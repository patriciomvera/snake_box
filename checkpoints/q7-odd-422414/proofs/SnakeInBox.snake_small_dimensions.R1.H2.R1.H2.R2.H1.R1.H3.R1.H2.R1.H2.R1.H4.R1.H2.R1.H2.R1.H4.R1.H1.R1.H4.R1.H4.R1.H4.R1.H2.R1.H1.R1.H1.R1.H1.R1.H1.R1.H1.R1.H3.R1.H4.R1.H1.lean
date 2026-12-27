import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2559980 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 63225878437907) (lf 120960977617098) (lf 3416479)) (node (lf 9731956871) (lf 103366643826858) (lf 199018181902378) (lf 138551351017536)) (node (lf 10805780631) (lf 7047028807) (lf 3187075) (lf 10805780631)) (node (lf 450599) (lf 7852499029) (lf 3162439) (lf 450599))) (node (node (lf 11208351879) (lf 7852171315) (lf 123709890978005) (lf 123154966773776)) (node (lf 3422773267) (lf 35738221912093) (lf 134156727763122) (lf 1982578)) (node (lf 120407060603019) (lf 14698504331) (lf 3522841) (lf 120407060603019)) (node (lf 483371) (lf 119311441748119) (lf 3473751) (lf 483371))) (node (node (lf 1812062219) (lf 100617260679318) (lf 8265136760400524181660) (lf 100066027552796)) (node (lf 1237015) (lf 139101174472885) (lf 1117027414004367540) (lf 1237015)) (node (lf 8117288054694580748428) (lf 13557612686) (lf 3457327) (lf 8117288054694580748428)) (node (lf 15906250925) (lf 53332287332377) (lf 3424615) (lf 15906250925))) (node (node (lf 7453250302387237781643) (lf 16711491737) (lf 942179) (lf 136351656640566)) (node (lf 118209782145171) (lf 696393) (lf 139104664527069) (lf 118209782145171)) (node (lf 106113677861009) (lf 133605092925651) (lf 3473723) (lf 106113677861009)) (node (lf 3288670225) (lf 136904298930377) (lf 3391859) (lf 3288670225)))) (node (node (node (lf 9799024774) (lf 102816619602099) (lf 1810525) (lf 3441023)) (node (lf 720655664502898824) (lf 1548349) (lf 139104127393965) (lf 133055269191766)) (node (lf 1946378251) (lf 14564270279) (lf 3293443) (lf 1946378251)) (node (lf 3288670247) (lf 14295916693) (lf 3244363) (lf 3288670247))) (node (node (lf 7305658333200028598407) (lf 12685058227) (lf 139103053766869) (lf 138548129792016)) (node (lf 12013723795) (lf 68723570745373) (lf 66528306159669) (lf 138555109113976)) (node (lf 837755303000948874) (lf 6241755211) (lf 3440927) (lf 837755303000948874)) (node (lf 12483657899) (lf 118761685926038) (lf 3440987) (lf 12483657899))) (node (node (lf 5033385995) (lf 12953510057) (lf 794719) (lf 119857237147676)) (node (lf 5838675991) (lf 7084401006900703232156) (lf 1693423836756607080) (lf 5838675991)) (node (lf 1812127759) (lf 184723054329872) (lf 3277107) (lf 1812127759)) (node (lf 8707709976289488486540) (lf 66526426767385) (lf 3309929) (lf 8707709976289488486540))) (node (node (lf 112710479093899) (lf 1116992775226982552) (lf 196819158614054) (lf 119859250413626)) (node (lf 963870386017198226) (lf 1745101) (lf 139104597278908) (lf 963870386017198226)) (node (lf 864779649611399312) (lf 120410953375891) (lf 3277117) (lf 864779649611399312)) (node (lf 106114751733905) (lf 9150593986187708924056) (lf 3539315) (lf 106114751733905)))) (node (node (node (lf 4764852231) (lf 133603213631667) (lf 53332555816989) (lf 3309953)) (node (lf 792721505079361672) (lf 68723839311931) (lf 63228563054643) (lf 1785946)) (node (lf 50031738724379) (lf 14564270217) (lf 3482023) (lf 50031738724379)) (node (lf 1384615) (lf 14832803989) (lf 3244369) (lf 1384615))) (node (node (lf 40133852274697) (lf 16443220149) (lf 139103053766813) (lf 105563317338136)) (node (lf 14161436819) (lf 106115557187757) (lf 13724936101522781667380) (lf 14161436819)) (node (lf 51131384569877) (lf 630797) (lf 3178789) (lf 51131384569877)) (node (lf 4094042157) (lf 53332287348821) (lf 3244381) (lf 4094042157))) (node (node (lf 10403029131) (lf 16711606441) (lf 1843297) (lf 136349911810076)) (node (lf 3691175943) (lf 175926223011888) (lf 136905574121688) (lf 3691175943)) (node (lf 157236471218190) (lf 63227623530515) (lf 3408183) (lf 157236471218190)) (node (lf 166029477363750) (lf 123709622509769) (lf 3457387) (lf 166029477363750))) (node (node (lf 918828892453707914) (lf 33539064487979) (lf 1621361843598065704) (lf 136351925076026)) (node (lf 1261021641035644936) (lf 5839052807) (lf 8658067577) (lf 1261021641035644936)) (node (lf 1482921) (lf 981902380739747986) (lf 3506497) (lf 1482921)) (node (lf 105564995911824) (lf 12765570287955625001034) (lf 3375481) (lf 105564995911824)))) (node (node (node (lf 10134560903) (lf 1089973376620331187) (lf 68725718556701) (lf 102264245534736)) (node (lf 5570207763) (lf 68723570860077) (lf 1666395090623021106) (lf 1835104)) (node (lf 6107389979) (lf 1486237360156401674) (lf 3391755) (lf 6107389979)) (node (lf 1908905) (lf 12617996333166656897046) (lf 3342675) (lf 1908905))) (node (node (lf 110512261177481) (lf 170427993702422) (lf 123709890863261) (lf 1245208)) (node (lf 29139004497941) (lf 103916399599773) (lf 139104664576213) (lf 29139004497941)) (node (lf 103914654638235) (lf 14832738445) (lf 3326245) (lf 103914654638235)) (node (lf 11611234445) (lf 53332287348761) (lf 3440993) (lf 11611234445))) (node (node (lf 11476787339) (lf 16711590041) (lf 123709823844512) (lf 117659958689846)) (node (lf 118207768879251) (lf 12953559217) (lf 68727329235005) (lf 118207768879251)) (node (lf 123705863938201) (lf 63228026183699) (lf 3522871) (lf 123705863938201)) (node (lf 1450033) (lf 119311441666201) (lf 3342701) (lf 1450033))) (node (node (lf 139279) (lf 1414163272302936090) (lf 7315677259) (lf 123158187999296)) (node (lf 1261056275853246472) (lf 14430036103) (lf 8658034753) (lf 1261056275853246472)) (node (lf 3691323431) (lf 5973385299) (lf 3195205) (lf 3691323431)) (node (lf 63225878454323) (lf 121510733439179) (lf 3187075) (lf 63225878454323))))) (node (node (node (node (lf 1138823) (lf 11289668611578937106450) (lf 120960977617050) (lf 3359103)) (node (lf 79174434898054) (lf 103366643826842) (lf 1941613) (lf 119861129461846)) (node (lf 7969714099905612644488) (lf 729161) (lf 3195139) (lf 7969714099905612644488)) (node (lf 319495) (lf 14564368595) (lf 3211591) (lf 319495))) (node (node (lf 11208417415) (lf 4094074901) (lf 123709890977997) (lf 1179664)) (node (lf 5570453523) (lf 68723839311917) (lf 16309174450) (lf 2031736)) (node (lf 120409073885339) (lf 119860459298954) (lf 3391773) (lf 120409073885339)) (node (lf 352267) (lf 119311441649815) (lf 3490135) (lf 352267))) (node (node (lf 2885804043) (lf 12953510069) (lf 9298154428528259072156) (lf 102265050841116)) (node (lf 1677910035) (lf 106115557073053) (lf 1135041812513849524) (lf 1677910035)) (node (lf 8117414157133615939732) (lf 6510190609) (lf 3506479) (lf 8117414157133615939732)) (node (lf 12684992653) (lf 66526426865689) (lf 3457383) (lf 12684992653))) (node (node (lf 15944059559947) (lf 864791196094234776) (lf 196819561496646) (lf 138550679928886)) (node (lf 118209782145159) (lf 178126521466952) (lf 139104664395965) (lf 118209782145159)) (node (lf 123705863905425) (lf 118211795902611) (lf 3506491) (lf 123705863905425)) (node (lf 4362477585) (lf 123709622395033) (lf 3424627) (lf 4362477585)))) (node (node (node (lf 1105927) (lf 133602945179827) (lf 53332555817045) (lf 3473791)) (node (lf 792713258540826760) (lf 35738222026805) (lf 16913375436) (lf 136353804124246)) (node (lf 3959660571) (lf 15638012103) (lf 3326211) (lf 3959660571)) (node (lf 7046766631) (lf 14832836821) (lf 3293515) (lf 7046766631))) (node (node (lf 1122313) (lf 16443154611) (lf 121510733455517) (lf 85772107743256)) (node (lf 14161207443) (lf 95509714816837451367415836) (lf 68727329415221) (lf 14161207443)) (node (lf 981870491076804746) (lf 7315497035) (lf 3473695) (lf 981870491076804746)) (node (lf 11544125578) (lf 118761685827734) (lf 3473755) (lf 11544125578))) (node (node (lf 5033517067) (lf 12953510041) (lf 6376087639) (lf 123155772080156)) (node (lf 47832447000599) (lf 9298010295745849426076) (lf 1693423836756607064) (lf 47832447000599)) (node (lf 157231907782670) (lf 1728595) (lf 3309875) (lf 157231907782670)) (node (lf 3288686631) (lf 123709622509781) (lf 3342697) (lf 3288686631))) (node (node (lf 112710479126669) (lf 1116998272919339160) (lf 1908841) (lf 123157785346106)) (node (lf 963870386017198214) (lf 14228750536) (lf 139104060407996) (lf 963870386017198214)) (node (lf 1008911880453062808) (lf 133605092909203) (lf 3309885) (lf 1008911880453062808)) (node (lf 105564995944616) (lf 1794139) (lf 3309941) (lf 105564995944616)))) (node (node (node (lf 2617434119) (lf 133602945163411) (lf 68725718605853) (lf 83572547584016)) (node (lf 1204243) (lf 33539064504349) (lf 1666395641519816786) (lf 133055537627226)) (node (lf 3959644179) (lf 1044953874296258696) (lf 3514795) (lf 3959644179)) (node (lf 1450153) (lf 1761367) (lf 3293521) (lf 1450153))) (node (node (lf 84122371432583) (lf 1499191) (lf 139103322218709) (lf 117657945423896)) (node (lf 7748434236364146507923) (lf 106115557187741) (lf 13724936103172250435636) (lf 7748434236364146507923)) (node (lf 10478164980977407000588) (lf 14832738507) (lf 3195173) (lf 10478164980977407000588)) (node (lf 7315267629) (lf 48934106603545) (lf 3318163) (lf 7315267629))) (node (node (lf 11476770955) (lf 16711606425) (lf 12987084341976450695256) (lf 138548935098396)) (node (lf 5838659591) (lf 175930450911292) (lf 2072701) (lf 5838659591)) (node (lf 157236471185422) (lf 63228026216531) (lf 3424567) (lf 157236471185422)) (node (lf 166029477363726) (lf 136904298930391) (lf 3539307) (lf 166029477363726))) (node (node (lf 1171471) (lf 32439015923739) (lf 136904835670185) (lf 138550948364346)) (node (lf 10330573011789929414664) (lf 1468220762355195910) (lf 8658067553) (lf 10330573011789929414664)) (node (lf 1482925) (lf 1089988771796639890) (lf 3522881) (lf 1482925)) (node (lf 1466419) (lf 12765570287955625000986) (lf 3424633) (lf 1466419)))) (node (node (node (lf 11208302727) (lf 1089971177462849682) (lf 68725718491165) (lf 105562780467216)) (node (lf 1812127763) (lf 68723570860061) (lf 134706483585203) (lf 133055940280416)) (node (lf 102814874558611) (lf 14698520779) (lf 3375385) (lf 102814874558611)) (node (lf 1400875) (lf 12617996333166656798742) (lf 3359063) (lf 1400875))) (node (node (lf 756688309946753158) (lf 170427993604118) (lf 139103322218653) (lf 133051108442136)) (node (lf 46731190542357) (lf 139100906021037) (lf 139104664576181) (lf 46731190542357)) (node (lf 121506840682651) (lf 15906480269) (lf 3359023) (lf 121506840682651)) (node (lf 15906218155) (lf 48934106505241) (lf 3490145) (lf 15906218155))) (node (node (lf 11476885643) (lf 12953395353) (lf 15101296800) (lf 119858981978166)) (node (lf 100615582834823) (lf 12953559201) (lf 14020102025498824900700) (lf 100615582834823)) (node (lf 106113677893777) (lf 12470404365078758055954) (lf 3359035) (lf 106113677893777)) (node (lf 4362477613) (lf 136903762043033) (lf 3285391) (lf 4362477613))) (node (node (lf 122891) (lf 1414162721943142426) (lf 199018853187658) (lf 1572928)) (node (lf 88520954929301) (lf 117661167575174) (lf 8657838145) (lf 88520954929301)) (node (lf 335911) (lf 6241820755) (lf 3227973) (lf 335911)) (node (lf 63225475784723) (lf 121510733439131) (lf 3219847) (lf 63225475784723))))) (node (node (node (node (lf 1204359) (lf 11289920813158069854226) (lf 120960977551514) (lf 3383707)) (node (lf 1140957193) (lf 103366643761306) (lf 8389501005) (lf 123159664394326)) (node (lf 1269787) (lf 860233) (lf 3260675) (lf 1269787)) (node (lf 12215189671) (lf 14832804051) (lf 3162443) (lf 12215189671))) (node (node (lf 13355901063) (lf 7852236853) (lf 139103322218715) (lf 133050571571216)) (node (lf 12013707411) (lf 68723839311901) (lf 2007157) (lf 2064508)) (node (lf 120409073868947) (lf 1679437) (lf 3359007) (lf 120409073868947)) (node (lf 3959775243) (lf 118211661586583) (lf 3359067) (lf 3959775243))) (node (node (lf 5033287691) (lf 12282405017) (lf 9298167940976408625308) (lf 105563585773596)) (node (lf 1677910023) (lf 139101174472877) (lf 1135043461982617780) (lf 1677910023)) (node (lf 8117414157133615939724) (lf 6510157841) (lf 3522863) (lf 8117414157133615939724)) (node (lf 15906349229) (lf 53332287234073) (lf 3178857) (lf 15906349229))) (node (node (lf 86321394720907) (lf 1116998272919437480) (lf 196819561496614) (lf 105565599039546)) (node (lf 819738705199775878) (lf 1679561) (lf 139104597410012) (lf 819738705199775878)) (node (lf 123708011454617) (lf 133605361361107) (lf 3522875) (lf 123708011454617)) (node (lf 35737416572945) (lf 136904298930329) (lf 3473779) (lf 35737416572945)))) (node (node (node (lf 1006706695) (lf 133603213615283) (lf 53332555817037) (lf 3506559)) (node (lf 792721505079378060) (lf 35738222026797) (lf 15906472108) (lf 138552827412566)) (node (lf 6107144219) (lf 13490512009) (lf 3350935) (lf 6107144219)) (node (lf 3288670217) (lf 16443449557) (lf 3178833) (lf 3288670217))) (node (node (lf 13745036271623) (lf 1548469) (lf 139103053766861) (lf 100065759117336)) (node (lf 12013756563) (lf 95509714830349899516968988) (lf 68727597867061) (lf 12013756563)) (node (lf 981886983751221386) (lf 761933) (lf 3490079) (lf 981886983751221386)) (node (lf 12483649674) (lf 118211594469526) (lf 3490139) (lf 12483649674))) (node (node (lf 80396297311661228071944203) (lf 16711688375) (lf 778331) (lf 1277980)) (node (lf 3691175955) (lf 9298023808193998979228) (lf 1693423836756508760) (lf 3691175955)) (node (lf 1288081172219478030) (lf 50033618231379) (lf 3326259) (lf 1288081172219478030)) (node (lf 3288686607) (lf 136903762043093) (lf 3391851) (lf 3288686607))) (node (node (lf 112711552868493) (lf 1116998272785121432) (lf 8121032777) (lf 1523770)) (node (lf 963870385950048390) (lf 1630279) (lf 1056863) (lf 963870385950048390)) (node (lf 160532187676712) (lf 133605361344659) (lf 3350935) (lf 160532187676712)) (node (lf 97318323159184) (lf 51133398278171) (lf 3342709) (lf 97318323159184)))) (node (node (node (lf 4764917767) (lf 133603213598867) (lf 68725987057749) (lf 85771570872336)) (node (lf 1812111379) (lf 68723570860085) (lf 1666395641519816754) (lf 136354072559706)) (node (lf 3959644171) (lf 1663051) (lf 3547567) (lf 3959644171)) (node (lf 11879653513) (lf 48934106587159) (lf 3162451) (lf 11879653513))) (node (node (lf 92918464454791) (lf 30239992635415) (lf 123709890928797) (lf 119856968712216)) (node (lf 1220629) (lf 139101174472891) (lf 139104933028083) (lf 1220629)) (node (lf 10478164998020038606868) (lf 15906480331) (lf 3260709) (lf 10478164998020038606868)) (node (lf 11879686315) (lf 53332287348809) (lf 3375457) (lf 11879686315))) (node (node (lf 13624254603) (lf 12953493657) (lf 123709890961569) (lf 102266795671606)) (node (lf 5838921751) (lf 1441222253865304112) (lf 70926889558077) (lf 5838921751)) (node (lf 88521223381137) (lf 50033618214931) (lf 3473719) (lf 88521223381137)) (node (lf 166029477330958) (lf 123709622509721) (lf 3178861) (lf 166029477330958))) (node (node (lf 1140973579) (lf 1414163272303001642) (lf 16644907176) (lf 117660629778496)) (node (lf 1261056275853262868) (lf 14430052551) (lf 8658067521) (lf 1261056275853262868)) (node (lf 12081004712) (lf 1089990970819895442) (lf 3547567) (lf 12081004712)) (node (lf 32439284441139) (lf 12765570287955624935450) (lf 3449251) (lf 32439284441139)))) (node (node (node (lf 13355786375) (lf 1089973376486105234) (lf 105181121517887267174711324) (lf 117657408552976)) (node (lf 3422740499) (lf 35738221977629) (lf 16376553682) (lf 136354475212896)) (node (lf 120407060603027) (lf 13758980235) (lf 3424537) (lf 120407060603027)) (node (lf 368683) (lf 12617996332616565440534) (lf 3408215) (lf 368683))) (node (node (lf 900812294652502150) (lf 1396146124410372118) (lf 139103053717661) (lf 136349643374616)) (node (lf 86321931657363) (lf 139100906021021) (lf 139104933028053) (lf 86321931657363)) (node (lf 121506572181645) (lf 1663175) (lf 3408175) (lf 121506572181645)) (node (lf 12685025453) (lf 66526426882073) (lf 3514795) (lf 12685025453))) (node (node (lf 13624369291) (lf 16711688361) (lf 15101264032) (lf 123157516910646)) (node (lf 118207768879239) (lf 12953460897) (lf 14020102025498824769596) (lf 118207768879239)) (node (lf 123705863938193) (lf 12470512451469814947858) (lf 3391803) (lf 123705863938193)) (node (lf 3288702993) (lf 136904298930389) (lf 3482023) (lf 3288702993))) (node (node (lf 122887) (lf 103916399648923) (lf 199018853187626) (lf 133053792796736)) (node (lf 84122774184073) (lf 1646665) (lf 14167680481138641207360) (lf 84122774184073)) (node (lf 3691323431) (lf 7852433491) (lf 3293509) (lf 3691323431)) (node (lf 32439284424723) (lf 121510733373595) (lf 3375485) (lf 32439284424723))))) (node (node (node (node (lf 1204363) (lf 11289920815357093109778) (lf 120410617757850) (lf 3408255)) (node (lf 3288473609) (lf 102816283967642) (lf 1639378441399271468) (lf 1753174)) (node (lf 1946378259) (lf 7047159881) (lf 3285391) (lf 1946378259)) (node (lf 11275657350) (lf 16443416787) (lf 3195211) (lf 11275657350))) (node (node (lf 13356032135) (lf 1482931) (lf 123709890977949) (lf 136349106503696)) (node (lf 10403111059) (lf 68723570810909) (lf 68727597867123) (lf 136355683172466)) (node (lf 120409073868939) (lf 630859) (lf 3408159) (lf 120409073868939)) (node (lf 102815948431499) (lf 118761685926086) (lf 3391835) (lf 102815948431499))) (node (node (lf 2885902347) (lf 16711606453) (lf 6510338139) (lf 117658213859356)) (node (lf 3691192343) (lf 139101174472861) (lf 2039929) (lf 3691192343)) (node (lf 8117414155484147122316) (lf 184724396539976) (lf 3162419) (lf 8117414155484147122316)) (node (lf 15906218125) (lf 66526963769369) (lf 3211625) (lf 15906218125))) (node (node (lf 112709673787531) (lf 1116998272919437464) (lf 196819561267238) (lf 117660227125306)) (node (lf 963853893275631750) (lf 1745097) (lf 139104597409980) (lf 963853893275631750)) (node (lf 123708011454609) (lf 133605361377491) (lf 3244349) (lf 123708011454609)) (node (lf 106114751766673) (lf 9150562459341049888920) (lf 3506547) (lf 106114751766673)))) (node (node (node (lf 1543626759) (lf 102816619585683) (lf 68725987057755) (lf 3539327)) (node (lf 792721505079378056) (lf 35738222026781) (lf 1990771) (lf 123159932829786)) (node (lf 50029725442067) (lf 15638143177) (lf 3449251) (lf 50029725442067)) (node (lf 7046832169) (lf 16443482325) (lf 3211601) (lf 7046832169))) (node (node (lf 22541666230281) (lf 2007221) (lf 121510733389981) (lf 102264782405656)) (node (lf 14161240211) (lf 106115557187765) (lf 13724918087124272185396) (lf 14161240211)) (node (lf 1286173) (lf 893005) (lf 3522847) (lf 1286173)) (node (lf 1417261) (lf 1777753) (lf 3539291) (lf 1417261))) (node (node (lf 9597722763) (lf 12282306713) (lf 778327) (lf 133051376877596)) (node (lf 5838659603) (lf 1581121) (lf 16712114393) (lf 5838659603)) (node (lf 157236471218198) (lf 63227757764691) (lf 3359031) (lf 157236471218198)) (node (lf 3288653839) (lf 119311441764505) (lf 3441003) (lf 3288653839))) (node (node (lf 918820095555379338) (lf 1531963) (lf 8121032745) (lf 133053390143546)) (node (lf 1253401) (lf 5839069255) (lf 25636634718) (lf 1253401)) (node (lf 1417385) (lf 1089990970954121427) (lf 3375425) (lf 1417385)) (node (lf 105564995944592) (lf 51133398212635) (lf 3252619) (lf 105564995944592)))) (node (node (node (lf 9597689991) (lf 837769598330101906) (lf 68725987057693) (lf 100065222246416)) (node (lf 3422724115) (lf 33539064438813) (lf 1666395641519685682) (lf 138553095848026)) (node (lf 6107127819) (lf 6107521035) (lf 3383707) (lf 6107127819)) (node (lf 1384585) (lf 12617996333166656897094) (lf 3227987) (lf 1384585))) (node (node (lf 110511187435657) (lf 170427993702438) (lf 139103322218701) (lf 123155503644696)) (node (lf 15944596496403) (lf 139100906021045) (lf 136905641320629) (lf 15944596496403)) (node (lf 10478164998020038606860) (lf 15906611405) (lf 3309861) (lf 10478164998020038606860)) (node (lf 12684992683) (lf 66526963769431) (lf 3408225) (lf 12684992683))) (node (node (lf 10403045515) (lf 16711688373) (lf 15101296856) (lf 105565330604086)) (node (lf 100615582834835) (lf 175930450911280) (lf 68727329366077) (lf 100615582834835)) (node (lf 106113677893785) (lf 63227757748243) (lf 3506487) (lf 106113677893785)) (node (lf 166029074677774) (lf 136903762043081) (lf 3244397) (lf 166029074677774))) (node (node (lf 1140973575) (lf 1414163272303001626) (lf 15638003880) (lf 119859653066816)) (node (lf 1261056275853262856) (lf 118210990497927) (lf 8658034785) (lf 1261056275853262856)) (node (lf 1368103) (lf 1089990970954113170) (lf 3178821) (lf 1368103)) (node (lf 63225610018867) (lf 12765570287405265141786) (lf 3539321) (lf 63225610018867)))) (node (node (node (lf 10134610055) (lf 4094074931) (lf 105181121531399715324264476) (lf 119856431841296)) (node (lf 5570224147) (lf 68723839311925) (lf 16376553650) (lf 138553498501216)) (node (lf 102814874558603) (lf 120410282221707) (lf 3490073) (lf 102814874558603)) (node (lf 3959775243) (lf 119311441748167) (lf 3424599) (lf 3959775243))) (node (node (lf 1138699) (lf 12282388631) (lf 139103053652125) (lf 138548666662936)) (node (lf 954862087250813074) (lf 106115557138589) (lf 139104933028021) (lf 954862087250813074)) (node (lf 6936696433977169445004) (lf 1630351) (lf 3440943) (lf 6936696433977169445004)) (node (lf 11879686285) (lf 66526963769429) (lf 3539297) (lf 11879686285))) (node (node (lf 13624500363) (lf 16711688345) (lf 123709823844512) (lf 1490998)) (node (lf 118209782161559) (lf 106115489988768) (lf 14020102025498287898684) (lf 118209782161559)) (node (lf 123708011454621) (lf 120410953392339) (lf 3440955) (lf 123708011454621)) (node (lf 4362477609) (lf 123709622493337) (lf 3359091) (lf 4362477609))) (node (node (lf 9731956875) (lf 846779546229620890) (lf 199018852991018) (lf 136352327729216)) (node (lf 119307280507029) (lf 598087) (lf 3162371) (lf 119307280507029)) (node (lf 3691307015) (lf 7852466261) (lf 3342661) (lf 3691307015)) (node (lf 63225878470707) (lf 120410684874907) (lf 3391869) (lf 63225878470707))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1492355c367074d 0x1ab62b785258c0a 0x17d429f46af829e 0x1ace302856e8d63) (w 0x18e235ac6ad05a9 0x1ade3518699078e 0x111c35cc119029d 0x15ca35dc6950ce2)) (q (w 0x1af616b85738a2a 0x14b416b85130ae1 0x1b0608282828d7f 0xbaa361c5f50be5) (w 0x14942f843d987b2 0x17cc2fa85b88d8b 0x17ce29285b48b73 0x145e28b860309dd))) (q (q (w 0x16d4363c6050c05 0x18142ad46c989de 0x15f42d985368ab7 0x170a365c2e302da) (w 0x1b3623485c38a22 0x13bc363c6c70be1 0x14ee359853a8d9f 0x742297c5150a5d)) (q (w 0x84414046d18302 0x1a44208864c8da7 0x1b5e30684ee8dab 0x14aa36cc52d0a26) (w 0x193236dc5410bba 0x3741d546dd851e 0x1b8608c81508dbf 0x22371c1a103a5)))) (q (q (q (w 0x17e42a346e5842a 0x151e0b682050a62 0x542373c22f0989 0x31c0a946e98db6) (w 0x1bb611382168dd7 0x1bbe0db81bb09cd 0x1bc60ab81590cf1 0x19dc33c84250d01)) (q (w 0x16c42f7857a8de7 0x12d425046f585c6 0x1a0415986728def 0x1bee12a81748df3) (w 0x1be416382bd0cc9 0x16ee2de85ba8df3 0x1692287c50f0aa5 0x1bfe2da86fd8c0a))) (q (q (w 0x149c2aec6010ab9 0x1bf637e85fc8e03 0x116a304c60909dd 0xf8c1ef82eb086e) (w 0x10cc175470388ba 0x70416f4705886e 0x1bea383c2c509d6 0xc6c202470984b6)) (q (w 0xf3c1ec470b885a 0xf66212845a879f 0x153a386c5110a81 0x144c2ab454f8c0a) (w 0x167a2abc52d0476 0x1c3e294859f8bea 0x18142cd47118736 0x143c294459b8be2))))) (q (q (q (q (w 0x15042ee860a8e27 0x151238ac1d509de 0x10b417545458a2a 0x19641db86608e2f) (w 0x18042ff47198cba 0x144e289852c8e37 0x14d410385070a91 0x14b62bb82e28a0f)) (q (w 0x14360b6850d0a71 0xa0a29cc3210809 0xda41d4471d856a 0x1c862ae85508e3f) (w 0x169a391c4b5093d 0x1c4c0a547258c02 0x1c9e38284568297 0x116a394c4b509a1))) (q (q (w 0x1ac42a9472b8e0a 0x144429581528aa7 0x1c440a945118a82 0x113c22686828a83) (w 0x1cb619084008d63 0x1cbe148828f0ca5 0x13bc16a86b30c05 0x1cc635f81528c07)) (q (w 0x1cce325810d0d1d 0x54a306c5bd0c19 0x13dc35147358db2 0x82414047378d32) (w 0x104c3474739855e 0x9e239dc64b0d3e 0x99a39ec29b0342 0x9a2133c26b02e2)))) (q (q (q (w 0xb5a135c16f02e6 0x17d42f1473f83c6 0x177e30285de8e83 0x9960b7817304c9) (w 0x1816189835f05d5 0x1d0e2f086010aa1 0xa0a3a2c1f30501 0xb4a3a3c227045a)) (q (w 0x154c0eb47498ade 0x1d2e2fc84fe8aa7 0x1d360b680010a62 0x17823a7c19d0346) (w 0x177c2f845e18c02 0x74c29d82d48bbf 0x140427f80008a77 0x14061c2844489ff))) (q (q (w 0x9ea3a8c1a10ce1 0x6040eb475383fe 0x145628a85648eab 0x11a22b2c4a709b9) (w 0xa2427447578302 0x10a438b4759894a 0x1c5e1c684c08853 0x52e063814b0471)) (q (w 0x100a3adc0790c41 0x17742e8475d824a 0x173630085cc8ebf 0x118424047618aa2) (w 0x178c2fa85ce8ec7 0x178e28a82748b9f 0x16562bb85f90b29 0x115a2c2c5f90b09)))))) (q (q (q (q (q (w 0xc440484765884a 0x1da615a84e88ecf 0xbaa3b5c1e30c45 0xeb41d482f50796) (w 0xf4417a83aa8edb 0x1dc61b384068edf 0x115a2e0c5f50b81 0xbaa3b9c2eb0846)) (q (w 0xa6c32247758846 0x8c01383ac8eef 0x1dee1c582ea8ef3 0x1df601080270681) (w 0xbaa3bfc0a70751 0xeb23c0c3cb07a2 0xf84175478385f2 0x177e2ef84ca8f0b))) (q (q (w 0x115a3c3c16f04d9 0xe1417547898f02 0x134411784c28f17 0x1e3e21087748f1b) (w 0x7ba3c8c3bd0995 0x8e20f7c1f102de 0xc6c1a041f18e42 0x1e2618d87888e43)) (q (w 0x98a3c9c3a108ad 0x66423b4795844e 0x7c1a0479789a2 0x61e0c881868f33) (w 0x7fc0f8479b8482 0x8b416f41f18ea6 0x43a585768ea7 0xc4016857785c6)))) (q (q (q (w 0x3d407b80bb016e 0x7d40fe874c8e97 0x138c11884c483fb 0xb7c0c982688f3b) (w 0x1e8610882408f3f 0xb9417483e708b9 0x1e9610882868f47 0x13923d3c2b10509)) (q (w 0x11cc26847a9871a 0xe601c82ea88e7 0x1b7a3d5c3670751 0xe3c24e46df879e) (w 0x1ebe21284e88f5b 0x185a0ccc19909a1 0x141c0b647b180f2 0x1ece19c808a8a0f))) (q (q (w 0x17ce0a785f308a5 0x1ed620383330805 0x1ede22780c9029d 0x149a3dcc2110945) (w 0x59c22d47bb8c02 0x13bc36384ca8f7b 0x114a3dfc4a70d8f 0x1c9430347c18d92)) (q (w 0x103c27783f10f87 0x1d223e2c44709e6 0x9e23a4c4f9054a 0xf4c1d447c78e02) (w 0x8e438981528f93 0x8ac24d84c08f97 0x120413984988f9b 0x74186803c84e7))))) (q (q (q (q (w 0x169e3dd85a6803b 0xd361aa834d0aed 0xf7e1f183df05d5 0x16aa3c2c3dd0f09) (w 0x12041f885d10bba 0x8ac11882808b57 0x1776085814e8ba3 0x1edc06483b90e21)) (q (w 0x23400b803c8f77 0x1bfc22940178122 0x84424f46ff87e6 0x1f4636c814e8f9f) (w 0x54a389c7130471 0x53a3e9c3990e1e 0x181c27747118e22 0x1f562ff86010c0f))) (q (q (w 0xe6c277860d0b45 0x183636c86b88737 0x17fc30085b708a5 0x17fe3ea84da8b6f) (w 0xb8a3ebc40f0f81 0x3541cd457f8afe 0x1c0e0b287028737 0x11722d1c5bd0b45)) (q (w 0x145430747d982c6 0x1f76277827b0fb7 0x183c2acc5750ab1 0x32c3efc4ef0472) (w 0xe9c01283a88fc3 0xd601a808a8fc7 0x1e5a3f2c3af08ad 0xf4c22b47e787a6)))) (q (q (q (w 0x182e30584ee8fd3 0x115a3f5c0d5029d 0x1b3c26647ed866e 0x15f42d985ea8d9f) (w 0xb8a3f7c2e30962 0x35411c457b8af6 0x1fce11882828fe3 0x9ea3fac4b509c9)) (q (w 0x15f417147f78232 0x128c11584c48afb 0x62c23847f9893a 0xb8a0c5c46308d2) (w 0x16f42d644638b2a 0x16b609384068b2b 0x16923edc7db09dd 0x1f6c13b45a58d66))) (q (q (w 0x1f6e21984e48d67 0xfca3fdc3af08b9 0x11723e1c4ef0f86 0xa0a3fec45b0716) (w 0xe3c3ce47ff8566 0x1bae22486ea8f3b 0x1b8235cc44d0d71 0x111c3eb48018892)) (q (w 0x1eee22487ba8faf 0x237fc4470dfd 0x142c00045098a12 0x140e28180008a17) (w 0x132000c5050001 0x14c40b6404d8a32 0x1466299816c8a0b 0x5b2298c53502d9))))))) (q (q (q (q (q (q (w 0x15e4171416d8a6e 0x13be30784ee85c7 0x148a27ec61109f9 0x180402645238c02) (w 0x14762fa851c809b 0x148228fc5bd0a3d 0x17e42c045218aea 0x14d62fd85868a67)) (q (w 0x1462281c5fb0a05 0x17ec17145198bf6 0x14de2f7859685c7 0x22bac5ef0af5) (w 0x176c29840018bb6 0x15e62d9858a8a63 0x14222bdc5b30b25 0x16cc2be45098b66))) (q (q (w 0x15362b6854c8afb 0x1f32285c56d0a15 0x113c3f5456d870e 0x161e27987d68b03) (w 0x115a1cdc44f0735 0x84120458b8666 0x165e08c87b68b27 0xb4a2d9c43908b5)) (q (w 0x2c424f45bd851e 0x11bc36545db86e2 0x16c0d5446f88da 0x14055879a8bdf) (w 0xa0c02d812a8beb 0xa0c0db81aa8bf3 0x2bc300c2870bf7 0x145c2b7460f800e)))) (q (q (q (w 0x1f3617683408c23 0x10123ebc5130f6d 0x166c1cc431f863e 0x42c13b459b8996) (w 0x200e08685808fd7 0x128a3d6c3850f59 0x1232402c49f070e 0x1f6c403c4e9038a)) (q (w 0x202616182de8fb7 0x202e21c815d08b5 0x1eda406c61105ad 0xad4275480f821a) (w 0x4141a584029023 0x3243db88138732 0x205636b85130b46 0x17ee10885fb0f49))) (q (q (w 0x166a40bc7d509b9 0x1844169459b8196 0x17262be85c88c23 0x20661de80c90fa5) (w 0x125240dc50b0b95 0x32439a481d83e6 0x201e40384e4903f 0xfca410c34b0751)) (q (w 0x17d2411c10d0826 0x8c426045f58162 0x20960f982828463 0x13aa413c7410b51) (w 0xd72118c4e50462 0x118423d446388c6 0x10f421f82ea9053 0x20ae28685d8887b))))) (q (q (q (q (w 0x1ea6118838b0f51 0xeac1d380ab06e9 0x12e41b0849c905b 0x12ee25d849e905f) (w 0x10762ba85b10839 0x16c614382bb0355 0x86a418c2b50509 0x20ce14382850452)) (q (w 0x13aa41ac2f705d5 0x7cc11c427d84fa 0x20e62b782d6906f 0x20ee20280af06e5) (w 0x116a22cc3af08b1 0xa44301483d82be 0x183e058860e907f 0x210614181b50bdd))) (q (q (w 0x125a421c0c11041 0xb4a422c1f30696 0xbaa3acc6c70eb2 0x872215c42f0856) (w 0xbaa217c241044e 0x10021e6c3d7079a 0xa44169483b9076 0xa14056821a908f)) (q (w 0x1d0424948498502 0x83c120484b8c12 0x213e08287d0909b 0x5c623b81710985) (w 0x13a223bc36d0945 0x31c0a744c3838a 0xcdc19a840090a3 0x2156108828290a7)))) (q (q (q (w 0x215e25b820d0941 0x127242cc29f05a5 0xcd427245db8bb6 0x217618d883a90b7) (w 0x12f617384bd0f2d 0x124c24c82210965 0x2176174885c90bf 0x20b2430c42b0809)) (q (w 0x114a431c2e705ea 0xad414045b98b72 0x15f42f584ae90cb 0x21a6199877a90cf) (w 0x219e112837f10cd 0x21ae1b580e10751 0x136e26f886709b5 0x1e2a26fc229042d))) (q (q (w 0x1524101478b8666 0x219e174848c8a93 0xe5a436c3530731 0xd4c3e9486f86a6) (w 0xbd41d347d38192 0xf84382487186ce 0x1f2a439c45d08b6 0x145413c4875818e)) (q (w 0x21e62ac823a90ef 0x39a43dc1c109cd 0x4441f9487d814e 0x2206055800890ff) (w 0xbe41d540238046 0x198c15e86409107 0x142a442c40f0822 0x1412443c113022a)))))) (q (q (q (q (q (w 0xbaa444c1db03be 0x115c21ac439086a 0x223619784869117 0x5b2447c28b05a5) (w 0xa12448c1db03be 0xe0c24e48938246 0xe0c1b8438d871a 0x225e11484e8912b)) (q (w 0x10023bac38b0ee9 0x150244cc405015e 0x79c40445418192 0x85610a82829013) (w 0x1b5a44dc80b07bd 0x65400e489d89f6 0x13aa00ec089011a 0x127a44fc1bd0382))) (q (q (w 0xa0225bc20d096e 0x1cf2450c285015a 0x11340a848a38222 0x2041a048a5821a) (w 0x10a420148a785f2 0x38407180089153 0x1e340b887969157 0x22b6115821a82e3)) (q (w 0xeaa3a1c7430475 0x1a62011c3a70046 0x1cc3e648af8892 0x6f411482cc9163) (w 0x22d605480089167 0x128c24e822b042d 0x22e61b384a2916f 0xd9c24e822b0945)))) (q (q (q (w 0x22ec10b84a29177 0xe0c1d548bb86ce 0x10ba1c1c2f90f06 0x5ec3a648bd830e) (w 0xcdc220417b8306 0x125a45fc4e909ce 0x15140e848c18bc2 0x23160ff82369187)) (q (w 0xc3e187830b0755 0x71e0dd81c700c1 0x10be45e8021085d 0x10122d8c5b10505) (w 0x231e2d68373070a 0xdca464c0b901f1 0xd944544373870a 0xa5413a48cb85d6))) (q (q (w 0x1174457429583ea 0xb8c2c78346919b 0x233e24484ea85c7 0xbea185c30b05f5) (w 0x118424a48d18612 0x144628881d691a7 0x197238ac1810e29 0x42c32648d58302)) (q (w 0x3543e548d78cda 0x178e2f184ee8f97 0x23661fd838506e9 0x13ac273838f0981) (w 0x127c40286e691b7 0x16e62dc84ca8dcf 0x237614381b70505 0x212246fc22d0501))))) (q (q (q (q (w 0xe141b848e18576 0x239637781aa91c7 0x1392473c1bb0919 0x89c46f44c38986) (w 0x103c208865291bf 0x23ae24484e691d3 0x23b634a83c70c69 0x98a395c3d10e55)) (q (w 0xd8c17548ef8332 0x192420b869686c7 0x129c312441791d2 0x12d427346298c52) (w 0x23c619b848c91d3 0x23ce17282e70885 0x116a20bc4170e75 0x23c4274473b91e6))) (q (q (w 0x23ce11788f189ce 0x39222cc40908b1 0x224a47ac3a90fc6 0x13ec3e04893857a) (w 0x23e60d0847c91ef 0x1b2a2cdc3bd0b35 0x116a017c031005e 0x1b34305403182ca)) (q (w 0xef431b46cd88c2 0xee434e48fb876e 0x18ca47dc8fb0c7a 0x87247ec685078e) (w 0x876115849b0162 0x23ee47d88fd0d15 0x1c247ec3df08b9 0x109c22d48ff80aa)))) (q (q (q (w 0x240e21c88fc9203 0x24162bf807b0a15 0x23623bac3d10ee9 0x13c42b248d9815e) (w 0x21b6225886c8acb 0x1b82411c44d1045 0x13c442c46e1889a 0x2276224889c90b3)) (q (w 0x1efa483c4fb05a5 0x113c40c490989e2 0x1f4e22687d29033 0x3aa2a0c44f0a81) (w 0x21ba074c0e9000a 0xf5c43140eb8896 0x20fe27a883e8897 0xc8a437c28f0c05))) (q (q (w 0x127a1fec05d07fa 0x100a262c805098a 0x1184232490b8812 0x243e434845a921b) (w 0xc7e4658429063d 0x1a6c347886d0d09 0x1a24253868c9197 0x244e1c383a89223)) (q (w 0x1bf641186fd09b9 0xa0a48ac0a70505 0x5cc39c85ef8bde 0x10944084739855e) (w 0x246610886e6922f 0x5d248dc4390f01 0x129c350491d8412 0x14c42b4491f8d4a)))))))) (q (q (q (q (q (q (q (w 0x15a63c284568a63 0x2284142805d0255 0x248e064886c9243 0x128a1c7c38f02e1) (w 0xd9c3f14925815e 0x424083850a924f 0xacc08d827e9253 0x24ae053828684ff)) (q (w 0x24b62b688d909d1 0xea41d683090ef5 0x236c43384c08ef7 0x70446d486791e2) (w 0xd2c485492f90ce 0x13c43ea85649217 0x1f560ff82388acb 0x1f3a498c2b70505))) (q (q (w 0x42c32447f38fe6 0x24d60a886e11267 0x118447c85cf0929 0x46449945cf83fe) (w 0x23e43b082369267 0x1d860ff84610302 0x11c4195837d0b91 0x126424a8301031e)) (q (w 0x74423284690902 0x1c3423081a10ec2 0x17842aa875f0b86 0x6040ff82370aa2) (w 0x155615a84e683a3 0x172606a80c70c65 0x190a3b0c1a10ca9 0x3243334937821a)))) (q (q (q (w 0x32432c49398c5e 0x1b822e4c5c90c5a 0x18b603c81d30db6 0x198232cc8c309dd) (w 0x68431648c38302 0x1ed43bd84028c5b 0x35411d493b86ce 0x24fe03d8508927b)) (q (w 0x1cc24a0c5a31195 0x17b2398c1e300f2 0x88410284af0a9a 0x250e3b5867a895f) (w 0x1a8a4a2c19303d5 0x6540f5494789f2 0x1bf24a4c08d0112 0x1bf6152841309ea))) (q (q (w 0xea24a5c2110941 0x79c16f494d8152 0x1e1e0b98786929f 0x5424a8c5250a35) (w 0x255608c895380f2 0x81a412c825092d 0x3040784207813a 0x25663af847c92af)) (q (w 0x184208ac11509fd 0x13d4308495b8892 0x191a224c4490522 0x21dc277495d8216) (w 0x226e44d845c90ef 0x2016251880506e1 0x20f24afc2c302e9 0xafc4af4961884e))))) (q (q (q (q (w 0x258e06884fe92bf 0x117a4b2c1bf027d 0x13ec437496787be 0x256e27d895a92d3) (w 0x116a4b5c8fb0d8d 0x21fa4b6c43b02b2 0xdf4259496f8822 0x25ae457896a8967)) (q (w 0x5d24b8c4b509d1 0xc042384973858a 0x8f24bac46508d2 0x4524bbc1d70292) (w 0x5e428281138226 0xa544bb829902fe 0x15642a287dd04ea 0x1d5208ac4ef0a2a))) (q (q (w 0x9e42b081798e1a 0xa56066896282ff 0x178a14cc40f09b9 0x1e1422e45618342) (w 0x1d5622d85e38872 0x12ce24a84b30931 0x25ca4b1c181046d 0x1f449f49798582)) (q (w 0x85e0588216927f 0x116a4bdc1650b91 0x25fe0ae897d8876 0x74a0f8c1a103e1) (w 0x68413a46db8db6 0x8bc11684e69303 0x261623084989307 0x2236138888d08f9)))) (q (q (q (w 0x23c24c3c0d70011 0x26260b984bf0452 0x13a225dc20b0975 0xdfc258498b8812) (w 0x121a1bfc4c9099a 0x257433344b19056 0x257625f88f09057 0x118430385cd0901)) (q (w 0x14342e58974931b 0x264603c86e2931f 0x115a4c9c93f1121 0x58c22d49958e2e) (w 0x5d44bc894e932f 0x125a4ccc2430492 0x6dc166499b86a6 0x2242166c283050e))) (q (q (w 0x79416b499d8a12 0x3543898580933f 0xaae29882aa9343 0x1852298c0790e69) (w 0x4342f949a380f2 0xd4c46085268be7 0x15bc39f49a5914a 0x103c40b473f8a2e)) (q (w 0x269e25a85da902f 0xe562ca839507e5 0x19724d4c0790c45 0x1f448249ab9342) (w 0x22941ac8379064e 0xc0c29783f307ea 0x181c27787c10e4a 0x189a1acc10d0822)))))) (q (q (q (q (q (w 0xe543e8490580f2 0x17ca1cac7c10dae 0xfb41cc44118822 0x1b5c3e087d10b46) (w 0x17be2f7828087db 0x17ce352840f0d21 0x26b632682a50d49 0x1a424d7c0570255)) (q (w 0x1a824d8c64d021a 0xd66326869106b2 0xe524d9c52f1149 0x73437043958232) (w 0x1b5c41f88770a26 0x22924dac1190522 0x143c49e49b78a26 0x25260d389489373))) (q (q (w 0x26ee032807f0111 0x26f600180050255 0x24c24dfc9ad05a5 0x4b248ec175123a) (w 0x722096c003000a 0x46432a49318512 0x270e0f1862c9383 0x18424e2c1cd10ed)) (q (w 0x154c11e49c78522 0x26d627a89b48aa7 0x13aa370c5130dc1 0x1be432249c98862) (w 0x272e05782828df3 0x1fda2bbc34f0aed 0xc5c1fb47f78342 0x6d40ba49cd822e)))) (q (q (q (w 0x27460c0890c939f 0x274e0b982c111e1 0x19b24eac4f30d49 0xac44a749d78342) (w 0xee406483ec93b3 0x276e121817487db 0x277616f81e703d2 0x277e34a84110ca1)) (q (w 0x18624f0c3c70ce1 0x278431749e380f2 0x279603c815293c3 0x27924f3c1e702e9) (w 0x1e430949e58192 0x18724f4c1510f6e 0x244426e495392a6 0x2fa4f5c68d0d16))) (q (q (w 0xe4609f81450722 0x204a4f6c2bf02e9 0x204e30487d10b3e 0xee43e084091029) (w 0x20541f68690902b 0x27be00f87a0902b 0x9344f8c7390989 0x13642b049f38422)) (q (w 0x1a2c47d86c70f82 0x7cc228868d0cce 0x100226cc24d0dce 0xe343d686ab067a) (w 0x9343fc46ab86ce 0x1364355c3670d56 0x259226cc81501de 0x114a3d6c2c305ba))))) (q (q (q (q (w 0x46434b45f38be6 0x114435b49658ce6 0x56c40449f581de 0x9ec08c86909013) (w 0x27d42f949f78a2a 0x27d60d089f68be7 0x93426c86c90be5 0x187c08c861889b3)) (q (w 0x17ce0a9814f00f2 0x17ca26cc9f309b1 0x242434446c98db2 0x1a9448486a08db3) (w 0x1ce6104873893ef 0x9344fbc9f70d45 0x93435144d989b2 0x26f226cc4d9078e))) (q (q (w 0x23c24fcc13b07f6 0x25ac345487b90f6 0x202436389de92d7 0x25ac45c86c902ea) (w 0x92411f849f094a 0x11440608243049a 0xfa24b5c81501de 0xeb61d483ad0612)) (q (w 0xfa417283230ef9 0x1e6c00182f90046 0x27d433640238482 0x13a420484530b7e) (w 0x25cc45f43e9858e 0x8c0f9821d07d2 0x1a1c41783ad06ce 0x25ac121824d0492)))) (q (q (q (w 0x136440a80ef08a2 0x10342ba856687d3 0x25bc1f9821f055a 0x157439287f704f2) (w 0xd2c08c86b90a4e 0x22e425181af11da 0x23ec4f0875102ea 0x12ec1268249047e)) (q (w 0x134c16784510182 0xbac10e88ea8acf 0x20bc17a83670046 0x25e40ba83ab0752) (w 0x12ec126824911f6 0xf041e283c70ace 0x3bc22883e9075e 0x1f4443402389b2))) (q (q (w 0xea406087d10e6a 0x15fc2f5885f0696 0x23e4240832b0afa 0x181c23085cd0bc2) (w 0x23ec4f086a70ea2 0xe941d0860487d3 0x414015870b0806 0x147c06087d101ee)) (q (w 0x244c26044bb8dae 0x181627485678e2e 0x12ee25d8175058a 0x1f020a1c15b0285) (w 0xb1c0a147518daa 0x1b2408280b50ea2 0x1b5c28f87d101ea 0x262a05ac7c10812))))))) (q (q (q (q (q (q (w 0x2d4060856712f2 0x1a1c3e084090976 0x93412484750486 0xf141e383e8816b) (w 0x93405a83af0782 0x205407784510046 0x22011c4d909a6 0x17d440882df13f2)) (q (w 0x6ac3dc81bb036a 0x844369828300b6 0x8c0a1c2b5016b 0x1dec27443c789b2) (w 0x24b434383e98ace 0x6ec1408831047e 0x93443388db0912 0x8c1e382b50e72))) (q (q (w 0x254a011c81509b2 0x43433443c79056 0x247c46944bb8c86 0x92c31c44d98d42) (w 0x24fc2a540238046 0x159e0bd86588a3f 0x1b262ee86b90c91 0x1a1a374c6e903a5)) (q (w 0x191a3a8c6390772 0xff21dcc62b0772 0x7a44f343fd8666 0x20ae223896e902b) (w 0x245242fc44d1399 0x8243f948878152 0x1f6e21987da8fe7 0x226a3e5c44f0f95)))) (q (q (q (w 0x13cc40b489b82aa 0x10462238410902f 0x1f6a14cc4f30531 0x11344aa47db8972) (w 0x203627c880c91d7 0x1a8a223c447102d 0x247c3c844d989b2 0x205e31c86a30d0e)) (q (w 0x6aa476c1bb02e9 0x1efc34d4913836a 0x23ea3dfc0230d3e 0x8c34e87bf0496) (w 0x18dc378864a8f7f 0x80a378c0c90216 0x207c31f4203854e 0xa9e31484a700f2))) (q (q (w 0x18a631c89e50c45 0x18ac40fc079103d 0x14bc31449158c2a 0x207c31d495589de) (w 0x1b64346496b8c4a 0x207c34546d992aa 0x1b6440fc6270c7a 0x25561de86388db3)) (q (w 0x207c36c896f8d0e 0x25ac15386c68db3 0x80c4f5495592aa 0x152c1ad841b092e) (w 0x24a428485990afe 0x254c45281090216 0x17f43a083c30792 0x242406280c30a26))))) (q (q (q (q (w 0x1cd436b85170c12 0x191c344861d00f2 0x2554319868d1222 0x59c0b2881f0466) (w 0xa0a101c7bf02be 0x8444a5835b8f3a 0xe64409866b0696 0x168c08287330216)) (q (w 0xf2632586d70fa2 0xf2403c815b0c41 0x23ec31b80c90e6a 0x92c01182030d0a) (w 0x204c108835a8b33 0xd2c30f86191296 0x144c0a9839900f2 0xa0a1adc6d70b46))) (q (q (w 0x17f649c821105b6 0x1e431383bd0c25 0x42c2fe815306b6 0x144c4f48105021a) (w 0x59c0b286d7122a 0xd6e101859902be 0x1b5c28989f3078d 0x59c0af820306b6)) (q (w 0x92c31b42038b32 0x236a1adc7350192 0xad439c883111ce 0x232c082866b0e16) (w 0x192c06487b70216 0x5840ad88fb0c6e 0x168c1ad80790c42 0x8c34286d70a26)))) (q (q (q (w 0x20c412488ec86b7 0x254a2ccc2b511b6 0x41436b851313d2 0x5940b387390b32) (w 0x18622fec20306b6 0x245408589390a62 0x1b5c28983c713d2 0x59c0b285fd078f)) (q (w 0xd6e101835b02be 0x144c39a86f102a1 0x1b143db45318dae 0x92c47d86370996) (w 0x16c4728105094a 0xad410886d30506 0xf222fec6850d3a 0x56c47d86370192))) (q (q (w 0x14c403c862102c2 0xd6c16785fd0cd6 0xf2601186850406 0x59c0b28143078d) (w 0x80c1ad83c902be 0x3242ee4143849a 0x11743fe83e68407 0x24221e3c73b06b7)) (q (w 0x1b1a1e4c56508b2 0xa241e443e7877a 0x3244a086d688b3 0x14c634288fb0c6e) (w 0x18fa13fc20f04fd 0x18ea2fec9090f6e 0x1b1c48885fd0f6e 0x110c13f8391020a)))))) (q (q (q (q (q (w 0x117422d87fd075e 0x1b5c28982430f46 0x7b40df81b5103e 0x8c29882df0492) (w 0x92416f89e70286 0x5d20f6c1430486 0xac4157827f8492 0x1e445241ed83da)) (q (w 0x7b612581ec8723 0x1a5a2fec7fb1211 0x17f431f86730b2e 0x199c47586828c67) (w 0x165c34946478c3a 0x191c319863b0cde 0x90c0ba81e7103e 0x7b40a182df0492))) (q (q (w 0x1b5c28980230a62 0x9244af83c683db 0x8c298814303da 0xabc0ba41ed8496) (w 0x1b6412489dd0562 0x1a62157c24b0286 0xa9c3c843c78046 0x17c42fe868d0c7e)) (q (w 0x50c1e3881f0a2e 0xafc2ee8652854f 0x18fc33981750192 0x144c0de84590d1a) (w 0x80c32942bf8dae 0x2024346863f0ce6 0xafc3a9827f0792 0x1b5c28989dd0512)))) (q (q (q (w 0xa9c12482af078e 0x20244f642038286 0x277406485dd0ca2 0x80c345863d0ce2) (w 0x144c0a182a70492 0x193a101c2af0dae 0x19bc06485dd1202 0x80c34d863b0d12)) (q (w 0x144c0f681430046 0x23f20f6c2af0dae 0x7b2101c9970846 0x21ea0f6c24d0496) (w 0xa9e22d84330982 0x7b4121892f05bd 0x7b412489790286 0x18a434341ed849a))) (q (q (w 0x276c0f386d70a26 0x9240a182df0496 0x7b44f9866c855f 0x275c46b8278857f) (w 0x92414489db0586 0x27cc15f86070aba 0x5a157c1ed055e 0xb7a00bc45d0ece)) (q (w 0x90c15a86d3139e 0x19c41f3862e857f 0xb7c43d84a50cce 0x92c0f68249057e) (w 0x24120f6c143055e 0x1b8c22e83af0d8e 0x5d40f3860b0e1a 0x1a6443d84a503b2))))) (q (q (q (q (w 0x8c121824905be 0x25cc0f68143055e 0x50e15782430492 0x19aa0f6c20f0011) (w 0x1522157c667076e 0x235c3db40018002 0x27da1e3c6870c72 0x8c34c82dd0ff6)) (q (w 0xf442d982ea8793 0x1cd21e5c45d0796 0x118403c884b1086 0xebc350891f0c46) (w 0x8c34c816713ee 0x9fa1f3c1430d46 0xf9c3a982df0562 0x8444f843c98792))) (q (q (w 0x57c22e43c98792 0x121420d85fe87cf 0x7e41f3846f0c9a 0x19b435b84c90786) (w 0x1a9448f863909b2 0xebc0ba81af0d42 0x181c4fb85f10bc2 0x92c12183c90a2e)) (q (w 0x1a421f3c6a30492 0x158445181f31172 0x13bc28a86a50536 0x161c35586908837) (w 0x50c0af86990d6e 0x7644c844598d4a 0x2024311845905be 0x151420d864d0586)))) (q (q (q (w 0x924336817509de 0xf240a182430496 0xa6c3f542c387ce 0xf9e1d788208793) (w 0x19a432183910c31 0x8fc49683e88723 0x5bc24488ed10ca 0x1ce42cc886711b6)) (q (w 0xb0c0a183e9856a 0x2d616182b5016a 0x5d437181e70eb5 0x151415381d90cd6) (w 0x90c12482d909de 0x2d401182c305ba 0x13042198456854f 0x218c382441b8e2e))) (q (q (w 0x1ebc274845508b3 0xb0c12186990836 0x106e16d81430046 0xb7c12182c504fd) (w 0x9fe16182a70836 0x1c12153c7930801 0x127c274823f0ede 0x41445489328837)) (q (w 0x8fc24d827b0ede 0x147c102448983e6 0x147e04e821f0983 0x24d4364887704f6) (w 0x68424488b91266 0x13bc28985150cda 0x106c24782330dae 0x50c011869902be))))))))) (q (q (q (q (q (q (q (q (w 0xb6c161827f016a 0x1a64395845c816b 0xb0c05a81430046 0x1a1c1db86988047) (w 0xabc33840b58d46 0x9fe254846e8287 0xb7c4978249057d 0x253a157c243056a)) (q (w 0x1adc4fb42bf858a 0x106e070871e8587 0x1312161c4510585 0x1e82244c2110fe6) (w 0x12b42374531830e 0x1b3c0ed832d082a 0x19b441f88f70d8e 0x1056011867b0d4a))) (q (q (w 0x12b610780e10f35 0x1e6c060884f0911 0x1adc20a82c30422 0x61c42642c388a2) (w 0xea4422879a830f 0x247c35080b501be 0xb0c22886070bc2 0x2012161c9f7075e)) (q (w 0x24641614415824e 0x103c2db82988587 0x122609088608533 0x19ec35289c70cd9) (w 0x2472161c2c30046 0xd022a4c2850576 0x69c48e4561874a 0x1c2c17545498a92)))) (q (q (q (w 0x7b4141459785ea 0x17341f787628b33 0x181c47b87d10d42 0xa14141819b0422) (w 0x1a44208864d057a 0x102c236857e87df 0x23dc367850b081a 0x1a441f780c3018a)) (q (w 0x102447b43ef807e 0x256a2d9c05f080a 0xfbc2d982850512 0xb0c22886b70c72) (w 0x152412780230cf6 0x83c2d843ef8586 0xb0c1f780090b67 0x1adc06f80b487df))) (q (q (w 0xd6429880c10822 0x47c093864d0d22 0x14c41ac45b788a2 0x2405381250236) (w 0x1a1a1acc3ef0b6e 0xfbe1d783b70752 0x274146899d0acd 0x275c3fb8279043e)) (q (w 0x19b408c84ef0a2a 0x20042dbc07d0acf 0x19b433d86910c1a 0x17f636b8513007e) (w 0x54414789c512d1 0x10c446b86298c9a 0x144c2fe8321080a 0x19b4011867b0dae))))) (q (q (q (q (w 0x542161c3590586 0x19ec34887d10b6e 0x1b5c2898105007e 0x16dc09086288b6f) (w 0x19b433d86d70a26 0xd6401182c3020a 0x1f403d85668587 0x19ec348860d1002)) (q (w 0x159e36b85130cda 0xdb435089d71319 0x10242028403062a 0xda41f745b78f82) (w 0x16dc35b80b5130e 0x2401184510ace 0xd2423686ce8acf 0x1f403d84ff0b1a))) (q (q (w 0x144c196815100f2 0x41404986d70f82 0x159c05380af07de 0xb0e1ac82c30012) (w 0x100a1acc3610941 0xaf42cc43ef8862 0x159e01b808888db 0x1a8a1a4c0750691)) (q (w 0x84c23b42c38586 0x816145820488ef 0x128a2ccc3531309 0x1d622dbc2130bea) (w 0x22f22fec5170ade 0x8ac44b45f58bea 0x18be05689248c53 0x24ea1abc3570aed)))) (q (q (q (w 0x113c343457781c2 0x133c42d877c889f 0xc6c3c246338482 0xd7c17b87728c7f) (w 0x38c1e983a90756 0xbde35888af089e 0x191e07183d31105 0x25f217bc8af05ee)) (q (w 0xd9c3c1465382be 0xd02333c44f01c6 0xe0c175831b085e 0x38c002876f05f2) (w 0x10be33388af089e 0x20d2341c781115d 0x1e043f183ab06be 0xfa40b44685915e))) (q (q (w 0x116c2028123114e 0x8c43f6833507aa 0x22bc212868505d2 0x199c22780e305ee) (w 0x177c26c4231885e 0x7cc35184ed123e 0x1a0c18d877d0482 0xebc118866705ee)) (q (w 0x113c07182f90756 0xbde1ff83408463 0x8c41f4c44d0d21 0xe0c1ba87828463) (w 0x8fc251442f800a 0x108c396444d86ce 0x22bc226876d0012 0x113c1b384770462)))))) (q (q (q (q (q (w 0x13b61288174889b 0xfa21acc4b906b1 0xb24478444d889a 0x12e609285b28593) (w 0x16ce0038127118d 0x1db22efc2310011 0x22ba1b1c76f06c6 0xc6c1b142a7854e)) (q (w 0x2264211868286c7 0x177c070841b06c6 0xd8e1f4844f115e 0xa9c20281271179) (w 0x1c227844d0462 0xc4a153c3630642 0x5a412484750076 0x117417a834100fe))) (q (q (w 0x8c445782eb0f02 0xee22780df06c6 0xd0403f824d02d1 0xf4c17588cd05ea) (w 0x108c1b183210076 0x22bc15384270842 0xbaa01dc44f01be 0x108c210803b0ede)) (q (w 0xee22788af054e 0xfa2118c3d110c5 0x1c5c3d7403b8076 0x10943d48173038a) (w 0xad44968864854f 0x106e18d878086c7 0x1d0a226c31b0d05 0x11840c08493018e)))) (q (q (q (w 0x1a8432f891f0c72 0x10041a586a30076 0x22bc3f483d5089a 0x1a842e7865e889b) (w 0x4a409c87af094a 0x173e457803b04de 0xd8e091836302d1 0x19b41b188a70011)) (q (w 0xd0402b81ab0b9e 0x22642008405073e 0x1ea422d841b0906 0xf543f4844d054e) (w 0x113c4578457115e 0x106e19085b286c7 0x22ba1b1c36307d1 0xd8c1b384010f12))) (q (q (w 0x1dd41b1c3e9089e 0x404072444d915e 0xda41fc8341003e 0xbac17a876f074e) (w 0x117421084230076 0x113c4578363089a 0xd8e1fc83408077 0xfa21b4c2f50e09)) (q (w 0x1e0422e403b8076 0xfe612c816887d3 0x197a1c7c38f0f2d 0x6fc038444d92c6) (w 0xba227c089011e 0xbe07a80f70172 0x16ce0cc8795093d 0x173e320873d0ca9))))) (q (q (q (q (w 0x1a9228bc03b0a2d 0x13c435145df89e2 0xec08c83f289e3 0x1b5a333c6b90b4e) (w 0xec3e046838076 0x16962d282d68d0b 0xec16980c70d5d 0x1a3601d89b48d13)) (q (w 0x19ea308c03b0c21 0x57c3aa469789ea 0x1aae0ae845c8d37 0x139a2efc5df0d51) (w 0x251c33d46a98386 0x22dc05484a28d5f 0x155c0a746b18752 0x8fc2d945578076))) (q (q (w 0xc3c4398101093e 0x16ce25a84d10e0a 0x1c1227dc4fb0cf5 0x1b7433d43d187a2) (w 0x114e01d84528d8b 0x1172301c03b0c05 0x13c42ef46d787aa 0x177e0c0861689e3)) (q (w 0x2236cc94d11e9 0x1b4c42a805b0236 0x1b8e48d845c8dbb 0x197a34bc6970d49) (w 0x275434c46f18302 0x182601d86088e3f 0x23c2395c03b1019 0x2192396c2b504d6)))) (q (q (q (w 0x1f0a2fcc2b50bf2 0x26cc32247338076 0x215402d86d28e73 0x16e601d85b880b7) (w 0x54a0a7c03b029d 0xec1cb41538076 0x54601d8150872f 0xfd20a6c03b0299)) (q (w 0xec1f943f58076 0xfc601d83f087e7 0xe621cec03b0739 0xec1fb43998076) (w 0x1cd601d873487ef 0x177239dc03b1211 0xec3ef45dd8076 0x1d0e01d87e08e7b))) (q (q (w 0x13ba363c03b0d8d 0xec30344ef8076 0x182e01d860a8c0f 0x1f722cdc03b0b35) (w 0xec3e847538076 0x16ae01d85aa8eb3 0x1b323adc03b10fd 0xec42546cd8076)) (q (w 0x1dce01d886e8ecf 0x17fa3c4c03b10a1 0xec49a45ff8076 0x159601d85648f27) (w 0x452359c03b0d65 0xec4c641158076 0x196601d86588f2b 0x1c521cac03b0729))))))) (q (q (q (q (q (q (w 0xec43b47158076 0x1cc601d87308f3b 0x21d21f6c03b07d9 0xec37447a38076) (w 0x144601d85108dd3 0x17ca364c03b0d91 0xec36745f38076 0x8e01d80228d9f)) (q (w 0x1cfa161c03b0585 0xec14c473f8076 0x1c4601d87108533 0x17f2306c03b0c19) (w 0x26dc341403b8076 0x1efe297814e8bfb 0xfca388c0c90e21 0x24da3e0c5270e4a))) (q (q (w 0x23d23e1c14f0d72 0x5d23e8c3a9110e 0x21223eec25d04ae 0x5023efc2b504ae) (w 0xf142bf47e180ca 0x38c441457f8782 0x1fb608581508fd7 0x1e436dc6db02a5)) (q (w 0xc00380e68fe7 0x3d404a814e8ff7 0x14bc27740958186 0x116a0a6c14d1003) (w 0x76430148099206 0x204e0d08752901b 0x1e6a01dc4f90075 0x83c49545938b26)))) (q (q (q (w 0xff61fe8340903f 0x1be2410c5a301d5 0xfda37cc119021a 0x169c1fb483586a6) (w 0x20fe129816887ef 0x20b2422c4fb0d31 0x1abc22b84250b66 0x115c1b48697108a)) (q (w 0x1a5a2d9c697108a 0x16ce2d986af097a 0x1abc2d983d31089 0x98613081688b67) (w 0x1bce33a83530de5 0x212e34383530d21 0x62c1ce80131035 0xc5c2e185a308d2))) (q (q (w 0x124c2d585e50bce 0x4e343869108c2 0x1bbc478822d02e9 0xbb4009418b88e6) (w 0xfcc039810f0682 0x179c2a2859503a6 0x62c25284930bd2 0xbf423085ab062a)) (q (w 0x212c17586910c9a 0x10ec204819b098e 0x211422b84370866 0x269c35040138d2e) (w 0x10cc4a18013021f 0x16cc357884508ae 0x237c42440138d2e 0x117413086ae8317))))) (q (q (q (q (w 0x211422b86970876 0x9841fc817484c3 0x1a5c21d845d0d5e 0x1172130c84508ae) (w 0x211422b843b107e 0x1a821fcc6af0d2e 0xd2c37984738dee 0x268439281f307e6)) (q (w 0x195c401810d0a4e 0x19d433b864507f2 0x13ec35785b309a6 0x1a5c22b843b0812) (w 0xa0433643f9908a 0x1264144828f03e6 0x16a42b9874105a2 0xaec14242d18b5e))) (q (q (w 0xfcc3ad81050cda 0x1a84425846105a2 0x10242d9876b0bb6 0x10ec32686910866) (w 0x9840098697108a 0x124e422845707f2 0x197c4d887c11005 0x1d6a27dc64d0d22)) (q (w 0x1524230866d05a2 0x1dac0e4806f00a2 0x1a8442584fb03de 0x124c25a84e109c6) (w 0xfe434386910c9a 0x10dc21d826102de 0x16cc34b84570812 0x4e42280130d5e)))) (q (q (q (w 0x1be1dd86f5083d 0x4c34b87651089 0x1abc1f088448027 0x5a2168c01304c3) (w 0x1e1442241398272 0x5a6009831b0d5e 0x20ec22d813912e1 0xf9421283dd080a)) (q (w 0x4c2d986af108a 0xe6209cc1690d2e 0x18cc32f41698e1e 0x11a424c818103e6) (w 0x16842ce85c30bc2 0xbb446880eb004a 0x3ae3438353075e 0x3ac1a080730fa5))) (q (q (w 0x18e44d386a108c2 0xbac21b86870d22 0x1abc42283dd07ca 0x4c1d785b30d2e) (w 0x1392075c13905a2 0xbac19a8333099e 0x1a5c357884507ba 0x4e07582d10026)) (q (w 0x414086870b0d21 0xd4c35040eb8d2e 0x1a1c34b8691134e 0x4e431f84008273) (w 0x14a42cf83990696 0x1a1c07580c90f6e 0xf74175864d0c72 0x58c35783d307c2)))))) (q (q (q (q (q (w 0x115c22d83af02ba 0x23ba075c8450026 0x1a8425a88571296 0x1c941f9834b1096) (w 0x1a5c34387b70a4e 0x18e434886af0812 0xb4625a849c8273 0xd2c42583bb8d42)) (q (w 0x4e4064866d0cce 0x18e408685b30d0e 0x193434882610fb2 0x10dc21d86af05d6) (w 0x102442284250866 0x4e009869701d6 0xfca075c5d5090d 0x7cc0828497104e))) (q (q (w 0x98628b88388273 0x1e40a843dd8026 0x107e039873487f3 0x19a2249c321080d) (w 0x1822271c6c90f86 0xe62272c4950e82 0xe7227dc3bd0192 0xaec467439d8b46)) (q (w 0x168600986828b3b 0x181a157c24d055d 0x4343c445ab9182 0x179620784528b67) (w 0x182a2f3c2b30509 0x2c410d45e98ebe 0x18fe1f187d88c67 0x62a34bc9970e0a)))) (q (q (q (w 0x1abe0da81c111d2 0x236a364c17312b9 0x76416b46f39306 0x1bde0ac88088deb) (w 0xdc2387c0130c21 0x2be1c283fb015e 0x4c27886530e6d 0x1d964eb81d68ebf)) (q (w 0x3d218cc3270631 0x27c04c814f12a2 0x64c4e7409986ba 0x1154189435d85be) (w 0x88c3a647c18e0a 0x3d40c6800d0362 0x54c07b82d7012a 0xd0c1a2852c801b))) (q (q (w 0x10944d88710812b 0x63635184f1077a 0x72111c1671351 0xbac278833907ca) (w 0x23fa1a1c3090e0a 0x13c43af8089057e 0xccc43487850622 0x1e431183430682)) (q (w 0x1ff422e845b00e6 0x13c2199c0130446 0xd0e22d843b0eaa 0x10943c783e109e1) (w 0xf4c1e884f0868b 0xc9c18b834c8e23 0x1c941fa83f305e2 0xccc40785410a4e))))) (q (q (q (q (w 0xd1434883af0812 0x18e417e87110d0e 0x1c141a1864d07c6 0x1934086845d08b6) (w 0x11741a286910686 0xbc427f434d88b6 0xfcc2c6831706aa 0xbfc392834707ea)) (q (w 0x26c440785410a4e 0x13c419283e50c72 0x1c44343834d0886 0xd0c32683450d22) (w 0x11743fe8409075e 0xbc634c833308b6 0x109434889b107e9 0xf0c17143438812))) (q (q (w 0x18e435183458606 0x1a64178801302ca 0x21c07b434d864e 0x90432f43c38db6) (w 0x1da406080c70ada 0x2409483c30efa 0x109420288990802 0xc541a683170d22)) (q (w 0x149c294804d0a3a 0xfc084806302a2 0x59431c84f10c9a 0x4c0af81670c46) (w 0x4a634c82f10666 0x7840ee88c902d9 0x10942024087810e 0x1ba20eec1051362)))) (q (q (q (w 0x193428e8087810e 0x59c31181650c72 0xc540ee81510a52 0x3d21e1c50902be) (w 0x149428d80b70186 0x3143a540c382a2 0x18e432680c30786 0xc9c0b3862302ca)) (q (w 0x7740a885250a36 0xc9c1a2815f062a 0x59431c86a309e2 0x1a6417883330026) (w 0xb407b41dd8252 0x544294851d018a 0x3142848086818b 0xd0c22b83af0186))) (q (q (w 0x149c29487250a3a 0x18e4278864d02a2 0x57c0b3862302ca 0xa0a043c3330026) (w 0xad43b484030ada 0x4144d888d7084a 0x4a40ee80868187 0xbc40af84f10186)) (q (w 0x197a043c6990026 0x7cc38b814b0da6 0x13a44eb88650ba2 0xad44eb40c58336) (w 0xd0c22b80c501ef 0x30c0a885270e4a 0x4a60af81650c72 0x1d2a07bc0f70025)))))))) (q (q (q (q (q (q (q (w 0x147432680c7069a 0xc9c06181510a52 0x59431c80870252 0x13c40af81670c46) (w 0x1a64009833305e2 0x66c43289d68297 0x77600984f1010e 0x1dbc36987050c09)) (q (w 0x1d2a1a2c19b13ae 0xd1434380c9077a 0x197c0ee8243047e 0x4a407b83270296) (w 0x544294851d010e 0x1a8c27883330186 0x57c32681650c72 0x1a6400981670c46))) (q (q (w 0x67c33640f785e2 0xd0c22b80c5056a 0x1c9404380f70096 0x13c406181510a4e) (w 0x59431c815f0666 0x12e009869905e2 0x21e05d837b0265 0x54429381a30099)) (q (w 0xccc0b3862300c6 0xbc40af864d0212 0x1502026c6990026 0x15a2061c30305fe) (w 0x21404340c5864a 0x2ec1d980f30732 0x32406180c50afa 0x13f41a187e90d0e)))) (q (q (q (w 0x59c31182cf0d4a 0x59431c815f0c9a 0x1c94291804b098e 0x14a42cf851d0a4e) (w 0x4c178833302a2 0x32407940f78d32 0x1fa422b8687075e 0x3241d980f28253)) (q (w 0x14a428e80f88297 0x67e4ab83a881f3 0xd9c1fd88250d41 0x1a1c07c8379033e) (w 0x19b409484550296 0x214144829b09aa 0xfd409981350d22 0x59c31184190176))) (q (q (w 0x59431c815f0c9a 0x149c2f087250a46 0xccc0a885290a3a 0x12c07b82e30026) (w 0x1a4207cc69905e2 0x1fa4204878f07ea 0x1c9417e80c30d0e 0x1a82094c1510a4e)) (q (w 0x197a09ac8711052 0x1a840f986d3047a 0x5ec0cd84610502 0x1a1c064847f08f6) (w 0xaa43c7866d026a 0x2e405b82890536 0xfd409981370d22 0xcc419780c50f0a))))) (q (q (q (q (w 0x4a407c8325065a 0x1c942e6850f01ee 0x54429385290a46 0x18e40af864d0666) (w 0x4c34c82f102ca 0xa1205bc04d0096 0x1dbc34340b985b6 0x14bc0a980c10192)) (q (w 0x2e40cd847f0ba6 0x3143c781650c72 0x2ec0a540c5865e 0x164427f8575005a) (w 0x14741a3802d8b1a 0x32406181530a52 0x59431c81670c46 0x3143268107009a))) (q (q (w 0x26c4199804b020a 0xbc40af80b711ae 0x1e32026c0130d32 0x1a82062c30f1276) (w 0x149c2e688710ec6 0x66c06280c102a6 0x10943c784210172 0x13434387e907a6)) (q (w 0x2dc08289b111ae 0x4c178815f0666 0x163a026c04b0d32 0xc9c18c83470a6a) (w 0x424202878f05fa 0x1934082810d1362 0x4c34c82f102be 0x208a05bc04d062a)))) (q (q (q (w 0x15ec01684fd06aa 0x4c16780c3068e 0xde404280f2805b 0x1d2a042c0bb010e) (w 0x30404282e30606 0x10241f9834b0752 0xb434387e907a6 0x19340b386230632)) (q (w 0x131c0b2863902be 0x148c02683270096 0x14a428e85270e4a 0xbc419980b702a2) (w 0xfca016c6990026 0x1e3c24786910132 0x1fa41e98409071e 0xb8418180c30d0e))) (q (q (w 0x1634269834705fa 0x15e42c2853709fa 0x59431c82cf0b12 0x134193804b098e) (w 0x2dc0a885270e4a 0x1a6400982f10666 0x1e3c18b8690810b 0x4cc05d82e305fa)) (q (w 0x59431c87e90812 0x149c29183270096 0x18c19980b702a2 0xb4311815f0c9a) (w 0x4c1788167010a 0xe62025c04d0d32 0x30c17180870766 0x18e402586870192)))))) (q (q (q (q (q (w 0x148c026832702ca 0x544294859f0a4e 0xb40318333016e 0x188c0af864d010a) (w 0x1a6400982f102ce 0x46c08f8008805b 0x13612680228097 0x18e122824f02e9)) (q (w 0x1d62006c00d05a5 0x4c30340858026 0x2662f48480810f 0x2de22e83e3121d) (w 0x4c27782610e71 0x76400982610cee 0x2e6039889b0406 0x2241a0803311a1))) (q (q (w 0xf541ef83390172 0x2de05b845d132e 0x2dc0f481e70df5 0x1a4408c866c816f) (w 0x2ee0ff87528173 0x5b2061c7010791 0xa2c28240f38516 0x1cf40a4829504ee)) (q (w 0x4c277851503fa 0x9c416940f7859e 0xb3c0098189046e 0x244027807081f3) (w 0x31c306404f811e 0x41e15e89c88123 0x26ba084c0790dd1 0x14042034129815a)))) (q (q (q (w 0x11842724133880a 0x1a144858398826b 0x6aa09bc6090b3e 0x16720a4c08b0372) (w 0x1d4434c414b886e 0x67e1c3837482db 0xa120eec0c10109 0x13b20a2c14500a6)) (q (w 0x13dc2dc42038412 0x9c63708682848b 0x1fb2154c8010fd9 0x203c33a42e18a26) (w 0xe52171c6310c8a 0x1d1c0ba42f1881e 0x5743aa42fd8322 0xc5e25a887a8607))) (q (q (w 0x2662061c0c30bb9 0x93439b84f102ce 0x1f0422b4319809a 0x1a1c1d7802b074a) (w 0x13ec07a80f10946 0x151c051809708ea 0x18e43518233091e 0xae06081f30e06)) (q (w 0xfe455803f02f5 0xbc240832b08f9 0xef440c834f0922 0x1a84100803f0d0e) (w 0x5dc12080c10056 0x9ec0eb821f03e6 0x14742cf870d04f2 0x14ac0f0855d0b9a))))) (q (q (q (q (w 0x1fb437485270a52 0x19b40af864d11ae 0x18e403c89d70d46 0xae27887370e06) (w 0x18b4017c3d90d21 0xb1401582df03b2 0x19b40ba8623035e 0xae27882430e6e)) (q (w 0x13201fc0c90ccd 0xae12483190056 0xaa04bc4bf13a5 0x42c084402b849a) (w 0x13412687368147 0x3c6212812a809b 0x1bcc27588550b6e 0x18e2084c1a70376))) (q (q (w 0xff41768687031a 0x2694350418d82be 0x1294343864d0446 0x1a44094818d0ed2) (w 0x6360f9815f09e2 0x63421282a708ad 0x20c411f892d0eda 0x57c08488650da6)) (q (w 0x5d40a5824b056a 0x8c27882430492 0xac01184f1055e 0x1e82011c24d009a) (w 0x27ba012c027004a 0x6dc44340218042 0x6dc17e4027903e 0x9c0d5402b8f4a)))) (q (q (q (w 0x2152026c007103e 0xae10882410056 0x136002804d0a61 0xeac084c2f71009) (w 0x13415d8919099e 0x8401287b90056 0x64424f822f02ea 0x1ee20c6c2110482)) (q (w 0x9410881098212 0x10fc4de41b78042 0x9b426286df09d6 0x6dc3f58367099e) (w 0x940c686d311da 0x9040c8802b009a 0x84424f822f0f72 0x26f2015c0230a62))) (q (q (w 0x1ee4012802105ee 0x17402b8560831b 0x94c0c6800901ce 0xb3402687b91232) (w 0x5cc15d82110572 0x134004418d8046 0x6de108804d082a 0x17402b85610f71)) (q (w 0x134004802b036e 0x93c2b080e6836f 0x16402f87b902ea 0x1340db87a50012) (w 0x636116802b031a 0x13410881090bf5 0x38c01080250006 0x212010c02b031a))))))) (q (q (q (q (q (q (w 0x215408280c10046 0x1eda010c02b0042 0x21f43cd40258d7e 0x21608281dc8057) (w 0x14bc31c87b70d0d 0x196404589428213 0x9042c981770036 0x6e4129802b010a)) (q (w 0xa0c140819b036a 0x13ba00dc0230026 0xae08280130212 0x126418a834b080d) (w 0x166423087950d22 0x7cc00986090e82 0xa1434386a10336 0x8401182530056))) (q (q (w 0x4c09a867c810b 0x4d6216885c8213 0x114a0c6c17311c1 0x1c25c41b7876e) (w 0xb9c1af88a883bb 0x22c019816a83c3 0xba43ed4201811a 0x90e00284ac845b)) (q (w 0x4a124c4f5108d 0x13cc2f2424b8fba 0xa9e27b82c2849b 0x61a14cc4f30531) (w 0x58c05b4187800a 0xabe27c899e816f 0x205a166c1bd0d5d 0xf5c06242e789e2)))) (q (q (q (w 0xb3c00982d4818b 0x92e12584f085ab 0x542153c4c7054d 0x78e03c81e30d6a) (w 0xa0c3b480af0941 0xedc12242f7856a 0x9540ab835c85fb 0x1fb408587c684ab)) (q (w 0x1024392875a8633 0xf1a198c60706a6 0x169c0a843338a26 0x31c39e434387e6) (w 0x7ba1a2c65d0c6e 0x12ec0a841ef8112 0x15cc4df43478f26 0x25c40e287f4869b))) (q (q (w 0x190c1528672869f 0x4a41fe42a58e5e 0xd561b483a68253 0xdce2028373080d) (w 0x12221bcc5330b89 0x1dac301437b8642 0xf0e060873c870f 0x1f5a1e3c80b07d1)) (q (w 0x2dc2d0863b021a 0x18b431243c983ce 0x109434981d90792 0x23a444f843b0c9e) (w 0x19f21e4c1bd0382 0x8c0c643d987ba 0x7641e4866f07b2 0x6f40e088e9036a))))) (q (q (q (q (w 0xf6616e88728793 0x4c33d828f1019 0xd4c0ff85aa851f 0x10ec14786490c82) (w 0x139c252889f084a 0xa3e00981bd0382 0x19241a9803f0c55 0x227c212843b0812)) (q (w 0x19da01fc28f04a6 0x4c01f833104c2 0x10941e481d907b2 0x4c012403f913e) (w 0x18d414281050cee 0x10940da81d90cd2 0x8c12981bd113e 0x266c3a28664804b))) (q (q (w 0x16a42b9874105ae 0xd4c08683f30b5e 0x10240da81d9004a 0x70444f84e7094a) (w 0x960118013037a 0xa1414083530271 0x6d401286430c92 0x1294212843b0812)) (q (w 0x6f40e0889f09ce 0x4e60c68642804b 0x102408685a507e5 0x13bc2978390851f) (w 0x764147866503ce 0x4e41a982cd084a 0x227c21d81c111d2 0xa3e01281bd036a)))) (q (q (q (w 0x186408680790685 0x1024147801303ce 0x23a409c8353059a 0x6d444f843b0382) (w 0x19a2086c025037a 0xfc012810d031a 0x70447481b50792 0x1a1c44f8425037a)) (q (w 0x6f40e088e908b2 0xeaa012c89f084a 0x1e1c13280df06d2 0xfc16e845c807f) (w 0x188a012c025113e 0x24cc25d403f857e 0xfcc3df85ae821b 0x7a401c804e8273))) (q (q (w 0x13e25a81988073 0x1e720ccc51309c5 0x270432d41bd8342 0xa3e027817484cb) (w 0x1a4215fc14b0ad1 0xb7634386a10b32 0x130c0b982bf1329 0xb763a082dc857f)) (q (w 0x7cc01180130c12 0x6ec15d82810663 0x4a21b4c2bf084a 0xda43bd83550746) (w 0xa0421983750296 0x6ec15d88a1050a 0x4a615f843b084a 0x6c30481f305b9)))))) (q (q (q (q (q (w 0x10940c3819f06aa 0x133c0118013057e 0x5cc09488db09ce 0xd5400d42dd8576) (w 0xb74013823f033e 0x4a446d84e7099e 0xafc21282bb02e6 0x13ac21d80f08037)) (q (w 0x16c42a804d0376 0x9e15d801b0da6 0xd72078c1bf03dd 0x4a61418285041a) (w 0x7be193832f08f5 0x1c7c32680790551 0xfec09d88be8553 0xe1405886ed050a))) (q (q (w 0xd3c25a82d10e46 0x98c13582df0d42 0x6ec0b7817308a2 0x11020e2c1c50382) (w 0x13a424e838507f6 0xafe2e584708577 0x18c216ec0230cf5 0x8c1ee432f84a6)) (q (w 0xb741aac76b05ba 0xd361a684ee86d3 0xd320a4c9130291 0x2121a6c0230026) (w 0x21630082030572 0x178430081f309b1 0x21401180130c0e 0xb741a681230042)))) (q (q (q (w 0xa744c940858006 0x1a1c32680cf02a2 0x6e414281050f7e 0x764144820100e2) (w 0xb7404082610c22 0x144c04281350006 0x8c00984ef0d06 0x239c08340718042)) (q (w 0x21409a80711126 0x12343d440718042 0x109401384570f0a 0x84042813500e2) (w 0xfb4310407186d2 0x21630e861f0c26 0x9fa083c76b04c1 0x132c35081b10702))) (q (q (w 0x15cc266890704c2 0xcb428b85f109de 0xfb434a41358d0a 0x4c16e81350d16) (w 0x1a6431c80710046 0x1294478413591f6 0xb9c26582890036 0x4d428b85f10c22)) (q (w 0x6e16e80230026 0x1a9c34a89230c79 0x16842d1801b0d16 0x1a8a00dc02300e2) (w 0x6e010801b12de 0x4d60b180b7011d 0x23c078824f03d5 0x3c601180810066))))) (q (q (q (q (w 0x13bc2b986f505b9 0xa120f5c0230026 0x22c03181c30372 0x3c40aa89bd03d6) (w 0xda4040803300e2 0xcc200dc01b00c7 0x2372038c0710422 0x1c403180230056)) (q (w 0x6c128824702ea 0x222408987b68037 0x15cc31c866d111e 0x168427782610a26) (w 0xb7400580230026 0x94c00d802b8d0e 0x2e43db863880c7 0x191c129802a80e3))) (q (q (w 0xbaa015c6470036 0xe0c21783d70e42 0x2043f580e305f2 0x24c2078c06306aa) (w 0x6e616b82d303b2 0x2604334824d0ce5 0x105c09681470512 0x15c42ad85bb08a6)) (q (w 0x7cc1a781b90ade 0x229c24f878b066a 0x6b40ba83cd00da 0xf5c2678367017e) (w 0x1e0c1c18021075e 0x3c403187eb01c6 0xc129824704a2 0xac0118013000a)))) (q (q (q (w 0xb74015869906aa 0x18e07187828057 0x16e144805b0549 0x1b615a89cb0bf1) (w 0x3c627a82910c21 0x54c0a780770225 0x44e0ae83c680ef 0x4b615982550bcd)) (q (w 0xea0d6c6c10eb1 0x59447e41eb8812 0x93e167870e8403 0x15d40fd83510931) (w 0x12c42ea85d709fe 0x440d9818f090e 0x75c32c8301008a 0x170c2778545121a))) (q (q (w 0xcac30385e10c16 0x14b2008c4610132 0x4520fdc40b081a 0x22e435041158342) (w 0x2bc24d876884ab 0x15442f088d2815f 0x7cc350865f0472 0x129401185c90e3a)) (q (w 0x6ec46d825f0dde 0x8c15a818d02e6 0x8c378855684ff 0x41401185c90cbe) (w 0x6ec46d825f04fe 0xad4011818d02e6 0x1bbc25a826a831b 0x1bc40ea427f8046)))))))))) (w 0x14ac311870d00f2 0x13840e481d9029e 0x1c98b92 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,17531416866987303042629638),(6,6491079259500535909039777599635466),(8,38690201538172298855792678),(9,1572993),(11,68008571363929545369591948),(13,117660295028871),(14,7342524800849396482188),(16,16308986039),(17,1581239),(18,9335065929974877135021),(19,1139534413333717165),(21,16711606407),(22,1056864),(23,139103321718874),(24,123709823656089),(26,6494015102006911402119),(28,524948238995019507152404578449),(29,1139531660124684353),(31,1139516820207960080),(37,102814874558598),(38,133603213631635),(39,1139547611231617193),(45,76171292577585963893006397),(49,118211594346631),(54,76472601821407069462741148),(55,2515256503451159143926840573526041),(56,1288149352678883415),(59,1752057489169498129),(66,67707889642689263953772560),(67,3408064),(72,576510784042360857),(74,213311766036497),(75,139104932602037),(76,70375321452586),(81,265738769112735761),(87,626471110018100837005806428315),(90,136354475982937),(91,123706937647249),(92,14631256091),(93,4722884429266077171738),(97,562982392370012182),(98,623997043512744963981675020438),(116,117659959230615),(117,1747464832456163372),(120,8389140539),(121,14905261979072161218600),(123,160950038792278780000107315206),(124,792375319292005981896594251817),(131,9664725057),(132,1089976670725079090),(134,119859250954267),(135,9335174017465378832498),(137,123709487816849),(138,576529475740033074),(148,8965986917917568270490),(150,869297542957056153),(153,76170591763467142023053466),(154,1013394038529835144),(155,66194370797589734380724246),(156,414381199000289302),(161,9150593984536695742522),(162,66497856896837421186105483),(164,770195260403957896),(165,1139534414541709485),(166,70370489188366),(167,19193348118),(168,19193348110),(169,19193315342),(180,1292581477406097430),(182,123159664853081),(184,9298280542512233480392),(188,233649912233998),(189,234211372496470026),(191,2213875031462549602318),(195,102816619348115),(197,1089974476467519658),(198,9335142490067554492589),(204,1932164099392897046),(207,1103514964244193426),(214,846779546229276694),(219,12987084355170791555159),(220,96722773211589328304603201),(222,70372771192858),(226,76473302667066483766345825),(227,8744666513181148037259),(228,2821377781057970631832412194478289617599692826),(232,65978415669303),(238,1139531114798833811),(240,1139531116678127770),(241,576496490458071057),(245,1139477232420061249),(246,842273747645841542),(247,24294211661),(248,517946396431826966),(253,1747449987975569480),(254,17833685210871661313736710),(256,123708749914265),(257,1121499123834839212),(258,757653760826863226768471777298),(259,11289920815357093109783),(266,1094478076094660755),(267,950361788171845811),(270,134704335896755),(273,123708011454479),(278,139104530211029),(280,1089994819513278665),(289,118210050842771),(290,544999333096554584),(292,175930249584699),(293,16912842881),(294,1585335794821455960),(295,532540),(298,120410953105522),(304,8590467120),(306,981886985562406939),(307,136352328237208),(309,136351657074840),(312,70374851567630),(313,916185041101049062167285293083),(318,9335115471767922434203),(319,9335146982120967463064),(327,9335174031209408135340),(330,213858702778378),(332,4612208489316584456252),(338,1135009371148263485),(339,100614307520609),(340,1135030261869142033),(341,37478951172067865624117276),(343,1441218405574451217),(349,626471413319525449780790788251),(351,1837534625711849512),(353,1116993321895460961),(356,76473560966526660678877340),(358,9335174000420800831661),(360,139104933011666),(362,175926223011888),(366,1499200),(368,235849203818510),(369,86446092173686434242977856),(376,4722929486155488092219),(379,76473561196225635710099634),(382,544999333096554583),(385,136904298438801),(389,128107467563142),(391,128107534688406),(395,1139547611231387825),(396,270248416054059022),(399,9335146996416430424203),(407,1121501872612966424),(409,1932161900369641624),(417,414381199000289294),(418,8264961083725534986290),(419,1288149352678916110),(420,1513251261070303243),(423,1139547611231649965),(427,34759827421229969580310534),(428,1139544310817661106),(429,9150598488137263218840),(430,869298094256513184),(433,995415928333713550),(436,1499280),(441,8929210537655118545042),(444,2957639),(445,120409946300555),(447,931043344366755122988932988980),(451,79173427667004),(454,16309231829),(455,9298280542512569057480),(458,4722803382617142648891),(459,1540279456911474758),(460,1540279456911474710),(461,576509136654090295),(462,1932092074401251350),(470,74961665925842512922214550),(476,7895909108658951888924),(477,139104932741234),(481,83021718282290),(485,123709487841437),(486,136903762043084),(487,119311441690777),(488,1139534415615697111),(495,123709622419609),(499,118207567044691),(502,576514084724989977),(503,1139531116342124698),(504,1558296054712647754),(505,1558296054712647706),(506,1558296054712582170),(507,1292583126337929242),(508,19193348113),(510,121509323694222),(520,4722803382067185033238),(523,1135030266030686301),(525,1089991520709730443),(526,37480131907821365445066780),(527,9597616150),(532,139103053766856),(533,121510733349021),(535,1089990971020722311),(538,123709890822301),(542,139103053611165),(547,563013731606028348),(548,68725986828347),(549,1121529362753708233),(550,20805238834),(551,61661120461090940959932552),(553,1585337444088905816),(561,34457559077345613054541842),(566,76471457997153916479946886),(567,4464584989983174459436),(569,1139547609016713330),(571,133605361115283),(585,120410617364619),(599,36272091640008663909163026),(600,4575283464424284061736),(601,921139219441970303187357696050),(603,136905506644149),(606,139104932790485),(608,4206100871776380796943),(620,1666470417237164082),(621,63140926257734053179022696360545189960),(623,851282596369686674),(625,1288149352678916118),(631,3539072),(632,16913465473),(637,1540297598853333017),(639,213856219643910),(641,216055242899462),(642,213308745809960),(643,34456525915544702910005266),(644,222652312666118),(645,224851335921670),(646,224853617901608),(647,3449143),(648,23092294500366),(649,3514655),(650,3547451),(651,3383424),(652,216057524879400),(654,3449113),(655,4206132398073284059151),(656,3547417),(658,3383583),(663,3547423),(668,120960977158283),(669,4722659249833994698766),(674,3547439),(676,9334894775043940892811),(678,3350835),(679,3383607),(681,2029367051181713702926),(682,1139544861982597307),(683,30239120113686),(684,3547447),(686,3416379),(690,563016481593065532),(691,7416311777693990502540),(694,136355885244595),(697,3547457),(698,218258695880776),(699,8966104026351018393747),(703,1837521980254421017),(704,157236001693722),(707,68725987041368),(709,123709555318987),(714,3514715),(715,9335038907827155951770),(717,38690090862199362336251929),(719,3449175),(721,3514711),(725,576524531696025650),(726,986403780672577675),(728,1139513522008572042),(729,1288079524898250777),(734,1441222253865295901),(736,3449191),(737,3481959),(740,117659959230487),(742,3416427),(743,94907539848284712645083162),(749,1099011914372661460),(750,157234122432534),(751,100065222123536),(752,3416435),(753,1121520017105748125),(759,103366643826860),(761,1288149352678817814),(762,8929174493463661691014),(764,76472601740338977031028882),(766,70374851321870),(767,576529479565672540),(768,102816283836554),(769,70373106745392),(771,3408000),(772,3440768),(773,3473536),(774,70374851567638),(775,14161502355),(788,139102986346675),(791,16308723859),(793,1089987120515678387),(799,123708548259985),(809,139103321989277),(812,70371965747238),(819,414381199000559638),(833,3506304),(834,70375254491224),(836,4722659249834464329753),(838,68725584175163),(843,139103321661585),(845,136904298733725),(852,1139544861982433421),(853,123709554925713),(854,2629919),(856,8966090515553948483766),(857,576493741612089370),(859,136354475475033),(860,157236270161942),(861,86447346669393527331102742),(862,238052857880624),(865,3449209),(866,105563585749051),(867,70376865300568),(868,139104932561077),(869,3099395317540793450536),(870,70376462270502),(871,70376865202264),(872,166029947174954),(874,119857237205085),(875,123709487841433),(876,7969961829223347151000),(878,8965964399369407144070),(881,1013431426622947485),(882,1094477525801844870),(883,138555110088882),(885,1288082823433101326),(886,102266796662930),(887,139104596893867),(888,1490983),(891,15100780697),(892,7084400972809869197339),(894,4612208486017445404701),(895,38689205310399632647012378),(896,2580767),(899,1139531664957218976),(900,12953419929),(901,139102919434394),(902,3481903),(903,12885434428),(905,157783609982998),(906,70372435558414),(907,1117027414004408500),(908,9150593984536427307062),(909,3416445),(910,1139516821147631770),(911,16913268865),(913,139104933011634),(914,3416411),(915,139103322177736),(916,1139547611231748312),(917,8120705072),(918,76473708774670279739097240),(920,70373106434065),(921,576511335945879578),(922,8590114830),(923,16644833409),(925,68727597850712),(926,70372435574806),(927,8590467089),(928,3449203),(929,576508584750628889),(931,12550840474),(932,1855551774074085405),(933,693273021171880193123770572810),(935,234210822807764998),(936,117657945514073),(937,576493191252230170),(938,136904298463389),(939,196819158614071),(940,8590147606),(942,990912328639144083),(944,102266795638827),(946,166038738354190),(947,576524531696156754),(948,1139544860908855483),(949,9664208945),(951,123709488177302),(952,1094495120404332698),(953,576496490391142429),(954,1013431426891849943),(955,7084252354570109820987),(956,118211594215559),(957,995413729243398294),(959,972895731106144403),(960,123709622509772),(961,118211594076295),(963,136352328163480),(964,157233853972505),(965,121510196502728),(967,123709890977992),(968,13872528070710125060121),(969,1288149350664855566),(970,70376462303274),(971,136905573990600),(972,111063963197575),(973,100617260548230),(974,576493741612023834),(975,74960522106096258303393944),(977,30239925411854),(979,869297544030929050),(981,1094495120471548054),(982,7121240444704224657556),(983,1139544861244612796),(984,100065222246415),(985,8154384215269987958920),(986,120410617782426),(987,157236001456153),(989,436896997308579865),(990,123709823656081),(994,563003285842837578),(996,1121520016703504534),(997,47832447205390),(998,13557153863),(999,134156727574711),(1000,65289927305000958932992152),(1002,1396179110363324438),(1004,123709554892945),(1006,16711688364),(1007,76473745659151227903459498),(1008,66496823744058005491163275),(1009,118761685926023),(1010,15101296729),(1011,1121530462735098056),(1013,118761685704839),(1014,157234122432526),(1015,37481017459623294560436276),(1016,170430141227058),(1017,26391097819153),(1019,172629432950834),(1020,1135043461848400082),(1021,117657945956491),(1023,869297544366366874),(1024,2351232),(1025,1288079527045947421),(1026,1094494570581213330),(1027,139104597278924),(1028,123705796829337),(1029,123708816728209),(1032,1139540462862344379),(1033,70372704010266),(1034,106114953126033),(1038,1666430276203339874),(1040,15827824379233628250182),(1041,1558314196654506013),(1045,12765583798204147130397),(1046,8929206035155875692742),(1047,139104530129109),(1048,1139516821147566234),(1049,8929066404872709161106),(1050,12765664862997775466522),(1051,170436315242518),(1054,123709823656093),(1056,846779546229678251),(1057,118761684885527),(1060,8929070911221921120426),(1065,130306826453197),(1068,1441220608355999797),(1071,190221619183627),(1073,1089990971088363721),(1074,1139516821147631786),(1075,9335169527058145902764),(1076,121510599155912),(1077,1094493471136735379),(1078,12618090910408166268950),(1080,1094495120471548105),(1084,238047958712342),(1085,139104597016753),(1088,116008611299462),(1090,57128644878783260614418486),(1091,103366643605651),(1092,213309618290737),(1093,123709555277981),(1094,901329760961665880649388941356),(1095,1441222253865295925),(1096,222105711312945),(1098,981904030141407378),(1101,123705595469969),(1102,28723388481),(1104,103366643761299),(1107,118211057164423),(1108,1139531116342476954),(1109,118209782145162),(1110,1103514961828012178),(1112,13556572175),(1113,9298023808193931911324),(1114,98416425255046),(1117,8966104026351219949714),(1118,8929061901821495361670),(1121,136351656640551),(1122,1396179110363324454),(1128,119311374540934),(1130,123157516910631),(1131,12483526683),(1132,133055739748507),(1137,995415378779332754),(1138,139104596877450),(1140,1139547611231781052),(1142,130304208887976),(1144,139104597016748),(1145,139100838863020),(1146,7969961829223346929810),(1148,199018853187643),(1149,1117015867252736089),(1152,123709756276893),(1158,196820299743270),(1161,11879669898),(1163,9335115474518849102011),(1165,1013431426757615773),(1167,138554706436213),(1168,8043694750228364476572),(1171,1094495120471548039),(1181,1094495120403939478),(1182,170430141227046),(1183,27179237391),(1185,12886081585),(1186,12886352044),(1188,475425498677160138348350767243),(1196,233653469462570),(1197,6510092348),(1200,123709756547229),(1202,1135026965348057115),(1203,1013430876128936089),(1206,139103321694361),(1208,1139547611231649980),(1210,13283268087714750464038),(1211,93702893101279751723859995),(1213,8301998709604642725911),(1215,139103321694353),(1216,172627352576050),(1217,16980476085),(1218,203417369329714),(1220,139104932503731),(1223,108203288515468355166339110),(1227,123709823328401),(1231,1441222253865148433),(1232,47832447205402),(1233,85771570872335),(1236,1179663),(1237,8264961052936457568282),(1238,138548934615101),(1240,14631010331),(1244,231453036568614),(1245,720662261773983880),(1249,50032141623313),(1256,196820299743287),(1258,16912490593),(1259,1523755),(1260,869297544030847121),(1265,102264245534735)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2559980,get4 s2559980 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2559980 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x59c0e482d10e59 0x8b41b881050046 0x2284329812b00a2 0x63413f87a7056a) (w 0xb7c166879e8393 0xae60b982b50046 0xad4011897104d5 0x63415c81c9059b)) (q (w 0x7260c682cd084a 0x52e0e4814b0401 0x26ac17e89a10cc1 0xa0427381f3094a) (w 0x97c0e081050812 0xb7c094870706ba 0x6340b982b50d0e 0x5420e0c0230296))) (q (q (w 0x268429781c98f62 0xedc26585f7059b 0x1d62173c9ab09ee 0xbf432e80d50e6e) (w 0xa040dd88110812 0xad434382e703e6 0x97c0e081610296 0x1e43e542e78046)) (q (w 0x102417e865d0c42 0x1c740dd81f31022 0x1a1c17381051062 0x8c0e081610296) (w 0x6dc16685be85cf 0x7cc3d381051356 0xbdc37784090e6e 0x1a1c17384a50ed2)))) (q (q (q (w 0x584011814b031a 0x24f20a5c25f0382 0x54c294850f1186 0x198431380d500f2) (w 0x8c343825f0296 0x18da0a5c1c102c2 0x706342865d0e86 0x5cc13480af05a1)) (q (w 0x9fc14087a702de 0x8c15a818d0296 0x52e12e8174815f 0x26e20c6c0af0fb9) (w 0x26a40a985290302 0x8c34385c90cbe 0x59c479879e8503 0x2bc15a80230502))) (q (q (w 0x1a141a24281831a 0x6b40f986290812 0x17240118737056a 0xa040c688fb0046) (w 0xa0439b8734859b 0xb9e011818d0b92 0xd20e0c0230381 0xd0404282fb03d2)) (q (w 0xb9419a833b10a6 0x7042048811091a 0x1cc03c88f10ada 0x1cdc47d82b505ce) (w 0xa0405782cd02ea 0x6b40f98687031a 0xa0439b82b50b92 0x197a01ac023031a))))) (q (q (q (q (w 0xd2042c6390196 0x278a01ac0af0e12 0x268c3ac87350216 0x1fcc31140af8e6a) (w 0x961ea80248197 0x8340c981750572 0xd443282df0316 0x4c01189d7056a)) (q (w 0xf4c278418b8336 0x153c28d418d8316 0x1bc4326874b0476 0x197c31c8623010a) (w 0xc9421c80130046 0xf9434383af0346 0x20540c5818d09e2 0xf841c582eb0026))) (q (q (w 0x92a0c6c18b09e2 0x63416f81a38562 0x13c412b818b0026 0x117422d818b0026) (w 0x636011865e8317 0x62c33641ad8026 0xc5c424418b8342 0x1cdc15a86c905be)) (q (w 0x8c0c589d70e3e 0xaea0c5c19b0026 0x23a44b883370276 0x20c43648849096a) (w 0x8c38f8737056a 0x31c31c413b8026 0x836228802c8383 0x275c0c5819b0276)))) (q (q (q (w 0xa060b286388317 0x8e215cc713029d 0x74c29f850f0382 0x92c0f3862300f2) (w 0x97c0d681d903e6 0x92e27880130316 0x59c32680a30c45 0x193215dc01302be)) (q (w 0x5d43d6803f0146 0x89c0c980ad014a 0x8c33682bb0dda 0x92c0ec818b0026) (w 0x1e7c0128708807f 0x9600980350046 0x5940b381c10195 0x76400981ad004a))) (q (q (w 0xf4c31986d8804b 0x8ac012831704be 0x8c01f803510f6 0x96125818b0026) (w 0x212445680071225 0x4c011887b0d92 0x1b2410c403f862e 0x9439b8317007e)) (q (w 0x9612580130046 0x1bb401fc0b105a1 0x89c47488ed0276 0x4c39b825d0046) (w 0x1bbc26783a88147 0xd43ef8175110e 0x28c10c821b0c66 0xb7c011873704ba)))))) (q (q (q (q (q (w 0x28e0128013044e 0x188c03c87a30c71 0x4c0b38165035a 0x4c16f80a3014b) (w 0x1c7a051c02503e6 0x4c01282df014a 0x5a012c1f30146 0xe200bc45d07ca)) (q (w 0xe6009845b086e 0x5a051c1a30025 0x5bc0e1862302ce 0x1a6c2a982cb00f2) (w 0x2c43e4868701aa 0x60405184df0152 0x4c01184f1035a 0x9411481f30316))) (q (q (w 0x9d438083f8802f 0x28e33688d70c46 0x29600982db0049 0x5d405280390145) (w 0xb1c1628219045a 0x4c0118017056a 0x8a414481f30316 0xb640094017804a)) (q (w 0x100a00bc025002e 0xfc10c4039884a 0x1cdc38f82b509be 0x5c11480130046) (w 0x143c4624017804a 0x6040ff82750abe 0xfe37386a0804b 0x1a82051c0790631)))) (q (q (q (w 0x59413440a58946 0x32e009802305be 0x1fb409dc1790a55 0x6b433686530c9a) (w 0x5bc12e85ef0e6e 0x5e600980170316 0x1c742fc806d0efd 0x41438e406d806a)) (q (w 0x245c267806c8347 0x17bc0dd86ef04d6 0x4c329802310ca 0x32c267845680db) (w 0x70e21287af045e 0x62c0d6813b068d 0x59403681c30ca6 0x5e400b801305be))) (q (q (w 0x4ee39186a080db 0x5c3d1866d03fe 0x97c31c80230cbe 0x5e603680130e6e) (w 0x13ac26788d90fa1 0x17bc0dd86ef04fe 0x5e401a88650e3a 0x8c036873704be)) (q (w 0x2192036c0170026 0xfbc32641799082 0xd2c3fb810b0d22 0x7fc13d8497020a) (w 0x197c18b86a10cda 0x21ec25280230e6e 0x74c29e85e10aba 0x1b40bc818b03b2))))) (q (q (q (q (w 0x150a0ddc013002e 0x62c0ec81d305c2 0x1b40bc864d0cda 0x4c0dd8653002e) (w 0x62c0e0851080db 0x275401641bb835a 0x6040d6402d80da 0xf9422e406d8376)) (q (w 0x13c438f806d02ca 0xb140a5406d8026 0xb403682c10377 0x28c31141c38026) (w 0x1cdc0c5801302ce 0x1cdc088802e8147 0x19b432680a302fe 0xad416381c3035a))) (q (q (w 0x4c016828900da 0x116c39b402d8316 0xd2c01280a4805f 0x9e42b1859507e6) (w 0x102421286910222 0x62c33680a3005e 0x194c32681ad002e 0x9600984f10e6e)) (q (w 0x5e40b9816f0195 0xbe00982b50bde 0x5bc06581e71351 0xa24016801302e6) (w 0x5c39b802f004a 0x8bc0ba406d89e2 0x4c0f489a88147 0x32c11182de8197)))) (q (q (q (w 0xa2403688f10146 0x13c439b802f004a 0x9601680170026 0x4a017c8150025) (w 0x155a036c71f0376 0x744063866d0346 0x1b416f81610c72 0xbc37887230d42)) (q (w 0x131c01680171352 0x1c7c04b80230cbe 0x4e0098025041a 0x200200bc49f0d41) (w 0xb62c080258026 0x1cd2017c013083d 0x1b14301406d8026 0x25e009866d0cf6))) (q (q (w 0x4c1a984a70ecd 0x32e00983c28147 0x1a82088c3670d41 0x128435041798416) (w 0x62e37286a082ff 0x86a0d1c01305ad 0x123c1ba41ad891e 0x70e00984528377)) (q (w 0x132a0e8c4b50d41 0x4c26641d38026 0x7a600984c883cf 0x1a82105c3610d41) (w 0x123c1b7420d86ca 0x86e24783768433 0x1a82111c36d0d41 0x126c350422786d6))))))) (q (q (q (q (q (q (w 0x8ae00984dc8453 0x1a82108c2110d41 0x4c16942138426 0x9763b886a08497) (w 0x1a12134c48f0e2d 0x1fe4350426b8026 0x9ee009873c84eb 0xe6a13fc0130dfd)) (q (w 0x8b435042bb8026 0xb06247882c845b 0x145a162c82f0d41 0x4c36342cb8026) (w 0xb4600984ee859b 0x181a169c0130c11 0x4c34142d78026 0xb6e009860a85b3))) (q (q (w 0x1d4a170c0130b35 0x4c3ac42e78026 0xbf600984da85ef 0x1a8218bc5db0d41) (w 0x123c431431990d6 0xcd61c686a08663 0x112a19bc8710d41 0x4c447433b891e)) (q (w 0xd1e009853a868b 0x22f21a6c8bb0d41 0x123c0b84351891e 0xd5625b86a082e3) (w 0x1a821aec0130d99 0x4c3b34215842a 0xd96009877286c3 0x1a821b3c9270d41)))) (q (q (q (w 0x123c48f431f863e 0xdb63e786a086d7 0x1e421b7c48f10cd 0x4c2ff43758026) (w 0xe0e00986b286ef 0x180a1c5c93b0d41 0x25c4350438d8026 0xe6e40286a08723)) (q (w 0x1e521bfc01306fd 0x4c32c43c38026 0xe560098394878f 0x1c521e4c0130821) (w 0x4c3ce43d98026 0xf86009899e87bb 0xfb21f2c0130e61 0x123c26c43e98026))) (q (q (w 0xfce00986ce87db 0x1cfa118c48f0461 0x4c16143fb8026 0x104623b86a08587) (w 0x17d21acc3590d41 0x4c3064415891e 0x107e247842e8833 0x106a210c5770d41)) (q (w 0x18bc350441b891e 0x10be0098688885b 0x1a8221bc6b10d41 0x4c39944398dba) (w 0xe3e247838e887f 0x982221c0130d79 0x1ca435042618026 0x114e00985bc8897))))) (q (q (q (q (w 0x24205dc0130175 0x4c00640918026 0x115600985fc801b 0x6da04cc0130131) (w 0x4c09b41b78026 0x536009814c826f 0x1a82178c01305e1 0x123c08440218042)) (q (w 0x116624788328213 0x16aa026c04d0d41 0x4c0f144718026 0x67e247819e83c7) (w 0x1a821b9c48f06e5 0xa3c350434f869e 0x4a609486a0851f 0x204a1c3c013070d))) (q (q (w 0x4c13844758026 0x13e02786a084e3 0x6f202dc05b0d41 0x4c08341bd8026) (w 0x11de3d586a0820f 0x18ca0dcc0130371 0x4c008447b891e 0x45600981148023)) (q (w 0x19b2009c013015d 0x66416c40af8d8a 0x11fe252822a8333 0x120616d846112b1) (w 0x121e34783b70d29 0x7e44c0822508e1 0x19420fcc2d10a2a 0x702238c69d1056)))) (q (q (q (w 0x274432a416582ca 0x123e204826a8913 0xe32248c1ff08e9 0x41417b438d8512) (w 0x21b42cf82d2892f 0x54402288348937 0xbfc0fd84ff022e 0x126c06780d304d6)) (q (w 0x11616c85950a26 0x259a08bc13d08bd 0x4f601b843500d6 0x1ac1ef81170205) (w 0x1cc2e4806c80d7 0xc444dd83230682 0x116c1ad84270612 0x44c3aa880b0d56))) (q (q (w 0x1b2081c15d1136 0x45e08185c90f62 0xc260af86e31079 0xd6e32b83fb0c2d) (w 0x1bdc08181170612 0x45e15981288207 0x170c16d412982b6 0x10d6238869487bf)) (q (w 0x93a22fc1df131d 0x9c432d44718512 0xc441d3449d8caa 0x54a00ec089003a) (w 0x2a41c5415382d2 0xd340b4c255085a 0x214c13e87b4869b 0xf4c3c082750846)))))) (q (q (q (q (q (w 0x9d619a82550222 0xbda13ec1110f05 0x133c13443358182 0xb8625382e084d3) (w 0xb6210cc3850431 0x1ddc340439d873a 0x15cc124442d854a 0x128638d82d6893f)) (q (w 0x86a20fc0e3083d 0xd0210dc0210836 0xbc1a044a380fe 0x1e403644ad8182) (w 0x12de011861b096b 0x17cc1fbc11907ed 0xa1225cc61f0c32 0x12dc25a84b9071a))) (q (q (w 0x24190805f00ba 0xc54011834b1286 0xfde1fb86b8896b 0x1fac05580c10969) (w 0x220225ac4ad0742 0x53a25bc3a10fd6 0x6e42b785250172 0x1e5a0dcc13b0916)) (q (w 0x5d40dc8331033e 0x67e143824704a2 0xf44c18331007d 0x2514045819704da) (w 0x199201fc787091a 0xd2c0cf867707ee 0x8c01f82870046 0xc7403f83150fd6)))) (q (q (q (w 0x30402e80550642 0x8fc06f83a10156 0x17c25684b7096a 0x2201fc4ad096e) (w 0x37e05580db81b6 0x23ec0cbc36308ad 0xb4c2cf8399075e 0x39c015801f0d0e)) (q (w 0x2ac1a580c101be 0x115c47d40df807e 0x1a1c169859f0732 0xd2c06080e70056) (w 0x37c05588e3112a 0x36e05580db007e 0x50206fc0250be5 0x37c0aa8065092e))) (q (q (w 0xe2410d80e78332 0x1fec06088e306e2 0x666055803f01b6 0x67e19084a30025) (w 0xc0dcc2c30d31 0x484202842704a6 0x86c3fd80c1033e 0x664190803f0156)) (q (w 0xd2c1ce403f81b6 0xe94060868705da 0x5543f0403f807e 0x6ac0b981ac81b7) (w 0x19920b9c4590c02 0x25120ccc42d054a 0x22404781bf0e12 0x3b400f801901d2))))) (q (q (q (q (w 0xbda0cfc03f0156 0x4040cf41ab91ae 0x8ea074c03f01d2 0x15643d880790bbe) (w 0x3a40cfc2d100da 0x12b2074c03f0182 0x210dc0e9074a 0x9cc02082210142)) (q (w 0x1b417b83610932 0x1d0400484610016 0x616b85cd05a6 0xc4c23587d50911) (w 0x17040b980090032 0xb4416980010ab2 0xe84055834b0182 0xbac1ff8315074a))) (q (q (w 0x86c190835f0636 0x60748111007e 0x2e32d83f70ca9 0x2862f980db09c5) (w 0x30400180e701c9 0xb041c283890156 0x3a400083a1074a 0x1e6400440e7807e)) (q (w 0xba405580e70646 0x41d083a50582 0x41422c40e781d2 0x4140b9421b85ee) (w 0xfc05580c105ee 0x17c10d417381ce 0x5cc03680730682 0xfc05580c101ce)))) (q (q (q (w 0x67a073c0e9074a 0x394060811f01b6 0x36e055803f0006 0x5ce11488071165) (w 0x5840b9805d050d 0x248401b80890116 0xc7402f805505d6 0x1560cf807f0946)) (q (w 0x82c00080c101b6 0x39407483a501ce 0x176055803f0006 0x19ea02ac20b00a9) (w 0xa2415980db870e 0x26ec08f814502e7 0x17407d80fd00aa 0x39c00083a50182))) (q (q (w 0xfc00180e501d2 0x159c3c540558156 0x1fc251806502aa 0x5160b9828480bb) (w 0xbc08f834100be 0x7443cb402f80ba 0xc74251819e80bf 0x30402a802f0882)) (q (w 0xe94073820b0002 0xfc00180e501d2 0x17406f402f8156 0x26ea02ac2f7021a) (w 0x2842f980fb01fa 0xbdc2898105021a 0xbc02a80c105b2 0x3a41d280010182)))))))) (q (q (q (q (q (q (q (w 0x2ac01f800301ca 0x1560c0823a805f 0x17601f80c1033d 0x2c1f888850509) (w 0x41402a865b0cba 0xb4417b85950ab2 0x52418a834b05b2 0x30400c801f114e)) (q (w 0x1740178001007e 0xbc055800901d2 0xd042c583228003 0x1f64041400b832e) (w 0x2ac005801f01ca 0x3a41d283a1007e 0x58c0cf400b8002 0xc07280c108ba))) (q (q (w 0x4055803f0016 0x19c2000c0e90742 0x1f341ce400b886a 0x98c0e285548033) (w 0x7440278355051e 0x4a44a48060803f 0xbe08f806502aa 0x66c1e387f30bbd)) (q (w 0x13e08f80c100c2 0x250c02780530289 0xbc080811f022e 0x1f8c052818b11ea) (w 0xe9c19f833d086e 0x1bc41ae402f8002 0x41d382ed005e 0x13e204843e805f)))) (q (q (q (w 0x14e1908121080d 0xc0768023005d 0xacc06f402f8046 0x1a40298157027e) (w 0x17408f80de80bb 0x3fc1e7831d0946 0x4029802f0746 0xc07280ed0182)) (q (w 0x1ab42ee402f8046 0x9ea029c0d508a6 0xe7c468405d81aa 0x20e146824e80d3) (w 0x2860a786ad0495 0x1fba06fc311089d 0x12c2072c40d0816 0x542073c1b303be))) (q (q (w 0xa5449f81d7008e 0x27410f88891122 0x1c34289844d0476 0xb64387872b0a1e) (w 0x197c37882d305b6 0x126a074c2cf0d46 0xf62076c68701aa 0x55c16f81d91352)) (q (w 0x3ee011865f0566 0x3f609281270011 0x197c01184530cf5 0xbdc16880c70ae6) (w 0x93a07fc64d0cda 0x1fb2080c67b015e 0x25c1ee8513039a 0x2bc326866d05b2))))) (q (q (q (q (w 0x4a60118100812f 0x231209fc11d024a 0x10c27f850502fa 0xa4c17b87ed01a2) (w 0x2ec289850f052e 0x7fc16c82d30706 0x49433681050126 0x4fc32f811d0c9a)) (q (w 0x2b605682548087 0x2b4016c02d0d0d 0x10c09f865f020a 0x2b62b9824a8087) (w 0x1dd435182450d31 0x47620483af07ae 0x10c0428751026d 0x252042c1690d0e))) (q (q (w 0x6fc0ba407780ee 0x23c04482590326 0x1dc3118155006e 0xec403988d70856) (w 0x9ac03682f70a26 0x354336840905b2 0x10c2018699010a 0x197c0b486870446)) (q (w 0x1c6c23f817e806f 0x1774061852703e6 0x8aa03bc29b01aa 0x1a92042c4a50942) (w 0x109c01c864d00ee 0x10c2018409006e 0x5a4343866d0446 0x10c09b40378cbe)))) (q (q (q (w 0x2d434c868701aa 0x109c0d5407782d2 0xfbc352409581aa 0x100c04a80768187) (w 0x5a434382230086 0x5fc148808480ef 0x88c01182130cf6 0xdc03b40858d4a)) (q (w 0x21433640378cbe 0x1a6405a826a80ef 0x102403b8473084a 0x84c02184210806) (w 0x29201bc223006e 0x88c01b80050316 0x275c1e14037800e 0x2c42038315006e))) (q (q (w 0x1dec34340778086 0x22d40f9805d010b 0x1ed43ae8005000e 0x2c403b820f0cbe) (w 0x1c300405d8086 0x1c107860080ef 0x1a942248698812b 0x10c08083ef084e)) (q (w 0x25433680230cf6 0x1da04ac0430806 0x1420a40778086 0x2ae01b860f0156) (w 0x2ac32f81ff1309 0x19b41a582d70bc2 0x254055c0370c1e 0x235c08a80c2812b)))))) (q (q (q (q (q (w 0x197c0ff84910cda 0x10c0558037012a 0x159435140378cda 0x17403b8036812b) (w 0x17609e806a806f 0x852035c7550d45 0x62c3ff867b08e2 0x1de00380050236)) (q (w 0x1a4403b80910cd9 0xf541d44077806e 0x24634380d9044e 0x1de03b88090c71) (w 0x2dc047813d0119 0xa4406480a0811f 0x10ec48d86a50d0e 0x19b4011867b08b6))) (q (q (w 0x1dc32f80210172 0x5fa03bc45d006e 0x1e1c1138175045e 0x32412086870322) (w 0x18e410980230182 0x202403b86388157 0x2c614881e280ef 0x2c4352843b069d)) (q (w 0x1340ba866d0172 0x19ec01b824704a2 0x1dc0ae862302be 0x197c0e083e48163) (w 0x57c33d81590162 0x2c603b815d0c46 0x2c413380ab07c9 0x188c0af867b02b2)))) (q (q (q (w 0x19b203bc07702ba 0x1414482910872 0x19b2055c0230cf6 0x8c33d80b181e2) (w 0xef40ae806a816b 0x1a441fd849b0c46 0x19ec06080d70c72 0x1ae03b80370046)) (q (w 0x17405982190281 0x1a8c27d8639017a 0x168c311815d0eaa 0xd4c03582d907f6) (w 0x8c33d86910726 0xdc05a811b041e 0x22ac3cd405d80ee 0x2d4107805d0d0e))) (q (q (w 0x11b202ec007000a 0x1ae00380050236 0x13fc14681e50a09 0x1d41a2824b0346) (w 0x1064138856f001e 0xdc34880930596 0x1ac33680230cf6 0x2ce311805d0d4a)) (q (w 0xca41cc83b300dd 0x14a433383f70b3e 0x1a441a980710192 0x2ca037c6390cda) (w 0xdc03786870226 0x1ac03b812f08a2 0x1a944b6805d0d4a 0xf54076405d80ba))))) (q (q (q (q (w 0x197c01b8691075e 0x56422e807700ba 0xb842f186a280df 0x17432f843b0d4a) (w 0x1a1c1a9806f0c72 0xdc34880770796 0x2e40f8407788b6 0xf9431140b38cda)) (q (w 0x1dc0af815d0cf6 0x17432f806f0382 0x1be4d882f680bb 0x115203bc03700ba) (w 0x17432686911352 0xf5405ac7d9006e 0x1dc06a81c10d0e 0x197c121812880ef))) (q (q (w 0x1a8a05bc05d00ee 0x3241b5863904a6 0x1a1c1a981390dfa 0x1a443528413016e) (w 0x19ec01b89b10c9a 0x17403b865f0046 0x18e434b89a8816f 0xd4c09c83430192)) (q (w 0x18e434b8106817b 0x197c011867b0192 0x21b2061c0b700ee 0x53c294859f0fca) (w 0x1a4405e84090186 0x2dc02e80371362 0xf4401d86a2817b 0x8c33d83af07a6)))) (q (q (q (w 0x197c05e8687016e 0x13c348403b80ee 0xd2c01b805d1362 0x1a1c00388ab0752) (w 0x115c03b865f017a 0x2bc0f1403b8076 0xdc02e89b1009a 0x141a027c03b0cf6)) (q (w 0x87c150856f07c2 0x14c15c80a10a4a 0x19ec32f80d51006 0x188c018804f809e) (w 0x115c1ea8687132e 0x26c432686910126 0xc601d803700ba 0x24c34b804f0c45))) (q (q (w 0xdc4d8864d0d22 0x13e02e803b0122 0x13c35282cb0e91 0x17433d864d0d46) (w 0x14e4d6824e809f 0x13c0298433021d 0xc4048867b0726 0x13e01b805d0076)) (q (w 0x21a40a688b10575 0x35405a83af07c6 0x24402780230cbe 0xec01b805d1362) (w 0x70417b40318062 0x13407f404f8cbe 0x26c401880538c72 0x13c02e803b006e))))))) (q (q (q (q (q (q (w 0x17401b89b10062 0x1a9405589ac8063 0xb0a027c0230cf6 0x94c0188699000a) (w 0x9da029c05300bb 0x16fc1be8515095e 0x103c126829904fe 0x19b423986a5009e)) (q (w 0x1a4404984c7009a 0x1a641098233006e 0xc641d782270062 0xd64027895a809b) (w 0x89c070804d075a 0x1a64011867b0426 0x392026c05d0062 0xdd43dd81e70602))) (q (q (w 0x70c29486c30d46 0x1edc29285b5049a 0x19b41a2813b0d0e 0x16d412686a500d6) (w 0x5b43db85250ade 0x18e4029804d0d0e 0x8c109867b00ba 0xc434c80370d22)) (q (w 0x134016865e809b 0x88418280e4805b 0x74c0f381c3049a 0x14a429286c30b6a) (w 0x19b2027c14f0572 0x7cc0c5822504ee 0x1294182817f01ca 0x157436181d303ce)))) (q (q (q (w 0x1c00285270a52 0x103c351802d044e 0xdc34880310d32 0xa542c8834880a7) (w 0x17620581fb0aea 0x1a4402e830507e5 0xf3c0298151064a 0x18e411380c10752)) (q (w 0x1a64351804f018e 0x197c01b86910062 0x1a62029c02d009a 0x14e029803104d6) (w 0x1adc02ec0d90751 0x89c0188053075e 0xc9c1fa4053805a 0x4e429384630e4a))) (q (q (w 0xf041e2840f029e 0x36423986390d4a 0xebc1d480c10152 0xc434c86910126) (w 0xdc01682270726 0x10bc33d406b80a6 0x1a941c88289058e 0x16d40e1824d0812)) (q (w 0x53c1e485250c9a 0xf6c02e4077818e 0x14c03580770c72 0x13432f802d044e) (w 0xc434c80370d22 0x70c05685be805b 0xaf415a86d50cf6 0x123c1c840318512))))) (q (q (q (q (w 0x161c1f586a50062 0x8dc103823a8063 0x9ea026c6cb02fa 0x1534026821f018e) (w 0x111c1bb84850afe 0xf141e080230cbe 0x13620782d10ab2 0x13440f980cb061d)) (q (w 0x13425280170f2e 0x197c137801f0d4a 0x1d4431c81af0046 0x95c0a5825f0062) (w 0x7c1d78030803f 0x1bc443c82d0803f 0x1ffc4d8404d8cbe 0x62c0538037005a))) (q (q (w 0xbc037402d8012 0xbe060802d000e 0xbc08883210b59 0x3f41c5402d805a) (w 0x3bc14086d6805f 0x26c436a843e80a7 0xf9c135405d8d22 0x4b4035c6d500ba)) (q (w 0xb401780530d32 0x7cc378823c80df 0x31c2d9864d0ffe 0x1a4432f806f0c72) (w 0xb442ac82d90a26 0x1be011802d005e 0x18e4029806b0d31 0x1bc025864d0b66)))) (q (q (q (w 0x1a4432f82d90a26 0xb6011802d005e 0xc095833504fa 0xbe082802d000a) (w 0x7c35186b7009d 0x7e011865f08a2 0x37400f83090d31 0xa2025c02d0182)) (q (w 0x96c17c8081030a 0x8c01680fb0066 0x18e4063801e8053 0x12c18486990052) (w 0x197c01781230d22 0x172014c1050046 0xa43c1834b025a 0xb406e80530d32))) (q (q (w 0x1ffc0f9827a805f 0x1a44063801f1362 0x1a64011865f0c72 0x45a00fc02f0052) (w 0x144c2d9864d02be 0xbc31c801f05b2 0xa4011865f0d22 0x5fc2ac8836803f)) (q (w 0x4740e184a50b7e 0x102443487750d32 0xe2c20183af0182 0x7c0888367080e) (w 0x8c32f802d0052 0x1bac020814e803f 0x15cc2978521001a 0x197c31c81c30b7e)))))) (q (q (q (q (q (w 0x30407180dd0812 0xebc088838b0806 0x4c40e1400d86ce 0x149428e85b501ea) (w 0x31c21787890a52 0x84407182408053 0x18e406e8782805b 0x414091864d0052)) (q (w 0x1a6400f867b001a 0xb432f8367075e 0x22006c1110ef2 0x44400680fd0926) (w 0xcdc3c7400d806e 0x44400684030eea 0x11da014c0c1092e 0x36006802904ea))) (q (q (w 0x197c0f980c70471 0x143c252836d002e 0x1a8c1d782d3059a 0x5e1ea863907a6) (w 0x129435286fd0c99 0x3a43f3805f1116 0x7c33d876f0042 0xea41a5800d0d22)) (q (w 0x11e417e4017802e 0xc1c352840f0f8a 0x3a4263803100be 0x1704378846908ce) (w 0xc9416b82d30e36 0x19ec17a802105d6 0x7c34c800d0d22 0xea41a5820b05da)))) (q (q (q (w 0x19ea014c0170756 0xc4010802d81d2 0x343488029075e 0x3600f80170d32) (w 0x8400680c10099 0x5e1178268801b 0x25a00fc02312f5 0x84014c1050046)) (q (w 0x943f6402f8242 0xc63328645004b 0x1862019c3fb0c29 0xc4019802507f6) (w 0x22c0da81a8804b 0x128c032830d00c2 0x841b4832100fe 0x8c03980248063))) (q (q (w 0x1aa403040418042 0x5e416486ef038e 0x8c001879b043a 0xc84203803f0042) (w 0xfc03f8040807f 0x8341728031088a 0xc61908405080e 0x1fc3b589d7068d)) (q (w 0xbec1a0403f80e6 0xc7c1bd8199007e 0x97401080030062 0xc6011832105ba) (w 0xe1c09a833305b1 0x8412e8341061a 0xb74213805b0f1e 0xc842028031084a))))) (q (q (q (q (w 0x1cc03f8024807f 0x10140188427007e 0xbc01080230642 0x101c0008350804b) (w 0x9419080070006 0xba014c029005f 0x1cc3b2402f8242 0xa601780288063)) (q (w 0xb0c33c83fb0c41 0xa140d38203005f 0x8c00180db0512 0x1a41c781b8807f) (w 0x1e6c01f84a305ea 0x1e3a01fc0010006 0x401f80418ede 0x49c19084050b5a))) (q (q (w 0xfe01280290836 0x128c1d583cd005d 0x10140008597084a 0x49c2d6870b03c2) (w 0x8c19080030836 0xff2012c03f004a 0xa2017c42905ea 0xfec33d4025804a)) (q (w 0xaa433640298c46 0xbd42cb837b0c46 0x1c1b983850682 0xfe1908405080e) (w 0xd02025c36b0d45 0x12c0628171073e 0xdcc0008405070a 0x1c741908407000e)))) (q (q (q (w 0x11841b0849903e6 0xa41698741007e 0xfe19084070696 0x62025c8d10681) (w 0x444343865f01aa 0x101c012834b007e 0x17241ce40198642 0x80434382ed007f)) (q (w 0x6421180410682 0x101c202834b0002 0x6601480250642 0x5840cc870f0cf5) (w 0x6d404687b3007a 0xce403081a902de 0x14e421584290266 0xa600c83210006))) (q (q (w 0x13e190878f0809 0xfb2029c0950d49 0xa24141805b83e6 0xb4c3a0840900a6) (w 0x10a41a08069071e 0x124c0278029080a 0xdca014c3210006 0x1c01484a305ea)) (q (w 0x4ca014c0190642 0xb94025845d1376 0x97400182fb061a 0xc8400c80290946) (w 0x1a1c0aa803e809f 0x111431f803e80a7 0x1a1c1a5804f00a6 0xb941768405004a))))))))) (q (q (q (q (q (q (q (w 0x128c12e800305f6 0x640148407041a 0x1c641cb403f8642 0xe7416c80d50b46) (w 0x101c17686870696 0x112c202842504ba 0x12c251830b007e 0xc00c802904ba)) (q (w 0x54a00cc0250642 0x1a1c1d783e30b92 0x3541ad40298696 0x1fc343806d003e) (w 0x64039802908ba 0x101c29c878f004a 0x4020401f8642 0xc8429c801f080e))) (q (q (w 0xc413588d4803f 0xcfc1d58459075e 0xb442a28059000e 0x6401284050812) (w 0x4190825d003e 0x197a00fc321080e 0x1cc036802981aa 0x9400f86870032)) (q (w 0x1ec424886188033 0xb64289815107f2 0x144c06a81c8803f 0xd3434382d90026) (w 0x4840828025003e 0x195a00fc019024e 0x190432a81d906ca 0x354045808902c2)))) (q (q (q (w 0xbdc17d830d0b92 0xc1a686870946 0x15c09081050642 0x64093801f00a2) (w 0xbc275401f804a 0x9e433184830512 0x1d842e7865511f2 0x15c090810508c2)) (q (w 0xb5c2e682d10a2a 0xbe0128019024e 0x2312018c4910cd9 0xc4017403f8302) (w 0x7c17b80290d0e 0x9400c8127020a 0x7e08884028033 0x3da012c3df1219))) (q (q (w 0x15bc2ac81a501f2 0xb2c16880bb04e2 0x344348808304c2 0xa633680b90166) (w 0x1992008c0110901 0x160a017c6770232 0x65401e40318a06 0x7401ec089011a)) (q (w 0xbdc421843e803b 0x11c02480988083 0x126078869e808f 0x2082025c1eb04d5) (w 0x13fa022c89d008a 0xdc004404f90be 0x33c069804e806f 0x1aec1a9839503f6))))) (q (q (q (q (w 0xed41db8143090e 0x114348404f8d0e 0x1cec33940458cf6 0xa3407940518ce2) (w 0x14e284824b055e 0xb44336849f0d49 0x1a1c027804480af 0x165428982c3083e)) (q (w 0xa432f404585b2 0x982014c699008a 0x10041a581f901ce 0x26423e83150656) (w 0x4044eb84610862 0x19b404385cd09a6 0x7bc23740298052 0x1440f482a3077e))) (q (q (w 0x17c42e688590496 0x129c16580870ae6 0x19c4339846105a2 0x15bc12486a4808b) (w 0x11601480450596 0xa402280490cd5 0x17b444684b28053 0xa2c146850d0bb2)) (q (w 0x92022c2d30e82 0x984022818f0312 0x1daa022c461049e 0x93c13080af12fe) (w 0x1a1a014c6a50052 0x2c4014404987aa 0x1fac15340298cf6 0xe41f7864a809f)))) (q (q (q (w 0x18ac34b80328073 0xebc19b40338c96 0x7c454840904d6 0xe04166401f8222) (w 0xd2c1cb82ff083a 0x6dc204832d0806 0xfac00f8687076e 0x168c16585b50216)) (q (w 0x41433686a305b2 0xca00fc0290172 0xfec30940338216 0x1a64480897f02b2) (w 0x44434384fb0066 0x42c01c834b0052 0x7c16c85a3020a 0x1a9405c866d0d46))) (q (q (w 0xce03a8052803f 0xe602783af0095 0xe41cd81f308e9 0x19b435182a7000a) (w 0x26a2002c01f0052 0x1dbc17581011016 0xe606082c50d32 0x1c401986970c45)) (q (w 0xe434380cf0d32 0x144c0a8800f000a 0xb2c16c82f70ade 0x7c33686a30052) (w 0x22002c6a501d2 0x104400c811100c6 0x6f42a58204801f 0x1a1c067893f08ea)))))) (q (q (q (q (q (w 0xbdc2898151001e 0xa4336823305b2 0x197a007c005003e 0x141a686870b02) (w 0x3c16c85130052 0x102002c0b1003e 0x3e2078587075e 0x25da002c0050cf5)) (q (w 0x197c0ff84910302 0x1514169850f0342 0x13200fc02305a2 0x1a1c0c680d50046) (w 0xa6011801f069a 0x106423a851f0379 0x8c132865b093a 0x1a42019c029003e))) (q (q (w 0x1a1c34c86a5001e 0xb6428980b90b02 0xdfc0c781fc8073 0x6c4156812f0016) (w 0xf1c2b585eb0696 0x1ec49f813b014a 0x3440f981f5046a 0x11d40de8151019a)) (q (w 0xe426980b905ee 0xb642f885130b2a 0x68416780330596 0x542005c029003e) (w 0x144c04e821f0982 0xb6423a81bd05ee 0x33401882f2803f 0x19b2014c0d501a2)))) (q (q (q (w 0x156402a400b8016 0x59436b86868063 0xce00580d50382 0xbda01cc0230caa) (w 0x2e417b404b8066 0x1464b0800a809f 0x1ef421180df0f1d 0x4c039816708ba)) (q (w 0x14400c800b00da 0x4c019865e8027 0x70402740138046 0x2c01181030dee) (w 0x35402440338026 0x117417b818d0382 0x1ec2024c10d0016 0x144c01c87930096))) (q (q (w 0x43401182d905ee 0xcc00980488073 0x2c0b380388093 0x2e00980330092) (w 0x4e09d82170775 0xbaa002c00b0009 0xce19d83cd097a 0x1a4201cc6970c35)) (q (w 0xfc33640498d1a 0x4a01fc2d10ab2 0xfc119813b1312 0x2c33d4013800a) (w 0xfc0098056807f 0x77c0fb82aa8027 0x93c13082370362 0x1b42025c2d10ab2))))) (q (q (q (q (w 0x117a027c19d03b6 0x15bc1258261053e 0x14616985c10596 0xbc00782f10d0d) (w 0x2c33286810cee 0x1c9a007c00b0cf2 0x197a029c3d30676 0xac01b40558026)) (q (w 0x6402a8005006f 0xde00c803680b3 0x2c04385cd0089 0xfc3368005098e) (w 0x19b202ec4d3008b 0x16400780450092 0xdc002400f80ba 0x1994017801e806f))) (q (q (w 0xb9a017c0130016 0x4ec0f989d70172 0x11600280370cda 0x1240228965003d) (w 0x4c01b802f0cda 0x11ca007c00f00aa 0x6400482130446 0xc0c08040138056)) (q (w 0x6434889c30c46 0x19ec336803b0012 0x1402a802b0016 0x1dbc3f3400b801e) (w 0x8b41dd83170002 0xfa000c01303a2 0x3c005800100ae 0x9bc000c00500aa)))) (q (q (q (w 0x2e1048000800b 0x2007c2b70001 0xa0c0004013823e 0xbe15e8000803f) (w 0x201bc2870001 0x1d1c000403b8562 0x1163d38000807f 0x2024c75d0001)) (q (w 0x16c400040559062 0x1664ec800080af 0x202ec2430001 0x61c000405f8a92) (w 0x1a6300800080c3 0x2035c7ff0001 0x84000406f8bde 0x1c60ee80008043))) (q (q (w 0x2013c0270001 0x6c00040758e3a 0xd601a80008037 0x203bc1ed0001) (w 0x140254001801a 0x27404f8984800b 0x12e21e8146801b 0x1c1d4801711c9)) (q (w 0xd40d6847b0152 0x96c31c400780ea 0x640ba86910b66 0x1ac034803b0c9a) (w 0xb64289865f003e 0x1c169874100b6 0x7e4d88040802f 0x7c34388030771))))))) (q (q (q (q (q (w 0x1a6420b826b075e 0x197c0b3816102b6 0x7e34882d90a26 0x1c3437889a903ad) (w 0x1ed4042403585b6 0x11ec05487f10092 0x6403481f3035a 0x7c02c814a8077)) (q (w 0x197c00b803b006a 0xb4c28780070336 0x15402d8036800f 0x5e1698741000e) (w 0x1c00b80450295 0x1d3a00bc02d000f 0x77c00680d1053a 0x14130804d049e))) (q (q (w 0x21c1ae85e10022 0x134c32f86f10cf6 0x13c0284005800e 0x19ec16d870d08c2) (w 0x1432f86a50de2 0x1600b84c7000e 0x60c19584ff01d5 0x1c340eb84810132)) (q (w 0x142c15f400785b6 0x75400a8301031e 0x12006c35d004a 0xc040144005807e) (w 0x170c230875708ca 0x1ec17b818105b6 0x41416c851302a2 0x441ae4005800a)))) (q (q (q (w 0x16002865e8023 0x2e037800b06dd 0x32007c00f0d91 0x118402380070396) (w 0x5e16885450136 0x25d4180837905e5 0x1f40e7835d121a 0x12ac40e401f88c2)) (q (w 0x340bb817b0482 0x544060809b008e 0x76c0ef801f00da 0x151416c851308c2) (w 0xb4c3a085c105a2 0x1254254874e801b 0xdc1ae81f3002a 0x77c003819b0396))) (q (q (w 0x41404d804703b6 0xb4403681510886 0xb4c3a082d90a26 0x73c008400788c2) (w 0x135c1274011839a 0x171c4ba81cb0902 0x170426384ab0a32 0x9840ef81db05a6)) (q (w 0x129437c88f0802b 0x17c084867702de 0x1e6c00481f30032 0x544060810500c2) (w 0x144c015802300da 0x2200fc4d305b2 0x12a012c01900e2 0x740b5802f0026))))) (q (q (q (q (w 0x2405f81bb00ce 0xcc02e833b05d2 0x14015802304a6 0x19d41f4832e8027) (w 0x1cc00786790026 0x19dc00f80790c36 0x14011802b004a 0x1a5c18182e2801f)) (q (w 0x9433b800f00a6 0x8c00f80790c36 0x1416c85130056 0x110c0ed8016801f) (w 0xb44263806d02a2 0x982009c2d90a26 0x134c00780130022 0x1dc0218068801f))) (q (q (w 0x1200bc0190012 0x5440e401985ba 0x4c06084610f36 0x4e169874100da) (w 0x1204177848506ad 0x734006836106ba 0x11841308015039e 0x4c03d807d0d4a)) (q (w 0x3c00c802b098e 0xe4340400d800a 0x191422a882300f2 0xd4c27d86310dee) (w 0x19fc33a86770cf2 0xb642ca85a30046 0x2e013800a801f 0x574032808f0079)))) (q (q (q (w 0x2c008838c8027 0x1e6c0f983ed09a6 0x26c422a82f70182 0x2403f80130c9a) (w 0x1a6411886910c46 0x1d0402e82dd07f6 0x2600b82c305a6 0x2400b82c3001d)) (q (w 0x1a007c005001a 0xa2416a86a30022 0xb442b984d30016 0x118405186a4800f) (w 0x1c35186870d22 0x5c004800f0d32 0x1e002800d0586 0xdac0f983ff00ad))) (q (q (w 0x11841b08499114e 0xb741fd86a30c46 0x6c031841f0696 0xb4c3a080070006) (w 0x84001c00d000a 0x1e01882d0800b 0x1c06a80010d0d 0x2865f0006)) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h16 h31 h40 h55 h56 h59 h61 h79 h92 h95 h103 h111 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u120 := (R u127 (R u119 (R u103 Z2840 103) 119) 127)
  have u117 := (R u127 (R u119 (R u103 Z2846 103) 119) 127)
  have u115 := (R u127 (R u119 (R u103 Z2849 103) 119) 127)
  have u87 := (R u127 (R u119 (R u103 Z2852 103) 119) 127)
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u23 := (R (R (R Z4030 u56 56) u87 87) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u50 := (R (R Z4145 u56 56) u120 120)
  have u114 := (R (R Z4146 u56 56) u120 120)
  have u51 := (R (R (R Z4154 u56 56) u115 115) u120 120)
  have u53 := (R (R (R Z4158 u56 56) u117 117) u120 120)
  have u113 := (R (R (R (R (R Z2537 u81 81) u97 97) u114 114) u115 115) u117 117)
  have good : Claims4 f s2559980 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1254,(R (R Z2323 u111 111) u125 125),Z3875⟩,⟨(R u103 Z333 103),(R (R Z1495 u95 95) u125 125),(R (R (R u53 Z2726 53) u55 55) u61 61),Z4078⟩,⟨(R u92 Z597 92),(R u34 Z1802 34),Z3318,(R u92 Z597 92)⟩,⟨(R u51 (R u23 Z935 23) 51),(R u34 Z2134 34),Z3642,(R u51 (R u23 Z935 23) 51)⟩⟩,⟨⟨(R u65 Z126 65),(R u18 Z1297 18),Z2356,Z3909⟩,⟨(R u1 Z423 1),Z1514,(R (R Z2961 u123 123) u125 125),(R (R Z4162 u56 56) u120 120)⟩,⟨Z653,(R u103 Z1893 103),Z3439,Z653⟩,⟨(R u53 (R u23 Z1038 23) 53),Z2200,Z3721,(R u53 (R u23 Z1038 23) 53)⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1393 u95 95) u123 123),Z2377,Z3944⟩,⟨Z512,Z1539,(R Z3015 u114 114),Z512⟩,⟨Z719,(R (R (R u103 Z2006 103) u104 104) u111 111),Z3540,Z719⟩,⟨(R u82 Z1115 82),Z2236,Z3787,(R u82 Z1115 82)⟩⟩,⟨⟨Z244,(R u92 Z1440 92),(R u53 (R u51 Z2499 51) 53),Z4048⟩,⟨Z554,(R u34 Z1720 34),Z3220,Z554⟩,⟨Z820,Z2093,Z3594,Z820⟩,⟨(R u23 Z1188 23),Z2266,Z3835,(R u23 Z1188 23)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1262,Z2329,Z3883⟩,⟨(R Z401 u104 104),Z1500,Z2799,Z4121⟩,⟨(R u15 Z620 15),(R u98 Z1827 98),Z3325,(R u15 Z620 15)⟩,⟨(R u18 Z971 18),(R u98 Z2152 98),Z3665,(R u18 Z971 18)⟩⟩,⟨⟨Z139,(R u82 Z1319 82),Z2361,Z3917⟩,⟨(R u65 Z446 65),Z1520,Z2969,Z4167⟩,⟨(R Z665 u79 79),(R u34 Z1910 34),Z3463,(R Z665 u79 79)⟩,⟨(R (R (R Z1071 u81 81) u87 87) u117 117),(R (R Z2219 u111 111) u123 123),Z3737,(R (R (R Z1071 u81 81) u87 87) u117 117)⟩⟩,⟨⟨(R u1 Z212 1),(R u92 Z1425 92),(R u63 (R u15 Z2392 15) 63),Z3951⟩,⟨(R u15 Z519 15),Z1547,(R (R Z3093 u28 28) u59 59),(R u15 Z519 15)⟩,⟨(R u15 Z735 15),(R (R u40 (R Z2034 u39 39) 40) u56 56),Z3559,(R u15 Z735 15)⟩,⟨Z1126,Z2243,Z3799,Z1126⟩⟩,⟨⟨Z282,(R u92 Z1444 92),(R (R (R u51 Z2620 51) u55 55) u59 59),Z4055⟩,⟨(R Z561 u79 79),(R u98 Z1739 98),(R (R Z3226 u125 125) u128 128),(R Z561 u79 79)⟩,⟨(R Z824 u79 79),Z2103,Z3602,(R Z824 u79 79)⟩,⟨Z1225,Z2275,Z3841,Z1225⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1274,Z2333,Z3891⟩,⟨(R Z405 u104 104),Z1504,Z2932,(R (R Z4129 u56 56) u120 120)⟩,⟨Z628,(R u98 Z1840 98),Z3335,Z628⟩,⟨(R u92 (R u82 Z998 82) 92),(R u98 Z2161 98),Z3691,(R u92 (R u82 Z998 82) 92)⟩⟩,⟨⟨Z159,(R u82 Z1332 82),Z2365,Z3925⟩,⟨(R u65 Z452 65),Z1528,(R Z2990 u50 50),(R u65 Z452 65)⟩,⟨Z690,(R u40 (R u34 Z1918 34) 40),Z3488,Z690⟩,⟨(R u18 Z1087 18),Z2224,Z3745,(R u18 Z1087 18)⟩⟩,⟨⟨(R u65 Z225 65),(R u92 Z1429 92),Z2435,Z3959⟩,⟨(R u15 Z529 15),(R (R (R Z1627 u16 16) u28 28) u31 31),(R (R Z3118 u123 123) u128 128),(R u15 Z529 15)⟩,⟨(R (R (R u15 Z748 15) u16 16) u31 31),Z2074,Z3574,(R (R (R u15 Z748 15) u16 16) u31 31)⟩,⟨(R (R (R u23 Z1151 23) u31 31) u55 55),Z2254,Z3806,(R (R (R u23 Z1151 23) u31 31) u55 55)⟩⟩,⟨⟨(R Z298 u66 66),Z1452,(R (R Z2673 u50 50) u56 56),Z4063⟩,⟨(R (R Z586 u16 16) u28 28),(R u51 Z1766 51),(R u63 Z3265 63),(R (R Z586 u16 16) u28 28)⟩,⟨(R u82 Z907 82),(R Z2112 u97 97),Z3618,(R u82 Z907 82)⟩,⟨(R (R Z1233 u87 87) u120 120),(R Z2297 u61 61),Z3858,(R (R Z1233 u87 87) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z1283 u81 81),Z2348,Z3902⟩,⟨(R u1 Z415 1),Z1509,(R (R Z2938 u59 59) u61 61),(R (R Z4137 u56 56) u120 120)⟩,⟨(R u15 Z634 15),(R (R Z1874 u33 33) u39 39),Z3363,(R u15 Z634 15)⟩,⟨(R u92 (R u82 Z1011 82) 92),(R Z2193 u59 59),Z3706,(R u92 (R u82 Z1011 82) 92)⟩⟩,⟨⟨Z186,(R (R (R Z1364 u28 28) u31 31) u59 59),Z2370,(R (R Z3936 u56 56) u120 120)⟩,⟨Z471,Z1534,Z2997,Z471⟩,⟨Z700,(R u98 Z1949 98),Z3496,Z700⟩,⟨(R u82 Z1108 82),Z2230,Z3760,(R u82 Z1108 82)⟩⟩,⟨⟨(R u65 Z232 65),(R u92 Z1436 92),(R (R Z2483 u104 104) u111 111),Z4039⟩,⟨Z542,(R u92 Z1643 92),Z3196,Z542⟩,⟨Z816,Z2083,Z3579,Z816⟩,⟨Z1182,Z2258,Z3817,Z1182⟩⟩,⟨⟨(R u23 (R u15 Z308 15) 23),(R (R Z1471 u31 31) u61 61),(R u53 Z2706 53),Z4070⟩,⟨(R (R Z591 u16 16) u28 28),(R u103 Z1790 103),(R u63 Z3271 63),(R (R Z591 u16 16) u28 28)⟩,⟨(R u23 Z922 23),(R u34 Z2119 34),Z3633,(R u23 Z922 23)⟩,⟨Z1242,Z2307,Z3866,Z1242⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1256 u17 17),(R (R Z2325 u111 111) u125 125),Z3880⟩,⟨(R (R Z347 u79 79) u87 87),(R (R Z1496 u95 95) u125 125),Z2753,Z4114⟩,⟨Z613,(R u40 (R u34 Z1810 34) 40),Z3319,Z613⟩,⟨(R u51 (R u23 Z936 23) 51),(R u98 Z2145 98),Z3644,(R u51 (R u23 Z936 23) 51)⟩⟩,⟨⟨(R u65 Z128 65),(R u18 Z1305 18),Z2357,(R (R Z3914 u56 56) u120 120)⟩,⟨(R u1 Z426 1),Z1515,(R (R (R Z2964 u113 113) u123 123) u125 125),(R (R Z4163 u56 56) u120 120)⟩,⟨Z654,(R (R Z1903 u97 97) u117 117),Z3452,Z654⟩,⟨(R u53 (R u23 Z1039 23) 53),Z2205,Z3722,(R u53 (R u23 Z1039 23) 53)⟩⟩,⟨⟨(R u1 Z206 1),(R u92 Z1421 92),Z2380,Z3945⟩,⟨(R u15 Z513 15),Z1540,(R Z3016 u114 114),(R u15 Z513 15)⟩,⟨Z720,(R u40 Z2026 40),Z3542,Z720⟩,⟨(R u82 Z1119 82),Z2239,Z3789,(R u82 Z1119 82)⟩⟩,⟨⟨Z249,(R u92 Z1441 92),(R (R (R u51 Z2615 51) u55 55) u59 59),Z4049⟩,⟨Z558,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3222,Z558⟩,⟨Z821,Z2094,Z3595,Z821⟩,⟨(R u23 Z1190 23),Z2267,Z3837,(R u23 Z1190 23)⟩⟩⟩,⟨⟨⟨Z88,Z1265,Z2330,Z3884⟩,⟨(R Z402 u104 104),Z1501,(R (R (R Z2800 u114 114) u117 117) u120 120),Z4122⟩,⟨(R u15 Z621 15),(R u98 Z1828 98),Z3327,(R u15 Z621 15)⟩,⟨(R u18 Z974 18),(R u98 Z2154 98),Z3668,(R u18 Z974 18)⟩⟩,⟨⟨Z141,(R u82 Z1323 82),Z2362,Z3918⟩,⟨(R u65 Z447 65),Z1525,Z2972,(R u65 Z447 65)⟩,⟨(R Z666 u79 79),(R u34 Z1911 34),Z3464,(R Z666 u79 79)⟩,⟨(R (R (R Z1072 u81 81) u87 87) u117 117),(R (R Z2221 u111 111) u123 123),Z3738,(R (R (R Z1072 u81 81) u87 87) u117 117)⟩⟩,⟨⟨(R u1 Z213 1),(R u92 Z1426 92),(R u63 Z2394 63),Z3952⟩,⟨Z522,Z1551,(R (R Z3094 u28 28) u59 59),Z522⟩,⟨(R (R (R u15 Z745 15) u16 16) u31 31),Z2064,Z3560,(R (R (R u15 Z745 15) u16 16) u31 31)⟩,⟨(R u23 Z1130 23),Z2250,Z3800,(R u23 Z1130 23)⟩⟩,⟨⟨Z288,(R u92 Z1445 92),Z2647,Z4056⟩,⟨(R Z563 u79 79),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z3227 u125 125) u128 128),(R Z563 u79 79)⟩,⟨(R Z826 u79 79),Z2106,Z3603,(R Z826 u79 79)⟩,⟨(R (R Z1230 u87 87) u120 120),Z2276,Z3848,(R (R Z1230 u87 87) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1277,Z2339,Z3895⟩,⟨Z406,Z1506,(R (R Z2933 u59 59) u61 61),Z4130⟩,⟨(R u15 Z630 15),(R Z1850 u104 104),Z3337,(R u15 Z630 15)⟩,⟨(R u92 (R u82 Z1007 82) 92),Z2170,Z3694,(R u92 (R u82 Z1007 82) 92)⟩⟩,⟨⟨Z172,Z1341,Z2367,Z3929⟩,⟨Z455,Z1529,(R Z2991 u50 50),Z455⟩,⟨(R Z693 u16 16),(R u98 Z1936 98),Z3489,(R Z693 u16 16)⟩,⟨(R u18 Z1089 18),Z2227,Z3756,(R u18 Z1089 18)⟩⟩,⟨⟨(R u65 Z226 65),(R u92 Z1430 92),(R Z2458 u16 16),Z3960⟩,⟨(R u15 Z530 15),(R (R (R Z1629 u16 16) u28 28) u31 31),Z3177,(R u15 Z530 15)⟩,⟨(R (R (R u15 Z749 15) u16 16) u31 31),Z2076,Z3575,(R (R (R u15 Z749 15) u16 16) u31 31)⟩,⟨(R (R (R u23 Z1153 23) u31 31) u55 55),Z2255,Z3809,(R (R (R u23 Z1153 23) u31 31) u55 55)⟩⟩,⟨⟨Z300,Z1464,Z2693,Z4064⟩,⟨(R Z587 u16 16),(R (R Z1768 u33 33) u39 39),(R u63 Z3267 63),(R Z587 u16 16)⟩,⟨(R u82 Z910 82),(R Z2114 u97 97),Z3619,(R u82 Z910 82)⟩,⟨Z1235,(R Z2299 u61 61),Z3860,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z1285 u81 81),Z2349,Z3903⟩,⟨(R u1 Z417 1),Z1510,Z2948,Z4138⟩,⟨Z650,(R u103 Z1880 103),Z3432,Z650⟩,⟨Z1023,(R Z2195 u59 59),Z3716,Z1023⟩⟩,⟨⟨(R Z188 u66 66),(R (R (R Z1366 u28 28) u31 31) u59 59),Z2371,Z3937⟩,⟨Z472,Z1535,Z2998,Z472⟩,⟨Z701,(R u98 Z1950 98),Z3536,Z701⟩,⟨(R u82 Z1109 82),Z2232,Z3762,(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z237 65),(R u92 Z1437 92),(R (R (R Z2485 u104 104) u111 111) u128 128),Z4040⟩,⟨Z546,(R u92 Z1644 92),(R Z3198 u61 61),Z546⟩,⟨Z817,(R Z2086 u33 33),Z3589,Z817⟩,⟨(R u23 Z1184 23),Z2259,Z3823,(R u23 Z1184 23)⟩⟩,⟨⟨(R u23 (R u15 Z314 15) 23),(R (R Z1473 u31 31) u61 61),(R (R (R u53 Z2721 53) u55 55) u61 61),(R (R Z4075 u56 56) u120 120)⟩,⟨Z592,(R (R Z1796 u97 97) u115 115),(R u63 Z3274 63),Z592⟩,⟨(R u51 (R u23 Z924 23) 51),(R u34 Z2122 34),Z3635,(R u51 (R u23 Z924 23) 51)⟩,⟨Z1245,Z2309,Z3868,Z1245⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1259 u17 17),(R (R Z2326 u111 111) u125 125),Z3881⟩,⟨(R u40 Z366 40),(R (R Z1497 u95 95) u125 125),(R u53 Z2761 53),Z4115⟩,⟨Z618,(R u40 (R u34 Z1811 34) 40),Z3323,Z618⟩,⟨(R (R (R Z965 u81 81) u87 87) u115 115),(R u98 Z2148 98),Z3661,(R (R (R Z965 u81 81) u87 87) u115 115)⟩⟩,⟨⟨(R u65 Z129 65),(R u18 Z1306 18),Z2358,Z3915⟩,⟨(R u65 Z440 65),Z1516,Z2965,(R (R Z4164 u56 56) u120 120)⟩,⟨Z663,Z1905,Z3460,Z663⟩,⟨(R u53 Z1043 53),Z2211,Z3733,(R u53 Z1043 53)⟩⟩,⟨⟨(R u1 Z207 1),(R u92 Z1423 92),Z2381,Z3946⟩,⟨(R u15 Z517 15),Z1541,(R Z3017 u114 114),(R u15 Z517 15)⟩,⟨Z721,(R u40 Z2029 40),Z3543,Z721⟩,⟨(R u82 Z1120 82),Z2241,Z3793,(R u82 Z1120 82)⟩⟩,⟨⟨Z275,(R u92 Z1442 92),(R (R (R u51 Z2616 51) u55 55) u59 59),Z4050⟩,⟨(R Z559 u79 79),(R u98 Z1735 98),(R (R Z3224 u125 125) u128 128),(R Z559 u79 79)⟩,⟨Z822,Z2096,Z3596,Z822⟩,⟨Z1199,Z2268,Z3839,Z1199⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1268,Z2331,Z3885⟩,⟨(R Z403 u104 104),Z1502,(R (R (R Z2802 u114 114) u117 117) u120 120),Z4123⟩,⟨(R u15 Z622 15),(R u98 Z1829 98),Z3328,(R u15 Z622 15)⟩,⟨(R u18 Z982 18),(R u98 Z2157 98),Z3689,(R u18 Z982 18)⟩⟩,⟨⟨Z146,(R u92 (R u82 Z1325 82) 92),Z2363,Z3923⟩,⟨(R u65 Z449 65),Z1526,Z2978,(R u65 Z449 65)⟩,⟨(R Z670 u79 79),(R u40 (R u34 Z1916 34) 40),Z3465,(R Z670 u79 79)⟩,⟨(R (R (R Z1075 u81 81) u87 87) u117 117),(R (R Z2222 u111 111) u123 123),Z3739,(R (R (R Z1075 u81 81) u87 87) u117 117)⟩⟩,⟨⟨Z218,(R u92 Z1427 92),(R u63 (R u15 Z2398 15) 63),(R (R Z3957 u56 56) u120 120)⟩,⟨(R u15 Z524 15),Z1552,(R (R Z3096 u28 28) u59 59),(R u15 Z524 15)⟩,⟨(R (R u15 Z746 15) u16 16),Z2065,Z3561,(R (R u15 Z746 15) u16 16)⟩,⟨(R u23 Z1132 23),Z2252,Z3803,(R u23 Z1132 23)⟩⟩,⟨⟨Z289,(R u92 Z1446 92),(R u51 Z2655 51),(R (R Z4061 u56 56) u120 120)⟩,⟨(R Z564 u79 79),Z1746,(R u63 Z3235 63),(R Z564 u79 79)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2109,Z3613,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R Z1231 u87 87) u120 120),Z2283,Z3849,(R (R Z1231 u87 87) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1280,Z2341,Z3896⟩,⟨(R u1 Z411 1),Z1507,(R (R Z2934 u59 59) u61 61),Z4131⟩,⟨(R u15 Z632 15),Z1852,Z3339,(R u15 Z632 15)⟩,⟨(R u82 Z1008 82),Z2174,Z3697,(R u82 Z1008 82)⟩⟩,⟨⟨Z173,Z1355,Z2368,Z3930⟩,⟨Z459,Z1530,Z2992,Z459⟩,⟨(R Z694 u16 16),(R u98 Z1937 98),Z3493,(R Z694 u16 16)⟩,⟨(R u82 Z1103 82),Z2228,Z3758,(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z227 65),(R u92 Z1432 92),Z2474,Z4034⟩,⟨(R u15 Z531 15),(R (R Z1630 u16 16) u31 31),Z3190,(R u15 Z531 15)⟩,⟨Z814,Z2077,Z3577,Z814⟩,⟨(R (R (R u23 Z1154 23) u31 31) u55 55),Z2256,Z3810,(R (R (R u23 Z1154 23) u31 31) u55 55)⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z1469 u31 31) u61 61),(R (R (R Z2695 u114 114) u115 115) u120 120),Z4068⟩,⟨(R (R Z588 u16 16) u28 28),(R u103 Z1777 103),(R u63 Z3268 63),(R (R Z588 u16 16) u28 28)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z2115 u97 97),Z3620,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1236,(R Z2300 u61 61),Z3861,Z1236⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z1286 u81 81),Z2354,Z3907⟩,⟨(R u1 Z420 1),Z1512,(R (R (R Z2959 u113 113) u123 123) u125 125),Z4139⟩,⟨Z651,(R u103 Z1882 103),Z3434,Z651⟩,⟨(R u53 (R u23 Z1027 23) 53),(R Z2196 u59 59),Z3718,(R u53 (R u23 Z1027 23) 53)⟩⟩,⟨⟨(R Z191 u66 66),(R (R Z1367 u31 31) u59 59),Z2374,Z3938⟩,⟨Z486,Z1536,Z3003,Z486⟩,⟨Z715,(R u119 (R u103 Z1996 103) 119),Z3538,Z715⟩,⟨(R u82 Z1113 82),Z2233,Z3763,(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z238 65),(R u92 Z1438 92),(R (R (R Z2486 u104 104) u111 111) u128 128),Z4041⟩,⟨Z547,(R u92 Z1649 92),(R Z3200 u61 61),Z547⟩,⟨Z818,(R Z2088 u33 33),Z3591,Z818⟩,⟨(R u23 Z1185 23),Z2261,Z3830,(R u23 Z1185 23)⟩⟩,⟨⟨(R u23 (R u15 Z317 15) 23),Z1479,(R (R (R u53 Z2722 53) u55 55) u61 61),Z4076⟩,⟨Z593,Z1799,(R Z3290 u56 56),Z593⟩,⟨(R u51 Z926 51),(R u34 Z2125 34),Z3639,(R u51 Z926 51)⟩,⟨Z1247,Z2311,Z3873,Z1247⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z1260 u17 17),(R (R Z2328 u111 111) u125 125),Z3882⟩,⟨(R u40 Z372 40),(R (R Z1499 u95 95) u125 125),(R (R Z2779 u50 50) u56 56),(R (R Z4120 u56 56) u120 120)⟩,⟨(R u15 Z619 15),(R u34 Z1813 34),Z3324,(R u15 Z619 15)⟩,⟨(R (R (R Z966 u81 81) u87 87) u115 115),(R u98 Z2151 98),Z3663,(R (R (R Z966 u81 81) u87 87) u115 115)⟩⟩,⟨⟨(R u65 Z130 65),(R u92 (R u82 Z1316 82) 92),Z2359,Z3916⟩,⟨(R u65 Z443 65),Z1519,Z2966,Z4165⟩,⟨Z664,(R u40 (R u34 Z1906 34) 40),Z3462,Z664⟩,⟨Z1057,(R (R Z2217 u111 111) u123 123),Z3735,Z1057⟩⟩,⟨⟨(R u1 Z211 1),(R u92 Z1424 92),(R u63 Z2385 63),Z3950⟩,⟨(R u15 Z518 15),Z1542,Z3071,(R u15 Z518 15)⟩,⟨Z722,(R (R u40 (R Z2032 u39 39) 40) u56 56),Z3553,Z722⟩,⟨(R u82 Z1121 82),Z2242,Z3794,(R u82 Z1121 82)⟩⟩,⟨⟨Z277,(R u92 Z1443 92),(R (R (R u51 Z2619 51) u55 55) u59 59),Z4054⟩,⟨(R Z560 u79 79),(R u98 Z1736 98),(R (R Z3225 u125 125) u128 128),(R Z560 u79 79)⟩,⟨Z823,Z2102,Z3601,Z823⟩,⟨Z1222,Z2273,Z3840,Z1222⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1273,Z2332,Z3886⟩,⟨(R Z404 u104 104),Z1503,Z2912,Z4124⟩,⟨Z625,(R u98 Z1839 98),Z3333,Z625⟩,⟨(R u18 Z983 18),(R u98 Z2160 98),Z3690,(R u18 Z983 18)⟩⟩,⟨⟨Z158,(R u92 (R u82 Z1329 82) 92),Z2364,Z3924⟩,⟨(R u65 Z450 65),Z1527,(R Z2989 u50 50),(R u65 Z450 65)⟩,⟨Z671,(R u40 (R u34 Z1917 34) 40),Z3467,Z671⟩,⟨Z1076,Z2223,Z3741,Z1076⟩⟩,⟨⟨(R u65 Z221 65),(R u92 Z1428 92),(R u63 (R u15 Z2401 15) 63),Z3958⟩,⟨(R u15 Z525 15),Z1606,(R u92 Z3113 92),(R u15 Z525 15)⟩,⟨(R (R (R u15 Z747 15) u16 16) u31 31),Z2067,Z3572,(R (R (R u15 Z747 15) u16 16) u31 31)⟩,⟨(R u23 Z1135 23),Z2253,Z3805,(R u23 Z1135 23)⟩⟩,⟨⟨(R Z295 u66 66),Z1447,(R u51 Z2656 51),Z4062⟩,⟨Z565,(R u51 Z1754 51),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z565⟩,⟨(R u82 Z906 82),(R Z2111 u97 97),Z3614,(R u82 Z906 82)⟩,⟨(R (R Z1232 u87 87) u120 120),Z2285,Z3854,(R (R Z1232 u87 87) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z1282 u81 81),Z2345,Z3901⟩,⟨(R u1 Z414 1),Z1508,(R (R Z2935 u59 59) u61 61),Z4132⟩,⟨(R u15 Z633 15),(R u53 Z1872 53),Z3341,(R u15 Z633 15)⟩,⟨(R u92 (R u82 Z1010 82) 92),(R Z2191 u59 59),Z3701,(R u92 (R u82 Z1010 82) 92)⟩⟩,⟨⟨Z185,(R (R (R Z1363 u28 28) u31 31) u59 59),Z2369,Z3931⟩,⟨Z460,Z1533,Z2995,Z460⟩,⟨(R Z695 u16 16),(R u98 Z1948 98),Z3495,(R Z695 u16 16)⟩,⟨(R u82 Z1107 82),Z2229,Z3759,(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z231 65),(R u92 Z1433 92),(R (R (R Z2482 u104 104) u111 111) u128 128),Z4035⟩,⟨Z541,(R (R (R Z1631 u16 16) u28 28) u31 31),Z3195,Z541⟩,⟨Z815,Z2080,Z3578,Z815⟩,⟨(R (R (R u23 Z1155 23) u31 31) u55 55),Z2257,Z3813,(R (R (R u23 Z1155 23) u31 31) u55 55)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z1470 u31 31) u61 61),(R (R (R Z2696 u114 114) u115 115) u120 120),Z4069⟩,⟨(R (R Z590 u16 16) u28 28),Z1781,(R u63 Z3270 63),(R (R Z590 u16 16) u28 28)⟩,⟨Z917,(R Z2116 u97 97),Z3632,Z917⟩,⟨Z1239,(R Z2302 u61 61),Z3864,Z1239⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u18 Z1293 18),Z2355,Z3908⟩,⟨(R u1 Z421 1),Z1513,(R (R (R Z2960 u113 113) u123 123) u125 125),Z4140⟩,⟨Z652,Z1887,Z3437,Z652⟩,⟨(R u23 Z1037 23),Z2198,Z3719,(R u23 Z1037 23)⟩⟩,⟨⟨Z194,(R u92 Z1370 92),Z2375,Z3939⟩,⟨(R Z509 u66 66),Z1538,Z3004,(R Z509 u66 66)⟩,⟨Z718,(R u119 (R u103 Z2003 103) 119),Z3539,Z718⟩,⟨(R u82 Z1114 82),Z2235,Z3764,(R u82 Z1114 82)⟩⟩,⟨⟨(R u65 Z239 65),(R u92 Z1439 92),(R (R Z2487 u104 104) u128 128),(R (R Z4046 u56 56) u120 120)⟩,⟨Z548,(R (R Z1656 u95 95) u128 128),(R Z3201 u61 61),Z548⟩,⟨Z819,Z2091,Z3593,Z819⟩,⟨(R u23 Z1187 23),Z2262,Z3833,(R u23 Z1187 23)⟩⟩,⟨⟨(R u103 Z330 103),(R Z1494 u95 95),(R (R (R u53 Z2724 53) u55 55) u61 61),Z4077⟩,⟨Z595,(R u40 (R u34 Z1800 34) 40),Z3317,Z595⟩,⟨(R u23 Z934 23),(R u34 Z2131 34),Z3641,(R u23 Z934 23)⟩,⟨Z1248,Z2320,Z3874,Z1248⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
