import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s2577496 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 15033983072) (lf 90119) (lf 90119)) (lf 129204361732267) (lf 8634004080183119200394) (lf 16443662547)) (node (lf 5301723143) (lf 97318524493969) (lf 5973385237) (lf 3244301)) (node (lf 100615582834823) (lf 1515577) (lf 53332555702301) (lf 3252619)) (node (lf 1400995) (lf 581699) (lf 132506789159081) (lf 1335363))) (node (node (node (lf 2617368583) (lf 13825253454) (lf 2617368583) (lf 2617368583)) (lf 3288702989) (lf 15906480269) (lf 139104664576213)) (node (lf 88520417992841) (lf 63225878470707) (lf 5906251846) (lf 3244331)) (node (lf 50031738724379) (lf 101717040857256) (lf 6510321697) (lf 15369109520)) (node (lf 30239724216359) (lf 1876169) (lf 129207851638955) (lf 16241279011))) (node (node (node (lf 110510650499207) (lf 15369764960) (lf 110510650499207) (lf 110510650499207)) (lf 26941189349391) (lf 7584096335) (lf 7047159865)) (node (lf 5570256915) (lf 1482805) (lf 123709622493337) (lf 3342661)) (node (lf 3394471143134332092428) (lf 103366643826858) (lf 1876069) (lf 123155503644696)) (node (lf 127005338427527) (lf 127007486173319) (lf 139104396091627) (lf 133052584837166))) (node (node (node (lf 13624270987) (lf 128658296356966) (lf 13624270987) (lf 13624270987)) (lf 96218677297294) (lf 6107586579) (lf 139104127525053)) (node (lf 116560313360530) (lf 16443220149) (lf 990912328639266970) (lf 3178845)) (node (lf 270353) (lf 8389107757) (lf 15638257831) (lf 14630469660)) (node (lf 11879653513) (lf 58829174317131) (lf 62129655578672) (lf 13087752250)))) (node (node (node (node (lf 1204359) (lf 15435874371) (lf 1204359) (lf 1204359)) (lf 129205167055019) (lf 630859) (lf 16309313715)) (node (lf 113809185431691) (lf 132503030800529) (lf 14832804051) (lf 3277077)) (node (lf 3246879176145877778440) (lf 3825655833) (lf 105181121517887267174711324) (lf 9663905808)) (node (lf 10773348927599370633250) (lf 1630403) (lf 1080992018976014504) (lf 14630469667))) (node (node (node (lf 4765048839) (lf 131955220676686) (lf 4765048839) (lf 4765048839)) (lf 11879686315) (lf 5302181903) (lf 1135041812513980628)) (node (lf 720655664502898824) (lf 92487031301390908245950482) (lf 1777753) (lf 3162419)) (node (lf 6107127819) (lf 33539064487963) (lf 123709823844512) (lf 133050571571216)) (node (lf 56628540203047) (lf 1026937276964864194) (lf 129207784521898) (lf 100067235512366))) (node (node (node (lf 900812294115631238) (lf 133055940280416) (lf 900812294115631238) (lf 900812294115631238)) (lf 26391433527310) (lf 6510190609) (lf 6980042808)) (node (lf 14161191059) (lf 4094107701) (lf 1794139) (lf 3244363)) (node (lf 1812127759) (lf 1548349) (lf 958565) (lf 128653061865496)) (node (lf 1384489) (lf 598087) (lf 139104127639725) (lf 13087719478))) (node (node (node (lf 9887797121270329483274) (lf 131957099724906) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 62125695688745) (lf 133605361361107) (lf 139104060407996)) (node (lf 3691192343) (lf 31339772698647) (lf 1810525) (lf 3309923)) (node (lf 6509830173) (lf 139100906021037) (lf 15503777959) (lf 15435874332)) (node (lf 8560118009301034123400) (lf 58829979607051) (lf 132506990739632) (lf 12483076154)))) (node (node (node (node (lf 1335435) (lf 16107044931) (lf 1335435) (lf 1335435)) (lf 8633859947400709554314) (lf 893005) (lf 8389566579)) (node (lf 113811198697611) (lf 1080961229026295952) (lf 14564368533) (lf 3227941)) (node (lf 7969822186296669536392) (lf 3825639449) (lf 139103053766869) (lf 100065222246416)) (node (lf 1417385) (lf 630857) (lf 58830516477995) (lf 1876003))) (node (node (node (lf 10134610055) (lf 14630559834) (lf 10134610055) (lf 10134610055)) (lf 12685025453) (lf 113813011087502) (lf 1135041811574325428)) (node (lf 1204243) (lf 102816485367955) (lf 794713) (lf 3277117)) (node (lf 120409073868947) (lf 32989308665882) (lf 1859683) (lf 10939990040)) (node (lf 88859811084653856798556166) (lf 6912811079) (lf 62129722712109) (lf 113261375242286))) (node (node (node (lf 2885804043) (lf 15704342629) (lf 2885804043) (lf 2885804043)) (lf 97318524510351) (lf 12396644405983100600336) (lf 68727329235005)) (node (lf 12013756563) (lf 7852236853) (lf 50583642456138) (lf 3211601)) (node (lf 1745010702) (lf 8389107771) (lf 2007269) (lf 286748)) (node (lf 3288670217) (lf 860233) (lf 8855504637150434525356) (lf 12214640694))) (node (node (node (lf 1171471) (lf 138554572243056) (lf 1171471) (lf 1171471)) (lf 3288702993) (lf 1089990970819895490) (lf 3195139)) (node (lf 3691175955) (lf 30239925518358) (lf 53332555816989) (lf 3342697)) (node (lf 15033704600) (lf 4094107681) (lf 7047274569) (lf 16912449564)) (node (lf 58827831877675) (lf 120410416455883) (lf 64329148555347) (lf 131953878499386)))) (node (node (node (node (lf 873787397950750854) (lf 16912449603) (lf 873787397950750854) (lf 873787397950750854)) (lf 4094009387) (lf 14832738507) (lf 8389566549)) (node (lf 927837190347636870) (lf 63225610018867) (lf 5973368903) (lf 3162407)) (node (lf 1946378251) (lf 466969) (lf 1008927827197329612) (lf 113259361976336)) (node (lf 1876141) (lf 1679555) (lf 58830449360938) (lf 15704342563))) (node (node (node (lf 13355901063) (lf 131956025983066) (lf 13355901063) (lf 13355901063)) (lf 15906349229) (lf 6510207053) (lf 16242229430)) (node (lf 1812127763) (lf 133603213598867) (lf 6510288981) (lf 3195205)) (node (lf 119859250946194) (lf 103916399648923) (lf 133606435250403) (lf 10201096216)) (node (lf 127005338443943) (lf 6912794631) (lf 68727060930605) (lf 15369355310))) (node (node (node (lf 5033517067) (lf 16241279077) (lf 5033517067) (lf 5033517067)) (lf 96768768688294) (lf 7718215763) (lf 68727262117948)) (node (lf 46732801187861) (lf 16443154611) (lf 121510733439179) (lf 3162451)) (node (lf 270365) (lf 68723570860061) (lf 57181517660198) (lf 12482723868)) (node (lf 12416524455) (lf 15638143177) (lf 7584194665) (lf 131953610063926))) (node (node (lf 5301739535) (lf 7583703057) (lf 5973385299) (lf 3293443)) (node (lf 188423) (lf 12282388647) (lf 68725718605853) (lf 3342701)) (node (lf 352291) (lf 4026990624) (lf 108807456308923179341512744) (lf 12215148598)) (node (lf 90067113590792198824411146) (lf 120410416439435) (lf 63779392733234) (lf 13826023502))))) (node (node (node (node (node (lf 548875) (lf 1876035) (lf 548875) (lf 548875)) (lf 102815948431499) (lf 8634058123378647646346) (lf 16443662515)) (node (lf 5301985295) (lf 132503030849705) (lf 7852499029) (lf 3162383)) (node (lf 100065692762246) (lf 3825655861) (lf 68725987057693) (lf 3187075)) (node (lf 1466531) (lf 614467) (lf 1080992019110461640) (lf 1597603))) (node (node (node (lf 4764852231) (lf 15369617486) (lf 4764852231) (lf 4764852231)) (lf 7315267629) (lf 1695823) (lf 139104664576181)) (node (lf 97317584773263) (lf 63225610002451) (lf 5906251798) (lf 3309867)) (node (lf 3959644179) (lf 101716906541208) (lf 6510288929) (lf 126453501706256)) (node (lf 56628003282983) (lf 1745101) (lf 129758144512202) (lf 16241680498))) (node (node (node (lf 92919001325703) (lf 126458870415456) (lf 92919001325703) (lf 92919001325703)) (lf 26941189316623) (lf 6510206993) (lf 7785480280)) (node (lf 5570453523) (lf 3825639475) (lf 123709622395033) (lf 3162439)) (node (lf 2214813719) (lf 103366643826842) (lf 827491) (lf 10201374744)) (node (lf 6715398561535624495238) (lf 1035941177416278210) (lf 132507057873101) (lf 138550143057966))) (node (node (node (lf 11476885643) (lf 131956831289446) (lf 11476885643) (lf 11476885643)) (lf 1450033) (lf 7718199315) (lf 139104597410012)) (node (lf 1237015) (lf 9002857885867424759956) (lf 120960977617050) (lf 3244381)) (node (lf 794657) (lf 8389107741) (lf 128108608413863) (lf 15033171996)) (node (lf 15637815465) (lf 58829979639883) (lf 132507057856689) (lf 113262180548666)))) (node (node (node (node (lf 1335431) (lf 15436636262) (lf 1335431) (lf 1335431)) (lf 129204361715851) (lf 6241755211) (lf 16309182643)) (node (lf 96216999387271) (lf 797232803100295312) (lf 16443416787) (lf 3244315)) (node (lf 119309428072601) (lf 466999) (lf 123709890978005) (lf 9663963152)) (node (lf 1384611) (lf 1663171) (lf 1925227) (lf 14631067738))) (node (node (node (lf 9597689991) (lf 133054732320846) (lf 9597689991) (lf 9597689991)) (lf 12684992683) (lf 43435743043599) (lf 1135041812513980596)) (node (lf 792713258540826760) (lf 92487031319405306755432466) (lf 6510288981) (lf 3277107)) (node (lf 6107389979) (lf 33539064422427) (lf 15101296800) (lf 138548129792016)) (node (lf 56628003266567) (lf 1630279) (lf 1941613) (lf 102266258800686))) (node (node (node (lf 1138699) (lf 138553498501216) (lf 1138699) (lf 1138699)) (lf 26391433494542) (lf 7584096329) (lf 2072701)) (node (lf 10403111059) (lf 3825639445) (lf 51133398278171) (lf 3293515)) (node (lf 2147696662) (lf 4094124085) (lf 1876195) (lf 131951596797976)) (node (lf 3288670247) (lf 5973286983) (lf 139104396091597) (lf 113261912113206))) (node (node (node (lf 112709673787531) (lf 133056611369066) (lf 112709673787531) (lf 112709673787531)) (lf 3288719377) (lf 120410819158163) (lf 1139544861982818492)) (node (lf 204823) (lf 30790016974886) (lf 53332555817045) (lf 3342691)) (node (lf 6509830169) (lf 103916332548268) (lf 1044962122311188646) (lf 15704342556)) (node (lf 1400875) (lf 99739700883462732043010058) (lf 16175169712) (lf 15369453626)))) (node (node (node (node (lf 1597579) (lf 16107724912) (lf 1597579) (lf 1597579)) (lf 8633913990596238000266) (lf 630797) (lf 7852679253)) (node (lf 113811198697607) (lf 1080961228892078224) (lf 16443482325) (lf 3260709)) (node (lf 7969822190145161576584) (lf 466997) (lf 139103053766861) (lf 102264245534736)) (node (lf 1482921) (lf 696393) (lf 59380809351242) (lf 1335397))) (node (node (node (lf 11208351879) (lf 15369715802) (lf 11208351879) (lf 11208351879)) (lf 11879686285) (lf 13893189774) (lf 1990887)) (node (lf 1543675923) (lf 133603213615283) (lf 6510288921) (lf 3309885)) (node (lf 120409073868939) (lf 32989308600346) (lf 63229100089443) (lf 95667712540696)) (node (lf 88859811120682653817520134) (lf 6912860231) (lf 68726792478797) (lf 119858445107246))) (node (node (node (lf 5033287691) (lf 15705350250) (lf 5033287691) (lf 5033287691)) (lf 97318524477583) (lf 12396716463577138528272) (lf 68726792364093)) (node (lf 14161240211) (lf 12416622771) (lf 50583642456090) (lf 3244369)) (node (lf 1318945) (lf 33539064504349) (lf 1892455) (lf 1335324)) (node (lf 7046832169) (lf 14564270279) (lf 9298226494919463764140) (lf 15369420854))) (node (node (node (lf 1140973579) (lf 138554706460786) (lf 1140973579) (lf 1140973579)) (lf 7583703085) (lf 1089987672217763986) (lf 3227907)) (node (lf 188435) (lf 12416639155) (lf 68725718605909) (lf 3178861)) (node (lf 15033704592) (lf 4094042145) (lf 7047274537) (lf 11677319203)) (node (lf 58827831894059) (lf 129206509478091) (lf 64329148555315) (lf 133053390143546)))) (node (node (node (node (lf 1105927) (lf 16913031292) (lf 1105927) (lf 1105927)) (lf 3020251149) (lf 15906480331) (lf 8389566517)) (node (lf 1187857) (lf 63225878454323) (lf 5973368855) (lf 3211559)) (node (lf 3959660571) (lf 3825541145) (lf 1135028616763703500) (lf 119856431841296)) (node (lf 1876149) (lf 1745091) (lf 130307900334283) (lf 15704809578))) (node (node (node (lf 13356032135) (lf 133055537627226) (lf 13356032135) (lf 13356032135)) (lf 15906218125) (lf 7583948877) (lf 7852597337)) (node (lf 3422740499) (lf 6863008549520194945170) (lf 5973385241) (lf 3227973)) (node (lf 119859250946186) (lf 103916399583387) (lf 8634112179769926238370) (lf 13087473688)) (node (lf 100616656707719) (lf 98531217785703672605851654) (lf 110016382146554406048989228) (lf 126455514972206))) (node (node (node (lf 13624254603) (lf 16242221170) (lf 13624254603) (lf 13624254603)) (lf 792729753094504590) (lf 63228026200147) (lf 68726725247036)) (node (lf 10182981059645284720658) (lf 12685090997) (lf 121510733373595) (lf 3277139)) (node (lf 6509830173) (lf 4094074909) (lf 57181517430822) (lf 548892)) (node (lf 11342766217) (lf 14564270217) (lf 62129722695729) (lf 133053121708086))) (node (node (lf 3154239499) (lf 91882494582086001678942224) (lf 6241820755) (lf 3326211)) (node (lf 450583) (lf 12282388631) (lf 68725987057749) (lf 3285391)) (node (lf 417827) (lf 4026925088) (lf 132506789404873) (lf 12482723875)) (node (lf 90068884478223274941366282) (lf 129206509461643) (lf 63779392602162) (lf 14630469699))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 1597541) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 129205167038635) (lf 8634058124478159274122) (lf 134706483716307)) (node (lf 81605370723237347941498886) (lf 132503030849681) (lf 7852433429) (lf 3244303)) (node (lf 1253401) (lf 3825655861) (lf 68725718491165) (lf 3219847)) (node (lf 1859747) (lf 680003) (lf 1080992019110461608) (lf 13825064995))) (node (node (node (lf 2617434119) (lf 126457662455886) (lf 2617434119) (lf 2617434119)) (lf 7315365933) (lf 5302214727) (lf 134706483601589)) (node (lf 97317584773257) (lf 63225878437907) (lf 5906153494) (lf 3326251)) (node (lf 6107127827) (lf 1531963) (lf 53332488683552) (lf 128652524994576)) (node (lf 56628540153895) (lf 1876173) (lf 129758144512170) (lf 16912449571))) (node (node (node (lf 110511187370119) (lf 128657893703776) (lf 110511187370119) (lf 110511187370119)) (lf 25841409253391) (lf 7583948817) (lf 7785480248)) (node (lf 10403094675) (lf 4094074931) (lf 123159866671304) (lf 3211591)) (node (lf 2214813711) (lf 103366643761306) (lf 860261) (lf 15369175064)) (node (lf 8486285992611741450374) (lf 1035937878814244998) (lf 132507057873069) (lf 102266795671606))) (node (node (node (lf 13624369291) (lf 133056342933606) (lf 13624369291) (lf 13624369291)) (lf 3288719405) (lf 63228026183699) (lf 139104597409980)) (node (lf 1677910035) (lf 1499191) (lf 120960977551514) (lf 3318163)) (node (lf 2214830105) (lf 95509714816837451367415836) (lf 15504007335) (lf 827420)) (node (lf 15637881001) (lf 50033081278475) (lf 16175169768) (lf 119859250413626)))) (node (node (node (node (lf 1597575) (lf 15704342595) (lf 1597575) (lf 1597575)) (lf 129205167022219) (lf 7315497035) (lf 1099011914909499570)) (node (lf 113809185431687) (lf 1080961229026328744) (lf 14832836821) (lf 3178789)) (node (lf 6789122479188201341064) (lf 3825655849) (lf 123709890977997) (lf 10939924496)) (node (lf 1417379) (lf 1728707) (lf 59930565173323) (lf 15033172003))) (node (node (node (lf 11208302727) (lf 138552290541646) (lf 11208302727) (lf 11208302727)) (lf 11611234445) (lf 43435675926542) (lf 1103514964915290292)) (node (lf 792721505079378060) (lf 102816619602099) (lf 729173) (lf 3309875)) (node (lf 50031738707979) (lf 32439015923739) (lf 15101264032) (lf 10200776728)) (node (lf 56628540137479) (lf 5302198343) (lf 68727060930667) (lf 11677491246))) (node (node (node (lf 1006739467) (lf 15435874405) (lf 1006739467) (lf 1006739467)) (lf 25841342136334) (lf 6510157841) (lf 68727329366109)) (node (lf 12013723795) (lf 7852204085) (lf 51133398212635) (lf 3342667)) (node (lf 2147696654) (lf 4094124077) (lf 1908965) (lf 133051108442136)) (node (lf 3825541159) (lf 7047028807) (lf 139104396091565) (lf 119858981978166))) (node (node (node (lf 918828891648401546) (lf 138554169589866) (lf 918828891648401546) (lf 918828891648401546)) (lf 7583703087) (lf 133604958691475) (lf 3162371)) (node (lf 1677910023) (lf 30790016974870) (lf 53332555817037) (lf 3211625)) (node (lf 123705863905425) (lf 138551150149804) (lf 1908841) (lf 16107044892)) (node (lf 32438747504683) (lf 99740291179273090748661770) (lf 16175136944) (lf 126456320278586)))) (node (node (node (node (lf 1335443) (lf 16241279043) (lf 1335443) (lf 1335443)) (lf 1417261) (lf 7315628109) (lf 7852679221)) (node (lf 783705509597364358) (lf 1466419) (lf 14832803989) (lf 3309861)) (node (lf 1269787) (lf 3825541145) (lf 139103322218709) (lf 9664225296)) (node (lf 1876137) (lf 11953940565911115726914) (lf 59380809351210) (lf 15435874339))) (node (node (node (lf 13355835527) (lf 126458467762266) (lf 13355835527) (lf 13355835527)) (lf 15906250925) (lf 13893157006) (lf 1990839)) (node (lf 1812111379) (lf 102816619585683) (lf 729161) (lf 3350935)) (node (lf 102264984453258) (lf 32438948806682) (lf 106993846205060452603936802) (lf 100065759117336)) (node (lf 100617059377319) (lf 5302181895) (lf 68726792478765) (lf 123156980039726))) (node (node (node (lf 2885902347) (lf 16107044965) (lf 2885902347) (lf 2885902347)) (lf 96218744414351) (lf 1728595) (lf 68727262249052)) (node (lf 14161436819) (lf 12685058227) (lf 50583642390554) (lf 3260753)) (node (lf 2214830105) (lf 68723570860085) (lf 57731273482279) (lf 11677319196)) (node (lf 7046897705) (lf 15638012103) (lf 9298240007367613317292) (lf 126456051843126))) (node (node (lf 1140973575) (lf 3288670225) (lf 1089990970752647314) (lf 3260675)) (node (lf 3691175955) (lf 12416639143) (lf 51133398294557) (lf 3244397)) (node (lf 1335331) (lf 3825606689) (lf 7584161865) (lf 11678277678)) (node (lf 58827026554891) (lf 129207314784459) (lf 64329148424243) (lf 138550948364346)))) (node (node (node (node (lf 1006706695) (lf 119860592590926) (lf 1006706695) (lf 1006706695)) (lf 7315234859) (lf 13758980237) (lf 7852433461)) (node (lf 26939175854093) (lf 63225475784723) (lf 5973270551) (lf 3326247)) (node (lf 6107144219) (lf 101717107974297) (lf 1843297) (lf 123154966773776)) (node (lf 1026919682631073954) (lf 1679561) (lf 130307900334251) (lf 16107044899))) (node (node (node (lf 7305658333200028598407) (lf 138553095848026) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1433647) (lf 6510207049) (lf 7852597305)) (node (lf 5570224147) (lf 8929043885775664726162) (lf 6510288969) (lf 3260741)) (node (lf 3394471143134332141588) (lf 102816351084699) (lf 8929260084949279064226) (lf 113259898847256)) (node (lf 100617059360903) (lf 127007486189767) (lf 110016824868412175078228012) (lf 128654538260526))) (node (node (node (lf 10403045515) (lf 16912449637) (lf 10403045515) (lf 10403045515)) (lf 96768768688270) (lf 63227623530515) (lf 139104664527069)) (node (lf 99516071190675) (lf 16443187381) (lf 120410684874907) (lf 3293523)) (node (lf 270361) (lf 8389107765) (lf 56631426072614) (lf 1597468)) (node (lf 15637749927) (lf 1663051) (lf 7584194609) (lf 138550679928886))) (node (node (lf 5301723147) (lf 97318524526737) (lf 6241853525) (lf 3350935)) (node (lf 3691175943) (lf 12282290327) (lf 53332555767837) (lf 3309941)) (node (lf 811043) (lf 3758489632) (lf 132506789404841) (lf 12483584058)) (node (lf 90068884532266470469812234) (lf 129207314768011) (lf 63228495937586) (lf 14631329882))))) (node (node (node (node (node (lf 1138823) (lf 1876163) (lf 1138823) (lf 1138823)) (lf 102816082649227) (lf 1679437) (lf 16309313747)) (node (lf 96216999387275) (lf 132503030833297) (lf 14564368595) (lf 3227925)) (node (lf 3246879176145877778452) (lf 3825655849) (lf 105180088500219139439820828) (lf 83572547584016)) (node (lf 434217) (lf 811075) (lf 1049465172316979368) (lf 13825761358))) (node (node (node (lf 4764917767) (lf 128656685744206) (lf 4764917767) (lf 4764917767)) (lf 7315234829) (lf 5302214671) (lf 139104664330421)) (node (lf 6493974569610265067656) (lf 92484965266054652776169490) (lf 5503500310) (lf 3211569)) (node (lf 3959644171) (lf 33539064487979) (lf 15101296856) (lf 131951059927056)) (node (lf 30239724199943) (lf 1876181) (lf 129758144315562) (lf 16912769148))) (node (node (node (lf 92919001391241) (lf 131956428636256) (lf 92919001391241) (lf 92919001391241)) (lf 26391433527334) (lf 7584096333) (lf 7785349176)) (node (lf 12013707411) (lf 3557187605) (lf 119311240331416) (lf 3342663)) (node (lf 2214780943) (lf 102816283967642) (lf 893029) (lf 126454038577176)) (node (lf 8486322021408760414342) (lf 1646665) (lf 139104127639757) (lf 12214362166))) (node (node (node (lf 13624500363) (lf 138553901154406) (lf 13624500363) (lf 13624500363)) (lf 3288719401) (lf 102158438020455122562727954) (lf 139104597278908)) (node (lf 1677910023) (lf 31339772796951) (lf 120410617757850) (lf 3162467)) (node (lf 2214830097) (lf 139100906021045) (lf 127008828350631) (lf 1875996)) (node (lf 15637749897) (lf 58829174300683) (lf 132506990739632) (lf 123157785346106)))) (node (node (node (node (lf 1204363) (lf 15705071722) (lf 1204363) (lf 1204363)) (lf 6862972516324592599178) (lf 761933) (lf 2007157)) (node (lf 113811198713999) (lf 1080961229026328720) (lf 16443449557) (lf 3195173)) (node (lf 7969822190145161576596) (lf 3825655833) (lf 139103322218715) (lf 95667175669776)) (node (lf 1482915) (lf 1859779) (lf 59930564976683) (lf 15033720928))) (node (node (node (lf 13355786375) (lf 123159932829786) (lf 13355786375) (lf 13355786375)) (lf 15906218155) (lf 13893189830) (lf 9298262528114529304756)) (node (lf 792721505079378056) (lf 100617462112403) (lf 6510288969) (lf 3326259)) (node (lf 85232590957988797898440714) (lf 32989308665898) (lf 123709823844512) (lf 10200834072)) (node (lf 88858040197222780681601030) (lf 56630151028807) (lf 62129722712141) (lf 13087653934))) (node (node (node (lf 1812062219) (lf 15436914790) (lf 1812062219) (lf 1812062219)) (lf 97318524510375) (lf 7584096273) (lf 68727329366077)) (node (lf 14161207443) (lf 4094074901) (lf 50033349713947) (lf 3178833)) (node (lf 2147663886) (lf 4094124061) (lf 1941733) (lf 138548666662936)) (node (lf 3825606697) (lf 729161) (lf 9298240007368016167116) (lf 123157516910646))) (node (node (node (lf 112161729912970) (lf 133057014022256) (lf 112161729912970) (lf 112161729912970)) (lf 62125695688721) (lf 133605361344659) (lf 3187075)) (node (lf 3691192343) (lf 30790016876566) (lf 68725987057755) (lf 3309929)) (node (lf 10805772432) (lf 4094107697) (lf 7584161895) (lf 16241279004)) (node (lf 58827026571307) (lf 99740291233316286277107722) (lf 1990771) (lf 128655343566906)))) (node (node (node (node (lf 1597587) (lf 16241942642) (lf 1597587) (lf 1597587)) (lf 3288703019) (lf 7315496973) (lf 68727329415253)) (node (lf 927820697673220230) (lf 32439284441139) (lf 9003002018649834406036) (lf 3326245)) (node (lf 1946378259) (lf 466985) (lf 139103322218701) (lf 13087408144)) (node (lf 1482925) (lf 1646787) (lf 59380809154602) (lf 15436374118))) (node (node (node (lf 11208417415) (lf 128657491050586) (lf 11208417415) (lf 11208417415)) (lf 12684992653) (lf 113813011087502) (lf 1892535)) (node (lf 3422724115) (lf 133603213631667) (lf 729113) (lf 3178821)) (node (lf 119857170497674) (lf 103916399648939) (lf 106994141370980030466244642) (lf 102264782405656)) (node (lf 96218610196615) (lf 56630151012359) (lf 68727060930637) (lf 11677769774))) (node (node (node (lf 5033385995) (lf 16108003440) (lf 5033385995) (lf 5033385995)) (lf 792729753094504590) (lf 6107603027) (lf 68727262249020)) (node (lf 7748434236364146507923) (lf 12148170901) (lf 50033282596890) (lf 3342673)) (node (lf 2214830097) (lf 68723570860077) (lf 57181517660230) (lf 12214255644)) (node (lf 11879653543) (lf 13490512009) (lf 1974385) (lf 128655075131446))) (node (node (lf 3154255887) (lf 7583703081) (lf 1744981) (lf 3285391)) (node (lf 3691175943) (lf 100617327796375) (lf 68725718605901) (lf 3309933)) (node (lf 319523) (lf 4026990640) (lf 7584161833) (lf 12214255651)) (node (lf 58827831861259) (lf 129207314800843) (lf 63779392733266) (lf 13825065027)))) (node (node (node (node (lf 1543626759) (lf 123159127523406) (lf 1543626759) (lf 1543626759)) (lf 4094042157) (lf 15906611405) (lf 112434676543674628493180980)) (node (lf 3288473615) (lf 32439284424723) (lf 5570617367) (lf 3162411)) (node (lf 50029725442059) (lf 101717107875993) (lf 6510321753) (lf 9664503824)) (node (lf 1368103) (lf 1745097) (lf 130307900137643) (lf 16107462768))) (node (node (node (lf 84122371432583) (lf 15033213024) (lf 84122371432583) (lf 84122371432583)) (lf 26941189349415) (lf 7583948873) (lf 7852466233)) (node (lf 3422773267) (lf 8929061900174174208146) (lf 6510288921) (lf 3293509)) (node (lf 3394471143134332141580) (lf 846779546229620890) (lf 8929278099347788546210) (lf 119856968712216)) (node (lf 127005875364007) (lf 113812943986823) (lf 110016824881924623227781164) (lf 131953073193006))) (node (node (node (lf 11476787339) (lf 16913309820) (lf 11476787339) (lf 11476787339)) (lf 96768768655502) (lf 7718264915) (lf 139104664395965)) (node (lf 117110136316053) (lf 12685058197) (lf 120960977617098) (lf 3342675)) (node (lf 6509830169) (lf 4094009373) (lf 15638257863) (lf 13825064988)) (node (lf 12416589993) (lf 50033081294923) (lf 7584161841) (lf 12482797626))) (node (node (lf 3154239495) (lf 132503030849709) (lf 7852466261) (lf 3178765)) (node (lf 100615582834835) (lf 828762948696850582) (lf 68725987057741) (lf 3342709)) (node (lf 1368227) (lf 1597507) (lf 128108608430249) (lf 1597475)) (node (lf 102816082665643) (lf 8043708269824413548682) (lf 16443662563) (lf 15033172035))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c3a43ac5470b79 0x155a43bc27904da 0x156243cc381070e 0x92243dc17702fa) (w 0x17c219487d80ee 0x22062b7884290ff 0x1d2a441c4bf0e8d 0x52a442c847097e)) (q (w 0x17c04a48878256 0x222e04784329113 0x1f9a441c8831085 0x15bc321488d8256) (w 0x218c2278722911f 0x1afc37286949123 0x22561ca88938312 0x168a44bc3f709bd))) (q (q (w 0x10ba44cc38b071e 0x174219489b8756 0x227e1fc84e5113b 0x1bd2450c3f30865) (w 0x16f62de86910e02 0x91a451c20904c1 0xcc21a48a58352 0x22a615b8340914f)) (q (w 0x1db2455c26d06f9 0x221a456c83909e2 0xd3c3b648af81f6 0x22ce1d584349163) (w 0x22d61bc834f0ec1 0x53245bc0711165 0x7cc12448b98256 0x58c0b0871c9177)))) (q (q (q (w 0x60c15c8018917b 0x1aa638186a8917f 0xaa60c482a90d1a 0x161a460c30b05d5) (w 0xdda461c3d50ac6 0xd5432b48c586a2 0x8bc33248c78c36 0xd441bc48c98456)) (q (w 0x1792466c1631197 0x1c0434348cf8b82 0x1c0435d46818d02 0x141c1ca86e30d0f) (w 0x23462e085a28a0f 0x432469c4c30a59 0x1e2c00c48d5863e 0x206c00c478b8ffa))) (q (q (w 0x200400c48d78f4e 0x1df400c478f8f1e 0x145c295477d8fc2 0x14b426184c10752) (w 0x145c28a83a891b3 0x144c1f884e491b7 0x237e287852a91bb 0x4e609d800f0271)) (q (w 0x4ee00980170269 0x23861c5838d09bd 0x238e2a185470b25 0x23962a785510cc5) (w 0x62473c0cb0205 0xea23bcc7c90ef2 0x12c43e748e98a26 0x23b618587ce91d7))))) (q (q (q (q (w 0x1f243e988d90fb9 0xaac33b86aa91df 0x1adc1ca46778d26 0x153c2a8866491e3) (w 0x217c3d3819c91e7 0x62433e86968f4f 0xe5416588928cfb 0x1a5e03183408597)) (q (w 0x169a449c20904b1 0x16f40c448f58412 0xb7c24a80e08b7b 0x10bc030809481c3) (w 0xe241e24495886a 0xe2c20c83a891ef 0x20d247cc52b085e 0x23f643288fb88be))) (q (q (w 0x23fe1a8834f0ee1 0x1da2480c36306f5 0x1fca481c7ed069e 0x1f0a482c76f069e) (w 0x156a483c75506c6 0x1ebc00c49098ade 0x1e1c00c490b8eea 0x14cc42247878ff2)) (q (w 0x1d8c08e882e921b 0x244103825c921f 0x7160bf81c49223 0x244e3f6811b0ed1) (w 0x17b248ac2ad0681 0x13e4417491787b2 0x10d248cc7631096 0x15b42f6491b8782)))) (q (q (q (w 0x247e2d585ea923b 0x17b2490c5ab0bcd 0x77c145492383ca 0xe241c5842e924b) (w 0x24a62a785d2924f 0xd0a495c0390869 0x19b2496c2d305b6 0x14346892f8e06)) (q (w 0x7bc0fa89318312 0x24ce309864683df 0x12249ac1f30499 0xf742c9493787b6) (w 0x24ee14a82fe9273 0x19b6337866d0009 0x10d2337c3f90865 0x18442fd493d8076))) (q (q (w 0x97c1148212927f 0x604130494184c2 0x1ea24a0c94102fe 0x184432c49438616) (w 0x251e0d4855c928b 0x25260c2854b0a79 0x252e03180650b51 0x16a24a6c3f7086d)) (q (w 0xdf24a7c05f00c2 0x113c41449518616 0x25562b7864892a7 0x198a4abc5c10b49) (w 0xd2433349598c1e 0x1704331495b8c1e 0x257e33085a292bb 0x14f631a86370a79)))))) (q (q (q (q (q (w 0x137c474c51111d1 0x65c31688c892c3 0x2596247862c92c7 0x25662fb85ab12b1) (w 0x138a4b1c9630421 0xb8433149678262 0x8d412e49698cd2 0x8c412e496b845e)) (q (w 0x75c12e496d8456 0x25c6150833092df 0x137a4b9c60f0cc9 0x11ca4bac51108d2) (w 0xef421a49778916 0x25ee140825e92f3 0x164a4bec57b0bc9 0x98c2f6497f8b56))) (q (q (w 0x260e24986689303 0x26161c5838d09cd 0x20b236cc7030db1 0x143c29349878c22) (w 0x262e1fb84e69313 0x7a24c6c56d0ad5 0x1c9a4c7c3d707aa 0x9b44c8c7bf04d6)) (q (w 0x21dc4c84993847a 0x26562d6865a9323 0x149a4cbc1eb068d 0x12242934999890e) (w 0x14341d4499b890e 0x267e28684de933b 0x10c24d0c48d0751 0xa4a4d1c0330076)))) (q (q (q (w 0x78c2c349a5832e 0x26724d3c5e50bd6 0x12dc323499d8a16 0xa440c8828e9353) (w 0xa464ac8592851f 0x1cc639d87310031 0xe54002892f0d6d 0xa5c14f89308e77)) (q (w 0x197c1708630853f 0x62e0c580188c63 0xe741d184c70a59 0x256615b8346925f) (w 0x137a4d5c48f0cc5 0x263c1e249ad890e 0x14ee2a5853a931f 0x26be28983f509c9))) (q (q (w 0x1ec44d8c3f7085d 0xeac29c87bb0766 0x26d628786669367 0x6224dbc0770e21) (w 0x89c44a46778cee 0xc4c18b8485082e 0x4f409f86590cb6 0x1064271422786f2)) (q (w 0x3ac0a5441789ce 0x159e2b38948890b 0x13424dcc6110c8d 0xf9439d49bb89de) (w 0x47411343df87be 0x1002113c15906c6 0x26f627184df00ca 0x174a4dfc36306f1))))) (q (q (q (q (w 0xcb42fe45d3883e 0x183c32149c18b32 0x16841a349c38ada 0x27162d685928b43) (w 0x13524e3c12b09a9 0x272e0a889c9884e 0x11441ca86870da5 0x118422b873a8d0f)) (q (w 0x130c26083a88da7 0x1924131891c939b 0x135248ec31906fa 0x27461f189cf823a) (w 0x17b42f282350ba5 0xb64170834093a7 0x275e08d814a93ab 0x9824ecc4ef09a9))) (q (q (w 0xcc24a496f92de 0x19444e4495886a 0x19ec35a86cc913b 0x168a1f6c00507da) (w 0xd241a249db8b8e 0x277e03c814e93bb 0x52a4f0c4410f7d 0x10f41ca49e381f6)) (q (w 0x13a429249e58d82 0x27a60eb81c493cf 0x14924f5c15b0ea9 0x13c43aa49ed8a06) (w 0x27c6277852493df 0xe5206fc0df0221 0x27ac29246c18d82 0x3ec25249eb89d2)))) (q (q (q (w 0x27d629387b493e7 0x1efc4fbc56f0aad 0x1ebc1e2842e93f3 0x27f64f987a893f7) (w 0x27fe1d984b10c6a 0x280624784930a4d 0x1d52501c16d0a59 0xecc4f94a0589f2)) (q (w 0x1ec41d989fc940f 0x282631a87bb13f6 0x1d5407d811d1395 0x12a44e5c52709d2) (w 0x1ed431a87a91412 0x1ecc4fd87b113fe 0x12c44f549fb8f76 0x27ec26f850b0f6a))) (q (q (w 0x16ac277865493f7 0x27d431087c30c1e 0x27fe249848f0f66 0x22fc3d5812b13b1) (w 0x281c3d849d98f5e 0x2764505c3fb1413 0x18d43d483dd0f76 0x28364a1864893b3)) (q (w 0x2832507c4410f61 0x1f0c2e087bf0ade 0x1ed431a87bb13b2 0x166c4ff860d0f66) (w 0xc3c17649d993f6 0xd643aa4a1181de 0x130424b84e90cb6 0x31c3d58a110e66))))))) (q (q (q (q (q (q (w 0x1dd45058019117e 0x183414a87a90f5e 0x149a24bc7bb0c6a 0x1ea450887330982) (w 0x276424b87c311b6 0x1ebc31a85ab0f72 0x166c4ff860d052a 0x4743aa449793f6)) (q (w 0xf7429384e909aa 0x125c25484b10f6a 0x196a24bc9fb0f66 0x183445f87ab06b2) (w 0x1ebc27484930eaa 0x12a425889f493b3 0x27664ec89f31417 0x188427180d10c19))) (q (q (w 0xecc4ec87c30a22 0xfdc1fe87b10032 0x166c31a87a9092e 0x16ac3d7877513f6) (w 0x123c29344978f76 0x10cc01a842e93b3 0x1ed43df8a0f13f7 0x285625889f29427)) (q (w 0x1ec44fa87bb0766 0x124c4ff84df07ee 0x27fe31a87a9091e 0x1ea43dd89fb1411) (w 0xeac4f94a098c6a 0x23450cc435142f 0x1efc3d4844f0e1e 0x28760b185249437)))) (q (q (q (w 0x27be4f78a1f8962 0x125a510c7b30f6a 0x272c3d84a099412 0x1ea450484a913f6) (w 0x28843d984970c6a 0x3ec4a182ec9397 0x183431a82950f52 0x166e4ff89cb0b36)) (q (w 0x18242d4833d041d 0xd641a087aa9397 0x18342ce865b0692 0x1d5450985c51396) (w 0x25d4274850b0f86 0x16ac3ba84e709be 0x166c24b89ff000e 0x16762548526892f))) (q (q (w 0x27f24baca150f51 0x25d43da850b0b3a 0x125c1fb87b10766 0x18cc3dd86350b36) (w 0x10bc4fd83c4892f 0x1ed42ce89f2878b 0xf143d883b30882 0x106c3dd86350f52)) (q (w 0xea42e187bf083e 0x18cc3dc87af092e 0x166e1d984a0892f 0x1efc2208a1b0f61) (w 0x272e20f852692eb 0x1cca4fec4450e1d 0x1c0c35b49ff82da 0x186429b83950dce))))) (q (q (q (q (w 0x1b9437e46b7887e 0xb341ca861f0d7e 0x112c3218649088e 0x1aec1ca46e78ade) (w 0x1ec4505859a8d77 0x1ebc20d841f078a 0x25d400c4a098f76 0x1dd411785a907f6)) (q (w 0x192c37347758f5e 0x11043d887750baa 0x1ee43db87ad0962 0x12244fa87bb0f7e) (w 0xea423b846d090e 0x17bc3d787b91412 0x18cc24b860708aa 0xf741e2446d8c6a))) (q (q (w 0x3ec25146e789a2 0x12c44bac7a90eeb 0xea4243848913ea 0x115431a846d0b86) (w 0x11b63d787b9092e 0x1ebc24bc3f30789 0x125c1d449f5941e 0x267e1fa899e9413)) (q (w 0x155a4fac9f50f7d 0x1afc1ca4a0b8bb2 0xc640b283788d7f 0x284e0ad8524941f) (w 0x139a50ac56d0bc9 0x3ec1764a1b8266 0x289644787be9447 0x1eea4fcc9f90f75)))) (q (q (q (w 0x269c3df4a25944a 0x28a62778a1c944f 0x16942d1806707fd 0x1ec41fb83c49457) (w 0x28be28a8662945b 0x28a43e189eb0cc5 0x28a629889f893d7 0xe8c3d784c91456)) (q (w 0x28c63dd87b10766 0x1ecc285859d140d 0x11b431a87a91462 0x1ee44d387bb0f62) (w 0x4a40024a0788da 0xf7437284d50cf2 0x6b42d186e9140a 0x156c298853708c2))) (q (q (w 0x1dcc3d689f9094e 0x1efc2b7858b0f6e 0x1b9a518c0fb0f76 0x28343d78499140a) (w 0x1efc2b787a91462 0x123429646e78f76 0x17bc3734a058a56 0x11b451787c30c6a)) (q (w 0x142c44b46e7940e 0x1ecc4d386e6941b 0x11b43dc8a07141a 0x1ed425889ea8dcf) (w 0x179a4f5c46d0dce 0x27845164a078ada 0x1ecc37387b50f5e 0x11b43dc89a713d6)))))) (q (q (q (q (q (w 0x106451485a28dcf 0x1eec3d883b30b3a 0x289435b89f893d7 0xecc3db87730f5a) (w 0x198a35bc7bf0f76 0x27ac35b4a0d91b6 0x269c3d884070b16 0x17bc5048a0d0f86)) (q (w 0x1ebc37383a908da 0x269c4fa4a298f72 0x1b9c1d48a290f6a 0x1b9e23687af0f72) (w 0xea450489eb111d 0x1ebc3dc87bf1402 0x11b4373860f0f76 0x27ae23687b9134e))) (q (q (w 0x12c4513860f111d 0x1ee437389eb0f6a 0x83a373c7bb08da 0x1b9a4f5c3370456) (w 0x47426946e78c66 0x2806483865893eb 0x2522513c0790299 0xe242b34949871e)) (q (w 0x14ee0c2853a8acf 0x70a15fc183057d 0x154431441c382fe 0x18b62a8862c8c53) (w 0x14fa317c5510c5d 0xe241e1453f830a 0xaf60c182bc8787 0x84a107c181041d)))) (q (q (q (w 0x60410842138302 0xffe1c583fe8423 0x11ca238c38d08e1 0xe3423a4473871a) (w 0x71e0bf81c688eb 0x18aa461c54d1185 0x60c15d462b8aa2 0x100e1c584028577)) (q (w 0x10022e8c54f0ba1 0xe2c20244018716 0x16162a68584880b 0x16222c1c54d0b05) (w 0x153c2ea45898a9a 0x173e2a785ce8bab 0x25da2c3c54d0b0d 0x15444b24977871a))) (q (q (w 0x14f60c2853c92cb 0x27aa318c4930c61 0x5e40fd49eb8306 0x15e62a2857883f7) (w 0xfba30fc5490c3d 0xe0c1f543ef8706 0x7f60bc81fc87d7 0xa9a155c17b0555)) (q (w 0x5dc0d742a782f6 0x16fe2a385be835f 0x119a2ddc5470b75 0x5e40fc4467870a) (w 0x6ce0bb81b283f3 0xeea0d8c1770361 0x5f429a43bb8702 0x14de0be85368a6b))))) (q (q (q (q (w 0x263a154c17b0551 0xe0c1f6498f8712 0x7be0bc81ee87db 0x1b4a1efc38307bd) (w 0x6044b146d3870a 0x19e633c800492c7 0x1233dc67b0009 0x19cc00246718ce2)) (q (w 0x1633a80048ce7 0x62233ac68d0311 0x1a440c4468d8d1e 0x1a4634981888d1f) (w 0xe520c4c6950311 0x1af41ca46938d72 0x1a5638186c2872b 0x1a62341c7030d05))) (q (q (w 0x1c0c34f46998e06 0x19c638286708d3f 0x1a4a346c7050d19 0x1c0433946938e0a) (w 0x1a3e380868e8ce7 0x1b5235cc7010d75 0x1bec00246bb8df6 0x1a4637d8690800b)) (q (w 0x1b2a1cac6fb0729 0x1b9436e46bd8dca 0x19e637286788d87 0x1a7235fc6e50d7d) (w 0x1ad4352469d8d6a 0x1abe35a86ae8d4b 0x6233dc6b50cf5 0x63c00c417f82fe)))) (q (q (q (w 0x6160c28018831f 0x620bac1750031 0x60c00c41818302 0x6360c680188307) (w 0x6235ac7810031 0x1e5c00c46cb8f26 0x1b763d180188dab 0x62372c79f0031)) (q (w 0x1e6c00c46fb8ea6 0x6638680188e03 0x672005c00b0339 0x540ce40118022) (w 0x6763c1819c802b 0x14da29ac3870a69 0x150c29a4537870e 0x14de2a185368a6b))) (q (q (w 0x14fa381c38f0a75 0x774461453f8a96 0x14f61c7853c8e0b 0x612318c5510c61) (w 0x1dfc0ba4185871e 0xdfe1bf86b482eb 0x67235ac8050d95 0x202c36a419d900e)) (q (w 0x1b5640b86dc8d97 0x1bea36ec8130dc9 0x203c38046e58eba 0x6638b80188df7) (w 0x1ee43d7899b0751 0x12b435f47018dce 0x524216470d896a 0x1ada3a9c4d7094e)))))))) (q (q (q (q (q (q (q (w 0x1ec420c89a70b3a 0x283450485a30f86 0xe8c20386010c0e 0x17bc3dc87af0e02) (w 0x18cc373846d0b16 0x6442c385ec88db 0x269c35bc929046a 0x1c061b786448dcf)) (q (w 0x60a3c0c5e10cae 0x14aa3c1c0110016 0xd3c1bc479389d2 0x1e6e1f184d08f2f) (w 0x22523cfc5170a4d 0x15cc44a47a3879e 0x18c10848078ae2 0xd0c11582109187))) (q (q (w 0x3c0698a29868e 0x28c633c86ac945b 0x26fa519c3f10789 0x28144a1c1531286) (w 0x18d428a87c30eaa 0x28d63d787b90752 0x183439982951421 0x276429384870982)) (q (w 0x18d43d4853b146a 0x11b43d787b90752 0x10fc02786d2946b 0x10b426a84d1035a) (w 0x15bc1f183b30ab6 0x269c1e287bf0f62 0x1ebc274841f0832 0x1eec3b987b70f72)))) (q (q (q (w 0x28d420386350f52 0x11b623687bd0f66 0x1d5451bc11d13c5 0x1ea4236852b02a6) (w 0x269a236c7b30c6a 0x3ec4ef4a398b96 0x131c0b6870f1477 0x14ac29387b102a6)) (q (w 0xe8c236850d1466 0x1ebc31a87a9146a 0x10bc030840288db 0x8d44944a35886a) (w 0x174251ec5e50bda 0x28bc51fc6670472 0x3e4079867a945f 0xd8433e4a41829e))) (q (q (w 0x29161ee84329487 0x21dc523c90706f5 0xed41d6873a9493 0x293627c89d09497) (w 0x842236c63308d9 0x73c1544a4f80be 0x294e131837c94a3 0x4400a800b1215)) (q (w 0x295e1d686d294ab 0x121252cc0710299 0x26543df4a5b823a 0x11542714a5d8f7a) (w 0x29862518a5f822a 0x27d2531c45f09a5 0x299627489f588be 0xea428587b30eaa))))) (q (q (q (q (w 0x11b43e087af0f72 0x1c47b843494cf 0x29ae2018a6980c2 0x1282536ca670a4d) (w 0x3e421583df096a 0x135c0a5814d01e6 0x13e41b1865894df 0x8bc2ea4a718c22)) (q (w 0x29d62d185a914e7 0xea253bc03302fd 0x29e63d787b9140a 0x199c53dc34906f1) (w 0x29fe1d683de94fb 0x26e253eca7d0f85 0x1afc37b4a818632 0x1bb42bc4a838b76))) (q (q (w 0x2a0453e4a858d1a 0x123c3998a7d8632 0x54c53684a90982 0x1ebc3dc83a914f2) (w 0x299e23687c114ce 0x1292536c611111d 0x27ec4854a79916e 0x44226ec4dd113a)) (q (w 0x18dc3d44a878092 0x14ac0a984849513 0x1d52545c4e3022a 0x16dc44a4a8d94e2) (w 0x3ac0a74a8f8b72 0x19ec36383ba9523 0x28fe51f86629527 0x139254ac11509c5)))) (q (q (q (w 0xfdc53a4a97822a 0x2a6608a89e294eb 0x2a6e08e84f909a5 0x19a254ec9d10f79) (w 0x13d42694a9f85c2 0x18b227ac11d14de 0x1e7c3e14a6f85c2 0x11b454687c08f3f)) (q (w 0x1e7e3d98a670f3e 0x2a8608a82950685 0x2a8e2f2856d0c85 0x19a2552c6110b86) (w 0x168a537c66314de 0x1ee452a4aa78832 0x190c0ea857894ab 0x19a2555c6471553))) (q (q (w 0x1be2556c5eb0462 0x12344d54aaf8cfa 0x135a558ca6f1357 0x16b432a4ab38256) (w 0x196411285ba956b 0x1bd42dd4ab78caa 0x2ae61cf8a6e8b77 0x62255dc3d50bc9)) (q (w 0x7c2164abd86c2 0x168a55fc3b5094a 0xb3430f45398a72 0x1f02560c6430c92) (w 0x10b2561c7bb0c66 0x1b0433d83e700fa 0x1ef407c843d0872 0x1dcc3d687b70b82)))))) (q (q (q (q (q (w 0x1edc21e8394958b 0x1afc55e4ac78f5a 0x195c0ea85710592 0x119c30889b90c86) (w 0x1f0c27f8ac70db6 0x1eb43db85ab158a 0x129405e847b0ee6 0x2a8a55ec3b30942)) (q (w 0x2a8a562c6630c1e 0x119c56287c30c22 0x2af42078ac70db6 0x1284252847b017a) (w 0x12c427489ef0766 0x75430f86469547 0x1bf45608579030e 0x61e34986bf0dda))) (q (q (w 0xb041af83170311 0xa2452a837b06fa 0x2af63b987b704c6 0x85c19785f30b29) (w 0x1eac1bd831704f6 0x183c333834906ce 0x15f4321864914aa 0x142455e85ed0ada)) (q (w 0x1ae435f86a70dc6 0x13a43d687b70d26 0x17ce325870f0bae 0x17ec25182e71511) (w 0x184c23d89330f57 0x17043de8ac30be6 0x17ce2d587bb0b9a 0x128425280bd08cd)))) (q (q (q (w 0x184455489b894ab 0x13ec34986ed1586 0x110c29085f30f86 0x1eb43db843d0872) (w 0x2a8c2eb84b113de 0x27be20d84008be7 0x98c321865106f5 0x14842f285eb0ada)) (q (w 0x10f42eb87b7030e 0x2aaa0c3c40f0f5a 0x184421e86930dda 0x61c56287c309fe) (w 0x12c427487ad0f6e 0x61e2f98aa30bae 0x61c27d8ac50f85 0x61e25884e90be6))) (q (q (w 0x14222f9c2e7054d 0x2782371c6b90dc6 0x10740544187830e 0x105420585928ddb) (w 0x61e0c38a1c8f5b 0x278635f86f7156d 0x2ad20c3c4b1030d 0xda41084a1d8c22)) (q (w 0x17fc2d24a89868e 0x1d542818a128bff 0xd1416a82bc9547 0xf644674aa9868e) (w 0x2af61ec85e4956f 0x2b0e27280d308e5 0xe8c28683f5133e 0x130c5408732958b))))) (q (q (q (q (w 0x61c3da85270952 0x1e7c2548aa49503 0x2a960c387b514ce 0x27e2563c3e31565) (w 0xdea564c7bb0766 0x2b361318acb86a2 0x2a92567c6350f51 0x1ed453387c1158a)) (q (w 0x248432b4aa5830e 0x1d54480836f04c6 0x12a432186470ada 0x1844295852702a6) (w 0x1ecc22f879a95a3 0x1ef456884e90a1a 0x61c3da8a67154a 0x2a043e04aa58f82))) (q (q (w 0x28062748a009503 0x2a943e086111502 0x3e41ef4a818f86 0xecc07784a4954b) (w 0x18d43dd87a915a3 0x12a426187330c66 0x2b56236852715a7 0x14b2569cad308d9)) (q (w 0x1ed431a8ad31286 0x18fc32c4943830e 0x1f0c4a1875495a7 0x2b443dd49439502) (w 0x12a426186330e66 0x18d43d4846d0a5a 0x89e27c82269503 0x1ef42d689070cad)))) (q (q (q (w 0x1f0c3e08611158a 0x2a343d94ad194ce 0x61c3da8ad1151b 0x1f044a187bf0f86) (w 0x1eac22a8a8a95a3 0x130c51289b90e66 0x1eae30885270952 0x28063e186111402)) (q (w 0x11cc512c0d51459 0x2a3450087c0945b 0x250c0c387b515a2 0x2402545c7c30f82) (w 0x54c0b6875510ee 0x1d544838a0e90ef 0x1ed45408a8a941f 0x59c5244a81830e))) (q (q (w 0x27fa0b3c70f0eaa 0x1ed45408167141e 0x59e4a187bf030e 0x2a3c18b827706ed) (w 0x196c32c861b0c32 0x168c10285d49287 0x15b449049ff8b52 0xe742bd8a3c9243)) (q (w 0x2a0655b852c9493 0x1d54545c9f50f65 0x59c29584e90a1e 0x2a363e081870f6a) (w 0x106c561cac309bd 0xe8c0b38a6f15a3 0x1c3c08e8a2695af 0x54c263816d0eaa))))))) (q (q (q (q (q (q (w 0x61c3da8a670746 0x2b662e58a6e8e1f 0x2b5c3d9870f0f3d 0x2a340c387b514ce) (w 0x1e7e20084e48e1f 0x26f4239800f01a6 0xc64307864695af 0x12a4261873314fa)) (q (w 0x61c3da81530a4e 0x1c3e3878a8d0f82 0x233c515857b1291 0x13a44e84a2b8b82) (w 0x1c3c28787b30eaa 0x29f60b381870f6a 0x116c23280e707bd 0x47426984d50296))) (q (q (w 0x1dcc3db816d0e66 0x28ac3df89fd02a6 0x1d543d98a7d0f7a 0x236c28b850f078e) (w 0x1ebc546870f09d2 0x1ed40b384230f72 0x2a72387c7c1030e 0x1ecc3aa84e91502)) (q (w 0x1c3c236852b0a1e 0x27f60b381870f6a 0x29f60c3852d0f69 0xc3c076869d035d) (w 0x156c25286eb0636 0x15bc1d985370c92 0x162c31987bb1592 0x3b63df870f0bde)))) (q (q (q (w 0x135421d811f0da5 0x1ef41f1879b157e 0x12a4261873301da 0xf1c3b987b714fa) (w 0x143c3d9875509d2 0x1ed4387846d0a56 0x27f43df8167030e 0x191c4ad837881db)) (q (w 0x1c3a18dc319023f 0x1a760c387b515aa 0x11840a58aa509a9 0x1edc27a811d08ae) (w 0x13a40a983c70ee6 0x1a7428787b30eaa 0x1ed4387846d01da 0x29ca076c167030e))) (q (q (w 0x59e2d185a9083e 0x61e34786a103f5 0xa4227ac2a50bf5 0x138c272845507ba) (w 0x118c07984a68523 0x1a862e185a28d3b 0x19a2387c3f513b5 0xaf23b9c5c906d2)) (q (w 0x1ede1a0834501a2 0x256e33a869f03f1 0x44a170c2e10c5d 0xe8c5334047808e) (w 0x13a42934113873e 0x26604c80aa93b7 0x199a4fec45f0b35 0x17343324a738472))))) (q (q (q (q (w 0x2a061f9842e94fb 0x29d40b383a31585 0x2a760a184d2951b 0x2a9621783d30789) (w 0x2b0a564c487112d 0x8bc1074ad587e2 0x9ec34686a695b7 0x2b7e1fc842e95bb)) (q (w 0xdf2570c3a315a9 0x4645204ae38bbe 0xfdc5464a41829a 0x2b9608a8a58951b) (w 0x128c25080270775 0xea42e38a6e95cf 0x195420889e095d3 0x21fe43f85a893c3))) (q (q (w 0x26ac2624aeb87f6 0x2b22576c5c1156e 0xef42174ac9891a 0x1a861f986a095df) (w 0x139426ec0d309b9 0x19f2578c3f7112e 0x1562579c27304ee 0xbb257ac573034a)) (q (w 0x3ec0a745f58bea 0x287e50f87b495ef 0x10d257cc2c30551 0x10644d04afb80e2) (w 0x11bc09884e695fb 0x2c0620d85e495ff 0xea224bc39d092d 0x26ae2e08ab71356)))) (q (q (q (w 0x2c0e1ce83a30989 0x1ada262c3d90989 0xb5415d46b78836 0x2c065808a3c8577) (w 0xd1a35bc6b7134d 0x17042f54b058572 0x2c2619c84e2960f 0x188423486670c1a)) (q (w 0x2c3635582a69617 0x2bc2587c2950bf9 0x2a8c3da4af189d2 0x1f0c3da8a1f0a3e) (w 0x1ec45788a1e9547 0x7dc2cc4af181da 0x2c4e1a4837a9623 0x288256cc3a315b1))) (q (q (w 0x278c3d44b1595e2 0x138c08a8637162f 0x288450f84e908aa 0x70e0eb81c29633) (w 0x12c458c863712e9 0x17943df49758f6a 0xeac2ab856d0bb2 0x2b942c984350b56)) (q (w 0x225c1ee87bd0a66 0x287c27484df09c6 0x1eec51080ed0f62 0xa42572c7c112ea) (w 0x2c543de853309ba 0x2a8c50f84e915ca 0x1eec07687b11442 0x2b02572c7c112ea)))))) (q (q (q (q (q (w 0xea258ac6bf0dfa 0xc4c33e4b199472 0x2c761d185d09637 0x137a571cae30c91) (w 0x2c7e1f888dd09ba 0x183406883390575 0x1c457b42bb89c6 0x242c1df84351643)) (q (w 0x13741d484e507f2 0x1ea415d846908de 0x2c7c3dc87af0c6a 0x13a433380ed0f62) (w 0x2bc43d7853b143e 0x25d45108aa315ca 0x138c08a8b168577 0x287c27486350c02))) (q (q (w 0xaee57282bb1442 0xaea26ec3bf0869 0xaee3da8a1f0a42 0x135a485c45f0945) (w 0x10cc1ee897588be 0x288622f84a0943f 0x2a42551c0eb1215 0x241c4a24ae580e2)) (q (w 0x1d543e187b309f2 0x14345008a66920f 0x2bc648382bb1403 0x44c1ce8877098d) (w 0x299a43bc7bf0576 0x2bc429588770f56 0x1eae3e189070576 0xf641e989b11479)))) (q (q (q (w 0x11cc270487794ce 0x5b404a800f113a 0x14ac4fd8433098e 0x21dc1ce850d07e2) (w 0x1ec415d81130f56 0x1eae48385ef01da 0x241c3d58a010a4d 0x98c52348778576)) (q (w 0x28c4444a018bda 0xf544a485ed0b52 0x27ec2178433077a 0x190a444c5ef07ee) (w 0x14cc2ab85f70932 0x29244e987bb0ada 0x21dc30888890f7a 0x14b4293850d14ce))) (q (q (w 0x1ec415d89070f56 0x1eae3e187b901da 0x54c3998ae50869 0x149c29584c307a6) (w 0x3b43d881130a36 0x1eac3e0846d073a 0x283c39947bd8576 0x1eac3e0846d0986)) (q (w 0x26cc4fc48778576 0xe743198a750a62 0x1eac3e087bd08da 0x222615d80ed0f62) (w 0x1f0c444836314b9 0x21dc29384e90eaa 0xf5450047c38576 0x1ea2444c153085e))))) (q (q (q (q (w 0x10d431a807115ee 0x22241fb89d307aa 0x1f043de846d0f86 0x149c29681530f56) (w 0x3b43d887b910ee 0x236c57447ab8576 0x1ccc2548aa28f7b 0x44c3de82bb0986)) (q (w 0xaec3d587af0f72 0x287c3d841138f82 0x4740a6807101da 0x236c29581530eaa) (w 0xaec3d587af0f72 0x1f0e1e98a348f7b 0x1ec408987bd073a 0x44e3e087b301da))) (q (q (w 0xe741e98ab71469 0xa9c35786c08f7b 0x1f042748a8a90ef 0xaec08985270eaa) (w 0x1ccc1878ace8227 0x15bc324846d0986 0x12a43df86330f76 0x1ea2187c2bb0226)) (q (w 0x54c3d98635146e 0xc3c3d4c7550a5a 0x1f0a187c2bb0226 0x1ee43d4839d1356) (w 0x44c187846d0f5e 0x1eac15d80ed0f62 0x1ccc0a98a908227 0xf4c21a8071139a)))) (q (q (q (w 0x14ac2938b1f14ce 0x1ee43d581130a1e 0xaec07687b10f5e 0x44e11a866481db) (w 0xaee30d8619151d 0x134a187c4470d81 0x23b4322446d8242 0x1ea622187ca8e67)) (q (w 0x1eae3ab85030fb9 0xd123d7c4f10ead 0x11043e547b1840e 0x104c24082ca8f73) (w 0x4fc09e81cf0442 0x1f2c22287108597 0x1f6422087ce8827 0xc5c16481888903))) (q (q (w 0x1ea438847bb844a 0x1efe10483468f53 0x9723e1c3630fb9 0x15dc547488983d6) (w 0xc641bc49078aea 0x48c093867a9367 0xc4c1ae837893f3 0xde416686589403)) (q (w 0x99c33a4a0f86ba 0x4a433c4a1f84ca 0x13c45094a47824a 0xd2c188837894bb) (w 0x99413381888623 0xd1416a834694cf 0x5400887789517 0x94c0e14a918fa6))))))))) (q (q (q (q (q (q (q (q (w 0x2c54841c38066 0x2a462b0825884a7 0xd12551c08b04bd 0x7742c34acf8412) (w 0x25bc0e3826095cb 0x2bc616a866695d3 0x9821f6c05307d9 0x17bc2b34b178076)) (q (w 0x139406984de963f 0x14ec30686389647 0x169420d83fe8a77 0x1f4c1294b258b52) (w 0x2c9e15c834284a7 0x71a594c08f04bd 0x6e412c4b2b83ba 0xd140688340965b))) (q (q (w 0x2cc608e814c965f 0xaf2599c3bd0751 0x1a3c3644b3585b2 0x2ce613f85ea966f) (w 0xdb259dc9c51095 0x3340c14b3d85aa 0x2d062da8656967f 0x24c25a1c4450e39)) (q (w 0x81c5544b458432 0x2d260de8940968f 0x2d2e0c0817f04c1 0x2b6e2d48adb0b45) (w 0x19125a6c3f70b51 0x68c4984b4f9102 0xa842fd4b518356 0x2d5615082ea96a7)))) (q (q (q (w 0x2d5e1c385431261 0x215a5acc3dd0b31 0x197c1704b5b8bca 0x197e1e4855a85c3) (w 0x19125aec2390ba9 0x245c1d44b5f8c22 0x2a26544834296c3 0x286c239848909c9)) (q (w 0x2d96244847296c7 0x10d25b3c1a91085 0x91a5b4ca3d07aa 0xd541974b6b833e) (w 0x184441e4297852e 0x2db61de88da86ab 0x23da5b7c3d511ed 0x14cc2fc4b7187a6))) (q (q (w 0x169420d85a896e7 0x20c03b871896eb 0x2de6041814e96ef 0x1f3a5bdc1a90495) (w 0x27b43b64b6796ce 0x1f2a5bfc87116fb 0x110443144818902 0x1f8c08d875e9703)) (q (w 0x1fc408d876c9707 0x2e1e08d8762970b 0x10b22e2c5c50b49 0x20a44318b898766) (w 0x16945ae83449717 0xd441974b5d96ea 0x7e433c86a2971b 0x4400586d4971f))))) (q (q (q (q (w 0x2c3be4b9190b6 0x9625c9c7eb0022 0x44005818102fe 0x17453b4b95833a) (w 0x1c4a53bc25d04b2 0x545c94b978886 0x2e665978a769727 0xd125cac0151729)) (q (w 0x124c3164b999732 0x2e763348b9b8cca 0xd025cfc0d509cd 0x14f417985a50472) (w 0xb6c1a04ba1840a 0x77c0ec82589747 0x17245cd877283b3 0xda43db477386d2))) (q (q (w 0x260e4c1862c9737 0x1f8a539ca730cc5 0x2e9638987e70886 0x2e9e13082011281) (w 0x16925d4c5cd1671 0xd122e4c2010b92 0x2e8a5d5c1ff12da 0x260c31542d385a6)) (q (w 0x254e22189528c57 0x260e3b6844f0e11 0x2e8e27784f10ee1 0x2eb640e84411071) (w 0x2ebe3f384f10eb1 0x1c9a5d8c5c10bcd 0x9f43c14bb38882 0x10025dac8530e4a)))) (q (q (q (w 0x1c925dbc4e7082e 0x110c38d4bb98886 0x140c41e4bbb903a 0x20aa5d1cba30ec2) (w 0x201c4334bbd930e 0x151430886150f4a 0x2f06308886a977f 0x2f0e39586110e51)) (q (w 0x1f2a5e2c6111075 0x14cc3ea4bc78766 0x2f2e20f85d09793 0x2c925e6c3670681) (w 0x8242d44b258412 0x14ee319853a979f 0x2d0e40f8b43108d 0x2d0c4a98bb30e31))) (q (q (w 0xe741cf851a92a7 0x24665d189189687 0x199a5d9cb430a55 0xb745e5c6651796) (w 0x2f4e2f387d897a3 0x97a551c1b71545 0x17125eac031006e 0x103c3d14bd78402)) (q (w 0x195410f81cf0592 0x14b23d1c5e10cae 0xd4432b4bd982a6 0x2f762b785e097b7) (w 0x2ec2f94bdf84da 0x2a7c4ae45f38586 0x19409a4a9f8b82 0x2f8e14185ec97c3)))))) (q (q (q (q (q (w 0x16225f2c3e309a9 0x7cc2ca43d987b2 0x2fa6299855c97cf 0x1cd25f5c4b70e6d) (w 0x12dc3984bed896e 0x2fc611c85ea97df 0x2fce25884b70e81 0x9625fac3e310d9)) (q (w 0x14b25fbc25f00be 0x77412f4bf9939a 0xe745b44bfb83c6 0x2ff6201843296d3) (w 0x16c0374bff873a 0x300e04187ca9803 0x3016360807b0cf5 0x14f229fc38f0a7d))) (q (q (w 0x124c170453d8a96 0x174e2a785d285c3 0x1e0a57ec38b15f9 0x55452d4783802a) (w 0x2d5e0be8b5694b7 0x1dca5d0c1991741 0x23844de4773832e 0x2e3e0bc8b8e937b)) (q (w 0x2a3a519c39d1465 0xe5c5154a8f8a8e 0x241e2a289069457 0xaea288c5111615) (w 0x5dc5a842bb8a8e 0x201e2a288069617 0x2efa5a8c80f1769 0x238456b4bb58c26)))) (q (q (q (w 0x169403383fe95af 0x6743c14bbf8b46 0x2d1e0078b468f07 0x26ca515c39d1455) (w 0xd3c1bd416b82d6 0x301e11785d09367 0x302633986850109 0x302e03284db0805)) (q (w 0x4d25c9c7eb1725 0x222a606c0070012 0x13a42714c0f87ee 0x304e29985589823) (w 0x2caa60ac3f70865 0x1caa2b1c03b0ac6 0x30664168c178886 0x306e38484430ebd))) (q (q (w 0x9645fb822f0425 0x307e1ce8928983b 0x179a610c3b30ab5 0x219a611c54d0a9e) (w 0x712612c82d0766 0x17aa613c1930c6e 0x307c2c34c29983a 0x30ae5ff88f6983f)) (q (w 0x14aa616c0670865 0x15bc4334c2f95fa 0x30ce04784349863 0x16942d18067041d) (w 0x30d634d81ae841f 0x30de1dc83b10da5 0x175261cc0931255 0x219261dc5a516ea))))) (q (q (q (q (w 0x545a54c3d8ade 0x31061f18598987f 0x17aa621c3f713f5 0x32c09b4c458b9a) (w 0x31261008258988f 0x25a210c42100dd 0x32c1a14c4b80ba 0x230e4618342989b)) (q (w 0x2406581c505fd 0x314648b8526989f 0x17b2629c45f0bed 0x18ac53e4c558b02) (w 0x143c3344a7d8b9a 0xbce179834098af 0x217a62cc4f914c5 0x2e4242fc85b0c22))) (q (q (w 0x4400a88d70c22 0x169242fc85f0016 0x540c24c5b8412 0x31762a5800b0022) (w 0x5fa62fc2ad0f05 0x18444374c61802a 0x1a443584c6390e2 0xd1403281368d63)) (q (w 0x14cc4fb4c65965e 0x2a941c4842e98cf 0x31a61288432954b 0xd0a635c56f0c89) (w 0x1f5a5cfc131173e 0x31b62d585ad11ea 0x27fa637c2091731 0x27fe1c7838b0732)))) (q (q (q (w 0x31c608c81170cf5 0x97250dc3fd1435 0x22c1304c73850a 0x31de034814098eb) (w 0x1b025e8c19717a1 0x12dc4854c798876 0x31f6263852698f7 0x2f2c5ce8b1d0c59)) (q (w 0x31fe26d8c64963b 0x1782640c2b50681 0xc417f4c838b56 0x2c7411a8b9c990b) (w 0x30ec11a85a4990f 0x322e3468c349913 0x307e2f58c1f0bd9 0x3042646c3dd09cd))) (q (q (w 0x17c6164c1188aa 0x323e2be85ec80bf 0xf12648c13114ed 0x324e1fb89b10712) (w 0x190a64ac4b10a49 0x325e5478907096a 0x317264cc2a105d9 0xd0a64dc2d303b2)) (q (w 0x543984c9d86ce 0x1d1400587450022 0x4400586fa8e63 0x2cba3a2c853002a) (w 0x2c0c04c9f83fe 0x2c3c34ca1802a 0x328e41180150022 0x22e4652c11b0ec1))))))) (q (q (q (q (q (q (w 0x153c2f24ca7829a 0x14cc41a4ca98a9a 0x207c1f1882e9957 0x32960958ca4995b) (w 0x32be3e281f30fad 0x1b943c784f10f15 0x54005878e9963 0x4743ac4cb38022)) (q (w 0x32de0758736996b 0x32e607d80eb0e69 0x1b2a659c8411965 0x213c00880150016) (w 0x2e4600a8b909977 0x18d465ec0fb0f89 0x3306207873a997f 0xecc661c0830859))) (q (q (w 0x331e07d82ee998b 0xdea641c2631905 0xb340c44cc984da 0x207a166c549039a) (w 0x123c3144ccb8106 0x333603b814e8c53 0x1d1a5a9c45f16a5 0x123c2634ccf82ba)) (q (w 0x334e0db825e99a3 0x195a66ac0770299 0x13ec35f4cd78446 0x290e1ae8a4299b3) (w 0x7f266dcaf30dfd 0x177432b4cdd80a2 0x13fc27d86c099bf 0x338e1fe85a899c3)))) (q (q (q (w 0x33761238cdd0495 0x338266cc4ff19b1 0x840d94ce58896 0x6c2673c2470492) (w 0xc1433e4ce9804a 0x18f432b4ceb861a 0x193c2f04ced8bc2 0x1a646734cef8c8a)) (q (w 0x11542fb4ce78cea 0x33ce237896699e3 0x291267ac08d1235 0x7ac5ac4cf780e2) (w 0x19d434c81b096b3 0xc3e579830e8363 0x1b0267cc3f71645 0x7ac5b54cfb99d6))) (q (q (w 0x33f60de825e96d7 0x19f46708ad30a49 0x33fe5008379087a 0x1392680c9f90299) (w 0x19b25acc34716b2 0x1a3c2dd4d03824e 0x1a3e0b183788b77 0x169a490c9210cad)) (q (w 0x341e2e18d0587e6 0xfd62e183f50b4d 0x22222d3c4e90a5d 0x1c412f488980e2) (w 0x342e0cf82589a13 0x2b561d1850d15a9 0x17b2686c19f04ad 0x3dc3364d0f8af6))))) (q (q (q (q (w 0x96e0f5825a9a23 0x2ec2689c26306f5 0x19842f54bb18afa 0x2cae0198b2a9a2b) (w 0x19d268bcc550751 0x21fc56d4d198d32 0x107c1d4487f87ee 0xbaa68dc5eb122e)) (q (w 0xbc268ec30d0342 0x340a68fc24d0292 0x348633a8d038246 0x1962688c0f11a21) (w 0x7cc1974d2389de 0x14d430a85f89a4b 0x19e2693c6e90312 0x135a694c07f00f6))) (q (q (w 0x54c2944d2b80a6 0x123468d4d2d8952 0x34c666c8a669a5f 0x2be2699c2850bd5) (w 0x2be6199832f017e 0x96269ac5330bf9 0x6d469bcbf70426 0x34ee0f188ce9a73)) (q (w 0x187a69ec4e90ccd 0x187e322864908fe 0x10c2557caaf0b7d 0x98c5834d3f87ba) (w 0x103437c85be9a83 0x350e5f385990cfa 0x14b26a2c5330b31 0x5b42958a051a36)))) (q (q (q (w 0x351e04188b89a37 0x2f726a4cd2914cd 0x236a380c56f0e02 0x25942934a2b9456) (w 0x165a6a6c9b51a97 0x5b42954cf799ee 0x1dbc30887709a9f 0x354e18587569aa3)) (q (w 0xaaa6aac45f127d 0x2c4c1a14a319462 0xd1c115836c9aaf 0x1a2c0974d598686) (w 0x24c12f412f8ce6 0x356e12f80ec8d17 0x98c038819f0486 0x5ec05f8a309abb))) (q (q (w 0x357e13a837c9463 0x25ba358c6b106c9 0x11044344d618122 0xecc4a34d63904e) (w 0x35961818674928f 0x359e03e8081025d 0x8241a28b3d068d 0x31d61048c74967b)) (q (w 0x9826b4c2ad06d9 0x24c4b74d6b8126 0x306c2818c189adb 0x1ca26b8cc951adf) (w 0x52a6b9c82b0886 0x9f412e4d75823a 0xc6439a4d7783fe 0x1e240974d798616)))))) (q (q (q (q (q (w 0x35f610285c49af7 0x97a6bfc0eb16f1 0x32826c0c281036a 0x1b8a650c19d0022) (w 0x171c6824d8388f6 0x5400881369a0b 0xda41b38cb29b0b 0x102403f8c049b0f)) (q (w 0x1354598846508f2 0x13c429283cf09a6 0xa243c14465823a 0x1e642324c05850e) (w 0x21ac3b58851101a 0x362e1af867c9b13 0x14940a584cb0945 0x230e46183409b1b))) (q (q (w 0x1c425c8c85b1721 0x167c4f74d8f8616 0xd8c43849ef80ce 0x17409b4d918eda) (w 0x1db408e88389b27 0x365e33686f29b2b 0xd1a6ccc6bf14cd 0x1b026cdcca11b0a)) (q (w 0x4da280c50109fa 0x14026cec345165e 0xc4c6cc4d9f887a 0x368618b8a429b33) (w 0x14926d1c3631289 0x29526cfca411b3e 0x2c1c4134da58792 0x2c1c3b54da79052)))) (q (q (q (w 0x15143214da98eda 0xd340c44dab8a92 0x36b635f8313062e 0x2c6e2808b1b06f1) (w 0x1cea6d7c0fb0f99 0x58c1be4db1824a 0x36d622588f09b67 0x36de276840909a9)) (q (w 0x36e60038009026d 0x36ee1bc88ab1b21 0x36f60088c5f1939 0x33826cdc7831b35) (w 0xb643c14dbf9486 0x370e4f887dc9b83 0x52a6e2c12b0f89 0xc7c0234dc781e6))) (q (q (w 0x37261a78708808f 0x25426e5c43d19c1 0xa246474dcd84da 0x37461448c549b9f) (w 0x9226e9c2c114cd 0x11043f841ed83da 0x30860d48c209bab 0x375e18584b10c91)) (q (w 0x15724ddc45f1375 0x14433c4dd98766 0x209c2d688289bb7 0x377e18587ca9bbb) (w 0x1b926f0c30b04a5 0x378e008800b002a 0x26ca6eacdd50fc5 0x5436e4de582d2))))) (q (q (q (q (w 0x22526f3c0110016 0x37a641887890ff6 0x1e7442a88111129 0x21b427788369bd7) (w 0x37be1188c449bdb 0x1cea6f8c4410f0d 0x10f40d58df388b2 0x2fa425083e707c2)) (q (w 0xecc2588cc50d3a 0x19ec6db86c09beb 0x37de03d807f0292 0x19a26fcc5711581) (w 0x2a744854dfb85aa 0xfa426b4a9d88be 0x8a465043e98252 0x21826ffc1e31bfb))) (q (q (w 0x2d52700c82713fa 0x46c0a64e03833e 0x2ee65dc88269c0b 0x1fc2703c4b10c8d) (w 0x306a704c7ed18d6 0x1fd260dcc1913da 0x56c4eb4e0b9172 0xe2c1fe818a9c1b)) (q (w 0x12cc0758d8c9c1f 0x44005878a8967 0x215c6f34d8d802a 0x38461d988629bcf) (w 0x1d3a6c6c8331b19 0x2e0c2424e13897e 0x140c4164e158e7a 0x37744164e178ebe)))) (q (q (q (w 0x2986530814a9bbb 0x209253cca79029d 0x120c58a4b819702 0x15bc447844b081e) (w 0x17041074b158a4a 0x382e705883c841f 0x386643889b910dd 0x385e29284411c2d)) (q (w 0x386e3fa81f310d9 0x317c42f888f109d 0x223a70ec2ad1bce 0x2f0e44887271786) (w 0x318270fc20d0b51 0x3186008819d0016 0x2f2a55ccab9134d 0xb6415f41138226))) (q (q (w 0x2ebe5d787e49c43 0x388e3ac811d0fc9 0x2dca712c03b0389 0x389e437886918c6) (w 0x209a5e0c5ad1781 0x221c3b04e298882 0x14cc1484e2b93ae 0x46c3b7876b0523)) (q (w 0x2dfa716c1151226 0x119441c4b7f9c2e 0x1e7442a886f0eda 0x140c50e4e179022) (w 0x38be0c085a8943b 0x302a6f1c7671bc5 0x8ec2104c0b8832 0xb360bb82cc8477)))))))) (q (q (q (q (q (q (q (w 0x28ca210c2db17a1 0xe6424b4a338732 0x2f460668c4c892f 0x29f2517c515145d) (w 0x5e44ad4a7d832e 0x31360688c4e92b7 0x16ea541c5471505 0x1fec6bd45bb8a8e)) (q (w 0x2abe2a38aae989f 0xd1214fc17b053d 0x18845174c7f98fe 0x28be6118d2e8c43) (w 0x1192697c15b1ae9 0x2ef4447446582b6 0x218a6bdc829104a 0x113c5e14e279c4e))) (q (q (w 0x12241d1879e9787 0x20523cfcbb708e6 0x26a2718c3811442 0x20e2719c74b18c6) (w 0x8bc6504e3597ba 0x14641ce89a69c6f 0x66c33486650926 0x38e60cf82fe8a33)) (q (w 0x211271dc2290421 0x143c6a64e3d8b5a 0x14b450284c69a9b 0xbfa5d9cbb31c7f) (w 0x30c2613c2d5184e 0x2512720c6491372 0x390e424884b1232 0x1dbc03b81571661)))) (q (q (q (w 0x1db2722c7291076 0x14345fc415582aa 0xecc41a4e479a9e 0x2612724c4a51216) (w 0x16b45ee413b8276 0x393611c8c3a9c97 0x1f9a727c2b50305 0x27fc5cc4e518962)) (q (w 0x145864e538412 0x19247208c3c961b 0x219c6128be8987b 0x140c6a84e4190da) (w 0x17b272ac65b0cae 0x13e46a84e5796de 0x195c5e2865b0cae 0x30f661e8e18978b))) (q (q (w 0x1fd43f389ed0eb1 0x3966258884a9aa3 0x307a0aac1550e95 0x1644ad4bf197e2) (w 0x256e2aa824680b3 0x22e23d1ca8f0f45 0x46c1984e5b80e2 0x1fd470287709cbb)) (q (w 0x38d671a88349cbf 0x37c636e8df10f1d 0x211a730c4b11965 0x18544034e638962) (w 0x1fb453687f29ccb 0x2fda733c7f50fe2 0x15bc5af4e69836a 0x220c70988850e9a))))) (q (q (q (q (w 0x30ea25fcc3d097e 0xc6445548838302 0x2d7e0ed81c4910b 0x91a5bfc89d16fd) (w 0x29b43a64e1384da 0xc643a5874f0e8e 0x18d428e8bf3097e 0x30ae6158434897f)) (q (w 0x29b446b4e6b811e 0x30b2536c6d50d96 0x35ec5bf83450112 0x33245e184410692) (w 0xbfc5b58c8096ff 0x30f466483010692 0x3fc15a80ed04da 0x3b425f8b7f14da))) (q (q (w 0x299c1bd4b6b82c6 0x14946708cd91486 0x190c2b8816316ff 0x318c70c83170626) (w 0x204442a887110c6 0x2dae0768b6b0f3a 0x38741bd8349067d 0x22746b08d7704c6)) (q (w 0x11040438d7b1222 0x44219fc2071786 0xf4c1eb8cbb01ba 0x10d41d588f71212) (w 0x23c0cf81b51aee 0x11041808d7b05fe 0x3fc15a8c3d1786 0x12fc5b5833f14da)))) (q (q (q (w 0x58c5be433f82c6 0x18d4258833f10e2 0x2b2c3088cde867f 0xf5e433886506a2) (w 0x624579834d06f5 0x223c24186bf0d82 0xf5c2b7887910f6 0xc4c223844b1b56)) (q (w 0x58c61e8525062e 0xdea1ebc33f1cce 0x195c403822302c6 0xc4c27f84fb0c86) (w 0x20443ce8c3d128a 0xd444378c6310c6 0xcfc73383d710e2 0x36f219fc6350962))) (q (q (w 0x2c8a1ebc34506d2 0x38408844bf92be 0xf5c1018dbc94db 0x2dae1fc882487af) (w 0x19ae5ef85ab0cd5 0xdec30784e90692 0x9b45bec88f0a4a 0x20d423288649787)) (q (w 0x1e54404884d0ed2 0x32061a48cc888cb 0x83410182ad1639 0xcfc31a83450686) (w 0x1b92101c0ed1902 0x2cfc1a34d2f9a5e 0x34bc3c589850302 0x9226bdc0e301fe)))))) (q (q (q (q (q (w 0x3cc241844b1bee 0x1e2c697888f0a4a 0xad435a817506fe 0x2c4c1a2834303d6) (w 0x355a697c0ed04da 0x9b469786cb056a 0xad40c04d2f81da 0x2c4c6abc3450686)) (q (w 0x9b41018d2f130a 0x13a4335420381da 0x3b444785250c1e 0x19ae31a84651902) (w 0x80c19f80ed0266 0x19ae33580ec9903 0x19ac0988b7d0d95 0x9b419f82031902))) (q (q (w 0x80e0b184b101da 0xfe44348df51051 0x20443ce8b6307fa 0x385c437800f10aa) (w 0x80c43180ed0c6a 0x12fc1fb80988cd7 0x26bc037837b1326 0x14f44f48b5f1c2e)) (q (w 0xc7c07f82ff0c6a 0xda4650816b0e96 0x2a241a38c9d0692 0x1b7400b82b51aae) (w 0x215c19f80ed0cd6 0x18d470b40998406 0x19ae0768133097f 0x19ac36e8131097d)))) (q (q (q (w 0x58c10180ed0132 0x80e4818cc88133 0x12fe3f688871069 0x19ae2588bc301d9) (w 0x80a4d7c8850e8d 0x3b404c833f0cd6 0x904199420382c6 0x1db40a6834f1bca)) (q (w 0x2643f880ed170a 0x22b464a40998406 0x17c62f884a08407 0x140204cc1630131) (w 0x1fdc3af844b15e6 0x11042928dab0f0a 0x24441bc83130962 0xd141a4837b04c6))) (q (q (w 0x1a0c478466b840e 0x113c042844b09d6 0x2f72341c4410a4a 0x2bcc33e837b044a) (w 0xc5c18984830d82 0x21e443d8955111e 0x12fa3fbcdab0ade 0x20d445c8683003e)) (q (w 0x112c3fb88090fda 0x12fe2928dab088e 0x12fa341ccdb0c3d 0x139225fc04b0962) (w 0x112c27487f716d6 0x12c42208525088e 0x12fe335823d097e 0x262335c20b19c5))))) (q (q (q (q (w 0x112c3fb44bf897e 0x1fde2588525088e 0x1fdc220889d1049 0x112c58d44bf897e) (w 0x2c6e1bd852504e6 0x32843b481c90962 0xd1c64e834906d2 0x1b2c00b82b51aae)) (q (w 0x1e54404884d109e 0x240c1994b5f8fee 0x340c33d814d00a2 0x11ec47886c101f2) (w 0x10d41d584a50942 0x112c4488825011e 0x1e542928441088e 0x2c43f6884d1012))) (q (q (w 0x2d7c3fb86cb0962 0x224625f8099067e 0x2d7e10482b5068d 0x2dae21983dd09ad) (w 0x2df606789e712cd 0x2df417f83010c91 0x1b2a5bec4b1056a 0x13c464a4bc38fee)) (q (w 0x4c43fb88350ed2 0x12fe44884bf1786 0x240c6f282771635 0x20243ca84b10ed2) (w 0x12fc3fb87ed109a 0x24dc08644bf82c6 0x98c5fb47f7821e 0xf5c1a481b506f6)))) (q (q (q (w 0x2121ebc207068a 0x1b04342843d089a 0x7c079867b0ce6 0xdec6d6837c810b) (w 0x19b204fc09f089a 0x23c400f86858176 0x383427e814d0662 0x1e743b68b85069e)) (q (w 0x10f43f888551022 0x103c27283f91052 0x398c025852509d2 0x215c28e83d70406) (w 0x1d2c6bd82fe9123 0x379c1808319036a 0xd241b383690d1e 0x26419f8d57056a))) (q (q (w 0x24de25f86dd002e 0x532456c8ad0a49 0x21a403885331382 0xecc41483f7086a) (w 0x11bc43784a10756 0x2c8c27183dd08aa 0x12c429284e9115a 0x224449b87f10dba)) (q (w 0x12fc4318099067e 0x12fc09982028133 0x85c49842038132 0xccc18983170176) (w 0xd3c6f2868f0662 0x52c0a6801f0eda 0x1e7402582030fe2 0x45425f88551022))))))) (q (q (q (q (q (q (w 0x4c445642038132 0x62400f8dda867f 0xc5c10b814d1123 0x379434783330626) (w 0x1fc43b6834f0296 0x1b740588e63067e 0x20443ce851d0406 0x26408a84bf10aa)) (q (w 0x244337409982c6 0x1d7c1d58a348407 0x1dbc6fa8a2115b2 0x2e8c7188dab0ea2) (w 0x12c429284e909e2 0x35a219fc4651b12 0x255c1a383450b8a 0xcfc076420d841a))) (q (q (w 0x2e8c3b383d6867f 0x83419f8c9509e2 0x17f219fc6351292 0x19ec25fc17b02fa) (w 0x3e407983b10d82 0x171622f890b1442 0x262456c5ab0b2d 0xf1c280433f867e)) (q (w 0x3e407988f70cf6 0x37d440e8a79146a 0x13a41eb8ad901da 0x20dc4f68525107a) (w 0x12c04c820d0ec2 0x1e2441887fb1292 0x18d441d88351066 0x31ca106c33f0962)))) (q (q (q (w 0x24b4613433f810e 0x24de48c8c9487af 0x32c464a49c18a3a 0x2a2449b4b1b8a3a) (w 0x24de28e8b1b056a 0x17f41e4861510ed 0x12840588b1b8bee 0x235c5d1c53308be)) (q (w 0x13b46f6887310ce 0x27c47188dab09d6 0x34d25e1c4b10a4a 0x83449b4bf788be) (w 0xdec6cc8378926f 0x117c25083490792 0x206c43987a51aae 0x38c46d584eb09da))) (q (q (w 0x3b4258852513e2 0xdec1318da8984f 0xd24258852509e2 0x17042d1838b1aae) (w 0x175c49b858b184e 0x24de10689490132 0xd1c2d4838b0305 0x263a613cb5f0412)) (q (w 0xa0c0da8a350602 0xd246f1875f06f2 0x1da46ab8c9d13fa 0x2b6400b82b50ede) (w 0x14942748cb109e2 0xc945e18ba90a3a 0x252404c8c2705ca 0x24de2588937041a))))) (q (q (q (q (w 0x2ed41be821f06f1 0x191c27688731032 0x263e29289f10c92 0x2dfa49bc635126d) (w 0x280432183170ae2 0x2ae25dac6111372 0x2ed441e8a890b82 0x1ecc258852509d2)) (q (w 0x1e2441887fb0132 0x1e2c41a82b51066 0x1ece49b883b041a 0x190c2fc857110ed) (w 0x21de3088a0109f6 0x6d418f80ff05fd 0x327448e80150e7e 0x1eb443b883d1752))) (q (q (w 0x1fec19282e50a4a 0xad405888331062 0x20dc25888350a66 0x252441d87b3184e) (w 0x24dc106878b0132 0x1334199420d8c6a 0x2f9c2cc8aaf044a 0x219c18983170a66)) (q (w 0x21cc4c78ded0f4a 0x13b44f887f51c36 0x1e8461b44cd8a4a 0x219448584a50946) (w 0x171423247b39216 0x36ac258804b0ede 0x13ac27884ed1c62 0x119625880ed0a4a)))) (q (q (q (w 0x1e8443bc0851171 0x13b427585c50fe6 0x24de11e804b0a4a 0x24dc3ca88770fd9) (w 0x13b47188dab0f66 0x8f4025852509d6 0xc5c6af47b38962 0x119410687b290ef)) (q (w 0x13ac276809e88cb 0x1e9440c872b1c16 0x27c4292885d0fea 0x5ec19a877a8f67) (w 0x18d4232493782f2 0x25744e188ce88cb 0x39a24e1c52509d2 0x2c6c5104ab98506))) (q (q (w 0x13ac2768b1b88be 0x1f7c3f482e50a4a 0x1fb43f785330162 0x1fcc3be851d1ca2) (w 0x30de1f485c49787 0x20aa640c45f1c02 0x10ca658cc811a8e 0x2b642018cb11cb6)) (q (w 0x13346d584651786 0x13ac27480990bae 0x3b4718852509da 0xf9c26b44cd841a) (w 0x1a543368ae7025a 0x288401383c911e2 0x23f443080b11216 0x13343ca86cb10ca)))))) (q (q (q (q (q (w 0x36ac2328bc31c62 0x83429284ed09d6 0x7b2096c6350962 0x1afc533867d00e2) (w 0xc4c18b84350d82 0x263c1d583c9184a 0x1fd43d288191442 0x13ac276887310ba)) (q (w 0x7b6258852513e2 0x83c4ab822b14f9 0x3b44a481ed041f 0x18d404c812d041a) (w 0x309473587b2825b 0x12c44f888731442 0x13362998b1a83db 0x1df43f98ba30fdd))) (q (q (w 0x396c21a498f8fda 0x27f451087870756 0x2c6e25886cb0daa 0xe741d2841b134d) (w 0x32025d1ca35085e 0xfa43364bc39b56 0x2e8c7008bc30f2a 0xeac01383c911e2)) (q (w 0x36ac22f890b1442 0x31cc3944bc38162 0x1e8445c8071013e 0x38c44c78b1b1786) (w 0x149427584ed1b56 0xb940f68ba90426 0x119409684b10132 0x23c3d9409f841a)))) (q (q (q (w 0x28841d58c25086a 0x4b425889f110e6 0xa0c2f541ed841a 0x170454f88e5002a) (w 0x168c1c5818113ce 0x7b45d485c112ae 0x4b423284b1013e 0x2c6204fc9490132)) (q (w 0xc644d4412d8746 0x27e31a809e83db 0x2072232cdfb057d 0x2dbc2ab842f0766) (w 0x16ac41a85e50ada 0x14cc6a2859507ba 0x20f44e1883703e6 0x1e2441887fb176a))) (q (q (w 0x12c441d87e5106a 0x195c11188068f67 0xd445658a010c86 0x149420784fb0c22) (w 0x113435f82cc931f 0x201c38d86490ab2 0x16540f581f1067e 0x17f42fc85ab08b2)) (q (w 0x20c43fd829508ca 0x14cc3f284b10f12 0x29e440e44659076 0x20724d4c0e31c92) (w 0x2fa41d583b31746 0x11944d482ff033e 0x20dc39f82c1063a 0x2ea44e1891d1b1a))))) (q (q (q (q (w 0x13a4207898f107a 0x20d43c487fb0a4a 0x2ae4258883b0fca 0x2643d980ed0f16) (w 0xa0c0da825888cb 0xecc1e2881c9353 0x2b645f4839f0806 0xbfc06b819f08e2)) (q (w 0x54157831d01ba 0x20dc39f80ff1352 0x2ea44e1891d0426 0x14944c784e9107a) (w 0x20cc3c487fb0ffa 0x12c441d87e5106a 0x1ecc0768465001e 0x27e106809f0132))) (q (q (w 0x299c5bf86c31b49 0x2b2c27d8a0104ce 0x256a106c4b10a4a 0x381c3218be706de) (w 0x199c334860f0b56 0xabe0f984b10692 0x2d8a04fc635013d 0x355a232c067001e)) (q (w 0xff45b144718f62 0x1b0e5af8c2707fb 0x2ef440a87a119fd 0x1e845bf47b18c22) (w 0x190c2fd83d1102a 0x99c1328dab0f62 0x1ece1bc831306f6 0x1ecc4adcc250941)))) (q (q (q (w 0xd141a38349052a 0x235a3d9c3f900ce 0x5d41bf86d5176a 0x115451287b30d96) (w 0x13a427184e51b56 0x9723d9c0ed0a4a 0x2d8c03080671a26 0x24843214a79801e)) (q (w 0x165c15a89969243 0x1844326886b0daa 0x14941bd82631242 0xd2404c84e507ba) (w 0x279c04f898508e2 0x14cc2748b58932f 0x21cc4368525056a 0x29e44cb88d710ce))) (q (q (w 0x26143d984710692 0x11941a247b3813e 0xff2232c9851aae 0x2ed436a43fd801e) (w 0x1ad4365817506fe 0x7744f485e6932f 0x33c2cf82ff038a 0xc0427484e309ca)) (q (w 0xd1c30883790cb2 0xfdc3d84ab9856a 0x99413384e51242 0x14941bd84e904c6) (w 0x3b44cb8ab910b2 0x11541fb895a8f63 0x149427484e309ca 0xd241fe87b112b7)))))))))) (q (q (q (q (q (w 0x2643d986c308ca 0xff6258809f1292 0x14cc33e89e51b4d 0x11962fe817d070e) (w 0x11962328cc51055 0x20943b480831b3d 0xa5423287951012 0xf741fc8067068e)) (q (w 0x1b0e0c18a8888cb 0x1154239847708c9 0xd241bd826304ca 0xc5c3618067068a) (w 0x47c6d58a250626 0x13a420784e309ca 0x3b44c285d70a4a 0x270c04c809f07fa))) (q (q (w 0x119625883fd0132 0x15b40ee8b7d0315 0xdec13185ed172a 0x23941a48a7906ce) (w 0x2ea44c2847113ce 0x26404f83fd08ca 0x5ec5da43fd8962 0x35144364465927e)) (q (w 0x34c2361c4651c36 0x1fb44338acb1402 0x1e8410647b18f2a 0x1ec436187f310e6) (w 0x149425083810792 0x139422a83dd1b56 0x132429284e909c6 0x83604f83fd01da)))) (q (q (q (w 0x1ec41d984651055 0x128461283810792 0x138c272845507ee 0x3b429284e91b56) (w 0x12c404f83fd041a 0x19f466b837a841b 0x5f41c38ce11486 0x138c1e884550bee)) (q (w 0xc4c18b86431b56 0x184429289b909d2 0x67c32f8cd888cb 0x7ac0f882590312) (w 0x193431e83dd0b2e 0xde449084e5062e 0x149413184e91402 0x1e8443583511596))) (q (q (w 0x1fcc4328859102a 0xc5c557464d88ca 0x185419381f106f2 0x17dc2fe85990b26) (w 0x138c272845507ba 0x149429984e9081e 0x1e9443987f510da 0x19362eb864d10ce)) (q (w 0x256c23289ed0edd 0x27c1fe820d0c9a 0x2bc2106c4b10132 0x38b40a642d985b2) (w 0x209c232c43500e2 0xeac1d982910fde 0x19b423b88f08523 0x1936007804b08e6))))) (q (q (w 0x2b9c0388d010d8d 0x19342008423086a 0xe043ca87ed01e6 0x128c25080270756) (w 0x1194415464d88aa 0x19341d982910fe6 0x115425083ab0792 0x36ac27184e515b2)) (w 0x270c29284e9081e 0x27c04c820d0962 0x9f87fa 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(35,65288746528717261354746001),(44,247610677356250354299502420008),(47,13892935819),(66,16617317549039901249022677280012492810),(76,1080990366688133217),(79,73148498413202374660988960),(111,65289853400927223210492040),(112,121508719665298),(118,1425454),(137,9335151511563211866289),(143,1139531657909829664),(150,76473450457222095683780802),(151,1825580289944514897476308764278790),(156,14631256219),(157,14698438842),(170,131951596797985),(179,9298240006267967611082),(181,6510051353),(186,80273610948643),(191,873790146729820294),(192,873792345753075846),(193,873796743799586950),(194,124804368777350),(195,2150183021712667094620374800023562),(196,14905419600110310195234),(197,873791246241448070),(198,873793445264703622),(199,873797843311214726),(206,107214464712872),(215,10846928735012546469894),(216,2069053383298060412922936460328966),(217,10847144912192706764806),(225,100067437764751),(226,1035923583082487942),(227,1035927981128999046),(236,101716571013289),(246,950297),(247,2170465435547780508135207559380998),(252,10994520702001000833034),(253,10994736874783114616842),(254,10994736881380184383498),(257,120410416210059),(263,76473487400253688703828142),(264,1053937981860438154),(265,1053944578930204810),(275,37782621621639056558669853),(285,15905955978),(297,819754099772031030),(301,792729752825872427),(327,131953275027600),(331,562982392705753130),(335,2028404386284037923462673126735878),(339,11289668611578937106450),(340,282280554095039643588122443794),(341,11289920815357093109778),(343,626464154746548379569436975151),(349,309520375071023889232731373602),(350,1089971177462849682),(351,1089973376486105234),(357,1115162498626680012456213617927265916492685338),(358,1819518574713471015),(361,102816753819818),(364,139102986346675),(368,134706416558269),(377,846779546699489450),(391,2292159902540046336915620455915554),(392,32439150051353),(397,1139531657909633049),(415,1085463728873414795),(426,1135026960717471834),(447,80273610948675),(458,14794739153262386675778),(477,12027736546106405347334),(481,126457663258823),(482,1035941727306318018),(491,467997858884264306003884032134),(492,131957033476264),(495,2028466290842674116885172300431366),(500,58829979664395),(501,12175256455500821782538),(502,262466865186225991416331493382),(503,12175328519691929477130),(506,1085496717511073962),(511,981897982156300426),(512,1053955576194228362),(513,1053962173263995018),(514,1053962173398212746),(521,927841588461051958),(523,120410617782426),(528,1139542662825058485),(563,12470512453668838203410),(566,414381199000559645),(568,58639839069354977142194310),(569,133055135768722),(570,133055538421906),(576,1080987069697146934),(578,2147696665),(586,932353986195153040),(587,129208052998349),(601,53332421115929),(607,7718191139),(610,128108138799316),(614,1282438506884391904323509773054218325771862034),(622,113812943519879),(634,522480784196984851),(640,123314123386407213708361757),(643,2028478672963555933725056765018140),(648,9335147000265996673211),(652,626470506366933354371870064821),(666,194620672491619),(667,194621209395299),(668,1094504467595583690),(669,73753441168069977045385394),(670,1859767),(671,16242262243),(689,128106460790951),(691,133056142303399),(700,13282160193960348811304),(705,131957033582792),(706,131957033582760),(707,128108541313192),(708,131957033337000),(717,56630755082319),(718,15101296729),(720,8670992143371883397274),(723,123709554950237),(733,277331515939561726010775109666),(734,2515288693821595256373964144181282),(735,13429788193594314162220),(738,2332732150294538081240659421315082),(740,1139539913509036205),(743,1135039063399416012),(744,1080994218401956012),(745,1135037413930541228),(746,1135039063399170220),(760,526984384965443654),(761,1378133375638200343),(762,4317056072838673784854),(767,1103515515208163498),(783,13724936099872842907700),(784,76473524289237686672859340),(788,138554908754137),(789,1103514965451964596),(790,134706416484532),(791,1135041812513849524),(792,16443482301),(821,1058470171944280203),(822,14351864145614343323654),(823,120410415939723),(824,14499438098204019736582),(825,14647012050793696149510),(826,14315123789751604543522),(827,2312442300355490579888528234397714),(828,14942159955973048975366),(829,15089733908562725388294),(830,15089887040847405711394),(832,2269453),(833,2515301075337755976543494484664354),(834,117570471157442691138142214),(835,247617025176151133020431597584),(837,932341891634348167),(838,14499591230488700059682),(839,6510051384),(840,14794739135668052885538),(841,14499591248083033849922),(842,3187015),(843,846779546229497995),(844,3186983),(846,7718092819),(847,3186987),(848,1085496717980852429),(850,3350827),(852,3186995),(855,3350835),(856,2515266397298923014271456770277404),(858,80273610948709),(859,76171219020333937954742472),(860,14647165200672710262850),(861,3285329),(862,3318091),(863,14942313105852063088706),(864,15052993570294320398402),(869,1035908187906162790),(873,247615513981974117185715519494),(874,1089951383434608754),(876,3187027),(878,1080944184179867760),(881,2515266406971510306941989988876316),(882,80273610948636),(883,76171219020333937954750664),(886,7564079388915934544008),(893,1053922586415644778),(896,522479686430548029),(897,15705358563),(898,15637995687),(902,1824012830639751234),(903,1139539913509396685),(920,810742502202212376),(921,1008906379874599008),(925,2028448957264014187361744988487686),(930,1053941280395296874),(937,409872651369660486),(953,1139543762403811501),(954,5906251831),(956,819735405792378934),(958,837749804301860922),(960,563013732679909480),(961,1026919683100868776),(963,927821796849270862),(965,981864992377716826),(967,1008886590141939808),(969,15100805213),(971,32439351377949),(973,481935743771099215),(975,73148646149313139567640714),(977,11419275138694105665279225301307527153371190722594),(979,1135006073687965820),(980,927841588460920886),(981,1135007168165814326),(982,58830449516621),(983,819708464737247286),(987,8929070911221921120426),(988,927841586380546102),(989,14905460158896376586274),(990,9335137988668561154249),(991,1058448728716075162),(993,1135007165749575709),(1019,455612715245090992391564951686),(1027,259998541189180248672323338274),(1071,9298248983227028275317),(1082,13429788191944845393964),(1083,2751725585),(1084,6980165699),(1085,6980165667),(1086,26391433527313),(1087,8670987648569691291822),(1088,1035951067181686880),(1089,5111761502371808633840335143911558),(1090,62125561348121),(1091,50031738748950),(1092,96768767647759),(1093,113813010899089),(1094,1008908577555570715),(1095,63779258556504),(1096,16616688715104353277841031299877453839),(1097,1058448728581857446),(1098,2028448957264014187371642338213922),(1099,1058466873409683663),(1100,15839617219),(1101,13893189703),(1102,13892804747),(1103,120960977592459),(1104,129206509478030),(1105,1058448728514674830),(1106,463901001410535466),(1107,113812742398087),(1108,1094478076094898346),(1109,62126165450784),(1110,130299309146154),(1111,50031738937376),(1112,131948912025659),(1113,13892698183),(1114,981834200749899808),(1115,13892116495),(1116,50031738748942),(1117,481917598943272974),(1118,15033565217),(1119,8965991420966902775942),(1120,3691397158),(1121,8633923006042299809964),(1122,68723436617776),(1123,68726724976693),(1124,139104596893867),(1125,68723436617760),(1126,68725986779192),(1127,139104396075240),(1128,1139543212648317130),(1129,123708548317337),(1130,55314591967526261657600136),(1131,1134987379708313724),(1132,9335079445720152146073),(1133,9335079445721964413122),(1134,1139531116141191322),(1135,139103322202272),(1136,14765744323),(1137,7181475914),(1138,16980418780),(1139,100065961238662),(1140,9335079443522806939842),(1141,123157516853302),(1142,123157516910649),(1143,8301854576272678551606),(1144,14315123807345938333762),(1145,16980418748),(1146,1062978718233223343),(1147,126457260597382),(1148,68917073707743966135894176),(1149,1035947768780996691),(1150,1089997568291422291),(1151,16911933499),(1152,68722698223645),(1153,126456320278589),(1154,133053390143549),(1155,309519165997612314212440637474),(1156,62129319755814),(1157,63228026224662),(1158,8634085096041432768608),(1159,123159932829723),(1160,932347939015483531),(1161,126456320278555),(1162,846779546565255338),(1163,132505715417264),(1164,138553499271261),(1165,127007485706375),(1166,132497056989209),(1167,16174678125),(1168,8892123345789683171388),(1169,132503567728809),(1170,833263249520951440),(1171,1695939),(1172,1135037413930401964),(1173,113809588076679),(1174,102816753819802),(1175,123708816752792),(1176,2028404384168011861222355525255174),(1177,63227824873528),(1178,481917598876090382),(1179,12482535450),(1180,111607678853218),(1181,828762947891413043),(1182,113810661818503),(1183,68727194927154),(1184,8633913992245169733770),(1185,309519165665512367493443190818),(1186,68727195009084),(1187,463924642990972975),(1188,16242229475),(1189,129207784136843),(1190,1058466322848465038),(1191,129207784038539),(1192,3691380768),(1193,131956429406352),(1194,62129319903288),(1195,1139543212648317098),(1196,1094477526070542490),(1198,1139544862318485724),(1199,9335110971469111836861),(1200,76472970792326687528386754),(1201,626470808524592267935048097930),(1202,134706416525492),(1203,990912328639144083),(1204,139104060407989),(1205,130303873360014),(1206,103915594293390),(1207,96218677321870),(1208,517946946456313882),(1209,139104060145781),(1210,63228026109978),(1211,134706416476306),(1212,127007486189710),(1213,788222854663643278),(1214,132506990731465),(1215,130299309342794),(1216,16175136817),(1217,131951059804188),(1218,14698438810),(1219,1135020363647705166),(1220,139103322202328),(1221,1058466323049865370),(1222,1040455772025438313),(1223,2535585957798913360236689163042848),(1224,131953073455153),(1225,131951059410991),(1226,563012083009683516),(1228,123709823819987),(1229,15101239507),(1230,8412728729038447247554),(1231,1058469622188753101),(1232,8412710712439907877058),(1233,113813010833543),(1234,1080963428250878096),(1235,1085497268005273800),(1236,1085468127255675049),(1237,76473450479740094625972418),(1238,990912329109119178),(1239,8486186883179006517280),(1240,129207314800838),(1241,32438814507037),(1242,1139544861244612796),(1243,819734300642893839),(1244,68727194976312),(1245,563013181850214474),(1246,8634067138824709456076),(1247,68723235094557),(1248,138553095626784),(1250,563012083009732682),(1251,50583642390587),(1252,414381198798962703),(1253,130307229155533),(1254,8412728726838417309849),(1255,50583642390557),(1256,481935743771074589),(1257,9298244509318241878237),(1258,134702725243050),(1259,32437740740630),(1260,134705275699413),(1261,15101263965),(1262,102815746965565),(1263,43432856961041),(1264,2535588436399407120580972233949250),(1265,3691249690),(1267,121502545149984),(1268,1035925232752582790),(1269,851278747542053002),(1270,563003285641101341),(1271,130305953980587),(1272,563003285842886688),(1273,5906153527),(1274,63228093358109),(1275,62129319985222),(1276,15089733922307694616582),(1277,13893189767),(1278,517970588104065103),(1279,1135039063264878779),(1280,8389042208),(1281,123709554892945),(1282,15101239456),(1283,132506990280809),(1284,71032878431570647573921986),(1285,508966688189595718),(1286,76473561164708137047490754),(1287,68725651185696),(1288,3691397145),(1289,53332488683549),(1290,16175169641),(1291,13355384887),(1292,113808983654455),(1293,1058466323049701515),(1294,4612203994514123923485),(1295,14315123789751940145186),(1296,63228026224710),(1297,3758546994),(1298,1053958323832209555),(1299,43432856993809),(1300,8633918497494601515146),(1301,42041744306580179925009874519949164738),(1302,8929278090550621724846),(1303,1085489020795371696),(1304,282270278373146871828672757766),(1305,126458535731405),(1306,1053962173465329862),(1307,50031470313501),(1308,9335137995266369102024),(1309,43434400546833),(1310,1135039612953886924),(1311,9335151511563212128460),(1312,15089733908563665068046),(1313,15089999657227509891106),(1314,13892698187),(1315,14942272563556993163270),(1316,1135039612953878729),(1317,2028448958170856148560897942634506),(1318,563008783400951837),(1319,1053937981860438159),(1320,2312442300053332916468614301057042),(1321,11878727712),(1322,12470512453669106647110),(1323,2028466290540442666484564878245894),(1324,9596829722),(1325,6107144217),(1326,53332421574685),(1327,120960976576539),(1328,990912320450592790),(1329,63228093358106),(1330,121503753134109),(1331,14905419600110645796898),(1332,1035941727373426827),(1333,70730646931628245026169032),(1334,547234786332095277797200773256),(1335,1139543762471190740),(1336,68727195000861),(1337,139104597278893),(1338,76171182131347190535807180),(1339,7158129430352400441490),(1341,12684034080),(1342,1139543762806472877),(1343,2028466290842674116884622544617478),(1344,129206509478086),(1345,277331515939597768003812868140),(1346,2271889873848535090615370251567138),(1347,4381495706021261461097490666356870),(1348,76473192009122789901680778),(1349,102816485294234),(1350,76171255940846431783051471),(1351,2535581007851665260734022372622370),(1352,1049465718582927530),(1353,2068998919981883390543564107759622),(1354,120960977616923),(1355,120960977551387),(1356,10402324512),(1357,68725584314397),(1358,517964540790112289),(1359,1139543212648267957),(1360,103366642786331),(1361,792729753027223687),(1362,126458401513674),(1363,1062978719844114637),(1364,8929066404872709161106),(1365,13282178212207149121608),(1366,1139543212715376813),(1367,307042983687456028022492430370),(1368,1139543762471190745),(1369,50033282596923),(1370,563013732679901276),(1371,1139543212648243401),(1373,132506990485703),(1374,132506990616777),(1375,48383813828615),(1376,13724936099872843169876),(1377,1089992070801293514),(1378,1090000317541212365),(1379,481935193411280955),(1380,1058466323519676623),(1381,68723436552224),(1382,97315168149536),(1383,1058449279075868826),(1384,8929291605748087423181),(1385,563000536929370169),(1386,1089994819580321997),(1387,73148646153823889913397452),(1388,1139543762806735053),(1389,8670987639222433071242),(1390,2271877479334687806636249575604240),(1391,120410416398475),(1392,1089992070801252557),(1393,62128313008160),(1394,128108541313191),(1395,12027736551604634632264),(1396,8486322025257252274310),(1397,129207784562827),(1398,1139543212648300761),(1399,127007486197961),(1401,15089945614031377539106),(1402,56631425949737),(1403,3691249678),(1404,2312442300960211771139970346336296),(1405,13893156879),(1406,1026942225639629000),(1407,1094495119531794579),(1408,1135039612953886923),(1409,15034163405),(1410,1094477525197996179),(1411,139104396075184),(1412,8117553796212002873523),(1413,2089335797133173826439968242941962),(1414,1338782651207984607975840436797446),(1415,98414009008210),(1416,481939041164943371),(1417,12683968544),(1418,2515301075337719083077889469988896),(1419,896312544523829383),(1420,76473450457222096153542850),(1422,76473487395749536770457772),(1423,124807925784691),(1424,9597018144),(1425,120960977551507),(1426,71032730812578761746538634),(1427,1094478076094660755),(1428,932341891634348177),(1429,1049465169229701263),(1430,1040428282691272873),(1431,103366643761299),(1432,50029926785038),(1433,69823878752919380542677186),(1434,1103514961828012178),(1435,12212194965348715659298),(1436,132506990272685),(1437,76170591286032248228020298),(1438,9298217461878128738458),(1439,873796744135131270),(1440,563013732276863021),(1441,138553297944777),(1442,16616688737389691836617105506075492358),(1443,8929066404873044705419),(1444,70729023460506175280332935),(1445,7158124910807975280774),(1446,1058470171944542378),(1447,8486511144002183233592),(1448,4746529559774594979481672800354320),(1449,522480784800964663),(1450,517946396499173414),(1451,29922832695026112912244742),(1453,129757943210096),(1454,76171182131347188388020378),(1456,72846193324476700395323568),(1457,73148092670419289255329931),(1458,133055739748498),(1459,8486511180284925698087),(1460,9298244509316563935374),(1461,932323194298843162),(1462,626467483757213892971438072002),(1463,128108541304966),(1464,126458401448070),(1465,522480785875066930),(1466,129207784546474),(1467,113259361722383),(1468,43433863675926),(1469,463901001410535438),(1472,1080990368231374945),(1473,113262180548635),(1474,131953878499355),(1475,123151745245211),(1476,56630151036942),(1477,8855473096552094449678),(1478,68723436568618),(1479,163425616307353245215308726278),(1480,1089970077414260850),(1481,837768498281513018),(1482,8412526042313250930856),(1483,837748702038319162),(1484,7158183480145401471146),(1485,76473487157030168680571050),(1486,1139543762470928564),(1487,986399381686542483),(1488,1058448729185902765),(1489,8892384612299277197510),(1490,1008919578712080442),(1491,6862977020473640075402),(1492,139104395583661),(1493,842269349196808334),(1494,1080983771161567322),(1495,1008926175781429306),(1496,9335137998015349260457),(1497,1135030815786533016),(1499,8634062630277010899082),(1500,1053955572166901857),(1501,981897978128900186),(1503,8707921672962785788108),(1504,8929278042715557077101),(1506,9298249004114594594876),(1507,927841585709244470),(1508,8486321992267675230262),(1509,9335151511563211866284),(1510,1139513522210095274),(1511,1058470170803527855),(1512,103366643605651),(1513,8707908137971828523062),(1514,96768768532615),(1515,1085496717980590253),(1516,15101263905),(1517,68727262249019),(1518,62129655570480),(1519,62129655570479),(1520,111612913737874),(1521,132506721837225),(1522,481935743771074586),(1523,486447590205251631),(1524,517972787932479526),(1525,102264782659642),(1526,100065759404086),(1527,684627416971264089),(1528,76171219020333935337275560),(1529,15033630809),(1530,9298212923638247186507),(1531,517972787932651570),(1532,8412728719690920362137),(1533,128104850071694),(1534,8634058125027981770890),(1535,8634058125027780444298),(1536,112163810541709),(1537,927841582420713487),(1538,8892357563211104788625),(1539,1080994218401956011),(1540,1582191371073917348503010435743750),(1541,128657693171867),(1542,12483518599),(1543,1058466322848276625),(1544,120406858768467),(1545,517972787999858726),(1546,129207314800782),(1547,1134986279256858703),(1548,1135020365459718241),(1549,9298086833844199817248),(1550,8744810635517526139046),(1551,76171219020333934464827560),(1552,468430991397412911),(1553,16175112368),(1555,581900129672843494267743715462),(1556,8892384588107202551974),(1557,70730646931628240864886918),(1558,113810930253963),(1559,8412728726838350250144),(1560,1135033558256984169),(1561,113812742463633),(1562,14462490573459618586630),(1563,19109822912281630997710075573343715394),(1564,113811198763143),(1565,9298240006267967209642),(1566,9298249016216268767288),(1567,4624869764775942602002249773301894),(1568,481939042305957930),(1569,129207314800775),(1570,139104395591853),(1571,119857170538634),(1572,1058442681200779430),(1573,927826745054322822),(1574,69520023853914703256576147),(1575,539769060099315557196938428422),(1576,1085491220020011184),(1577,63779392733275),(1578,132504641470633),(1579,1139540463198101692),(1580,563013181447053338),(1581,1062978719843836079),(1582,124806650757288),(1583,8412557571359201657000),(1584,1026919682631073959),(1585,1135040163111411824),(1586,981896331814985898),(1587,517976086736068678),(1588,932356185419800747),(1589,63779258556472),(1590,500184299868763656465291255862),(1591,8670843516337842946223),(1592,15089733908563463725062),(1593,1085463728873414798),(1594,8670811983992216232071),(1595,44531004028663239178086170507574640650),(1596,123314603015258981706301506),(1597,63228025708566),(1598,1013430876666134680),(1599,995407130697097386),(1601,130304007086184),(1602,6789226075724599910535),(1603,76473487395749536770457777),(1604,9298240006267967250602),(1605,2028374673607142817089751238328326),(1606,120410617364555),(1607,132506654736553),(1608,66195846802871445708161179),(1609,1058472370967797960),(1610,6510313504),(1611,2535588436701749183877181948100642),(1612,517946396499173398),(1613,8375664084311025746090),(1614,1139513522210095258),(1615,846779546028318867),(1616,1026919682631098536),(1617,927840490828922958),(1618,14630215707),(1619,119850727112718),(1620,1974501),(1621,8486484121854260568154),(1622,8265123242997524987979),(1623,8633913996085943459883),(1625,1008905284121591904),(1626,102260688764955),(1627,102264782405655),(1628,12215058455),(1629,1035926881885814886),(1630,102266795671575),(1631,133603145498647),(1632,2028471242602572963435951522136070),(1633,43435675926575),(1634,56630151036975),(1635,3758546982),(1636,62126433886240),(1637,1008919572671488015),(1638,25840670916625),(1639,126454038577185),(1640,134704738664600),(1641,792729753027199111),(1642,25840670949393),(1643,563013729122656301),(1644,122408351372412926619615298),(1646,90068884532268669761585190),(1647,563013732679516209),(1648,123315045737123898500644930),(1650,123315045795672343192510530),(1651,16949685320931284596141119062757670946),(1652,10847144907794660253719),(1653,15089887043596923011106),(1654,4612194984562935668784),(1655,4612194982363979513904),(1656,116006262300770),(1657,1094495670428459155),(1658,127007485730951),(1659,932304503674585103),(1660,1058466873409659027),(1661,2028448957264014187374391855513634),(1662,824255500577259655),(1665,14351864159359312551942),(1666,1139539912234213546),(1667,1085496716705767594),(1668,96768768655375),(1669,96768768688167),(1670,792729753094307879),(1671,132506654941360),(1672,14351864157160289263626),(1673,11878760480),(1674,1139543211708489904),(1675,72846193301954303540723881),(1676,10884029392041627942946),(1677,72846193360495599930253457),(1678,30239925592105),(1679,2029367053930761338907),(1680,2028404386283927211470834052063238),(1681,563013731606028348),(1682,481918149437308975),(1683,8194378238124608294704079677227042),(1684,14942159963120948363279),(1685,409872647812407307),(1686,123709822804001),(1689,132506990272657),(1690,517972787932577842),(1691,8633913992795529773222),(1692,70729023460506727251017897),(1693,1139543212647915689),(1694,139104597016669),(1695,113812742193227),(1696,139104396075057),(1697,1382798666589732142444542366306068702817484834),(1698,517972787932512298),(1700,247607957051781782249547120655),(1701,1103514964714029236),(1702,9335142496116613284020),(1703,123709823328401),(1704,9298167921726632443936),(1705,12214280220),(1706,68727195000882),(1707,58639839069354975732777094),(1708,1135009922515615898),(1709,96768164479022),(1710,3288653839),(1712,932341341543014539),(1713,1080992567254663265),(1714,117269494108169190139822114),(1715,1825612478804273427330400673480719),(1717,932341341542989959),(1718,932341341543014535),(1719,1135020365459497053),(1720,1135020365459496992),(1721,1089984369185931361),(1722,50029926785046),(1723,842269349196734606),(1724,12215058489),(1726,1085496717980688557),(1727,43433863675929),(1728,824254950418817166),(1729,2515266406971510302438390361505820),(1730,8412697181297912905883),(1731,9335061411529963667552),(1733,123616354679158742280585245),(1734,981883686357368922),(1735,100065222270992),(1736,138554572144701),(1737,119857170497679),(1738,131956025983003),(1739,13466420430076284846086),(1741,8412697185146740506792),(1742,981888085410529418),(1744,15089999657227510030370),(1745,68727195009053),(1749,827480),(1751,119858981978135),(1752,16617195854582279560451134473835200518),(1753,6510018608),(1754,117269973917192982993928258),(1755,53332421484570),(1756,14631002247),(1757,1135039051251179552),(1759,2535548817784198423396314847182882),(1760,1103507265045233832),(1761,76169041687463665823301664),(1762,837769592356388891),(1763,2147696659),(1764,79168931323920),(1765,123315045737123898500702274),(1766,62126098341920),(1767,132506654679185),(1768,132504641413265),(1769,14905784418068741873698),(1770,1080977172749623354),(1771,6980116535),(1772,56631426146342),(1774,9298240005716868702286),(1775,113261912113209),(1776,819754099772031033),(1778,53330273763357),(1779,1080962878159519856),(1780,539769061058762446553242501160),(1781,594245071879327059109264850984),(1783,139104395698349),(1784,8855446074956612452486),(1785,19109680885889549608608827686720192518),(1788,112434676530157781491810377),(1790,1026919682966642856),(1791,1049464069583937707),(1793,752164363649351735),(1794,32437740740622),(1796,8855473085557246476344),(1799,8670956114573656211590),(1800,1080990361922953287),(1801,62125561430054),(1802,927843788020891680),(1804,9298249016208349921336),(1805,9298212957725321977899),(1807,1058470170803527819),(1808,1103514962096447634),(1809,119859250151451),(1810,1035937327380496551),(1811,76171255940845882294796338),(1812,1053955570086527073),(1813,119850727112726),(1815,71032730740514567887077510),(1816,133047014588483),(1817,9298249016211034472504),(1818,8855473103148895911984),(1819,1067478468093370536),(1820,828762948696719399),(1821,1053939631262097546),(1822,8634085101539662078048),(1823,123708481208472),(1824,76170960747889306391961638),(1825,9298249007419370504252),(1826,1089990966255697967),(1827,68917073739262014017183889),(1829,563012083009773616),(1830,76171182140359338062487722),(1831,7158178974346951868550),(1832,123157785288762),(1833,76171182131326297667141807),(1834,9298248952986162962492),(1835,1085493967389589638),(1836,138553498501209),(1838,32989308665885),(1839,1135009369000509454),(1840,1008905284121591897),(1841,131956428636249),(1842,2373326681574384249572409773228066)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577496,get4 s2577496 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577496 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27a106cabb085d 0x140c4a2409f8c6a 0x1b5446b83630523 0xff609881330dca) (w 0x7cc70d89ed0ed5 0x14746a888ff0666 0xcfc44e8c1a88cb 0x454031846501da)) (q (w 0x1b2c0ba898e80c7 0x1df436a88d706fe 0x397c3088920867f 0x85c12e82a900e2) (w 0xb0c13181cf03d6 0xcc41bd833306f2 0x14746a88dab11fe 0xcfc058846501da))) (q (q (w 0xff408a82e500c6 0x27c04c89c10962 0xff62818c9480c7 0x270409886e511ae) (w 0x18c4a4809f1296 0x193622f8d2a88cb 0x38ba154c2170551 0x34a472f465f91c2)) (q (w 0x1a9c72a827b1032 0xc5c34681890b76 0xde404d82170586 0x35bc199837b0662) (w 0x103c6d5889711fe 0x24dc2928d5109d2 0x2c4069858b0a3a 0x25244a58115067e)))) (q (q (q (w 0x18c23289c10962 0x18e04f80990bae 0x38c43b785c50ed1 0x166213dc4eb09e2) (w 0x7bc04186c907d6 0x3e407980850ce6 0x14cc0a5814d09fa 0x20d441d88370ec2)) (q (w 0x103c13d87fb0f12 0xc5c189827b8a4a 0x14942748dab023e 0x30da025c1150096) (w 0x149422f8db709d6 0x1b5435a837f0d96 0x45402586fb0f16 0x602025c063013e))) (q (q (w 0x255c4a585a30716 0x27c04c804b0b82 0x1daa025c0631292 0x13c43b78769099a) (w 0x207219fc40f09d6 0x2fa41d583b3146a 0xcfc41a883b106e 0xbfc13d819f0006)) (q (w 0x47c18083170626 0x14942748dab15b2 0xe058832505ca 0x255c19d85191739) (w 0x32c00189490b82 0x26428e804b01a2 0x12c4031809f022a 0x5fc18082fe8007))))) (q (q (q (q (w 0x13a4470811f0306 0x12c40a5852501c6 0x45400181310266 0x17da001c063013e) (w 0x4e404f404b893e 0xabc19941398006 0x1bec3be86cb03e6 0x1afc6e9837a84f7)) (q (w 0xf242e6834906d6 0x128433186670702 0x2b0c22a897708ee 0x24dc13d806509be) (w 0x149420784e9022a 0x29645a5427b9b56 0x3072157c115113a 0xdec13185ed15ca))) (q (q (w 0x122c4d386670692 0xabc56b89bd073e 0x2b64472827b01da 0x27c29284e911c2) (w 0xc03181390132 0x7744f485ec84f7 0x32c0688c4d05fe 0x212157c11f0602)) (q (w 0x13f4530814d00a2 0x1fcc3f787591a8a 0x13a449b87df0fda 0x360a042c525081e) (w 0x12841e389b3070a 0x9741d588f704c6 0x84c0428a59086a 0xf74157823d1752)))) (q (q (q (w 0x2c8c56c89bd1b56 0x34c29284e9081e 0x27c08a827b001e 0x4e426480990c96) (w 0x216258800300c6 0x136c54f836b0cd1 0x170410785a31672 0x18c0018139010a)) (q (w 0x18d404f80991292 0x14cc620400382c6 0x2160478c7280c7 0x37ca04fc3011c71) (w 0xa6c58540d388c6 0x9ee0ef82928273 0x237a157c2db05fd 0x24c4a0433f82a6))) (q (q (w 0x171c506436b837a 0xad4544437f873a 0x2d8a24fc13108cb 0x2b42266c00f0266) (w 0x153458045198746 0x153437345c58d6e 0x82414545c7947a 0x13361fc84cc8d4f)) (q (w 0x16a235bc3631329 0x104c3ec46c398ca 0x1b9e0d488c08827 0x1ec60c2818d1105) (w 0x2a4057823300dd 0x1f7e2d685968f67 0x17940f182290d4d 0x2ba2353c5eb0b4a)))))) (q (q (q (q (q (w 0xf044a64883840e 0x225e2e08bbe8783 0x24860b081590e11 0x212a49bc12b09a5) (w 0x58c40f494d9832 0x263e0b1884492b7 0x1d824cbc15d0e81 0x57439649c382b2)) (q (w 0x27a622087e693cb 0x28362928ad30d1d 0x247a51ec1a90499 0x58c4174a61850a) (w 0x207c5f2884494f3 0x2b4620f89a69573 0xbba569cbad105d 0x2072572c30d034a))) (q (q (w 0x5644f24af18882 0x2c6e71e884693cb 0x308a5acc3e31389 0x5643b14b5f84c6) (w 0xa1412f4b6382c6 0x2dfe189867496fb 0xf25dac5c1134d 0x4ac1984bbd833e)) (q (w 0x30666bc837c9787 0x1d7a60dc1590ee1 0x2a6c3b54c239536 0x308e2688c2307c6) (w 0xd0c15981ff0f05 0xa245c94c25868a 0x58c3f34c37850e 0x32061418cd2989b)))) (q (q (q (w 0x1fc22c4cbfb0b11 0x212a4f4c7e313d2 0x81c0c04cb19636 0x98c1a48b9899b7) (w 0x6a43ec4ce386f2 0x338c1be4cff90c6 0x23ce4798bb499c7 0xbdc0c1803104c1)) (q (w 0x106c5354bb5856a 0x71a680c5eb078a 0x2cac12e4d2b8066 0x221c65a4b2b84b2) (w 0x8243614cb58296 0x34be22287288d87 0x34c62958a2f0a59 0x10cc48d83f90da9))) (q (q (w 0x35461b1876e9a8f 0x22c6b94d5f90e6 0x11ec060873a9ad3 0x35ce0e682469adf) (w 0x15401281cd1689 0x53412582490172 0x21d25a2c2c9029e 0x21ca6bdc1f31596)) (q (w 0x35cc6734d838b5a 0xdf45a2837a99cf 0x41c05a814a9ae7 0x10bc41540b581ca) (w 0x366608a81509b13 0xcca6cfc1590edd 0x7cc19a4da583d6 0x1d340ae831a9b4f))))) (q (q (q (q (w 0xc6e24684a90982 0x1bfc36083d11581 0x99413383130cfa 0x14941bd811f081e) (w 0x205442c8d9f0c96 0xd2423b84a90f42 0x2124247848d0cce 0xd8c664431b8636)) (q (w 0x13061e989b0891b 0x228a137c26f10f9 0x2440c1487d837a 0x315468049b19ad6) (w 0x4c40678bb698ab 0x36b662f83469b53 0xffa6cbcd970b7d 0x2c61f43ff8832))) (q (q (w 0x16c11d40118022 0x4da02dc4330156 0xd145978c3f913a 0x100c63482109b7b) (w 0x30b202fc22900be 0x28d2527c211149e 0x1fc25b6c92716da 0x14cc4244c2d8542)) (q (w 0x374e13080ec98d3 0x10d26edc0a30869 0x2aec6ed4de3805e 0xf5451a4ddb8bd6) (w 0x37ce37985be9bdb 0x365e0fb81f11b2d 0x37d6306853d0a75 0x37de112821d0665)))) (q (q (q (w 0x2b626fdc50f15ad 0x5746bf4e018a2e 0x172c2e089bc9c0f 0x2fc02b81389c17) (w 0x28ae2878a2a8273 0x383600980170031 0x129a70bc3dd0859 0x302c06b4e1d88be)) (q (w 0x1e5c3b144d989b2 0x32d43f24e2d8fce 0xa545114e2b9c56 0x1ec688814a9c5f) (w 0xec42ab4e3182b2 0xffa29bc5371c73 0x78c2c24e3d80ca 0x395613c89509c93))) (q (q (w 0x1d7a72dc15d0909 0x117c7224e6782b2 0xfa46d844d389a6 0xeb427b84f309ae) (w 0xf8c3a9879b076a 0x15242a185f6875b 0x5e40be85989b63 0x36c41c083ac9c8b)) (q (w 0xf8c722845f0ea6 0x1d4e0418150875b 0x135c0a8842b094d 0x10c08088d49b63) (w 0x2356071814a8087 0xa32734ccd301d9 0x195a735c193032e 0x35741774e6d8b5a))))))) (q (q (q (q (q (q (w 0x97469582589cdf 0x10d41f88b329a57 0x130c5014b338866 0x39c66a788db1407) (w 0xbbc16280bb0ced 0x9dc139837905d6 0xb1433b4e7386fa 0x39d61048ce28cef)) (q (w 0x199273bc1c11ad5 0x255a4eac36713aa 0x74c5424e798412 0x15ac0e18434950b) (w 0x39ee1f185968387 0x1f5c22f83e309ad 0x37b273ec7cd0f96 0x10645354ded873a))) (q (q (w 0x10642174a6b878a 0x11e4029873a9cff 0x36dc23689c7017a 0x46c0a5814d003e) (w 0xfaa236c525079e 0x7c4498473b8812 0x5341998051003e 0x12bc3604e818296)) (q (w 0x10fc63c44ab8956 0x18cc29f856a98f3 0x4841a783329d07 0x3a1e1d984a49d0b) (w 0x7410f82cf1261 0xdf405a810703a2 0x195200ec14f0212 0x170447a40b58c22)))) (q (q (q (w 0x9c413a8b7e820f 0x1282084c37b06f2 0xf4c57e41d18da6 0x138a167c433086a) (w 0x1e5a47ac4df17c2 0x44c5cc493182b2 0x21a429985f90c1e 0x21bc4a480650b52)) (q (w 0xd0445486dd052a 0x11c40df8863165e 0x17da089c1bd1026 0x21bc41c845f0a66) (w 0x1b7431a860f0262 0x7fc10388691796 0x6fc43181130412 0x44e0de881308e2))) (q (q (w 0x22a61b383691bcd 0x35a089c1b50226 0x21a436e853319e2 0x218c1a387bf040e) (w 0x2fa4025814a96ff 0xcec61d88690a66 0x318c0ac8b7f022a 0x1db431a853d10de)) (q (w 0x215c62f8de705be 0x44c0de81b5033e 0x20e2025c1bf10c6 0x25b464880711662) (w 0x56411582311026 0x1db25bfc04b0eda 0xbe41a34be182b2 0x12c1158b7f1877))))) (q (q (q (q (w 0x6f440984708097 0xbe41a04b7f8096 0x21ba678c04b03fe 0x20e427c863514c6) (w 0x317c34b86dd0262 0x21c40da885719e2 0x1db408a804b0226 0x2c4a025c1bd16fe)) (q (w 0x1c9c238811382c2 0x964043805d04c6 0x1c025881304c2 0x8c46f34697840e) (w 0x2dfe16d825903b2 0x389a179c2f305fd 0x224c12c8337163a 0x321c7134cf1852a))) (q (q (w 0xf745c488289d13 0x8242d480710126 0x25244318e891146 0x98c14087270226) (w 0x44e14a819119e2 0x8c411a85a51d11 0x44c6f381ff04b2 0x12c31a86371292)) (q (w 0xad436e82ad052a 0x2dfc17941138d2e 0xbce025811305fe 0xc041a48be106f1) (w 0x1a5e089804b05fe 0xc7e18e831f1bcd 0x3864210c4211639 0x1a5c18f874b096e)))) (q (q (q (w 0xc04179820903fe 0x12c31a811305fe 0x13c00e83788097 0x20440ae814f0296) (w 0x53a00ec8550f3a 0x5640a5411382ba 0x38c1a381150eda 0x5841bd42f38096)) (q (w 0x21c1318727063f 0xbdc1308259176a 0x12c409834905e6 0x98402e8bb485e7) (w 0xbcc1a0834505ee 0xdea179c04b1026 0x97c13182f797c2 0x1a5e025834905fa))) (q (q (w 0x1b7407f81130e95 0x38c34b80710062 0x3fe179804b040e 0x1d2c25b83190039) (w 0xd0c06586dd0202 0x12c10380e305f6 0x240200ec2f301fe 0xb3c296404b82b2)) (q (w 0x44e295808f01ff 0x1292167c1590ed5 0x1d5a179ca211b5e 0x12a44f988ef1202) (w 0x1a5e2618c2e85f7 0x2dfe3b089c70eb1 0x22d63f289c31169 0x2dfa34bc6970a59)))))) (q (q (q (q (q (w 0x367a4e7c8b5139e 0x18dc25482fb05e6 0x125c29c8a810756 0x107c723869704c6) (w 0xbee6a7852d139a 0x5dc3ad87651689 0x2cc441e4a818496 0xdec1be8a8106c6)) (q (w 0x270c54e8d9e9503 0x1b4a5a2c4e91502 0x27cc3ba81a7079a 0x18d46a987570c92) (w 0x7d46d5817702b2 0x270c167824b0492 0x2d1407684a91502 0x391c13188d905f6))) (q (q (w 0x14b44e684070952 0x44c07680711a9e 0x2bda089c6970866 0x1fc20d3c7db1b3e) (w 0x16ea167c8390256 0x23b417642fb882a 0x38bc1a146978f9e 0xddc6ae88c09503)) (q (w 0xd141a38349052a 0x10141d98067085a 0x1ed25a2c3dd103e 0x2ba414a86e78dce) (w 0x1c0338061068e 0x18d43e786331086 0x12d413c868696ff 0x2c6c4aa8bdd095a)))) (q (q (q (w 0xe7420385c5108e 0x2d142118b7f0806 0x1f3c325883f0ffe 0x18cc421863511da) (w 0x211c3078b4e968b 0x106420d812d0cc6 0x212c5bf8403073a 0x23b44208801168a)) (q (w 0x14ea096c6330c6a 0x126c30782ed052a 0x211c44089550c8a 0x11541ce841b134e) (w 0x45403284d70806 0x200441788ed025a 0x18d43e783dd1082 0x278a032c6331086))) (q (q (w 0x18d43e7811516c6 0xd0c31884e2825b 0x174a20cc6030c02 0x60a29dc2390cc2) (w 0x25ba2e9c4011ada 0x32cc37385d300c2 0x1f3c31988431002 0xacc15c82950c6a)) (q (w 0x194096860b082e 0x32c45ef45d3866e 0x17ac3da8631908e 0x64411883691a56) (w 0x210c19b853b0ba6 0x182c27186350c66 0x165a2e9c12d00ca 0x8bc46485eb1962))))) (q (q (q (q (w 0x1b9e42281eb0452 0x180c373812d0689 0x4b41a1460387ba 0x12d467d46038c06) (w 0x183c4478645095a 0x165c65885af0cca 0x8bc2f588471102 0x8540f5822b0452)) (q (w 0x1f3c41f878d0ffe 0x211431988430c6a 0x19144b98cb08dcf 0x210c423888117ba) (w 0x7cc45249738c66 0x8d44b98b390f6a 0x18d447687cf04c6 0x229642286331086))) (q (q (w 0x1ed44b9c1a9198d 0x1f3c0c888a51a56 0x1f9c47683dd0dce 0x2d1631a86331086) (w 0xee4134804f053d 0x349448482470666 0x211c0f981a9147a 0x8e469585eb0f6a)) (q (w 0x1b9c5a283490462 0x1ffc10a81910fce 0x18d43e783dd107e 0x9a642286331086) (w 0x174c1b4812d1ab1 0x4b60cb82690c06 0x18dc4768b6306f1 0x17ac4e2884684d3)))) (q (q (q (w 0x211442185331096 0x21241ee836904d2 0x8e41188349025a 0x156468580ec8ba7) (w 0x211c440859903e6 0x180e42185330bd6 0x3b412c819f1181 0x1f3c5a2c2a11a4a)) (q (w 0x1f9c3018b4f8c6e 0x8c411c822b0ba6 0x21241ee88450692 0x2d1442245d3825a) (w 0x65c2e987b70fce 0x4b442486370f9e 0x165c2d58b9c96ff 0x67c12c87b503e6))) (q (q (w 0xd4442588ed16aa 0x65c3db87e716fe 0x174c422884907ba 0x2dfe09686370f9e) (w 0x2c6c2f3856d0e65 0x2c6e0f588450b2e 0x18ac464884b0c22 0x65c31b8b7f045e)) (q (w 0x174c096884907ba 0x18ac3328cb096ff 0x65c2c985ab0bd6 0x174c5bf88430a66) (w 0x4b442283dd1092 0xa545b9884296ff 0x21243db83410c6e 0x30be13f80ec976b)))))))) (q (q (q (q (q (q (q (w 0x16642c981f31962 0x126c49f4cb3908a 0xa84678c9b905da 0x210c31b87cf11da) (w 0x1f9c1ee8cb30a66 0x19944258611176a 0x8a442482350c56 0x211409685d316fe)) (q (w 0x18442fc412d832e 0xa545ce85d39096 0x2dfe2f781970682 0xa6c5858ce71189) (w 0x17dc2fc80c30542 0x212c45d861100a6 0x65c31582470cca 0x20fc3c687ff042a))) (q (q (w 0x2dfc3f381f30b32 0x17bc11882350452 0x207a45dc84504c6 0x15744a383ab086e) (w 0x1f3c5bd81a900e2 0x212431986351086 0x22ee131812d1176 0x18dc31a8c691085)) (q (w 0x23b4678884a918b 0x1f9c150862b0cca 0x1f3c0cb85ef0f6e 0x23b41754947918a) (w 0x1f9c0d48341052a 0x212431988a51086 0x8a411a8231128e 0x1ed445d88c50f9e)))) (q (q (q (w 0x22f44a848a5908a 0x98c31a87cf1177 0x2dfa5bdc8a504fa 0x8a40cb87b7118a) (w 0x21244228231046a 0xd447364bb596f6 0x18ac332884b0c22 0x2ed43f38c699092)) (q (w 0x229413f884716f6 0x21140cb8231046a 0x2dee0f58b8c914b 0x16ac5dacbe70f69) (w 0x212c464866504b2 0x32ce2fc860f0c22 0x2d5c2cb80570669 0x1ed41a581f31a3a))) (q (q (w 0x16ac1178c1d168a 0x67c19288a5042a 0x2d1642282a11182 0x19944a38b7b1095) (w 0x32cc07a8b450c56 0x230434b819f004a 0x22940cb82e50542 0x211a07ac5ef108a)) (q (w 0x212c2ac8a7d0ade 0x17e46598611033e 0x7dc2ca462b8bde 0x19d42f5866d0b56) (w 0xee42b78573108e 0x1ffc10a8be90ab2 0xee6421883f0f1a 0x16ac34bc61117b5))))) (q (q (q (q (w 0x17bc53e85eb1096 0x16ac60e8bb4928f 0x67c4a3884718d2 0x18ac14d82a50772) (w 0x1f3c31b88c51086 0x2294192819701ea 0x211207ac5ef108a 0x4e419943b9969e)) (q (w 0x9643da81f31a4a 0x211c4408559033e 0x210c2f586030a66 0x20fc3ff82150772) (w 0x8e41a488a5108a 0x207a07ac0f50456 0x17ac31841399136 0x210c452823906d2))) (q (q (w 0x211c53e884a8773 0x16ac2fc8bdf0c22 0xee41a08b7f052a 0x17bc07a87e70f6a) (w 0xee642288430a66 0xda461d8c911c85 0x2e6412c8d2b0692 0x17bc40081910772)) (q (w 0xee645280f50fce 0x18dc3db834904d1 0x1f9c2f781970772 0x137c41740f581ea) (w 0x16342fb845508be 0x18444a2865709d2 0xee61b1876284d3 0x211431b8b1b04d2)))) (q (q (q (w 0x17bc5ce884b0c22 0x14cc658859484d3 0x2e7413488430bd6 0x3d40f5822b045e) (w 0x4b442281970bde 0x6a470940f5914a 0x1274484422b8f6a 0x6240d28ae504d3)) (q (w 0x10244aa870d052e 0x7fc3f386e711da 0x1ffc10a81eb0456 0x18d43e7883f0f1a) (w 0x3d442486331086 0x308409c89088457 0x34ac14bc7b50352 0x229409681910456))) (q (q (w 0x220442186350f9e 0x8ae07a88490c66 0x34ac464860f0e65 0x2204115884b052e) (w 0x1f3c452812d0322 0x212431988430c6a 0x4e42ad422b81ea 0x230209cc1a91842)) (q (w 0x19b214bc341052a 0x19d405d80fd00a6 0xbbc1758a3d0b2e 0x1f9c47681f3118e) (w 0x6a409c8573052e 0x8bc4258d2b0f6a 0x17ac2e685ab0472 0x210c3e7822b108e)))))) (q (q (q (q (q (w 0x3d442486330c6a 0x1e343ff82150322 0x22940968845107e 0x3f6150833481eb) (w 0x37d2096c2831659 0x4c423784190f7e 0x7cc1234139802e 0x1f6a115c7f310d6)) (q (w 0xd2c0c442979a22 0xd34690814c893b 0xdec07b8303060e 0x19d226fc14f06fa) (w 0x52468883310696 0xbb46818d648b1b 0xa7e14f858d0296 0xfee1fd820b0b51))) (q (q (w 0xa7a2c6c22305f5 0xd34183807d0102 0x137e1bd837d09be 0x2c1a022c0450221) (w 0x75c45146039a76 0x364a315c20904ba 0xf6c4d040d181a2 0x43a318c10d021e)) (q (w 0x1e0a050c1110142 0x26a412c810f84fe 0x2fdc41246e7855a 0x1ed640e882b104e) (w 0x210a3ffc163132d 0x3044251489b921a 0xecc70e48a58a4a 0x107620e8c00918b)))) (q (q (q (w 0x231e055822d0421 0x117c41d8b73106d 0x36441bd490d8bf6 0x265e1368828928f) (w 0x29e0a980a71179 0x1fe24d0c0711c09 0x158c2f64a3d924e 0x282626e8a088ac7)) (q (w 0x10da58dcd391729 0x229a5a2c3890716 0x236a0e2c1c51c4a 0x14b446f852b0f7a) (w 0x334433347bd9952 0x2d3e455886e914f 0x3242570c51315c1 0xa0c6474b738676))) (q (q (w 0x2dfe0cb8b9a96f7 0x223a5cdcc510751 0x2dfc2e84bb58962 0x3c24f4bdb980e) (w 0x2ac01f8170893f 0x23426e4171815a 0x30462a78e369803 0x18820ddc1bb0389)) (q (w 0x144c56c41c58746 0xdfe1d2837e8a27 0x36a228cc41f0a31 0x3c2324621801e) (w 0x44e0b6811288cb 0x269a4e9cca913a5 0x249c1e24ad99952 0x2b42534ca69183b))))) (q (q (q (q (w 0x6740084ad1873a 0x61e0bc81868023 0x173a542c5451509 0x57c25945cf97b6) (w 0x12ce1c28d6e82bf 0x365a069c38501a5 0x8746bd4bdb82f2 0x28260068a089843)) (q (w 0x2b421bfc39906fd 0x5844ef4ad1874a 0x4e615c813898a3 0x2bda634ce310299) (w 0x3b2647c12f009e 0xefc1d44cb38106 0x24a611c892899a3 0x334a20cc4190c19))) (q (q (w 0xd9c62e4cd38126 0x9945424cf186d2 0x13c0108a3099f7 0x331c511835b0043) (w 0x342e1bc8af713c6 0x2d02684c2631a11 0xecc70b435786ae 0x212444d85589683)) (q (w 0x243447e4d1d9086 0x253c31548fd8bf6 0xb6616c8782921b 0x2efa486c90d1649) (w 0x37fc2f245d58baa 0x170e5ba85c30bd6 0x2efe39f80e90f99 0xa3a69cc3190e6d)))) (q (q (q (w 0x4ac3f140a98152 0x8046954d3b903a 0x329c711814c8403 0x240078096994f) (w 0x35b608e87569acb 0x39ea5facbf51079 0x20bc40f88451962 0x35be1618a309963)) (q (w 0x1cce42388810e65 0x1f626bdc30b0f89 0x13c42364d918616 0x364e095833288db) (w 0x232a2e1c5c3112d 0x221439e4d978616 0x20c4144da99052 0x1d641b187f49beb))) (q (q (w 0xa0c08748ff91fe 0x26c64d88260821f 0x139a6ffc26b0e35 0x16a25b2c4e516ca) (w 0x21ca608c5a31822 0xccc19a83510542 0x384670888289c2f 0x2f1c70cc0fb0fa9)) (q (w 0x2f1e25184a10eea 0x19d26e5cdcb0a49 0x73c32d8a0f0446 0x61a70ec37b06f2) (w 0xcbc02a8e25842e 0xf3c165432f8662 0x36c11081408597 0xe5436086890cfa))))))) (q (q (q (q (q (q (w 0x88611d86688283 0x2bf21cac4150a0d 0x222c2968d4f1406 0x1a260ac87668a0f) (w 0x5644f2875d1ce1 0x3722717c9210d12 0x25443eb4dc980f2 0x319e1d98c669c63)) (q (w 0x3461a280d10681 0x6540cc8ca90525 0x1d9c3ae88da9c6f 0x388e6528e229c87) (w 0x1d72744c34f0ebd 0x289c3884e8b82b2 0x3a360a580fb0f96 0xcca747c4b71239))) (q (q (w 0x14d42fb4e9183e6 0x3a5620784d09d27 0x1f3274bc1610e35 0x34bc4374dc59b8a) (w 0x1c9c0b08d729a5f 0x1e7442a88111326 0x20c0ac8b309d33 0x3a7641c876d1d37)) (q (w 0x36420f6c1ed0e7d 0x1da274fc3791992 0x3a860ac876d111e 0x352a751c1591aa5) (w 0x36f2539ca73032e 0x29cc287822f06d2 0x352e1b48197173a 0x36f61b481971739)))) (q (q (q (w 0x20c4f28b310ed5 0x38d42698be51ce2 0x25ac0768e9d04da 0x174009811509d2) (w 0x16ac1178d9d068a 0x29cc28787731b7a 0x20d2269c19906d2 0x20aa3b9c83718ce)) (q (w 0x454269881d14c6 0xda46de822f068a 0x352c539850f09d2 0x18d41b48a7d0c6e) (w 0x2a611980a8845f 0x2942119c3d90a59 0xdec10d80b7058e 0x2de09f813d06f2))) (q (q (w 0x16a210dc3190e59 0xb1e104838f0716 0xf6620484110b25 0x134e0ea81cd0ab1) (w 0x25ae3f785330fd9 0x1f3a528cbc90fad 0x144c4d54a7393c6 0x2b2426083a89793)) (q (w 0x2c1c301828a8983 0x367645f87be9593 0x225a6deca031339 0x2fa244bc5c1154e) (w 0xf744bf4aa79166 0x3a760b0872692ff 0x10c2752c45f126d 0x67c60985d91272))))) (q (q (q (q (w 0x24e622f8ab28863 0xdf243ec09310f9 0x98c1808ab39242 0x30e417f4ea784be) (w 0xbfa754c1bd055a 0x2d9421b833d0072 0x6f46b580930c6a 0x35142d688669d57)) (q (w 0x280464b4ead8b2e 0x21b45ee81611782 0x20343cc88610e4a 0x321c1d484771d5a) (w 0xbfc01e8337077e 0x18dc13181eb001a 0xa0c0f0801d1872 0x7fc75480110392))) (q (q (w 0x21f4049825f1ad6 0x72754c1bd0c6a 0xab40878c871b06 0x1d342cb810105fe) (w 0xdf41bd83190692 0xfc47548d9f10d6 0x7ac7538eab07ba 0x6f412f82631ad6)) (q (w 0x360e31a887d0126 0xf741be83011d55 0x213c4298d4502c2 0x35ac0f5872110b6) (w 0x24c0de825f04c6 0x360c31a887d0c6e 0x89459b83ea8e43 0x1da2427c547081a)))) (q (q (q (w 0x150c2998ce706be 0x5dc0e6884f0b2a 0xb24124824700a6 0x19ec366873a966f) (w 0xd0414a85fd08c6 0x5e40f5859103ea 0xdec1a4837d166e 0x1dc6b941f58706)) (q (w 0x1e8439dc7290d9b 0x24841c181f510b2 0xe0e40a873a83eb 0x7bc1a08463161d) (w 0x14cc6a284d303d6 0x335438a872308c7 0xd241be82c90706 0x7d44718e4506f6))) (q (q (w 0x7d626481151242 0xe1c67384630705 0x165c2cc82150a8e 0xd241a281eb0422) (w 0xb941be837b0592 0xf744908e4501da 0x6c17281f516ca 0x18d439080ed0c6e)) (q (w 0x281c2ac41f58846 0x35142c9823f0b56 0x1c8c29989fb07ba 0x98c4c9826b0e52) (w 0x1c84076863703ea 0x9ac36641f58c6a 0x1e6439281610423 0x3b40fa880d10a2)))))) (q (q (q (q (q (w 0x30520facc430e42 0xc644aa4215811a 0x211444d8b3a89a7 0xfc3d946cd908e) (w 0x54c5b189e515aa 0x1c560fa8635011a 0x164a390c08d1bc5 0x1d1a39dc5331416)) (q (w 0x396c3a448e39cb6 0x282e72d874c940f 0x4544718a070e76 0x231a39dc3dd068a) (w 0x10c401e48c79c76 0x14cc4fd873b0756 0x4544718a071416 0xd2431a8637068a))) (q (q (w 0x9040a744319992 0x21a43a58d4501d6 0x10c44a3886f10c6 0x1c8404689fb07ba) (w 0x231c49586350c6e 0x1c843d9816d01da 0xc643984431811a 0xdf418082ff055a)) (q (w 0x35dc61c828104c6 0x5b421881bd04be 0x10c604687210f66 0x3004390c5c513f5) (w 0x18dc56a84310e63 0x1c540fa8635042a 0x231c4ee8cc88863 0x3ab45c8473b81da)))) (q (q (q (w 0x35dc14081eb16a2 0x389c39d8d6b04be 0x23404d8295055a 0x171421948e38c6e) (w 0x1cc631b87308b8b 0x277643383630ed1 0x21b45da8bc117bd 0x206442e8462940f)) (q (w 0x1b345038533138a 0x21cc28186b688c7 0x140e435876f1092 0x140c164846313b9) (w 0x35ac0768e271992 0x171c471833d0672 0x85400d87150862 0xefc1f8891b0c6a))) (q (q (w 0x7d404689fb005e 0xbfc14a80070012 0x10c601c83010076 0xce45ce8c8700b5) (w 0x7ba231c5d70e76 0x1a746a283170626 0x2154437886310d2 0x301402d45039022)) (q (w 0x140a2e3cca915b2 0x321a231c23d08c6 0x3b46b5825f066e 0x1ecc0a985c708c6) (w 0xe417f82ad0862 0xeac1df803b005e 0x246c10a86350036 0x23418089fb07e2))))) (q (q (q (q (w 0x10c6003800903ea 0x10d2231c8e505b1 0x2344fd83dd0862 0x10c6003800903ea) (w 0x36ec281ccfd01d9 0x1c54398837d04c6 0x1c10a8431011a 0xd6c6a446cd8012)) (q (w 0x1e743b680f3029a 0x22ac0a5881110aa 0x35ac1a280ed022a 0xd240b8806f045a) (w 0x2d8c1be837904c6 0x2b840038431011a 0x5c2037c6350d9a 0x2b6411d8b6314a6))) (q (q (w 0x10c4046806f1802 0x229a037c0070c6e 0x149c0a98c0114f6 0x1bc28788df02da) (w 0x882037c6cd0862 0x98c1a480ab18fe 0x1ecc0a9837d06f2 0x6f401689a3118e)) (q (w 0x10c43668ae100de 0x18d4003808d042a 0x1be004800703ea 0x17f42fc845f06a9) (w 0x2c2cf82d282e3 0x10bc2018d7d0d4e 0x161c003839d077e 0x153431a894900de)))) (q (q (q (w 0x7942c2863703ca 0x178474c41f58c6e 0x9240f585a50b56 0x264421a8a3500e2) (w 0x334c1ce83bf01da 0x25242c285831c92 0x84210ac56d0c6a 0x1c8c4048795109a)) (q (w 0x20c462988588443 0x340211dc5490a86 0x345ff858703c6 0x1bc0038637042a) (w 0xd5401a8ba286ab 0xd560378637042a 0x10c638d8d550e55 0x21ec10845838e52))) (q (q (w 0x8ec110858310f2 0x345c50281530b0b 0x178c17f829518be 0x10d435380310066) (w 0x15342b6800d1592 0x7d410a8d7d0d42 0x18d431b894900de 0x1a9e1aa887d01da)) (q (w 0xa5421a84951909 0x35f42b68ac90b0a 0x252403781f5042a 0x21f407686350c6e) (w 0x125635388bd06aa 0x1c4ab89eb11e5 0x54c50280a68d4f 0x78c14a86a70b0a))))))))) (q (q (q (q (q (q (q (q (w 0xe42c383a905fe 0xefc01a803b005e 0x35f4076806d092a 0x8541aa887d0d42) (w 0x25240378007001a 0x15342b686350c6e 0x15bc677406d83ea 0x29e0b087230e56)) (q (w 0x7d618089931565 0x35ac12f81ff04f5 0x7d40768093037a 0xdf4053837683eb) (w 0x21cc725886a814f 0x18fc510421590ca 0x85447e8611107a 0xa5419b8c87014e))) (q (q (w 0xeac01c819305fe 0x7fc21a82630526 0x35ac43e801d04be 0x1bc31a8093037a) (w 0x1c92053c1f50c6e 0x58413dc72317ee 0x1e646b943559d2e 0x9ec5fb8077101a)) (q (w 0x84438d42218442 0xd5411087890ff6 0x29c11d899101da 0x88631a806f0c6e) (w 0x8843d08d9f0705 0x29c11d899101da 0x24aa110c06f0c6a 0xcc49e427b8062)))) (q (q (q (w 0x88414a827b05fe 0x6ec17f422183ea 0x153c46c89e48377 0x16945ae8153117a) (w 0xd244f5833906f6 0xd564c8800d000e 0xd141ee811512e9 0xbc0f444958b52)) (q (w 0x160a0f4cc11086e 0x7a42cf8b9d00ee 0x7a60f5824900e2 0x38d424a87a10705) (w 0x24840f485a50b56 0x264407681f500da 0xab414a823b051e 0x29c110835505f2))) (q (q (w 0x1bc31a86371292 0x88603b872683d3 0x29c0f4827b0375 0x160a053c63703ea) (w 0xd241a2811519aa 0xa54490863506f6 0x75c301859f05fe 0x106c492828b0806)) (q (w 0x17b42f28263046a 0x1c076827b13f6 0x1b6053806d00de 0x24c26e86370e41) (w 0x6ee053806d10fa 0x6ec71b8a3900bd 0x97c6b584dd0c6e 0x21f4049806f037a))))) (q (q (q (q (w 0x211a036c0a700da 0x29e3a083191156 0x1e7410f84831cc9 0xdf4323886f1022) (w 0xc64324888502d6 0x1eea0b5c525081e 0x2f7c571844b0d7e 0x1ce43a584eb1992)) (q (w 0x103c0b5873f0e5e 0x1bc11d80a70a4a 0x2b8a053cbf30ffe 0x29c43187470632) (w 0x218a053c7ff17e6 0x1454504416b935e 0x352c307811f1796 0x38cc32388570692))) (q (q (w 0x23418c888506f2 0x1a1a0ddc0a700da 0x223c1d884110c26 0x1d2c0f4ca2117be) (w 0x6ec39f87390e9a 0x29c28e823b0136 0x108c037816b00da 0x2f7c20886868377)) (q (w 0x1ce43a584b5095a 0x5ac0dd84b703eb 0x1bc211823b0136 0x5ae03680a70a3a) (w 0x1ce43a581f503d1 0x367c667815d0e7e 0x8ec053851d02d6 0x108c076806d0136)))) (q (q (q (w 0x37a2053c06f0c6a 0x103c10f82670c2a 0x191c324848307a2 0x20bc292837906fa) (w 0xa246d6416b9076 0x36e402d8d7d0b3e 0x2b64017841b0806 0x27ec26e84351952)) (q (w 0x1b4046806f000e 0xbe31a8949014e 0x212402dc90f12e9 0x3254278876e814f) (w 0x29c2588a211b3e 0x27ec21a83ab07ba 0x29e037806d011a 0xc0417f82ad0b8d))) (q (q (w 0x20bc0b184b102d6 0x137401f8101014e 0x1b404684350076 0xbc31a80ed00de) (w 0x27ec37687b28077 0x234003803b02da 0xee036802f007e 0x44c05481950519)) (q (w 0x3342053c16d015e 0x11c01e8b030922 0xa340ca81d70086 0x29c08080af0152) (w 0x10e006808d007e 0x1be422583b910e9 0x8940c4867d0d7e 0x15bc5ef88790822)))))) (q (q (q (q (q (w 0x2e7423b894713ba 0x22842cf81770752 0x7ac46382470b16 0x75c01e83bf18ca) (w 0x404076828d0392 0xb241a48e6b0476 0x98c1be89fb06f6 0x54c0378635000e)) (q (w 0xfc01d80a70086 0xbc006806d011a 0x29e1148c64808f 0x29c1468195008d) (w 0x98c1bd834913f6 0xec021815300de 0x27ea01dc02f00da 0x8b41a24043883a))) (q (q (w 0xec0558043046e 0x23401f806f1b72 0xbe31b802f00da 0x17c17f83a518bd) (w 0x35ac3ff837d0602 0x360412f82631aee 0x31d403784350072 0x1b4046802f037a)) (q (w 0x29ac1d18c7c8073 0x1c5ff803900be 0x18dc12f8d6b001a 0x23401781bd18ea) (w 0x17a01cc06f00da 0xee0b6888b0dda 0x37f462f831d05fd 0x20cc7308a208087)))) (q (q (q (w 0xec021819b10b6 0xfc31a803d0756 0x97c6bb80390202 0x6f46b58c751b02) (w 0x1b4046806f005e 0xbfc31a82be805f 0xee003836a8073 0x10e00380911105)) (q (w 0x6f40ff827f04b1 0x1b65ec8b62808f 0x280c2968b7111f1 0x54c0048637140a) (w 0x24845b1868913ca 0x29e0ac86e48123 0x23401f8113015d 0x1ac5fc40a9801a))) (q (q (w 0x4c0448113015a 0x54c04880a9014e 0x1a2449089e516c6 0x10fc0d182ba80d7) (w 0x1db41d9890917be 0x14e44d387691d42 0x295a048c75b0ea2 0xf8c0948cc3157e)) (q (w 0x2443b58c2317ca 0x1d943448a9d1b3e 0x2484501875f0ea2 0x27940a9852d0952) (w 0x242c3b0409196c6 0x54c2968e470952 0x2a66cf875d0ece 0x3a8c4aa86330ed1))))) (q (q (q (q (w 0x1ac0a9852d0952 0x3ec054875f16c6 0x27945b1806b0eae 0x165a054c75f1242) (w 0x64c4d240ab884a 0x191c23e8654815b 0xddc52186c10c32 0x1e8a057c5e10aea)) (q (w 0x5ae18983170c82 0x195a0ddc5d90169 0x1d443b285d91486 0x190c2ba8ce103aa) (w 0x147c308875b0eca 0x75c28f89b883af 0xb1469341d78ec6 0x19146358577120e))) (q (q (w 0x1afc0b585b90c22 0x1d944a280b50b6e 0x184455a875b0ea2 0x1d8c25c84bd03d3) (w 0x6ec32141f583ae 0x6ee30881d703ea 0x1bac29a84590bed 0xb242dc89070cfa)) (q (w 0x1d443b28945016a 0x7543088ab50eb6 0x184444786470c86 0x23fc62d875483af) (w 0x54c0b687090422 0x1cb42fb85310a5a 0xf3c0f484bb08f2 0x12a44a280b50b56)))) (q (q (q (w 0x1d9455a876b03ae 0x1844325875b0ea2 0x18dc3b441d78376 0x254432987570e02) (w 0x5b4384827906f6 0x6ec0eb879302a6 0x276c0eb41e98c22 0x7a410d89b90952)) (q (w 0xc2c51141bb8376 0x7a672685a483af 0x2b940d282690c91 0x14aa0fac56f061a) (w 0x185c74942299c86 0xf8c33c83df0dd2 0x31043cc422d87ca 0x340a11bc17902fa))) (q (q (w 0x1d60a7814b00ea 0x9a60bc817d0b29 0x1e6a145cce50a49 0x3482146c4f308ae) (w 0x3224729428f8622 0x2ef215fc20903d2 0x267429543118756 0x33dc0a7435591a6)) (q (w 0xec61b78af886d7 0xefe3a6815d06f9 0x1d340ae89bf0edd 0xefc1318b0710e6) (w 0x1d340ae87c1169e 0x1d321dfc74d0632 0x1d3220ec7c11c0e 0x9041b544918632))))))) (q (q (q (q (q (q (w 0x17ac2d580eb029e 0x22ac1be886f04c6 0x21ac20e882b0922 0x1f043a6815d077e) (w 0x21bc68d8728877f 0x216c131826d04d6 0x10761df87c1102e 0x21643d08e710705)) (q (w 0xefc3e0881710b6 0x10741bd8d5f083a 0x44c51743839b3e 0x10760b68d4f0a5a) (w 0x19d463481170cd9 0x1bc04c4117860e 0x212460a849f1a8e 0x21cc08b87db0706))) (q (q (w 0x175c3b7835f06c6 0x1c44558cc90592 0x20c415807f00f6 0x367c13688151ae6) (w 0x1be3e088590f42 0x340c0a586851b4d 0x21ac11581cd0cea 0x1bc3f9834d182a)) (q (w 0x1c44558cc90592 0x20c415807f00f6 0x367c13688151ae6 0x1be3e088590f42) (w 0x13ac05e866d1b69 0x10cc1ee89c709ae 0x111c3f988870256 0x1fc03d80711092)))) (q (q (q (w 0x20546b980831056 0x1e841c18d9f04da 0x3372115c7c110b2 0x12463518189039a) (w 0x12560a580bd09ad 0xf742488a470cf2 0x371a248c58b0866 0x20ec6cf849f824a)) (q (w 0x17842c784d48977 0x754278811d048e 0x21ac0c48365039a 0x332416488490922) (w 0x1fc03d80711156 0x20546b980831056 0x1e841c18d9f04da 0xc9435987c110b2))) (q (q (w 0xd7c3b741cd8456 0x7566cf87c11992 0x7540e684ab13e1 0x19ec41d8849088e) (w 0x12ec694807f00f6 0x9b440a8d7300de 0x1f0442c83831b3e 0x49424a406f8f42)) (q (w 0xe0c2588848839b 0x29542778ac083ab 0xe0c6cf88490a4a 0x103c229839307a2) (w 0x1b3c36d81d50a4a 0x34a433680050dfa 0xeac211809b1092 0x1fc03d806f086a))))) (q (q (q (q (w 0xe0c6cf88151ae6 0x8ae3e088590f42 0x8ac0ea80f30949 0x1dba115c4350756) (w 0x1b7c002807b1482 0x20543d084670db6 0x21aa002cd9f0f82 0x2c1c2f58241115a)) (q (w 0x13bc2658873029a 0x3cc07c847b000a 0xf743e084a50942 0x98c21a83ab0866) (w 0xe0c6cf88490a4a 0x754115806f10de 0x1c4598876e800b 0x287a0eacd9f000a))) (q (q (w 0xd241ad8d57052e 0x205c42c88150f42 0x262c514422b8f82 0xc0405080c70192) (w 0x38143f9822b0d1e 0x75441d876f0232 0x23436a83bf1092 0x1f0440a8d730112)) (q (w 0x53c07188590f42 0x14038814d022a 0x2d82050c3831b3e 0x20ec43988dd0636) (w 0x205c42d84f113da 0x212425485250f82 0x2843b783831b3e 0x35cc0a68263022a)))) (q (q (q (w 0x20543d0800500e2 0x21bc6cf87c110b2 0xd6c63b400580de 0x1404533867f01b2) (w 0x31c433c866d0d82 0x330c1e480270872 0x28608c80b904ca 0xd8c32c847f0281)) (q (w 0x2c1c51640c9941e 0x10f421c80c910e6 0x139c27484890a4a 0x1fcc05083dd09ca) (w 0x1dbc08e8e051076 0x98c13381150172 0x20c5bc8d73029a 0x20543d080051056))) (q (q (w 0x212408287c110b2 0x26c1df83831b3e 0x842002c06f10de 0x1f0442c88150f42) (w 0x1600287291b3e 0x1be5648def14f9 0x246a050cdd70fb5 0x395439440c98126)) (q (w 0x36640b885b1ce2 0x113c394808f1431 0x367c06c88490962 0x277c39440d9800a) (w 0x20ac22088491ce2 0x205c42d80fb01b2 0x18dc3ed40d99b3e 0x36643780d9020b)))))) (q (q (q (q (q (w 0x2bcc37f85df0c3d 0xdf473a87f30696 0x205c42c87a10632 0x1d346cf864b000a) (w 0x1a0a06cc86f01b2 0x46642c87a106de 0xc5c0a0c4110b79 0xd2c08c837d0bc2)) (q (w 0x46642c87a1069a 0x1fcc6378c8318b5 0x1440b856f0232 0x192c6cf83490b16) (w 0x3644a4886510de 0xdc01888a281b3 0x53c010814a806f 0xc2c0824021902a))) (q (q (w 0x1fcc439835106f2 0x4662b28bd6820b 0xd640028da504b9 0x1fcc439876f0236) (w 0x7540a98acc83ab 0x54c4d087f310e6 0x10d20eac7f30ede 0x2dfa115c25f0ac6)) (q (w 0x219214bc1ff045e 0x2f2c307863718d6 0x84176431b8bae 0xc6c3ed8e7301d2) (w 0x24141a7835b052e 0x1ca4738874d0ede 0x1e8406c837d04f2 0x1440b885b10b2)))) (q (q (q (w 0x36c2010c3490bae 0x2ffa06cc46101e6 0x19e47b843300ce 0x205c73a88cb0fe5) (w 0x3a61858d9f000a 0xa5e6cf8d5f06f5 0x1afc37f8df910c9 0x1f6c0c4867d0c6e)) (q (w 0x20543d08951062e 0xdf41bd82c910b2 0x1dbc27e835f1b3e 0x103c14b864b06f6) (w 0xb6214bcd9f0a4a 0xe417f8193032e 0xb660048101037a 0xa5a18dc6370005))) (q (q (w 0xf4454242978962 0x15a4484886486cb 0x2ca421a819f0756 0x113c4158729011e) (w 0x34aa1c1c0050882 0xefe12a80330006 0x10d40f580ab1055 0x21942ad83bf04ba)) (q (w 0x140ee85610e0a 0x17b42b685eb0b56 0x3622055c38310de 0xefe1ee83ab084a) (w 0x28643286370141 0x7ac2cb83bf0ab6 0x16ac00280ab04b2 0x15b4583886b0bd6))))) (q (q (q (q (w 0x98c1c1886f0bda 0xb4444a40ab852e 0x191410f83cf0972 0x35a2212c3790c92) (w 0xc2c3ed8003005e 0x10240508553084a 0x96412f81eb0b2e 0x2ac0cf81cb1852)) (q (w 0x17b42d5886b0ada 0xe0c43785eb160e 0x1442c88150f42 0x28614b82631b3e) (w 0x113c4158c330e51 0x4ba055c0050882 0x21ac4df88cb07c6 0x1e84074830b01ee))) (q (q (w 0x4be02b8d9f102a 0x53c097831b0fb5 0x1b5421680b1029a 0x23c043808b1056) (w 0x2844398d9f000a 0x12e4292412f80e2 0x11240c48cd90d7e 0x280443b8271089a)) (q (w 0x6f40df80028707 0xd2455089e2837f 0x230446583790fe6 0x67c0df87db0616) (w 0x14131812f04be 0x28443983830e52 0x205442c8d9f052e 0x1445c7412f8f42)))) (q (q (q (w 0x193c5508597029a 0x230417780f701e2 0x2b740e981cb0c8a 0xde43f98349043e) (w 0x3a4185886b1196 0x8f442c88150f42 0x3a66cf8a01000a 0x6fc12f808b0635)) (q (w 0x4bc1df80e90fb6 0x1e842eb83830e52 0x367c0028859102a 0x284439829704c6) (w 0x21ac15f810481d3 0x7ac2ad859710ca 0x9741ee819f0ace 0xeac047843304be))) (q (q (w 0x177c055882b0e52 0x21bc220844f0bba 0xa5c13180a101d2 0x31d2050cd9f000a) (w 0xca417640ab8382 0x2542074c14b06f2 0x69c07d830b1cde 0x18dc082cd9f0fb6)) (q (w 0x216c46d8d5e825f 0x69e0508849102e 0xa5e32d8d13123d 0x752082c2e50209) (w 0x4bc4a48005057e 0x149c21a8a2a83ab 0x233c55b825107aa 0x170456c8b0712ae)))))))) (q (q (q (q (q (q (w 0x143c6f6431b9292 0x2e442f2896915b2 0xc6c2f5828304fe 0x205c00280a11092) (w 0x1d32194c12f10b6 0x216c25489cd123a 0x2844248d9f102e 0x2e4448a8904877f)) (q (w 0x17b41418d1300be 0x236c3308a3507aa 0x17341df85271312 0x216c18d83290b96) (w 0x21240978d9f102e 0x4143ed80050142 0x9742cf8c0680bf 0x9e4394808f1116))) (q (q (w 0x212428b8bdd04c6 0x17c43780050142 0xc6e2d5812f10ca 0x216c4e684d30e99) (w 0x21940508849102e 0x2a92194c4a9025e 0xc6c29383290836 0x17c43780a11092)) (q (w 0xe8c537831b825e 0x28442485270652 0xcc202fc05f10de 0x24140908e85016e) (w 0x4146cf88590fe6 0x19c13040b78ede 0xe8e0388b308243 0x302c61d44259b3e)))) (q (q (q (w 0x10cc21a80670242 0x2dc2128c5b005e 0x13a4287876f1076 0x21244a4831b00be) (w 0x1f6c09780050142 0x841bc405f820a 0xc6425b811e8043 0x21246cf802080cf)) (q (w 0x39c43a640218142 0x205c42d83191a5e 0x17c41580a11092 0x172c56c41218bae) (w 0x21aa212c39d0637 0x20ac4a4889713a2 0x1dbc274812f00be 0x284424850f1076))) (q (q (w 0x86090802080bf 0x2124293805f10de 0x10941df405f8142 0x84437805f025e) (w 0x1ca46a7874c8043 0x85461e82790632 0x12a401080a11092 0x840ea812f10de)) (q (w 0xd8c28c8bc480bf 0xe7456c85ab0ede 0x84439812f077e 0x2124295805f0243) (w 0x316c435405f8142 0x69c41d8995016e 0xca41ce850d083e 0x17c274812110de))))) (q (q (q (q (w 0x25240508849000a 0x17e0108873025e 0x844398d9f052d 0x212402f852709d2) (w 0x844398d510142 0x1fcc15f8214816f 0x25246cf80051596 0x2dc437802110e6)) (q (w 0x1adc3b74121825e 0xafc435852709d2 0x25240508849000a 0x4bc02f802110e6) (w 0x1dba02fc0b710de 0x7ac12e80711c0a 0x17c3f988cb0762 0x484131827304ee))) (q (q (w 0x21cc6cf800510b2 0x41405b886f0042 0x8625b84a4800b 0x1ae414e845d0bf9) (w 0x2abc37986f50cda 0x88c0e985db0b7e 0x91c1e680530046 0x16642068c13049a)) (q (w 0x323c0a5405f8a66 0x2de31980048143 0xde2082c6111cd9 0x14cc5ac41219af2) (w 0x13ac27688f0825f 0x3f452f85fa834f 0x1e43e541d38542 0x3bc3ec41d58e22)))) (q (q (q (w 0x143c5b640ef8e96 0x117c25b873e842b 0x370214bc4a5094e 0x143c271429d8aa2) (w 0xec621787ca8653 0xefe2c383d51745 0xcc21e6c50f11c1 0x198a1a9c3530536)) (q (w 0x106c21744498bfe 0x11765828004889b 0xbda10ac5170429 0x391a17bc7f11162) (w 0x2794490868902a6 0x2ba233cb6308c3 0x33bc32385770c9e 0x33b21b9c37306e2))) (q (q (w 0xddc1898317151e 0x2bcc30d86468913 0x13cc360848906ea 0x2a421f83731286) (w 0x2f843a8875b0eca 0x101c72389c302b2 0x3a2c73889cd1836 0x1a240a9806d0952)) (q (w 0x1b65b189e51242 0x44c142809101d9 0x2734203841f0bd6 0x353c5ec84e915fa) (w 0xd543b889c311a6 0x54c74581591ce2 0x2d8c03689e50d12 0x1a04034406d9242)))))) (q (q (q (q (q (w 0x88c026809d01b6 0x4f432d8a0f08ae 0x13e454d837b027e 0x3cc52d8b3106c6) (w 0x532026c11d0296 0x88c2dd40698106 0x5840ae87068123 0x5ec0bb82f0813b)) (q (w 0x117c30885f681b7 0x13dc2db8654827f 0x4a41f284d686e7 0x36609280d886eb) (w 0xf963f889f70fd9 0x73c1508303065d 0x101e13f8c48865f 0x1220fc0830ff1))) (q (q (w 0xacc00244898c6a 0x124631280048567 0x1224ac6230009 0x17bc31644bb8c1a) (w 0x134e2f7862e8997 0x14fa26ac8bf0009 0x181c00244f38bde 0x1436304800489ef)) (q (w 0xaf228bc6050009 0x11a400242bd8bde 0x11ce2f7847288d3 0x1223ac5ef08e9) (w 0x182c002446f88de 0x14e62f786388a3f 0x1229fc6010009 0xae400242b7856e)))) (q (q (q (w 0x156e2f789628573 0x25222b0c5ef12ed 0x17bc4b245638bde 0x7160e280048acf) (w 0x2b5a2b4c5ef14dd 0x17bc56145758bde 0x160e57f80048aef 0x2ac22c2c5ef1589)) (q (w 0x17bc54645878bde 0x144628880048b1f 0xb822dec5ef168d 0x2c9c00242e18bde) (w 0x17662f78a7c8b8f 0x217a2ffc5ef18c5 0x17bc5ce46018bde 0x181e2f78b1c8c0b))) (q (q (w 0x2b52304ccbf0009 0x33cc002460b8bde 0x185e2f787b68c1b 0x30f2311c5ef1c65) (w 0x17bc6a646258bde 0x83e2f7820e8c5b 0x144a28cc5ef0a31 0x17bc26645138bde)) (q (w 0x18be6128004899b 0x12319c5ef1c01 0x17bc3cf463592b2 0x19062f78dfa8c73) (w 0x12327c5ef1669 0x19400241398272 0x173e2f785ce80cb 0x1ed2314c5ef0c51))))) (q (q (q (w 0x17bc55446538bde 0x19862f78d1c8cab 0x2dfa20cc4190009 0x17bc5b2467f8bde) (w 0x1a0e2f78e168d03 0x23f2037c5ef00dd 0x17bc11d46858bde 0x1a1e6ce80048477)) (q (w 0x2f22350c5ef1c41 0x17bc21046a78bde 0x1622480048843 0x1fc2224cdbd1a9d) (w 0x336c1a245ef9162 0x39ec3e545c78b8e 0x1ae629985948d67 0x1652366c825104e))) (q (q (w 0x20ba367ce7b1956 0x1acc3eb46d58962 0x1b6e31b8dae8d67 0xc3a36fc56f1825) (w 0xa846d3430f8896 0x1bd64d685768ddb 0x1bf64de84870ae9 0x140432183c90be1)) (q (w 0x85c2f6867d0ada 0xdec2cb859304c6 0x199c4b0834907ba 0xc5c1cf848f090e) (w 0x13a4254811f0626 0x73f 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,126456119214177),(2,9335115480016474161266),(5,1026919682631073927),(8,8412526041763293757582),(10,1026919682631073939),(12,657604719695413264),(14,1080966727188471920),(16,4697825302),(23,113812004331655),(27,1058448728514551943),(28,56221839838157080735432850),(29,8634008573885799587975),(33,8486434621845811880075),(34,65289410679054060817121415),(35,8892172917275381571719),(37,8389001245),(38,562999986300911645),(44,247610677356250354299502420008),(45,8265123192969007685706),(47,1382802750310584181911351040286974821047517218),(49,4243233078744281899050),(50,70730425570697160346714208),(51,139102985125913),(52,43433863675930),(53,13893034017),(54,33),(55,9335137998011523793011),(58,117570471193471488761184273),(66,1085481321395208337),(72,277331515939561726011110653986),(76,1080990366688133217),(78,10201727009),(79,824256598410469415),(80,14955153735231813122062350581154070534),(83,80273610948641),(84,62127641731100),(85,8671010148973494280327),(86,131953543487632),(87,20771479613849797588214764032659619874),(90,68727195140188),(91,1892466),(100,127007485976711),(104,981888085410529423),(105,284756435243629658348332335110),(108,6107553811),(109,3691274262),(111,65289853400927223210492040),(112,121508719665298),(116,265743168031686678),(118,1425454),(119,1080963976328511511),(122,128657894252640),(126,517946396431958042),(127,8412728729037641613454),(130,563013182924087356),(131,9335137998013403193519),(132,14315123794148979900433),(135,8892357563211104788655),(137,68917073685218819629588625),(139,1115127103943263416086837268368361415640170502),(140,8892389116445774422183),(143,1139531657909829664),(144,100065759166496),(150,1085494515534741673),(151,37783175123059703584350287),(156,986391134476591218),(157,14698438842),(159,68727195058267),(160,307042076882518938999410982946),(170,131951596797985),(175,6510305305),(179,9298240006267967611082),(181,20771540473458009415776258130446852130),(184,1135026960583114802),(186,80273610948643),(191,873790146729820294),(192,873792345753075846),(193,873796743799586950),(194,124804368777350),(195,262473513392659557448776220682),(196,14905419600110310195234),(197,873791246241448070),(198,873793445264703622),(199,873797843311214726),(206,107214464712872),(211,117269494288334069109948482),(215,10846928735012546469894),(216,2069053383298060412922936460328966),(217,10847144912192706764806),(221,68727195181084),(223,100617059360865),(225,70126220951337874474057905),(226,9335133493865563725938),(227,1035927981128999046),(230,50032745381907),(232,2028466292051489242523460824023046),(233,66499000275189672045895722),(234,927841588460568591),(235,450610),(236,101716571013289),(244,9298240006267967348906),(246,119856968925274),(247,2170465435547780508135207559380998),(250,62129319632937),(252,10994520702001000833034),(253,10994736874783114616842),(254,10994736881380184383498),(256,71032878224385271357874344),(257,120410416210059),(262,1085497266461556937),(263,76473450479738993033724019),(264,3689646078158121992209),(265,1053944578930204810),(266,76473192207308664719777999),(269,10201014300),(272,1080943082922696719),(275,37782621621639056558669853),(276,1139534414205943836),(277,8892262988718240293006),(278,11419263973348417458889450578661860031988794277894),(279,1139534413333717165),(281,1080992018774425760),(283,128648968003619),(285,14630674533),(297,819754099772031030),(301,792729752825872427),(308,7248633891),(311,62125561430033),(317,13892771975),(325,1010196855158147835432710717472),(326,563008783401001039),(327,16616688732435513717128868009200525318),(328,563013181849960477),(331,981868289368571926),(334,134702188298408),(335,136123914096138964260731154650879536218118),(339,11289668611578937106450),(340,2312442299146564760276648040136722),(341,11289920815357093109778),(343,6973693518111768363158),(345,102816485367922),(347,102816619585650),(348,102816350888050),(349,309520375071023889232731373602),(350,819754100241612915),(351,9298240006267967332527),(355,129205704024239),(357,136128234695624792864063018420408653422618),(358,1819518574713471015),(359,1080983769819512859),(361,102816753819818),(364,5132014196879569847026981633466503),(368,134705007009907),(377,981884782043136070),(379,131953878499376),(381,277331515939638287204440408098),(391,279804675603032996812295643170),(392,5534662808035803062311),(397,1139543212312600776),(399,4026925073),(404,1139534415481421978),(407,2332739577933629964770504813715502),(415,139103322202145),(425,517946396297633818),(426,8412728727937257570457),(427,563013732276854829),(434,33853797224860848480419874),(437,7637438494102201303062),(441,563013732679770189),(442,50033282637835),(447,1139544861915750605),(449,309515236545801049269525020689),(458,2211030263823540322784191168659484),(463,104090266900511936036087004246226108709904576159706763190681731101),(465,78621188554781),(470,563013182521303119),(472,909835988594442294),(476,123153691705405),(477,12027736546106405347334),(479,72846414757473075492151464),(480,8671010166567827783815),(481,126457663258823),(482,1035941727306318018),(486,139103322202307),(491,467997858884264306003884032134),(492,7181451341),(495,2028466290842674116885172300431366),(498,8855473085556038615098),(500,58829979664395),(501,12175256455500821782538),(502,262466865186225991416331493382),(503,12175328519691929477130),(506,1085496717511073962),(509,1058470171138973835),(510,68725986557981),(511,995415378242396298),(512,1053955576194228362),(513,1053962173263995018),(514,1053962173398212746),(515,1085496714558021798),(521,1080977172481572918),(523,120410617782426),(524,68312389427989571186147442),(526,72846193360502747963793553),(527,113262784274447),(528,76473413581726355199197299),(530,139104396034253),(536,9298140877040935911440),(548,8412728727937257513105),(550,130306021105862),(558,842266599142613106),(560,123709756555297),(561,1139531664017686696),(562,76473192009125538680750227),(563,14698430497),(564,120410819158130),(566,247617327665806401165731299357),(567,120410684416114),(568,58639839069354977142194310),(569,116562393710707),(570,119860928594035),(576,1080987069697146934),(578,2147696665),(580,1499250),(582,563012078982660125),(584,134704470073458),(586,139104664068210),(587,129208052998349),(590,122105197404644304371384354),(591,6107168787),(597,15052993577442018426946),(601,2028471242300489109506482273075206),(605,1099002567986659442),(607,7718191139),(608,71032804604064704868483266),(610,128108138799316),(613,134704402956403),(614,986402130398109811),(617,1135041810500321395),(618,7158178972145177116786),(620,579422739617679909790434885779),(622,113812943519879),(623,247611886577249404253492232224),(633,15705333875),(634,522480784196984851),(635,15235440754),(640,123314123386407213708361757),(641,824255498362609710),(643,68917073685208373128274065),(646,15235178610),(648,9335070435223637811314),(649,1139543211574403187),(651,134705409843314),(652,130306826412147),(655,14161436786),(666,194620672491619),(667,13060808272824979218505),(668,15436529779),(669,130307833176253),(670,1859767),(671,16443400306),(685,626468390451520031307223613555),(688,134704335569011),(689,15436898419),(691,134704738500723),(692,1139540462862499955),(698,70730278001253119375802483),(699,990912328773484659),(700,13282160193960348811304),(705,986399381619105906),(706,1058469622188712051),(707,1139540462862540915),(708,1080992017096761486),(710,277331515939638287204775952418),(711,76171182131347190535807091),(717,56630755082319),(718,15101296729),(720,8670992143371883397274),(723,123709554950237),(733,277331515939561726010775109666),(734,6899902034917157068915),(735,13429788193594314162220),(737,626470506330030860124707995828),(738,76171219020333936545431694),(739,58639839069350577686233202),(740,1139539913509036205),(743,72544293987523164351414387),(744,1080994218401956012),(745,9298167882694641057842),(746,623994324019996184319509495980),(748,1139543209493766259),(759,131953878499389),(761,1378133375638200343),(762,4317056072838673784854),(767,1135039055345377392),(768,9297969755651815940211),(769,139104396075177),(770,1139540460714754163),(771,76473413581726354863652979),(772,102262232268823),(773,1013430326574817395),(774,990912327095312498),(779,6936818044912748806259),(783,13724936099872842907700),(784,8634062628076712550547),(785,9298239960630785081400),(786,9298240003511738368056),(788,138554908549235),(789,1058448728514699406),(790,9335065931622332661875),(791,68915708536074926610923634),(792,4624936620792319960538468557439124),(793,1139543211977056371),(794,842273747041992818),(796,70730241049186286936604787),(800,626468390340871112955428175987),(806,517963986671624203),(807,1103481976277581939),(809,70730646931627689296642098),(810,6899902032168378056819),(815,581900130890490747562029564038),(816,70730646958599258543751206),(821,1058470171944280203),(822,14351864145614343323654),(823,120410415939723),(824,14499438098204019736582),(825,14647012050793696149510),(826,14315123789751604543522),(827,2312442301262406305528384630046738),(828,14942159955973048975366),(829,15089733908562725388294),(830,15089887040847405711394),(831,9334894774494520754291),(832,986399379404505203),(833,9297676959546045972506),(834,8634112174264918368306),(835,581890458266250536891381235826),(836,1876001),(837,932341891634348167),(838,14499591230488700059682),(839,6510051384),(840,14794739135668052885538),(841,14499591248083033849922),(842,3187015),(843,68727195140155),(844,3186983),(846,7718092819),(847,3186987),(848,1103484175300837491),(850,3350827),(851,626470506330030856276350091379),(852,3186995),(855,3350835),(856,2515266397298923014271456770277404),(857,70729761325728686972256298),(858,80273610948709),(859,563012083009683485),(860,517973337956999210),(861,3285329),(862,3318091),(863,14942313105852063088706),(864,15052993570294320398402),(865,8670987648018660417711),(869,1035908187906162790),(870,70730646877534465519370282),(871,69521277926230652866912298),(873,247615513981974117185715519494),(874,123159932780633),(876,3187027),(877,127008223477783),(878,1080944184179867760),(879,517976086736068646),(881,2515266406971510306941989988876316),(882,80273610948636),(883,596756014607177867081553363110),(886,4243233054552609906714),(890,990912329109028979),(893,1053922586415644778),(894,70730278001255868154871923),(897,15705358563),(902,1824012830639751234),(903,1139539913509396685),(921,8855473106452397064288),(930,1053941280395296874),(937,43433863626774),(953,70730646931577661383458895),(954,5906251831),(956,819735405792378934),(958,837749804301860922),(960,563013732679909480),(961,1026919683100868776),(963,927821796849270862),(965,981864992377716826),(967,1008886590141939808),(971,32439351377949),(973,481935743771099215),(977,11419275138694105665279225301307527153371190722594),(979,1135006073687965820),(980,927841588460920886),(981,1135007168165814326),(982,58830449516621),(983,819708464737247286),(984,76171182131329593450250374),(988,927841586380546102),(990,9335137992516180656288),(991,1058448728716075162),(993,1135007165749575709),(1007,563012083009536042),(1019,455612715245090992391564951686),(1027,259998541189180248672323338274),(1063,2211005499581924213504224828604426),(1082,13429788191944845393964),(1083,2751725585),(1084,6980165699),(1085,6980165667),(1087,8670987648569691291822),(1088,1035951067181686880),(1091,50031738748950),(1092,96768767647759),(1093,113813010899089),(1094,1008908577555570715),(1095,63779258556504),(1096,16616688715104353277841031299877453839),(1097,1058448728581857446),(1099,76473450479738995382894798),(1100,15839617219),(1101,8634112177563386011744),(1102,13892804747),(1103,120960977592459),(1105,1058448728514674830),(1106,8080367511959618453526),(1108,9335133469124001595504),(1109,62126165450784),(1111,50031738937376),(1113,13892698183),(1114,119859250413624),(1115,13892116495),(1116,50031738748942),(1117,123154966437936),(1118,15033565217),(1120,3691397158),(1121,8633923006042299809964),(1122,517970588103991318),(1124,139104596893867),(1125,68723436617760),(1126,68725986779192),(1127,139104396075240),(1128,1139543212648317130),(1130,10133700634),(1131,1134987379708313724),(1132,9335079445720152146073),(1133,9335079445721964413122),(1135,139103322202272),(1136,14765744323),(1138,16980418780),(1139,100065961238662),(1140,9335079443522806939842),(1141,123157516853302),(1142,123157516910649),(1143,8301854576272678551606),(1144,14315123807345938333762),(1145,9335137998015282348220),(1146,990912328639135890),(1149,1035947768780996691),(1151,16912957501),(1152,68722698223645),(1153,126456320278589),(1155,309519165997612314212440637474),(1156,62129319755814),(1157,63228026224662),(1158,71032730812578761746538665),(1159,123159932829723),(1160,932347939015483531),(1161,126456320278555),(1163,132505715417264),(1164,138553499271261),(1167,16174678125),(1168,1179681),(1169,132503567728809),(1171,1695939),(1172,1135037413930401981),(1174,102816753819802),(1175,123708816752792),(1176,3959881757),(1177,63227824873528),(1178,481917598876090382),(1179,50583642456123),(1180,63228026110011),(1181,828762947891413043),(1182,113810661818503),(1183,68727194927154),(1184,8633913992245169733770),(1186,68727195009084),(1187,1135039055009284128),(1189,129207784136843),(1190,1135030265225281660),(1191,129207784038539),(1192,3691380768),(1193,131956429406352),(1194,62129319903288),(1195,1139543212648317098),(1197,123159127375905),(1198,1139544862318485724),(1199,9335110971469111836861),(1203,990912328639144083),(1205,8634112156672665083962),(1206,103915594293390),(1207,96218677321870),(1208,517946946456313882),(1209,56628607377455),(1210,63228026109978),(1212,127007486189710),(1213,788222854663643278),(1214,132506990731465),(1215,130305751867490),(1216,16175136817),(1217,131951059804188),(1218,14698438810),(1219,1135020363647705166),(1220,139103322202328),(1221,1058466323049865370),(1222,1040455772025438313),(1223,128657893703713),(1225,131951059410991),(1227,1080977165501472815),(1228,123709823819987),(1229,15101239507),(1230,8412728729038447247554),(1231,1058469622188753101),(1236,1085468127255675049),(1237,76473450479740094625972418),(1240,62569069307998211073687698),(1241,32438814507037),(1242,1139544861244612796),(1243,819734300642893839),(1244,68727194976312),(1245,563013181850214474),(1246,8634067138824709456076),(1247,68723235094557),(1248,138553095626784),(1249,14630469665),(1250,563012083009732682),(1251,50583642390587),(1252,414381198798962703),(1253,130307229155533),(1254,8412728726838417309849),(1255,981886979522773048),(1257,1135039612953886941),(1258,1139540460647653546),(1259,32437740740630),(1260,134705275699413),(1262,138553900974141),(1263,43432856961041),(1264,2535588436399407120580972233949250),(1265,3691249690),(1266,1245217),(1267,121502545149984),(1268,1080987069697179706),(1270,563003285641101341),(1271,130305953980587),(1272,563003285842886688),(1273,5906153527),(1274,63228093358109),(1275,62129319985222),(1276,15089733922307694616582),(1277,13893189767),(1278,517970588104065103),(1279,1135039063264878779),(1280,8389042208),(1282,15101239456),(1284,71032878431570647573446791),(1286,563003285909766176),(1288,3691397145),(1289,53332488683549),(1290,16175169641),(1291,13355384887),(1293,1058466323049701515),(1294,4612203994514123923485),(1295,14315123789751940145186),(1296,63228026224710),(1297,3758546994),(1298,1053958323832209555),(1299,43432856993809),(1300,8633918497494601515146),(1304,282270278373146871828672757766),(1305,126458535731405),(1306,1053962173465329862),(1307,50031470313501),(1309,43434400546833),(1310,1597518),(1311,9335151511563212128460),(1313,15089999657227509891106),(1314,13892698187),(1316,1135039612953878729),(1317,2028448958170856148560897942634506),(1318,563008783400951837),(1319,1053956123936522411),(1320,8634112154473641828406),(1321,11878727712),(1322,12470512453669106647110),(1324,9596829722),(1326,53332421574685),(1328,132502896386157),(1329,63228093358106),(1330,121503753134109),(1331,14905419600110645796898),(1332,126457730367627),(1334,547234786332095277797200773256),(1336,68727195000861),(1337,1008906378531831834),(1338,76171182131347190535807180),(1339,7158129430352400441490),(1340,123159932780577),(1343,2028466290842674116884622544617478),(1344,846779544618074167),(1345,277331515939597768003812868140),(1346,277330306866150144393750085666),(1347,4381495706021261461097490666356870),(1348,76473192009122789901680778),(1349,102816485294234),(1351,2535581007851665260734022372622370),(1352,1049465718582927530),(1353,2068998919981883390543564107759622),(1354,120960977616923),(1355,120960977551387),(1356,10402324512),(1357,68725584314397),(1358,517964540790112289),(1359,1139543212648267957),(1361,792729753027223687),(1363,7637591620891941068838),(1365,13282178212207149121608),(1366,1139543212715376813),(1367,307042983687456028022492430370),(1371,1139543212648243401),(1372,70730425516595134570651674),(1373,132506990485703),(1374,132506990616777),(1375,48383813828615),(1379,481935193411280955),(1381,68723436552224),(1382,97315168149536),(1383,1058449279075868826),(1384,132506587996365),(1385,1080987070502649946),(1388,132506990723272),(1389,8670987639222433071242),(1390,2271877479334687806636249575604240),(1391,120410416398475),(1393,62128313008160),(1394,56628540153878),(1395,12027736551604634632264),(1396,8486322025257252274310),(1397,129207784562827),(1398,1139543212648300761),(1399,127007486197961),(1400,981897976048525402),(1401,15089945614031377539106),(1402,56631425949737),(1403,3691249678),(1405,13893156879),(1408,1135039612953886923),(1409,15034163405),(1411,139104396075184),(1412,8117553796212002873523),(1413,2089335797133173826439968242941962),(1414,1338782651207984607975840436797446),(1416,481939041164943371),(1417,12683968544),(1418,2515301075337719083077889469988896),(1419,896312544523829383),(1420,76473450457222096153542850),(1421,579424854020289055635369484460),(1423,124807925784691),(1424,9597018144),(1425,120960977551507),(1426,71032730812578761746538634),(1428,932341891634348177),(1429,8597218666330316988586),(1430,1040428282691272873),(1431,103366643761299),(1432,50029926785038),(1433,69823878784447326914625678),(1436,132506990272685),(1438,9298217461878128738458),(1439,873796744135131270),(1440,111607343079438),(1441,138553297944777),(1442,13893132430),(1444,70729023460506175280332935),(1445,7158124910807975280774),(1446,1058470171944542378),(1449,522480784800964663),(1450,517946396499173414),(1451,29922832695026112912244742),(1453,129757943210096),(1455,16175112241),(1457,1835041),(1459,8486511180284925698087),(1460,9298244509316563935374),(1461,932323194298843162),(1463,128108541304966),(1464,126458401448070),(1465,66195846811884692344004763),(1466,129207784546474),(1467,113259361722383),(1468,43433863675926),(1469,132506654728361),(1470,1085463728604979342),(1472,1080990368231374945),(1473,113262180548635),(1474,131953878499355),(1475,123151745245211),(1476,56630151036942),(1477,8855473096552094449678),(1478,68723436568618),(1479,163425616307353245215308726278),(1481,837768498281513018),(1482,8412526042313250930856),(1483,837748702038319162),(1484,7158183480145401471146),(1485,596756016009297068013580206256),(1487,986399381686542483),(1488,1058448729185902765),(1489,8892384612299277197510),(1490,1008919578712080442),(1491,6862977020473640075402),(1492,139104395583661),(1493,842269349196808334),(1494,1080983771161567322),(1495,1008926175781429306),(1496,9335137998015349260457),(1497,1135030815786533016),(1499,8634062630277010899082),(1500,1053955572166901857),(1501,981897978128900186),(1503,981884784526180375),(1505,50031806079026),(1507,1035941176207409234),(1509,9335151511563211866284),(1510,1139513522210095274),(1511,1058470170803527855),(1512,103366643605651),(1513,8707908137971828523062),(1514,96768768532615),(1515,1085496717980590253),(1516,15101263905),(1517,20605305834445075151186452002658992134),(1518,62129655570480),(1519,62129655570479),(1520,16107044897),(1521,132506721837225),(1522,481935743771074586),(1523,486447590205251631),(1524,517972787932479526),(1525,102264782659642),(1526,100065759404086),(1527,684627416971264089),(1528,76171219020333935337275560),(1529,15033630809),(1530,9298212975317508284491),(1531,517972787932651570),(1533,128104850071694),(1534,8634058125027981770890),(1535,8634058125027780444298),(1536,113812943544455),(1537,927841582420713487),(1539,1080994218401956011),(1540,1582191371073917348503010435743750),(1542,12483518599),(1543,1058466322848276625),(1544,1058470170803470504),(1545,517972787999858726),(1546,129207314800782),(1547,1134986279256858703),(1548,100065759068192),(1549,16912449569),(1550,126457730384072),(1551,76171219020333934464827560),(1552,901253294632512176744873418784),(1555,581900129672843494267743715462),(1557,70730646931628240864886918),(1558,8855274888140710928435),(1559,132503030833198),(1560,1135033558256984169),(1561,113812742463633),(1562,14462490573459618586630),(1563,8892168412026620747834),(1565,842273747042099354),(1567,119860660232338),(1568,481939042305957930),(1569,129207314800775),(1570,139104395591853),(1571,119857170538634),(1573,927826745054322822),(1574,123157785034785),(1575,539769060099315557196938428422),(1576,5301780497),(1578,596757829582484920745732735145),(1579,1139540463198101692),(1580,563013181447053338),(1581,1062978719843836079),(1582,124806650757288),(1583,8412557571359201657000),(1584,1026919682631073959),(1586,981896331814985898),(1587,517976086736068687),(1589,63779258556472),(1590,500184299868763656465291255862),(1591,8670843516337842946223),(1593,1085463728873414798),(1594,8670811983992216232071),(1596,15053052125886106165314),(1597,63228025708566),(1598,1013430876666134680),(1600,1085463728806281351),(1605,2028374673607142817089751238328326),(1606,120410617364555),(1608,66195846802871445708161179),(1609,1058472370967797960),(1610,6510313504),(1611,2535588436701749183877181948100642),(1612,517946396499173398),(1613,8375664084311025746090),(1614,1139513522210095258),(1615,846779546028318867),(1616,1026919682631098536),(1617,927840490828922958),(1618,14630215707),(1619,119859249938446),(1620,1974501),(1622,8265123242997524987979),(1623,8633913996085943459883),(1624,623994323983093688972834766890),(1625,11677589519),(1626,102260688551958),(1627,102264782405655),(1628,12215058455),(1629,1035926881885814886),(1630,102266795671575),(1632,2028471242602572963435951522136070),(1633,43435675926575),(1634,56630151036975),(1635,3758546982),(1636,62126433886240),(1637,1008919572671488015),(1638,25840670916625),(1639,126454038577185),(1641,932341891634372743),(1642,25840670949393),(1643,563013729122656301),(1644,122408351372412926619615298),(1645,7158178969948368552070),(1647,563013732679516209),(1649,7158178969948300705824),(1651,16949685328359529442341665865445228578),(1652,10847144907794660253719),(1653,15089887043596923011106),(1654,4612194984562935668784),(1655,4612194982363979513904),(1656,1139535512979595432),(1658,127007485730951),(1660,1058466873409659027),(1661,277330306866150144393750110242),(1663,8855473083357954695207),(1665,14351864159359312551942),(1666,1139539912234213546),(1667,1085496716705767594),(1668,96218407903247),(1669,34456821090474229544255517),(1670,792729753094307879),(1671,132506654941360),(1672,14351864157160289263626),(1673,11878760480),(1674,1139543211708489904),(1675,72846193301954303540723881),(1676,10884029392041627942946),(1679,2029367053930761338907),(1681,563013731606028348),(1682,481918149437308975),(1683,8194378238124608294704079677227042),(1684,14942159963120948363279),(1685,8486322025807343861928),(1686,123709822804001),(1688,1085491218274975904),(1689,132506990272657),(1690,517972787932577842),(1691,8633913992795529773222),(1692,102264782405689),(1693,981897980947316763),(1694,139104597016669),(1695,113812742193227),(1696,139104396075057),(1697,1382798666589732142444542366306068702817484834),(1698,517972787932512298),(1703,123709823328401),(1705,12214280220),(1707,58639839069354975732777094),(1708,1135009922515615898),(1709,96768164479022),(1710,3288653839),(1712,932341341543014539),(1713,1080992567254663265),(1714,113259563843727),(1715,1825612478804273427330400673480719),(1717,932341341542989959),(1718,100061665476635),(1719,282270278373169389826809610246),(1720,1135020365459496992),(1721,30225580676782081947467790),(1722,50029926785046),(1724,12215058489),(1725,102266795671609),(1726,1085496717980688557),(1727,43433863675929),(1730,8412697181297912905883),(1731,9335061411529963667552),(1733,123616354679158742280585245),(1734,981883686357368922),(1735,100065222270992),(1736,131953610063929),(1737,50031806079018),(1738,131956025983003),(1739,68723436609568),(1740,10402054158),(1741,8412697185146740506792),(1744,15089999657227510030370),(1745,68727195009053),(1748,8855364980471941685280),(1749,827480),(1751,119858981978135),(1753,6510018608),(1755,53332421484570),(1756,14631002247),(1759,2535548817784198423396314847182882),(1761,76169041687463665823301664),(1762,981886985562406939),(1764,648561781144772623),(1765,1010196854678518973768973959200),(1766,62126098341920),(1767,132506654679185),(1768,132504641413265),(1769,93469629595694),(1770,1080977172749623354),(1772,56631426146342),(1773,8892393606853006991505),(1774,9298240005716868702286),(1775,113261912113209),(1776,819754099772031033),(1778,53330273763357),(1779,1080962878159519856),(1781,594245071879327059109264850984),(1784,8855446074956612452486),(1785,14315231909132372639788),(1786,1080977167783157775),(1787,59927343505434),(1791,981863889644167215),(1793,752164363649351735),(1794,32437740740622),(1796,8855473085557246476344),(1797,76473450488742895968469198),(1798,107212048482320),(1799,8670956114573656211590),(1800,1080990368231456839),(1801,62125561430054),(1802,927843788020891680),(1804,126456051843095),(1805,9298212957725321977899),(1806,117270416639048001633140768),(1807,1058470170803527819),(1809,14631256091),(1810,262473513392673069347169959946),(1812,1053955570086527073),(1813,119859249938454),(1814,1008908577555284000),(1815,16980385825),(1816,1053942375476756512),(1818,8855473103148895911984),(1820,57181517660233),(1822,995415378242396315),(1823,123708481208472),(1824,76170960747889306391961638),(1825,1139534415615557660),(1826,7181254691),(1831,7158178974346951868550),(1832,123157785288762),(1835,1085493967389589638),(1836,138553498501209),(1838,32989308665885),(1839,1135009369000509454),(1840,1008905284121591897),(1841,131956428636249),(1843,13825064993),(1844,792726452680319022),(1848,9335079445720152088721),(1849,2312474499490454489182211777249312),(1850,8670843515787280842784),(1851,1040445325121503367),(1852,9335137998015013806255),(1853,486447589735653418),(1854,70730204155713530599227418),(1855,121509928083654),(1856,145657469730896578290034604044681839067154),(1857,1053969871657287846),(1859,56630755057686),(1860,113254932652091),(1861,1597473),(1862,927841588460388378),(1863,16173498393),(1864,481918149437284378),(1866,50033282621514),(1869,50033081049117),(1870,131951059927073),(1871,1080963970153963552),(1874,63228093358139)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577496 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x245c2c981c314a1 0xea426283dd07a6 0x13cc37e839f0aee 0x161c57685ab0fae) (w 0x1f1c3bb87d11606 0x13a428e87c90fa6 0x1f643ab84f10f9a 0x19f41af837a8387)) (q (w 0x2b8c18b8313061e 0x1f440e1844b0a02 0x13f425487c70eee 0x70e3ab815b0eae) (w 0x70c3ab84a91425 0x106c22283b08387 0x1c4431985870fb2 0x130c4e68e7111b6))) (q (q (w 0x28841d587c90fa6 0x70c3e787cd0952 0x1f34254890b1972 0x14644e6873486bf) (w 0x1f243e9858700ce 0xd7c0e187cf0a1e 0x273439a875702ca 0xd7c28785870a32)) (q (w 0x1f243e981c30f9e 0x176c2d58bd282cb 0xd8c025865704c6 0x184432187570ada) (w 0x59625481650fba 0x18444a283950cad 0x4a4326814c8387 0x14941e481a70cda)))) (q (q (q (w 0xd7e48580f301f2 0x1d5a1cac98106f5 0xb6c190439f82b2 0xec665c814e8643) (w 0x232c3ee448f80e2 0x47a261c7c5073e 0x59429344c58b3a 0x110e2218d8e89e7)) (q (w 0x143c13182871175 0x173455685cd0bd6 0x22f41438c4489fb 0x14b42548646850f) (w 0x1734332860f050e 0x8c42f5428782a6 0x2002143c5cd050e 0xc2c143459d82c6))) (q (q (w 0x2c1c1318950850f 0x1bf61a789708be3 0x1c060c881ff1a55 0xde2382c30b0f2d) (w 0x1c561a487078616 0x1912390c8ed1c59 0x285432247238616 0xa1e14387068e53)) (q (w 0xd24332860f0e51 0xa1e18585cd050e 0x1ca61768ce905d5 0x1cc63e288b90f99) (w 0x2d8a39cc4b112a9 0x10a4702473b9c5e 0x1bbe3778aaa8e7f 0x17da0afc15f0f9d))))) (q (q (q (q (w 0x38e2241c4590906 0x117c573474d87a2 0x336430886ee8eab 0x1f3a377c7c70fa2) (w 0xf44321475b9b86 0x54c4df876687a3 0x1e4e28788e48edf 0x25143cbc3630ecd)) (q (w 0x6640ca87a709d2 0x1e5c3d3479f8336 0x1e5e0cd81950332 0x1e861bb8b5f10ad) (w 0x32ec2448de112aa 0x66c0ca8199016e 0x153c1d08ad88f67 0x2a3c37585368f6b))) (q (q (w 0x241c0fa85b919d6 0x1ed442b89550b5a 0x32ec40187910a82 0x66c0ca8199016e) (w 0x186c32d84890fa6 0x14de27486590c32 0x200c3c881f50575 0x14dc25a863f0f42)) (q (w 0x1e9c3cb865b0cb2 0x66405b8cbb09d2 0x12243e9819b032a 0x2a6c3b345378f3e) (w 0xd643b3461b88be 0xd240f586170fd6 0x214c08285ad0b2e 0x175c3d3854b0b1e)))) (q (q (q (w 0x6640ca819b05ca 0xd661d3857707ba 0x316c0f581d30fd5 0x20cc1ac85750b4a) (w 0xe9c1d2854b0c36 0x180429b87a70a9e 0x74e0cc81950336 0x37844558d2d1371)) (q (w 0x3b40cc81950336 0xb9429b87a703a6 0x74e0cc81950336 0x12b425a83050f45) (w 0x1e442a0888f18d6 0x7d60fa856f1006 0x2554254876f0a51 0x6640ca819b1bc2))) (q (q (w 0x74c05b8cbb05ca 0x66c0cc81950f4e 0x5ac63541d38a6e 0x32ec44784ad096a) (w 0x1f4c24486370c02 0x200c3c8854103a6 0x66c0cc81950f4e 0x74e2a7854d16b6)) (q (w 0x13a41d089f51c85 0x74c3c9883311ca 0x1c1c2548bd886b3 0x154433283490f66) (w 0x74c24487d30a9e 0x398429241d386b2 0x1d9c0b488e509d2 0x66c0ca81d31082)))))) (q (q (q (q (q (w 0x16b435c43598332 0x29d44dd8832874f 0x30441ee84411046 0x74c42083a50a96) (w 0x6540cd83590f4e 0x208a1d2c8570332 0x27141ee8441183a 0x215c1d288530a66)) (q (w 0x1e9c0e988410742 0x6540cd83591976 0x85c67643a58332 0xa2c3288ceb0b2e) (w 0x16b40fa87390a4a 0xf744198c9310a6 0x32ec7308c1d13e2 0x200c3c885410742))) (q (q (w 0x6640ca83590f4e 0x215c22088230336 0x1f4c0e988411952 0x26e431b8de083eb) (w 0x32a41ac87a7074a 0x6540cc819b1cc2 0x12240fa419583a6 0x6563448195016e)) (q (w 0x2b8a0ccc03b0005 0x39c20cdc30b0962 0x36620e9c195079a 0x11d20fac07101c6) (w 0x129a145c489099a 0x22ac3f843599166 0xe9657d814e8743 0x404053447581c6)))) (q (q (q (w 0x11d6067847513ca 0xa2c03680e31c55 0x11d456f80cf08ea 0xeac22a84a68517) (w 0x40a145c28b01c6 0x9ee14580cf04f6 0x9ba145cb850295 0x3962137c8711c36)) (q (w 0x11d632286490c22 0x23621d4c1950751 0x65446d44cd832a 0x14de0ca855a8a53) (w 0x27322a0c19511d1 0x65400a454b832a 0x2e0ca800a802b 0x1e0a2a6c1951355))) (q (q (w 0x6545ca454f832a 0x156e0ca8c5e8aa3 0x36122bbc1951b35 0x65465045a5832a) (w 0x186e0ca8b188c03 0x2672317c1950c5d 0x6540084651832a 0x44e0ca81128023)) (q (w 0x18c2344c1951ce1 0x65468b4631832a 0x1d9e0ca8b1a8dd7 0x1b9a3b7c19518c1) (w 0x65450446e7832a 0x43e0ca810e8f07 0x141a3c8c1951665 0x6542e14507832a))))) (q (q (q (q (w 0x3fe0ca80fe8b87 0xd5220ec1950839 0x6542604355832a 0x1a9e0ca86a68983) (w 0x2e6a224c1950891 0x65416c4793832a 0x6560ca821485b3 0x2a0210ac923183d)) (q (w 0x288a3cbc34906e2 0xba41be479f91da 0x1e8607d84a685d3 0xd44465832f1595) (w 0x1ece6a0837c8f47 0x1ed61c283810f41 0x138a3dbc16106f9 0x1f1a3ddc50f0a3e))) (q (q (w 0x149a3e0c7b50912 0xa3e9c50f156e 0x65429347db9886 0x1ed431b87c6832b) (w 0x1f1e1a78e5c8f6b 0x9ec0a581151315 0x34240a747eb81c6 0x194429347f386fa)) (q (w 0x128431d88788ff7 0xe043da88090bee 0xe063e08385070e 0xb1c613813102fd) (w 0x11ca1c2c1bd0cd6 0x197429343879336 0x1f4094814c88e7 0x1ed613c87b68c77)))) (q (q (q (w 0xd023dbc01d0fe1 0x2c8c09a42af855e 0x2d2c659413589ca 0x71a3e0c0710f0e) (w 0x420e3c8a30c56 0x8243158bab1516 0x200626d86688fff 0x128a100c1910401)) (q (w 0x13c6b748038966 0x278c57b82f1198e 0xee442548098702 0xc3e1c0830e8773) (w 0x2aba406c34b0972 0x2046111826d04ce 0x21c43ec8d970fe1 0x20a46ef88aa902b))) (q (q (w 0xba43e88d72902f 0x2de4041824b02ee 0x2bdc3ec42e98702 0x344416286749033) (w 0x90c03d82ef05d6 0x254413282671032 0x1f643ce88551d3e 0x202240cc3811b22)) (q (w 0x53c1be807f0486 0x8c549482381f6 0x129c257804f024a 0x117c485814f0296) (w 0xf2c32144af8702 0x2a7a2b8c5710aae 0x13c660482b912e 0xf7c21684d109ae))))))) (q (q (q (q (q (q (w 0xe0422f84b5095a 0x5f46ec879487bf 0x34440d3483382ee 0xe04292843d0c76) (w 0x170e41585c29077 0x1ffa420c3811495 0x2bdc4f18071022a 0x2c2ad8bcc9093)) (q (w 0x143c64a884690a7 0x17bc1bc485789d2 0x216e1208e0490b3 0x1db43f882f70666) (w 0x381242fcbe10bde 0xa6c10b81cf1122 0xcc4199885905ee 0x1fc442a879d0296))) (q (q (w 0xe045f085ef0eda 0x454058848905ef 0x2a643ec48598262 0x1124393485990b2) (w 0x5540ad8157108e 0x5c42c88658eda 0x21ae00e8a2890b3 0xa2e07d88650515)) (q (w 0xa2a437c5ef0e0d 0x12243ec828b802e 0x13542d0841890e7 0x139c43980170012) (w 0x1686007885908de 0x168420c80b70e05 0x21cc00b800909aa 0x1686007885908de)))) (q (q (q (w 0x1292439c6f10af1 0x2e1419848798852 0x21f614a87f10bde 0x5ca17bcb8505ed) (w 0x1d2c318836d0652 0x25bc0ec808f1422 0x185e6f387d90c2e 0x13a42d08da30ed9)) (q (w 0x1994318c87112ce 0x31c14a8617066e 0x262c2e782b112ce 0x21642d08417056a) (w 0x21f4004800f167e 0x18c220bc01701aa 0xad420b81ff0cfe 0x105e2d080d510fa))) (q (q (w 0xc0c08b822506f5 0x91412180a10b2e 0x2bdc178807f00f6 0x1e741c080fb1446) (w 0x219419284c910aa 0x262c434841701da 0x1f6400b82950162 0x21f427383dd056a)) (q (w 0x2bda050c85901aa 0x18c443e41179bea 0x45c076441781aa 0x211c0b482b50fb2) (w 0x1c5456745cf8eda 0x1db442381690b9e 0xad43ec84170652 0x35400780a1176e))))) (q (q (q (q (w 0x21aa0b4c87d10b2 0xbda20bc00f056a 0x18c62d086178162 0x21f642c898b082e) (w 0xd6622a80fb06b1 0x1f6431b8d3510c5 0x3054434845506b2 0xc7c60448838b42)) (q (w 0x2fa412e802304c6 0x67c0f581f7064e 0x1edc43189411a8a 0x2c400784170c6e) (w 0x21a411e84230f3a 0xf742d08859182a 0xc7e1c080711106 0x7ac6a2897910c5))) (q (q (w 0x1f6415087f1068e 0xfc41d48883063e 0x21a406a846b07ba 0x216400b8071182a) (w 0xc7e03884330b42 0x218c4a0819f154d 0xd643ec8637003a 0x16840078c1510d2)) (q (w 0x3a74702876c864f 0xc9c047831f0f6e 0xc7c74e814e86b3 0x1f6407d8327011e) (w 0x2c8460a431f86b2 0x257c0b34327944a 0x355c1fb8cf90a7a 0x3c00b800910d6)))) (q (q (q (w 0xc9a0b3c0d510b2 0x1f6418f801710ca 0x59e2d0861702ce 0x59c145887d0fb1) (w 0xde400b88648517 0x105c1a183491b22 0xa2c42c81671316 0xac424984ca863f)) (q (w 0x259c2d0831f0142 0x173a050c1670516 0x259c24984d30652 0x35405085a110b2) (w 0x2eda0b3c2b102d2 0x28406a8167159e 0x21641a18859001e 0x356442b896682cf))) (q (q (w 0x2de407180d705be 0x2164050882902ce 0x2eda145c01710ca 0x3c14580ed0f7e) (w 0x2e2a145c8590142 0x1f64272863707ba 0x3b46fa8865022e 0x219457b431f8f7e)) (q (w 0x64c1b643278fb2 0x215a0c8c19106b3 0x59c0c8831f10ca 0x64642c80a1002e) (w 0x5c00483d7064d 0x216414580cf02ce 0xc7e05080ed1bea 0xc7c6f38205068d)))))) (q (q (q (q (q (w 0x64642c87bf0322 0x165a0cbc1971ab1 0x2b7421585b5042e 0x26fc0a789df039e) (w 0x1db44328947047a 0x65c6f382c1063e 0x1e7400b88a910e2 0x129c434816710aa)) (q (w 0x64420b87d901f6 0x284414828b08aa 0x6e44bd419790b2 0x277c07680710e4e) (w 0x3ec4148117029e 0x129c708819710ca 0x64420b87d901f6 0x2841458455002e))) (q (q (w 0xb8427140a190b2 0x59c05080d502d2 0x21a2050c5a110b2 0x28431841678a66) (w 0x3fe07f852a8143 0x5a61c0821101d9 0x52a0c8c2cf13c5 0x242a0cbc0a11b2a)) (q (w 0x65c0a9852d0952 0x65e07d80a11072 0x1db441c8a7110e1 0x740b442058142) (w 0x1d2c34487270c2e 0x21543ce801701d6 0x8140cb87d917c2 0x2f840508d950296)))) (q (q (q (w 0x1f62102c489032f 0x1c9c1028157146e 0x1db441c80170d12 0xe4411341578142) (w 0x1e740ab8871009a 0x1db4050883910aa 0x1f62026c38100da 0x554102815793c6)) (q (w 0x1360508d95009a 0x1c320aac38103dd 0xe0433941ef8702 0x89e1c08678840b) (w 0x1b8a145c3810cf5 0xe0435f42cf8702 0xc7e1c088f085c3 0x1a4a193c3810d81))) (q (q (w 0xe0433643918702 0x10ae1c08670882f 0xaea249c381120d 0xe044fc42bb8702) (w 0x16861c08b8e89a7 0x201a2e7c3811615 0xe0454146178702 0x19b61c08c968c63)) (q (w 0x34a2338c38119b1 0xe0468846738702 0x19ee1c08d028cf3 0x2782280c3810a01) (w 0xe0451846938702 0x1b061c08d668d7f 0x35ca371c3811629 0xe045ed470d8702))))) (q (q (q (q (w 0x1ede1c08e808e4f 0x137a14fc381053d 0xe0425544df8702 0x201e1c08c788957) (w 0x3022236c38108d9 0xe0468548578702 0xb2e1c082ca90b3 0x842432c3811b95)) (q (w 0xe040b542118702 0x2be1c080ae82d7 0x8b2147c381051d 0xe04586422d8702) (w 0x1d61c0807490d7 0xe0a02fc38100bd 0xe046df43838702 0x69e1c081a690fb))) (q (q (w 0xd7a0e1c3810385 0x33fc177435f8702 0x11b21c0c7d901da 0x464203415b82b6) (w 0xdec19582488233 0x1a02203c14d0657 0x12241fc800f113a 0xfe608d8332801f)) (q (w 0x2d8c490850713c9 0x23fc1bd446d82a6 0xde413c8d8e8a0f 0x5a4388488386f6) (w 0x1fba0b4c7770fa2 0x221643687d71b2e 0x224633780891241 0x2240a780fb02d1)))) (q (q (q (w 0x80c33780711122 0x33e432f400f801e 0x2c8c0078185001e 0x21743db886c8113) (w 0x105c18f41698f4a 0x197e0b1884a8407 0x31042c9821d0b41 0x2504076421d87c6)) (q (w 0x224618083788cdf 0x22561e4840f0965 0x17d618585f50c8d 0x1c4a43cc879029d) (w 0x33bc3a748978f6a 0xddc667815d0ade 0x9b428148a186fa 0x19d2281c8a104c6))) (q (q (w 0xdec1be8361062e 0x22c5be48a19402 0x1c29e8b24914f 0x248465348a98126) (w 0x22a6454808b00e2 0x10b41d989130299 0x1f8c702875e915b 0x1a041ee88ad915a)) (q (w 0x22c60048921181a 0xde419883011275 0x18dc45888a89167 0x1c404580930912) (w 0x1b9c157800a9163 0x11e0de80471352 0x2b40ec8ba10015 0x9640458031008e)))))))) (q (q (q (q (q (q (q (w 0xabe0de88b10412 0xe1c2878b090c59 0x18dc17f8563057e 0x96402380ad055e) (w 0x22a445882090912 0x6f400480310116 0xe40ef80108063 0x140c311403984be)) (q (w 0x26d431b8489008f 0xc0418e82db05ba 0x240038ba70072 0x2e343a741df837a) (w 0x26d40238d390632 0xa5435082d50892 0x77c31b82ff0912 0x2b413081eb001a))) (q (q (w 0x228c0038ba70072 0x6f4018825f0012 0x29401f892e808f 0x17541ce83c3007a) (w 0x44c4f28506814b 0x2b4131800d014a 0x240038ba70072 0x228c29e863704be)) (q (w 0x29602381bd0062 0xa5c22f8937196d 0x10401e83ab1c6a 0x199427485290b56) (w 0xb54052868908c6 0x3417f84890d42 0xe4056819304c6 0x97c0048007174e)))) (q (q (q (w 0xc445180470c6e 0x27941be4041837a 0x98c020831d0602 0x1c5d3803904be) (w 0x240de80311146 0xf6c1e9803c8083 0x2b62023c52d1c7e 0x29621984dd0b3e)) (q (w 0x229c13189210a0d 0x6f402088a304be 0x984052882b0062 0x158c0038ba70072) (w 0x2402084890c6e 0x2960de80311146 0x1bd42cf8abd15b1 0x29431b82610a4e))) (q (q (w 0x10424481bd0062 0xbfc16b804483bf 0x6f4006831d0a96 0x9840b7804684c3) (w 0x2942c281df0ca2 0xe402088a70912 0x228c5d3800d0012 0xe60de8031000e)) (q (w 0x1e940a58315051d 0x2b2c1a6874f10ba 0x6c1bd837d1a72 0x404071825f04c6) (w 0x6f401888a30072 0x10601c810113ca 0x199c2b084e31c55 0x279460680091626))))) (q (q (q (q (w 0x98c07181010082 0xc4451803904be 0x143c7154047837a 0x40402089e5008e) (w 0xc4451803901c6 0x217a018c489037a 0xf9c5884039970a 0x16542aa861e8083)) (q (w 0x19f440886ff0d72 0x11e1a8834b06de 0x11f45f386590b7d 0x187432286470aaa) (w 0x173c379831f0626 0x349474880bf082e 0xd2c33c8674814b 0x77e3ce88550fe2))) (q (q (w 0x98619882e70295 0x114a14bc051030d 0x105c368807300fa 0x13ac27681a70722) (w 0xb5620b8674855f 0xb5e62183f70111 0x168a16dc5890ad5 0x15ac4a0825f0bc6)) (q (w 0xe2c1c4839705b6 0xb6e1858c9884bf 0xb9e3be82dd81f6 0xb9c18ac6370f91) (w 0x1a2173c0b70302 0x13a4531431d822a 0xf342ce89e2870f 0x1de464e8115026e)))) (q (q (q (w 0xe4617381810c6e 0x1de41c8829503ad 0x29b45f743918c6e 0x128c3038a3f0952) (w 0x15f40f281e701f6 0xb1c0dc856b0206 0x1de41cc8389030a 0x40e0ce839b0996)) (q (w 0x91c0cf898d0bc1 0x23442d586dd04da 0x40c07685370b46 0x2dc265845f1192) (w 0xe6c1c4818503d6 0x6043c582e70716 0x278a081c3910c6e 0x1e3c4c2811502c6))) (q (q (w 0x1de40c08103079a 0x3a2c4f141038c6e 0x1de44c28115033b 0x1b920f2c1810c6e) (w 0x40c46b845f1536 0x40e05b81e50f16 0x1b9202fc05f0d71 0xc720f2c78b1d36)) (q (w 0x7944c281e79d16 0x91e001878e83cb 0x3b449381e50f0d 0x28f40c041e58302) (w 0xccc1a786e485cf 0x82418ec77d0256 0x6040f58063101e 0x40c36582e703ca)))))) (q (q (q (q (q (w 0x1b4c25343918f16 0xecc7438411079e 0x1f8416386fb1cf6 0x5d40f581490256) (w 0x1b2c0f281810d6a 0xb9c03e80810206 0x3ec24487c88733 0x1e2c0c083990296)) (q (w 0xc2c17743918722 0xe4605383908733 0x38740a580b3082d 0xd8c08a84e9027a) (w 0x235c3728bb711c2 0xe3435a8175079a 0x204c53085968167 0x1bec0f58441084e))) (q (q (w 0x3a2c16380b30f1e 0x1f40f280790e2e 0xb9c21183910102 0x4ec1c840b38302) (w 0x532059c0b30302 0x261409ec1151d16 0x2e220bac1810166 0xb9c08186cb07c6)) (q (w 0x60416386fb0166 0x2ce0ba878b03ca 0xc72081c4cf094d 0x7ac0ba878b0166) (w 0x79661687d88167 0x1fd2173ca850c89 0xc7627484ef153e 0x149434782cb06f5)))) (q (q (q (w 0x14c42b42cb823a 0xe6e274811e8723 0xc7a1e1c417034d 0x18ec33c883b0972) (w 0xd340e58adc879f 0x1c1c4a888c10696 0x251427c81ba87b7 0x109e21586c48823)) (q (w 0x6ee3b881bb0ed9 0x210a221c44311d9 0x32944b8446382c6 0x25c41b88c988997) (w 0x133e12b80ec86e3 0x3b2275c1590375 0x23c0764085810a 0x140e33e832689db))) (q (q (w 0x1c32283c28501d9 0x87c32d453784da 0xb842f081890a42 0x112c30c84470576) (w 0x192418683050c86 0x1b241f742bb8962 0x10e41e7430d840a 0x14f608a88a48a43)) (q (w 0x52a2b0c4f10a49 0x15c2cc456b824a 0x7fc076457d80aa 0x16265d580ec83ff) (w 0x3b22cec62b01d9 0xe6c292459f96f6 0x175621c82e08737 0x3b22f1c84901d9))))) (q (q (q (q (w 0x1ffc076461999c6 0x1f346b6814a8c3b 0x17d62fa84a28c3f 0x190a311c507160d) (w 0x2882315c43d19f6 0x7dc20b435f86be 0x196e2be814c8c5b 0x8c027840f1005)) (q (w 0x52c0a785250792 0x1e24418882f094a 0x1e1444a46a19216 0x8c43c85251042) (w 0x128c0a5814f009e 0x1296743881f094a 0x1ad625288791049 0xf243aa8695034d))) (q (q (w 0xc7a34ac5251442 0x13ec21e8a550db2 0x2e22362c525081e 0x34c03e814d00ae) (w 0x3e4207843d0b36 0x3b2069ce870a4a 0x110473146cb979e 0x1b66446882e8da3)) (q (w 0x36dc4ba83ed0299 0x32641b7832e8dcb 0x1fa43bd80d2865f 0x1b7237ac7e31ca2) (w 0x215406946fb8142 0x20cc22086d110c6 0x27c43d2835e8da3 0x12c44f846ff8962)))) (q (q (q (w 0xe2c05985a88e2f 0x3e41454755802e 0x12bc6db84ab01e6 0xfa61f484ab8d2a) (w 0xfa213fc27f0e01 0x23ec43087ed0256 0xd7a1f4c795106a 0x20e2380c8370f32)) (q (w 0x1b7a3bec79d06be 0x1df439c888f059a 0x14cc241874d05c2 0xb36292840f0e02) (w 0x1c62241c6951069 0x264c38647398422 0x1f7445787f48e9b 0xeb43e64787907a))) (q (q (w 0x29c43ab478b8fae 0xe1c29747ff8f9a 0x288425384a90286 0x932297c45f02a6) (w 0x2d4a401c17902ee 0x193445c48138c22 0x1f3c3e28dc50956 0x1b62255c45f097e)) (q (w 0x12ac07d89e3095e 0x12ae22f823b097e 0x1d5a257c9e31cf9 0x1ddc3e787c502b6) (w 0x52c07d8daf0fa2 0xc2c074464d9c46 0x1f543e886e29057 0x212613e82009077))))))) (q (q (q (q (q (q (w 0x377a3fbc1730fed 0x1f44362485f8882 0x346439446c58f96 0x22365008a1e90f3) (w 0x1b4a12ec25d01d9 0x56c3e648958252 0x1f443bb87c50eae 0x1d443b283da82b7)) (q (w 0x27245d784f10542 0x1f9437e8760914b 0x18dc390815b114a 0x175c034814d144e) (w 0xde20adce2316c6 0x2d8c32646fd91fe 0xf6a0adc15b0912 0xd8417343db8542))) (q (q (w 0x1f3c6cb884a85cf 0x184c39181b28c9b 0x1bc4193869b0af2 0x99c012828b0856) (w 0xfbc0138cc28857 0xcb469386bd044e 0x73420b432d849a 0x1f443eb831f07c6)) (q (w 0x31ec39b43ef8c76 0x3ec65a457981f6 0x75235ec6370f8a 0x12bc2f885c11a66) (w 0x3b431b812b0846 0x1af409588b900d2 0x73c3e88e248de3 0x132c6c983790536)))) (q (q (q (w 0xa6e47f8bc306f6 0x132c2c5878b0fb9 0x4ac03488ff0536 0x1bc431b88b900fa) (w 0x12a454e429b8d7a 0x54c295852d09d2 0x24c20adc15b0536 0x7543ab86891af2)) (q (w 0x56e0ad80b68537 0x18dc3e6830b1169 0xd444b8415b82b6 0x1af629485268997) (w 0x1bc6319854d12fa 0x1c4a391ce5106bd 0x1bc425548a58d12 0x56c2a985c11132))) (q (q (w 0x7dc14f46f18c6e 0x2d5407b834d0396 0x22e44b8895101fa 0x209c3e58ddf110e) (w 0x20843c287e31a76 0x12ae2a984aa83ef 0x59450b86331469 0x7dc25581950952)) (q (w 0x7de0ad86370de2 0x1f8c3e58d971059 0x35ec4dc87f48957 0x2a6c45787588de3) (w 0x18dc22f87870ffe 0x17c43e241f783ee 0x21dc1a6849c9133 0x42620b82270212))))) (q (q (q (q (w 0x4ac45c807116d5 0x39fc51a449d88be 0x7de0fb80b69153 0x195a457cacd0bd5) (w 0x18441a888af0b56 0x22c616e87cc915f 0x2dc0fb87e50c6e 0x313436c837083ef)) (q (w 0x399c49381530f7a 0x18dc1cf80fb02b6 0x197a45ac1f702c6 0x3a92409cc4d1026) (w 0x1074295873709d2 0x54c0ae88b51026 0x399c49089271386 0x7dc31b839f02b6))) (q (q (w 0x6443ec415b816e 0x7de220815b0323 0x20a4409c19b0f95 0x7de0ad863703ee) (w 0x29ca45ac277053d 0x56c4f4812b03ee 0x7de0ad8ad30c6e 0x15e63f086890af1)) (q (w 0x1fd430885df0c89 0x25443da87130af2 0x177e3e28d7b0fe2 0x22ee0ad86370321) (w 0x97a14dc0fb0535 0x4c3e4830b1c06 0x22d44a8425f871e 0xd443ee87a510ba)))) (q (q (q (w 0x10443ee48b5869a 0x97c14d88b512e2 0x221c038807d0102 0x1a407688bb1172) (w 0x7dc31b85df0256 0x278c3e5425f82b6 0x18dc2ef812b04be 0x1c6a12fc1f702b6)) (q (w 0x20f45df829b8d12 0xc2c6cb8c990f6a 0x1f9441c86370f9a 0x56c0fb825f0ffa) (w 0x39446bd8ae283ef 0x1f1471189e284bf 0x7de0fb849d0c6e 0x18dc0fb88b10fc9))) (q (q (w 0x7dc0ad8be083ef 0xe7c07d83708bbf 0x58c62686d90c6e 0xed451048b183ee) (w 0x14d437481ef044e 0x4fc1b980d906ea 0x1a243fa8611075a 0x1dec3f187130e6e)) (q (w 0x14d622f87e10fd2 0x58429a812b06e1 0x1f920aec0fb02ba 0xe7c07d815d05b6) (w 0x154c2ef88b10c6e 0x2a45f0415d83ee 0x108c0fb815902b6 0x89c35640a982ba)))))) (q (q (q (q (q (w 0x2a605480b682b7 0x5762a285470bc1 0x1fc20b0c1f319cd 0x23ac57141f784be) (w 0x48c215832c84bf 0x99c401814f024e 0x10f421c806904ca 0x1d6447f829085b7)) (q (w 0x217416d42918fea 0x13fc2dd42db905a 0x184450089450cae 0x99c13282db06a2) (w 0x2b2a16dc8030656 0x1e14416867b111a 0xcb6041807f1042 0x28044a282fb0cad))) (q (q (w 0x99442583510c22 0x200c19582db04ce 0x110c6ef42db865a 0x98c31b82fb86fa) (w 0x1f72195c5c10bd6 0x1a8a196cacb12a2 0x1ea20fdc1fb044e 0xc2c46643718c6e)) (q (w 0x2e941958c1706e2 0x1f2c3d1882c86e3 0x18dc2c583711042 0x1a21b8c32b174a) (w 0x1e1439c42db85b6 0x19341b882db1042 0x13242a98ba50656 0x18dc2eb858b0152)))) (q (q (q (w 0x30dc5d88b928657 0x13f44be8541153e 0xb9a1b8c7e10b82 0x1bc41bc84bd06ba) (w 0x1fd43088d7b0ef6 0x1f143f3837112a2 0x18dc2eb80a90aa6 0x1a431142e78656)) (q (w 0x138c08a89710f96 0x2574334848b0692 0x17044be85410752 0x2b721aec13b0a26) (w 0x2b2c46581cf19ae 0x1f741a886111402 0x2d521b8c7d10eee 0xd341a58add0396))) (q (q (w 0x1e94185809b0bae 0x23344a8870710ba 0x132416d83710616 0x26c173835d0b16) (w 0x2a42eb86370656 0xb9c1ae84ab0aa6 0x193405486370656 0x18dc19582e706ba)) (q (w 0xb6e4f4809b8152 0x18dc220886f0fb1 0x184c27a42e78136 0x105c193814b017a) (w 0xd3433a867d0cf6 0x111c225807f00f6 0x14dc6648313062e 0x18dc409432b9156))))) (q (q (q (q (w 0xb9e04d82e71052 0xd341a5827710f1 0x373438384df06bb 0x18dc3e788ed0542) (w 0x211c3c6883f103e 0x154c04d82db05ce 0x6cc02a824c8137 0x26e04d80b685b7)) (q (w 0x9dc03e8081053d 0xa7e26f814f04e6 0xb5a173c0fb0be9 0x13a416b43718a82) (w 0x26c054842b992a 0x110e07d8c988137 0x137e3e7848b91da 0x2dc31b809b0fce))) (q (q (w 0x23fc4a287f48137 0xe5227ac4e90a1e 0x1944287857b11fe 0x35ec2f886fc872b) (w 0x149a27ec6370f8a 0x110a29ac13b0d4e 0x13ca2bdc7571aa6 0x23fc2bd811b12e2)) (q (w 0x177e07d80e889e7 0xe5427e853509e5 0x18dc054809b0276 0xde46a78d78872b) (w 0x1d5c3ec834f1106 0x61c03e8e0489e7 0xccc13982770626 0x1f443ec832d0986)))) (q (q (q (w 0x23fc08d897100d2 0x2fac08f41878376 0x1c4c37e84c383a6 0x35ec07d84f518a2) (w 0x20b227ac7e30f8a 0x61c08d87cb0996 0x20aa0c3c50f0376 0x61c27984fd81f6)) (q (w 0x162c31b839509ea 0x61e05b809b0152 0x19421cacaef0ff5 0x61c1fb82d715de) (w 0x26e054809b0276 0x313431b848b073d 0x2dc04d818782c6 0xb5c09d846085af))) (q (q (w 0x1c8204dc09b0152 0x25143ee42d7992a 0xde46a9811b12e2 0x18dc27482d68917) (w 0x1c1c3d542d796c6 0xa4647f82910916 0x377c6bd873f1aa5 0x1154258811f0942)) (q (w 0x1c841488513137a 0x26c31b82d70152 0x1e9442e83da8523 0xc5c56e42d78fba) (w 0x13d6665853687b7 0x1a6433d80690e51 0xd2c07b81cb0cea 0x1c1c0748b55069a))))))))) (q (q (q (q (q (q (q (q (w 0x1f646c881e512a2 0x14d6414879d10aa 0xd72311c5530882 0x205c347837d0542) (w 0x20843c28ddf0f96 0x188e2a985350c46 0xa841aec35d0e0d 0x1f3c4768dcd12a2)) (q (w 0x14d4311878d107e 0x154c148863713d2 0x13ec11186308523 0xa460c382908a6b) (w 0x10f419384b910c9 0x18541b246238872 0x1c1c3238649043e 0x39443e28d7b12a2))) (q (q (w 0x1d5a1b2c5530ef6 0x84c5484631869e 0x98c2f585ed0b9a 0x191e007863106f6) (w 0xdec1ee88110b2d 0x33d43bc86311646 0x3b465782110e22 0x192c08f83130c8e)) (q (w 0x3254274840f001e 0xb9c3eb87771b56 0xf4437746478962 0x191c3ee861107a3) (w 0x154c64a84b105ce 0x18dc1b284df0bae 0xa4404d80a90bae 0xeac22c84a086cb)))) (q (q (q (w 0x112c6d58435059e 0x116664a84b1088e 0x11dc1878acb1bca 0x12c46d584c90f22) (w 0x14dc0764477924e 0x1c4423b8071011e 0x1f6412f844f0626 0x12c46d582e70eee)) (q (w 0xd9431b81f709be 0x2dc0c382910152 0x20fc3c684f4830f 0x97e07b814e83ef) (w 0x1e72148c53d0295 0x14da1b2c1771c26 0x122c3f044778106 0x143c47f8a490ca2))) (q (q (w 0x18dc0c380a909d2 0x26642ba448b8136 0x26c0548513137a 0x75226fc48b030e) (w 0x354c70284490e0a 0x2a41bc8d7b1af2 0x23fc27ac637030e 0x45426544df89be)) (q (w 0xf343e4881b09c2 0x137c1c6838b0fc2 0x18dc0c380a90916 0x18dc6bd84c48917) (w 0x131605481870a1e 0x1d443b280fb053d 0x1314744834f09e6 0x18dc24584f50bde))))) (q (q (q (q (w 0x61c05483cd0a1e 0x1c1c08287dc898b 0x131440a888511fe 0x2dc31b809b0916) (w 0xb0c05d87b68917 0x1f1c4eb87d10eee 0x354c0e7811b0e0a 0x131647f837906f6)) (q (w 0x12a42a58d79023d 0xf3428785131312 0x47e31b81870152 0x35ec3f884c3112d) (w 0x18dc0c380a90a1e 0x5940ca411f823e 0x1c146a980e88987 0x122c08f84c301f6))) (q (q (w 0x47e0c3809b0c6e 0x4d40b783f10a95 0x47c05b4135801e 0x149c25486f0823f) (w 0x47c04d8a490ca2 0x122c2118a3d0152 0x15ea1f8c637030e 0x149c0b283f10e0a)) (q (w 0x47c04d8a490ca2 0x122c2118a3d0152 0x1f5a054c637030e 0x26c08f87c5098a) (w 0x4143fa41878c6e 0x23fc38287ef0fe2 0x47c05481870376 0x26e03680b70136)))) (q (q (q (w 0x3a42054cab9105d 0x2d2208fc0691d12 0x1b320c3c003000e 0x12fc1e143f18d9e) (w 0x288422f807b0792 0x2e5a1e1c5251172 0x1f1400181bf114e 0x3a22245c7e30fce)) (q (w 0x98c142837b1b92 0xf7404d88ad0bd6 0x158c10785c10b46 0xd3c1fc44c38136) (w 0x83c261848a87f3 0x1fb2245c09b0ac6 0x13163f384c38dea 0x10f402381ab0149))) (q (q (w 0x99413381f3126a 0x200c203876b0eca 0x244c08d81270872 0x11e04d80690106) (w 0x2964138b83023d 0x2940348047170d 0x1d9425880d2808f 0x61a052c9130236)) (q (w 0x20cc052814d00e2 0x6fc08088b2814b 0x3a245c18e150006 0x1572052c09b014a) (w 0xecc4d98e051aba 0x226c421881f0ec6 0x175c02380ed014a 0x29604d848b098a)))))) (q (q (q (q (q (w 0x344a069c0070005 0x289c1ed411f8692 0x24c41a983f9042e 0x1d5c0238de50236) (w 0x1ddc3e887cb0f9e 0x26c24584c5014a 0xa1417d40478bae 0x11c1728b0704c6)) (q (w 0x29604d8563041e 0x61e1ad85d50311 0x1ac430a82c50bf1 0x2bd410f84b9030e) (w 0x2544383843d0736 0x1f9c6bd87ed12d6 0x192c3f4877b0fc6 0x3c416a418785ca))) (q (q (w 0xd340d281ad0082 0x230429980e90696 0x1d443b28d530e0e 0xa8417287690ed6) (w 0x61c382875f0e0a 0x11e04d8047014a 0x3944008831d0a49 0x2f5c00180931902)) (q (w 0x23441fb87e5041e 0x26c44c87e70ac6 0x279c54f40a5808e 0xc0498c810022) (w 0x2f5c49c882f0daa 0x23441fb83dd041e 0x12743e641878ac6 0x61c2b188d107ee)))) (q (q (q (w 0x11c04d80a50be2 0x30744bf8ad8814b 0x3b410887131802 0x1dec3f480030076) (w 0x39441cd41878fde 0x25ac0c382859af6 0x294023809b0fce 0x164c0e68726830f)) (q (w 0x221c45c801f0b32 0x36dc0388a4505f7 0x137418d8bfc863b 0x37fc203431b800e) (w 0xc6c038808d1172 0x26c001803b01da 0xc6e0c380a5008e 0x164c4e3841505f5))) (q (q (w 0x211445c8071148a 0xbee2eb889b105e 0x1f5c528831d0e61 0xbec18d87cd1b8a) (w 0x11c2eb864b0136 0x3b217dc187014a 0x13f417d425b84b6 0x115447a42fb830e)) (q (w 0x15041d584b10942 0x1c940468c01086a 0x2401d80ed0422 0x1f5c42887990006) (w 0x35141dd413b8276 0x14240f884a10726 0x1b8433a86c708aa 0x46c33d84d309c6))))) (q (q (q (q (w 0xc6e27484c9022a 0x2abc33a862d0b2d 0x3cc18d87b7069a 0xa44189831701f2) (w 0x32542078dab0736 0x175c3258e450962 0x1de209dc13b0846 0x13a44fd8b230006)) (q (w 0x3c09d83dd192a 0x61c17d809b05ba 0x1fda09dc047014a 0x31cc00a82f501ba) (w 0x84c3c7894112de 0x3760078ba90076 0xd3420686f70b7d 0x3a445f386730b32))) (q (q (w 0x1d0406e80ed03e6 0x175c325848501e6 0x52c071878d108a 0x3b206ec14d00e2) (w 0x2d5410982631a1a 0x23b414389510dda 0x53403880dd0f9e 0x4ec44d8845170e)) (q (w 0x2940c382fb001e 0x1c8a023c09b008e 0x1f943f3877b0fd2 0x11043c2835e814b) (w 0x8ec2588bad0efa 0xecc1ef40dd808e 0x204079845f0b36 0x210c40f88b9110e)))) (q (q (q (w 0x374417878d107e 0x3cc372413b8136 0x37941674187803e 0xf7443d830f1272) (w 0x112c2b783130c26 0x120c571888f13f6 0x12c464a840f0efa 0x84e21180030476)) (q (w 0x371445c8187110d 0x19d20c3c7770f9a 0x4ae095867b1062 0x3f4038824304b5) (w 0x940e5812b029a 0xd2c1a6819f02ee 0x1c1c460826301d2 0x61c15089510616))) (q (q (w 0x3f6211809b0426 0x24e4079840b07d9 0x22e4443801f14c6 0x3f441786d90f1a) (w 0x11c325813b0846 0x375207ec0a50b16 0x303c389412b808e 0x1fc4095887f089e)) (q (w 0x26c02380fd0ac6 0x26c36888288257 0xc0416c873c8277 0x12944aa84e901d6) (w 0x1b442588c95104a 0x1e1419540eb8006 0x6c20c3c4411042 0x9cc13b80f70696))))))) (q (q (q (q (q (q (w 0x254414f87071182 0x21343ca87d50542 0x203457141b1904a 0x1f2c6ef89510e0e) (w 0x15bc43d84411042 0x61c07680eb0362 0x26c09580470276 0x3054047898281d7)) (q (w 0xfdc2d481eb07f2 0x158c09580eb10fe 0x3ae04d804701fa 0xd34379843b10e9) (w 0x3574459841717ba 0x53407180f900fa 0x24240cf8b870296 0x162c32583b30d3a))) (q (q (w 0x207c3f388430f1a 0x184c57988068257 0x1f3c39989510c2a 0x20fc3c6881f0256) (w 0x26c0758047108e 0x7ac1fc87628257 0x1f9c09583f70b52 0x3f404d856301d6)) (q (w 0x20e42d882cc81d7 0x14cc05283c317ce 0x12c4350870101e6 0xec076823b07d2) (w 0x11c07580990036 0x29606e84230136 0x294439888b713ed 0x37405281910faa)))) (q (q (q (w 0x66c023809b01d6 0x29602380a50322 0x73420b845b063d 0x10456383af0f5a) (w 0x20bc40f80a9195a 0x2bec41f878d108a 0x22e436f83ab0052 0x1f9c421884713ee)) (q (w 0x226c41786d9108a 0x26c02380eb014a 0x246068638814b 0x26c0758099000e) (w 0x77a054c0a5008e 0xde457a8041069a 0x36443ec853301d2 0x26c414886310d2))) (q (q (w 0x1040cd87b88083 0x11c07580a913d2 0x91442785988083 0x3324189831700f6) (w 0xe8429b8bdf0dbe 0x1fbc3f887ed12d6 0x2a604d87e90ef6 0x2184426879502c1)) (q (w 0x3084152833481bb 0x19d437c867b082e 0x2f7c43d85470cfa 0xc5c03d80dd0ade) (w 0xd2c1a68407088e 0xe4664826d1156 0x6c01d80ed0152 0x132404d82e50132))))) (q (q (q (q (w 0x66c3e240398846 0x37341ae403b8fe2 0x1f5415089510616 0x2a6431884d0f2a) (w 0x36440f28a230fb1 0xd2c03d884e81bb 0x2f7c074c1a30b32 0x3b46578e9f0a6e)) (q (w 0x1b7c4fb83ab1866 0x1f5c3e8871114a2 0x15bc43d844f0846 0x3740cd809b0152) (w 0x3ac02080390076 0xe605284c9008e 0x332201dc429103d 0x19bc5ef81f301d2))) (q (q (w 0x1c401d8423001e 0x27dc36f814d033e 0x1e344218847170e 0xe444d88450fce) (w 0x11c07580a50992 0x26c26140398136 0xc5c6fb867c8077 0x232c500865709a6)) (q (w 0x219c308862306a2 0x305a020c84d0f2a 0x11e00181bf114e 0x3b456d80831681) (w 0x1040038563008e 0x195a020c0030036 0xd4456586590a6a 0x10f402086110872)))) (q (q (q (w 0x242020c5d70b16 0x196432b831709fe 0xd444658acb1402 0x1e144168987014b) (w 0x1062eb858b0082 0x2b7433a867b144d 0xd340d681cb0352 0xa8438388c10696)) (q (w 0x219c3ee885d0f4a 0x1ddc18b809081bb 0xd444658a010cae 0x3743088d970872) (w 0xec02084ab065a 0x26c2c580390bae 0x195c18b858c8077 0x232c5658a010cb2))) (q (q (w 0x1e34425861106a2 0xe401d80418fce 0x1a4a01dc5d70b16 0x13bc4f884b9097a) (w 0x2d42b9887c81bb 0x16ac25e87070c8a 0x168c37887c51af6 0x3743f283f70fb6)) (q (w 0x1dec3fa87ed0c22 0x3762c585630fd2 0x3a641e885d0dfd 0x13fc11187890b75) (w 0x283432b8d23062e 0xd4456588cb1402 0x19d2075c0e90c22 0x9c41a580f70cf6)))))) (q (q (q (q (q (w 0x1c1c197868310ee 0x21743d287dd05ae 0xcb42d581eb0d2e 0x1f6c11e85a30b52) (w 0x374075887f07ee 0x10404d858b0ac6 0xec2eb858b0072 0x12f40b586448077)) (q (w 0x15bc308888f0972 0x1dec3f887f50fda 0x163c07440418fd2 0x158c4388441105a) (w 0x20d4447883881bb 0x18441a884b11a46 0x337c56540e98136 0xd440018c430276))) (q (q (w 0x10406e80e90c22 0x3a601c803b0136 0x1f443bb84bd02d5 0x13ec6c8830b111e) (w 0xd4450683790152 0x10406e80e90c22 0x2a601d80390136 0x9dc23e83130cd9)) (q (w 0x1e04565894506f2 0x1844447856f06a2 0x1e3442188471096 0x26c01d80a90fce) (w 0xe0c229403b8072 0x188c45080b50b66 0x1abc35486bb0ce2 0x185a054c6ab0d5a)))) (q (q (q (w 0x19141b084b907b2 0xb9418587070de2 0x17e406180a9054e 0x17dc2eb8a010ae2) (w 0x1fb44b580410c22 0x1fa43bd87ef0fea 0x664023882c8083 0x1bcc13285be808f)) (q (w 0x1a4041867b080e 0x2a44fd882c8153 0x2f9c2cc840d07ba 0x6c02380ed1c36) (w 0x14cc3d285d70006 0x1f72023c86710da 0xec020804705ba 0x292023c09b0072))) (q (q (w 0x2ce469b40a58f32 0x5ec16a40a9837e 0x3a4469281270246 0x88c05280a901da) (w 0xc5c32b85ab0a8e 0x2b2c1bc82630626 0xd442eb80030036 0x1ddc2b885028153)) (q (w 0xd5c52887d50fa2 0x13ec1858313062e 0x28341bc80a509fe 0x1844054861106a2) (w 0xec02085d7008e 0xf2023c09b0072 0x1d3c046803f0202 0x19242208319105a))))) (q (q (q (q (w 0x23661880031cb2 0x2343ee830b08e9 0x27dc395819f0756 0x14cc618844f0dbe) (w 0x236433886d10e2 0x15c2052c5dd10d1 0x4144318deb0a66 0x13fc27d8223014a)) (q (w 0x18445008a0d0cae 0xd4456588cb039e 0x26c0208047011a 0x140a020c03b0072) (w 0xd5c0e787ad08f6 0xde44a28a010ae2 0x18441a88acb0bee 0x1e3441f88431096))) (q (q (w 0x10444d88450fce 0xe604d80390076 0xee0f882230b29 0xffa020c1cb1825) (w 0x9443e98abb086a 0x170458388f30cd2 0x35041bd40478416 0x255c46880470692)) (q (w 0xe404d8563041e 0x89c039814c808f 0x1d407380e5051e 0x1d60c4867515ba) (w 0xfe412080511c49 0xc4c18b87711cbe 0x1fd447f837906f6 0x152c088408d90ba)))) (q (q (q (w 0x162c023808c814b 0x2367118a62808f 0x149c4c484e90fca 0x2a63f084250a96) (w 0x15cc35c80590b25 0x67c2f58c130b56 0x8f43f787e91a6e 0x98c3ac835b00b3)) (q (w 0x37669c837d043e 0x1663b382c100b1 0x25ac3f68ba901b9 0x8fc35c40dd8152) (w 0x17ac2b685ab1826 0x37407682630bda 0x1fbc0548d3906fa 0x2ea402c40a98fda))) (q (q (w 0x1c4c108827101da 0x35ec69c82630d12 0x25ac054837906f6 0x1f843f4877b0fda) (w 0x16604d80470072 0x2624274808d0ec1 0x1d74212854b0a4e 0x2a604d872d011b)) (q (w 0x2a206ec6890e11 0x2a61a780390632 0x1cb403a85730081 0x1dac3b487510eca) (w 0x23411e837d0bae 0x14cc0f98d428083 0x1dac3b487510eca 0x104076826700eb)))))))) (q (q (q (q (q (q (w 0xd2c1a680a906fa 0x11c2eb8039069e 0x1eda020c0590136 0x1cbc08d87c7054a) (w 0xc4c10d87490e86 0x2a61bc83170632 0x2341fc88891c09 0x216c1fc408d84c6)) (q (w 0x234076826500ea 0xc4c1bd85d70152 0x1640208379062e 0x10602380390136) (w 0x46c3e382a502d1 0xde418983170ee2 0x11c02087f511fe 0x2f7411281408083))) (q (q (w 0x11e189831706de 0x3944e788070721 0x329c274873701ce 0x26d433386891c56) (w 0x185430987130cfa 0x1ed413982770c1e 0x11c1d0837d1c12 0x1fa43f080390692)) (q (w 0x1fb402087f10ef6 0x229202cc58b0136 0xde41bd8d3904f2 0x84464540758fc2) (w 0x1a245ee87130b62 0xc2c189831706de 0x1dec3f487e11a72 0x15e40d7408d80ea)))) (q (q (q (w 0x1a344da869b0fca 0x9dc30786150e26 0xdf470487b504e6 0xf94014808d0742) (w 0x1643f7896b0dbe 0x1fb43f880750692 0x10401c87e90ef6 0x1d9402340598136)) (q (w 0x162c3b485ef0ea2 0x1cb425b895480eb 0x2361a787690bde 0x17bc3ae87b501b9) (w 0x1d61a78075011a 0x86c1fc82971c09 0x1d2c3a1826d04e6 0x23618b83190626))) (q (q (w 0x1db43ae827901b9 0x7c15281fa8153 0x5e4120821700a2 0xfe44eb8e050f8e) (w 0xdec04680a901bb 0x1042c5807506f2 0x1d602c80390136 0x1c2434d8211035d)) (q (w 0x1a2434689f70052 0x1d443b285330dbe 0x17bc481876b0eba 0xd3c18b821b0616) (w 0x30d2046c34d0696 0x1a342ab80e58052 0x22ac13b86df0a66 0x1dac3a887650ade))))) (q (q (q (q (w 0xd3c22185ef1206 0x2341be834d0696 0x1a3407289f6811b 0x14cc36f803b04da) (w 0x1d2c3a1872f0e8e 0x1b7c426403b8e92 0x95c17b87b7033e 0x7ac03882a501da)) (q (w 0x1f1c06e8e9102f2 0x2a408d83f91c0a 0x98c1bc83170626 0xc6418b803b06f6) (w 0xde41bd87070626 0xe402c8075011a 0x6ea01dc09b0082 0x162c47f837b01ba))) (q (q (w 0x166020803b0fea 0x6bc034826f08a1 0x1a6c33d85af0792 0x1a3433a8bdd0dae) (w 0xc2c18b836f0cfa 0x21b443887a510ba 0x1fd41a6834b0052 0x11fc1e5832680eb)) (q (w 0xdf43128c6b15e6 0x21743fa834b00ea 0x14cc4fb86df0f4a 0x1d6438886710da) (w 0xc4c18b82731915 0xde41bd87071992 0x27dc01483d900ea 0x16443685330dbe)))) (q (q (q (w 0x219c42e87a510e2 0xe428e809b0076 0x141404840298082 0xdec4a28657062e) (w 0x1dec47f875906f2 0x280430885d70c96 0x21ea01cc0290b16 0x1da42f385bb0ada)) (q (w 0x3742d58223082a 0x251432b8263039e 0xe41a88acb1196 0xa404d86111402) (w 0x1a4201cc58b0bae 0x23fc35586570b6a 0x192c1858317054e 0x2d201dc77b0fd2))) (q (q (w 0x11e430b85b30f5a 0xde44dc864506c2 0x28042fc80c30076 0x1fb43f7896b0bee) (w 0xe445786110ef6 0x62201cc0290136 0xc5c2db85b903de 0x19143c08a010077)) (q (w 0x1fb43f8888f0ade 0x10630887e90ef6 0x176c0c481ef0c85 0x88c2a388630f2a) (w 0x1d63ce85ba80b3 0x223c43d847d0cd9 0x73c02c80750ade 0x251420a83790626)))))) (q (q (q (q (w 0x18441a886570446 0x11ec6f540599596 0x218c29985f70ae2 0x105411180590b5a) (w 0x25140e783130cae 0xd443088acb06f2 0xa404d80390082 0x147424482848053)) (q (w 0x4d43f140398052 0x12a439b859b0d12 0x237c22a852700ce 0xe43f383290a1e) (w 0x1fd404d87ed130a 0x354c2ef87568073 0x23b42ef87ce8083 0xa4244804080b3))) (q (q (w 0x388c08a80390236 0x19e01484888073 0xe401486090295 0x2361ea8ad880eb) (w 0x23ac6db843d03a1 0x1a241d9807d0f9e 0x1f443bb87c90f96 0x32e44f18e8d1c32)) (q (w 0x52c0a6801f1b5e 0x24604d80290912 0x233a054c0730211 0xaba046c5c1011a) (w 0x100c64a8a69078e 0x10d43e7808d084a 0x2a4388841d0866 0x278c07987d10eee)))) (q (w 0x2445a28daf1972 0x52c0a68071003e 0xa404d85d70912 0x2464f18480811b) (w 0x376258883b0fb1 0x23401480e593c6 0x26c033803900ea 0x11b))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,126456119214177),(2,9335115480016474161266),(5,98967590600839),(7,14698537099),(8,810744151738220686),(10,98967590600851),(12,657604719695413264),(14,1080966727188471920),(16,4697825302),(20,12483190816),(23,113812004331655),(24,1058469619772547207),(27,1058448728514551943),(28,102262903144475),(29,309519165997589798962478874658),(32,100059517812764),(33,8486434621845811880075),(34,65289410679054060817121415),(35,307043285808352090816887857186),(37,8389001245),(38,131956496031856),(44,1008906378532053024),(45,8265123192969007685706),(47,20605366676720917908702815054700265506),(49,4243233078744281899050),(50,70730425570697160346714208),(51,12483747872),(52,43433863675930),(53,13893034017),(54,33),(55,9335137998011523793011),(58,102262903357472),(66,1085481321059459118),(68,8670960626971927199878),(70,9335034388278703562784),(72,8855446074959027503130),(76,1080990366688133217),(77,1892538),(78,10201727009),(79,824256598410469415),(80,131956093378672),(82,557134680053386916845965181064),(83,80273610948641),(84,247605840767438092857222750214),(85,8671010148973494280327),(86,131953543487632),(87,2535581007550024119649624467505186),(89,94018043199622),(90,68727195140188),(91,1892466),(100,127007485976711),(104,981888085410529423),(105,126456119255137),(108,6107553811),(109,3691274262),(110,594280738806783724991868747808),(111,65289853400927223210492040),(112,121508719665298),(114,594280738806783724991868567578),(118,1425454),(119,1080963976328511511),(122,128657894252640),(127,123708950970510),(129,409868802474598422),(130,563013182924087356),(131,9335137998013403193519),(135,1085466478256726191),(137,8301967184956671336593),(139,8855364958480165625888),(140,1085496718316134573),(143,12685025312),(144,100065759166496),(150,1085494515534741673),(151,37783175123059703584350287),(156,986391134476591218),(158,13087498254),(159,68727195058267),(170,264949393471234821048244518918),(171,1080963973643501594),(173,1382623778508455942),(174,7584129072),(175,1008906378196467737),(178,119309226369078),(179,8855491060922825105507),(184,1135026960583114802),(186,986382336437338246),(191,873790146729820294),(192,873792345753075846),(193,873796743799586950),(194,124804368777350),(196,14905419600110310195234),(197,873791246241448070),(198,873793445264703622),(199,873797843311214726),(202,9335106470618532085967),(203,1080987615492989040),(205,62128916979744),(206,13086679066),(211,14315123814493904920648),(217,10847144912192706764806),(221,138554572169244),(223,100617059360865),(225,2535585956892182111054665594929180),(226,9335133493865563725938),(227,71032878246906568029356166),(230,50032745381907),(233,1139534415480955025),(234,927841588460568591),(235,450610),(236,101716571013289),(243,107212786229295),(244,9298240006267967348906),(246,119856968925274),(250,10403111055),(251,8265069148673967251488),(252,10994520702001000833034),(254,10994736881380184383498),(255,102815948431406),(256,8671005642625155195053),(257,247613398103517339262421909510),(258,1787947744971800582),(262,1085497266461556937),(264,450385803542265873),(266,76171219020333935068840108),(270,2170460491344405912926764312641542),(272,1080943082922696719),(275,1823976541990764550),(276,1139534414205943836),(277,8892262988718240293006),(278,1393953121746632990587091135090559083788517382),(279,1139534413333717165),(281,1080992018774425760),(283,128648968003619),(285,14630674533),(291,8486511180838037700742),(297,819754099772031030),(302,96768432914478),(303,30238717362183),(304,2213875032562933694490),(308,7248633891),(317,14161666199),(319,8892366574258851537069),(325,1841990940500246534),(326,563008783401001039),(328,986341650613927958),(333,76472860107349846261448720),(334,134702188298408),(339,11289668611578937106450),(340,2312442299146564760276648040136722),(341,11289920815357093109778),(345,102816485367922),(347,102816619585650),(348,102816350888050),(349,309519165813122362623295504417),(350,819754100241612915),(351,9298240006267967332527),(355,129205704024239),(357,247617327702812479853590478877),(361,102816753819818),(365,5963280979563838061115823297224710),(368,1824012830304206920),(371,7718240311),(372,819698566112337952),(377,981884782043136070),(390,262470491963684835303855570950),(392,5534662808035803062311),(394,15503745078),(399,1747451636638908488),(400,103916265455784),(403,1837523629186318408),(404,1139534415481421978),(415,139103322202145),(426,1013430325702033561),(428,138551150084265),(431,34760307099634528222986272),(434,131944549793827),(437,7637438494102201303062),(440,9335110967619881599170),(441,563013732679770189),(442,50033282637835),(447,1139544861915750605),(448,72544035498902454085812246),(450,71032730817071915745009831),(451,121503753134106),(458,69823768103985083680637122),(460,3691298838),(461,1139464037944721440),(463,12214255649),(465,78621188554781),(466,113812741292054),(467,4612203994514123972650),(468,116561924391106),(470,563013182521303119),(472,100065758937102),(476,138553498271805),(477,12027736546106405347334),(479,72846414757473075492151464),(480,8671010166567827783815),(482,1035941727306318018),(486,139103322202307),(487,16617317566371968862434698710594355223),(488,30242472492544142431416841398645358646),(491,467997858884264306003884032134),(495,2332724719934145447309703498579974),(501,12175256455500821782538),(503,318534537220809780375818313409131662540806),(504,579425459663894030720105799722),(506,1085496717511073962),(509,1058470171138973835),(510,68725986557981),(512,1053955576194228362),(514,1053962173398212746),(520,563013182923956284),(521,1080977172481572918),(523,1751918947952836614),(524,68312389427989571186147442),(526,8892344067256636088465),(527,113262784274447),(528,76473413581726355199197299),(530,139104396034253),(531,1472695771055865862),(533,1058466322847637536),(536,9298140877040935911440),(548,1013430325701976209),(550,130306021105862),(556,4198810400407996493905700227121180),(558,842266599142613106),(560,123709756555297),(561,126458870415393),(562,76473192009125538680750227),(563,14698430497),(564,120410819158130),(566,13892968481),(567,120410684416114),(568,58639839069354977142194310),(569,1139545411805782232),(570,1135030259118047288),(571,4169414564054959407136),(576,1080987069697146934),(580,1499250),(582,563012078982660125),(583,100065759846432),(584,134704470073458),(585,37783101318067909449646114),(586,139104664068210),(587,129208052998349),(591,6107168787),(599,70730204155713530599047194),(601,2028471242300489109506482273075206),(605,1099002567986659442),(607,7718191139),(608,8670956122272788218050),(614,1139534413803290777),(615,792727004046802990),(618,7158178972145177116786),(620,579422739617679909790434885779),(622,113812943519879),(629,138554572169249),(630,113809185431598),(635,15235440754),(640,15052993577442286829597),(643,132503030603822),(646,15235178610),(648,9335070435223637811314),(649,1139543211574403187),(651,134705409843314),(652,130306826412147),(655,14161436786),(656,2028481148238765712253927414824983),(660,1139534415615557826),(663,1013373144184438817),(667,4169414546461900931086),(668,15436529779),(669,130307833176253),(671,16443400306),(672,1139532216458084546),(677,1013429226861772953),(678,9335137998014409965762),(679,98968060395688),(680,810744701695393960),(685,842273747646120104),(688,436899197539844125),(689,15436898419),(691,134704738500723),(692,1139540462862499955),(693,50029926727699),(696,63778587426889),(698,70730278001253119375802483),(699,981887535184969896),(702,58830448975883),(705,986399381619105906),(706,1058469622188712051),(707,1139540462862540915),(708,842268248410013742),(718,1058448728111824942),(719,132506654679086),(720,17531121683048928624328710),(722,981883686357368987),(723,123709554950237),(734,6899902034917157068915),(737,9335137998015014060238),(738,76171219020333936545431694),(739,58639839069350577686233202),(740,1139539913509036205),(743,255045873156951779398740230154),(744,1080994218401956012),(745,9298167882694641057842),(748,1139543209493766259),(753,1058448720460628000),(760,1139543212646916128),(761,1378133375638200343),(762,63227824627734),(767,1135039055345377392),(768,98967590625448),(769,139104396075177),(770,1139540460714754163),(771,76473413581726354863652979),(773,1013430326574817395),(774,990912327095312498),(780,7158178967191871143968),(781,9335137995265295319234),(782,1058448727105191982),(783,981884777949036566),(784,8634062628076712550547),(785,15053106169082507026464),(788,138554908549235),(789,19276077821325976856518685237151391778),(791,6936818041063652671602),(792,100059652251702),(793,1139543211977056371),(794,842273747041992818),(796,70730241049186286936604787),(797,50033080926219),(800,626468390340871112955428175987),(807,1103481976277581939),(808,1013431426891710658),(809,70730646931627689296642098),(810,6899902032168378056819),(813,481939038346002443),(815,138553498501153),(816,70730646958599258543751206),(821,1058470171944280203),(822,309520072839568992171567939618),(825,1823983689890152463),(826,14315123789751604543522),(827,2312442301262406305528384630046738),(828,1751930493898776586),(831,9334894774494520754291),(832,986399379404505203),(834,8634112174264918368306),(835,581890458266250536891381235826),(836,1139534413803233425),(837,932341891634348167),(842,284757040333823350210204123168),(844,3186983),(846,7718092819),(847,3186987),(848,8265123192968470331414),(850,3350827),(852,3186995),(855,3350835),(856,2515266397298923014271456770277404),(857,70729761325728686972256298),(858,8486511193478528237590),(859,563012083009683485),(860,517973337956999210),(862,1139534415280013506),(863,34456525915544701768908806),(864,222853085496281288740656267279),(865,8670987648018660417711),(866,34231312599528916117567998507539152928),(869,1058470170803527726),(870,70730646877534465519370282),(873,247615513981974117185715519494),(874,123159932780633),(877,127008223477783),(878,1080944184179867760),(879,517976086736068646),(881,307043588298061411508531429408),(883,72844680538322124993282214),(885,8892285518812213018793),(893,1080984316354281584),(897,15705358563),(899,4026982432),(902,3689565013364829323278),(903,1139539913509396685),(906,12684025888),(907,68725987041312),(921,8855473106452397064288),(925,2072609),(930,1053941280395296874),(934,72540862289556782375501838),(937,43433863626774),(938,1058470170333364358),(941,76170591596771825752129568),(951,98967590600871),(953,70730646931577661383458895),(954,5906251831),(956,819735405792378934),(961,8671005659119909716103),(963,9298140900135176994848),(965,70730204047595803461148726),(967,1008886590141939808),(969,72846082657523057020125360),(971,842257796807712801),(973,481935743771099215),(975,1008906378532020274),(976,5503500343),(979,1135006073687965820),(983,819708464737247286),(984,76171182131329593450250374),(985,1139543212646924320),(986,7583760401),(987,17780452833154253255857309269333590034),(989,9335065931621728469106),(990,9335137992516180656288),(991,1058448728716075162),(992,7600932336969656090639),(993,1135007165749575709),(1007,563012083009536042),(1013,1058466322848079904),(1017,788221198013300758),(1023,981884782714445878),(1024,9335115471219240435867),(1025,3154403342),(1028,34456525929048354161082374),(1032,37480722140563735369343010),(1036,1080963973643624480),(1041,4206118888374182207520),(1049,15435685923),(1053,4665404856495090850590331383496736),(1056,247613398214215838445227622410),(1060,8671005642625088069777),(1065,76471457997162163891142791),(1067,193132550029904561722414415878),(1068,4206118888374182084637),(1071,927841586380546105),(1077,143617366974359995321851920390),(1081,15053047625036465766440),(1088,1035951067181686880),(1089,819734304602423328),(1093,113813010899089),(1095,63779258556504),(1096,12415631392),(1097,1058448728581857446),(1098,247615513981974117185715658758),(1101,8634112177563386011744),(1102,13892804747),(1103,120960977592459),(1104,14315236406130836258848),(1105,1058448728514674830),(1107,1085463728604979335),(1108,1053963823470993606),(1109,62126165450784),(1115,13892116495),(1118,15033565217),(1120,3691397158),(1121,8633923006042299809964),(1122,517970588103991318),(1128,1139543212648317130),(1130,10133700634),(1135,139103322202272),(1136,14765744323),(1139,100065961238662),(1141,123157516853302),(1142,123157516910649),(1143,8301854576272678551606),(1152,68722698223645),(1156,62129319755814),(1157,63228026224662),(1158,71032730812578761746538665),(1159,123159932829723),(1160,932347939015483531),(1164,138553499271261),(1167,16174678125),(1168,1179681),(1172,1135037413930401981),(1174,102816753819802),(1177,63227824873528),(1182,113810661818503),(1183,68727194927154),(1186,68727195009084),(1189,129207784136843),(1190,1135030265225281660),(1191,129207784038539),(1192,3691380768),(1193,131956429406352),(1195,1139543212648317098),(1197,123159127375905),(1203,990912328639144083),(1206,103915594293390),(1207,96218677321870),(1209,56628607377455),(1210,63228026109978),(1214,132506990731465),(1219,1135020363647705166),(1220,139103322202328),(1223,128657893703713),(1227,1080977165501472815),(1228,123709823819987),(1231,1058469622188753101),(1236,1085468127255675049),(1240,62569069307998211073687698),(1243,819734300642893839),(1247,68723235094557),(1248,138553095626784),(1249,14630469665),(1253,130307229155533),(1257,1135039612953886941),(1258,1139540460647653546),(1260,134705275699413),(1262,138553900974141),(1265,3691249690),(1266,1245217),(1270,563003285641101341),(1271,130305953980587),(1272,563003285842886688),(1273,5906153527),(1275,62129319985222),(1277,13893189767),(1278,517970588104065103),(1279,1135039063264878779),(1280,8389042208),(1282,15101239456),(1291,13355384887),(1293,1058466323049701515),(1294,4612203994514123923485),(1295,14315123789751940145186),(1297,3758546994),(1300,8633918497494601515146),(1305,126458535731405),(1307,50031470313501),(1309,43434400546833),(1313,15089999657227509891106),(1314,13892698187),(1316,1135039612953878729),(1318,563008783400951837),(1319,1053956123936522411),(1321,11878727712),(1324,9596829722),(1326,53332421574685),(1329,63228093358106),(1330,121503753134109),(1331,14905419600110645796898),(1336,68727195000861),(1337,1008906378531831834),(1339,7158129430352400441490),(1340,123159932780577),(1343,2028466290842674116884622544617478),(1347,4381495706021261461097490666356870),(1348,76473192009122789901680778),(1349,102816485294234),(1354,120960977616923),(1355,120960977551387),(1361,792729753027223687),(1375,48383813828615),(1381,68723436552224),(1383,1058449279075868826),(1384,132506587996365),(1388,132506990723272),(1393,62128313008160),(1394,56628540153878),(1396,8486322025257252274310),(1397,129207784562827),(1399,127007486197961),(1400,981897976048525402),(1402,56631425949737),(1403,3691249678),(1405,13893156879),(1408,1135039612953886923),(1411,139104396075184),(1417,12683968544),(1419,896312544523829383),(1423,124807925784691),(1425,120960977551507),(1426,71032730812578761746538634),(1428,932341891634348177),(1429,8597218666330316988586),(1430,1040428282691272873),(1431,103366643761299),(1432,50029926785038),(1436,132506990272685),(1438,9298217461878128738458),(1441,138553297944777),(1446,1058470171944542378),(1451,29922832695026112912244742),(1457,1835041),(1459,8486511180284925698087),(1460,9298244509316563935374),(1463,128108541304966),(1464,126458401448070),(1465,66195846811884692344004763),(1466,129207784546474),(1467,113259361722383),(1468,43433863675926),(1470,1085463728604979342),(1472,1080990368231374945),(1476,56630151036942),(1484,7158183480145401471146),(1487,986399381686542483),(1489,8892384612299277197510),(1492,139104395583661),(1497,1135030815786533016),(1499,8634062630277010899082),(1500,1053955572166901857),(1501,981897978128900186),(1507,1035941176207409234),(1509,9335151511563211866284),(1512,103366643605651),(1514,96768768532615),(1519,62129655570479),(1520,16107044897),(1521,132506721837225),(1522,481935743771074586),(1524,517972787932479526),(1526,100065759404086),(1528,76171219020333935337275560),(1529,15033630809),(1530,9298212975317508284491),(1531,517972787932651570),(1533,128104850071694),(1535,8634058125027780444298),(1536,113812943544455),(1537,927841582420713487),(1539,1080994218401956011),(1545,517972787999858726),(1546,129207314800782),(1548,100065759068192),(1549,16912449569),(1551,76171219020333934464827560),(1555,581900129672843494267743715462),(1557,70730646931628240864886918),(1559,132503030833198),(1565,842273747042099354),(1567,119860660232338),(1569,129207314800775),(1571,119857170538634),(1573,927826745054322822),(1575,539769060099315557196938428422),(1578,596757829582484920745732735145),(1579,1139540463198101692),(1580,563013181447053338),(1581,1062978719843836079),(1582,124806650757288),(1586,981896331814985898),(1587,517976086736068687),(1590,500184299868763656465291255862),(1591,8670843516337842946223),(1593,1085463728873414798),(1594,8670811983992216232071),(1598,1013430876666134680),(1606,120410617364555),(1608,66195846802871445708161179),(1610,6510313504),(1613,8375664084311025746090),(1614,1139513522210095258),(1615,846779546028318867),(1617,927840490828922958),(1622,8265123242997524987979),(1624,623994323983093688972834766890),(1628,12215058455),(1629,1035926881885814886),(1630,102266795671575),(1633,43435675926575),(1634,56630151036975),(1635,3758546982),(1636,62126433886240),(1637,1008919572671488015),(1638,25840670916625),(1639,126454038577185),(1641,932341891634372743),(1642,25840670949393),(1645,7158178969948368552070),(1656,1139535512979595432),(1658,127007485730951),(1666,1139539912234213546),(1667,1085496716705767594),(1671,132506654941360),(1673,11878760480),(1674,1139543211708489904),(1679,2029367053930761338907),(1681,563013731606028348),(1685,8486322025807343861928),(1688,1085491218274975904),(1694,139104597016669),(1695,113812742193227),(1696,139104396075057),(1698,517972787932512298),(1708,1135009922515615898),(1709,96768164479022),(1710,3288653839),(1712,932341341543014539),(1713,1080992567254663265),(1714,113259563843727),(1717,932341341542989959),(1718,100061665476635),(1720,1135020365459496992),(1722,50029926785046),(1724,12215058489),(1725,102266795671609),(1726,1085496717980688557),(1727,43433863675929),(1731,9335061411529963667552),(1733,123616354679158742280585245),(1734,981883686357368922),(1735,100065222270992),(1736,131953610063929),(1738,131956025983003),(1744,15089999657227510030370),(1748,8855364980471941685280),(1749,827480),(1751,119858981978135),(1753,6510018608),(1756,14631002247),(1761,76169041687463665823301664),(1766,62126098341920),(1767,132506654679185),(1768,132504641413265),(1769,93469629595694),(1773,8892393606853006991505),(1774,9298240005716868702286),(1775,113261912113209),(1779,1080962878159519856),(1784,8855446074956612452486),(1785,14315231909132372639788),(1786,1080977167783157775),(1797,76473450488742895968469198),(1798,107212048482320),(1799,8670956114573656211590),(1800,1080990368231456839),(1801,62125561430054),(1807,1058470170803527819),(1812,1053955570086527073),(1816,1053942375476756512),(1822,995415378242396315),(1824,76170960747889306391961638),(1826,7181254691),(1831,7158178974346951868550),(1835,1085493967389589638),(1836,138553498501209),(1843,13825064993),(1844,792726452680319022),(1849,2312474499490454489182211777249312),(1850,8670843515787280842784),(1851,1040445325121503367),(1852,9335137998015013806255),(1853,486447589735653418),(1857,1053969871657287846),(1859,56630755057686),(1861,1597473),(1862,927841588460388378),(1863,16173498393),(1866,50033282621514),(1869,50033081049117),(1871,1080963970153963552)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577496 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c42073c6891af1 0x1f443bb80a902da 0x278c079805911de 0x53400f808d1972) (w 0x1d401c80670296 0x164033878680b3 0x10f423d820280b3 0x32546ef8bc700fa)) (q (w 0x1f5c31887b680eb 0xc4c18b8075182a 0x23ac64a839b081e 0x2a438881d30f9e) (w 0x278c07987d10eee 0x53400f80711972 0x19c01c814b197a 0x1f7202cc09b00b2))) (q (q (w 0x19c0a5805901f6 0x22c07640398072 0x1d607982a880b3 0xbb2045cb690b89) (w 0x2282046cae50cee 0x1ec339841714ce 0x15c18640a99402 0x15e07c842d0812)) (q (w 0x3a62a485470cad 0xbb40a780bf0d81 0x2fc572867681d7 0x3f61bc82ed06c2) (w 0x1fa4014803901f6 0x1f1404d87ed0ef6 0x1f144f180671af6 0x46c020409b80ce)))) (q (q (q (w 0x1d2020c0670136 0xcc4199814b0626 0x73c074804104c2 0x26c1a88acb06f2) (w 0xdc2014c0290072 0x180c62e4039841a 0xfdc2e080388083 0x231407c83de8073)) (q (w 0x19e4fe83b301b2 0x1b4a03ac41d1241 0x20403e8e87096a 0x103c26b8b89028e) (w 0xa204dcbe507c6 0x3a2c230402980da 0xdfc28b870e81d3 0x200c3864109933e))) (q (q (w 0xc1c13b837c8237 0x49e040825e8247 0x4ae21f843b0da5 0xa42075c0eb0295) (w 0x285c1d241358962 0x5061d582f28277 0x51e21b8b1715d1 0x6b40a780231211)) (q (w 0x23ac41d402381ee 0x58669f859881ef 0x1afa047c08f0455 0x1fc17882ef0586) (w 0x52c0a7804f0352 0x340098754809f 0x11a42714169871e 0x61e2c083a882d7))))) (q (q (q (q (w 0x17f422a8c8d0b31 0x6660da80ec8323 0x3b20d1c20901d9 0x24c07641ad837a) (w 0x6be0e080ec8127 0x2520d8c1b701d9 0x9640764095847a 0x6de14180ec836b)) (q (w 0x3b20dec20701d9 0x94407641c184aa 0x21e04380ec8397 0x3b20dcc1b901d9) (w 0x9f407641d18502 0x77e12780ec83a7 0x3b20f2c91101d9 0x25bc07641ef92da))) (q (q (w 0x7ce57480ec83e3 0x3b20fdc89301d9 0x2ca407642039672 0x8262de80ec840f) (w 0x3b2105c23d1511 0x2ea4076420d965a 0x84e5cc80ec841f 0x3b210bca7701d9)) (q (w 0x2c9407641d983b2 0x88e45180ec8437 0x3b2115c55101d9 0x31cc076424f9116) (w 0x95663680ec84a3 0x3b212bcbd501d9 0x327c076425997f6 0x97e64d80ec84b7)))) (q (q (q (w 0x3b2130cc9101d9 0x35ac076426f9ac2 0x9de63a80ec84e3 0x3b213ec9a901d9) (w 0x8f41eb428188e2 0xa1633580ec8507 0x3b2143cc2701d9 0x8f4514428f8c5e)) (q (w 0xa7e59580ec852f 0x3b2150c23d149d 0x1b0c07640118022 0xaa656780ec854b) (w 0x1192157c7bf01d9 0x8f446142c3847a 0x7600e80ec859b 0x3b2167cc5b01d9))) (q (q (w 0x39e407642d58b92 0xb661fd80ec85af 0x3b216ecc6f01d9 0x41c07642f19a56) (w 0x4e609c80ec820f 0x3b217bce7501d9 0x39dc076412d825a 0xc1e5b980ec85f7)) (q (w 0x3b2186c6e701d9 0x2434076430f99a6 0xc764d880ec8637 0x3b2087c10f01d9) (w 0x464076432b9546 0x1be11e806e8233 0x3b2064c0c901d9 0x1a1c076432d96fa)))))) (q (q (q (q (q (w 0x10e02180ec865f 0x3b215fc2bf01d9 0x1a2c0764331967a 0xde01b80ec8667) (w 0x3b2055c0ab01d9 0x6fc07642c7858e 0xcd666d80ec837f 0x3b213fc27f01d9)) (q (w 0x1fcc076434b8b8e 0xd3e1c280ec869b 0x3b20e3c1c701d9 0x2f8c07642018402) (w 0x8f611e838086a3 0x3b21a9c46d01d9 0xc40764357914e 0x23e04780ec8063))) (q (q (w 0x3b20a3c14701d9 0x8e410140ed9092 0xd761318d5a8407 0x281456884c10a35) (w 0x17e21b0c52d0a56 0xcb21b7c5490a86 0xf74268432d89da 0x141c04743718b52)) (q (w 0xfdc2608394811f 0x1534296437f8b0a 0x2bbc2a043818c66 0x9b42f040898112) (w 0xe1622088208707 0x21121c7c4ed04b9 0x59c43143919ac6 0xe4e13c837a82cf)))) (q (q (q (w 0x5e43c480630f09 0xd960bc8364872b 0x196a1cdc4b10735 0x141c698407380e6) (w 0xe9652188728743 0x22aa1d7c75b0f99 0x384a1e1ce9f008e 0x279204fc8ab013e)) (q (w 0x159c23943c7899a 0xf1e0a983c68793 0x2260b483f70111 0x10ca1eac00f0df5) (w 0x112465c43d79602 0xc0df835687b3 0xf7e189881087b7 0x20b2170c2e114cd))) (q (q (w 0xf9640f875f13da 0xa21f4c8eb1b85 0x11044764325864a 0x217a1f6cd911bbe) (w 0xbdc6c888ed0856 0xdea1fcc02916c6 0xd24183826316c6 0xa40d18341068e)) (q (w 0x1b2c049818487f7 0x10c1fb81470b06 0x1f621ffc0290346 0x254a201c0290bc6) (w 0xa41fd855b03a2 0x16a416a81b507ee 0x68c2b1834f057e 0xfe4244802907f2))))) (q (q (q (q (w 0x158c24483fe85ab 0xfe601483f70d96 0x2f2a1fdc05912a5 0xab401443ff8c9e) (w 0xac61588028855b 0xa2159c2b30051 0x68c014436786ce 0x101e26a80288347)) (q (w 0xa2099c1330051 0xcf401441318262 0xce619c8028867b 0xa21a0c3410051) (w 0xd0c0144345868a 0xd1e1a380288687 0xaaa0fec32503f9 0xc9415342ab864a))) (q (q (w 0x7e619281f8854f 0xa215bc2b70051 0x6f401441ff83fe 0xae615c8028837b) (w 0xa215ac2b50051 0xda40144337866e 0xcee19d802886d3 0xa20f2c1e50051)) (q (w 0x160c0144409925a 0x103e28880288817 0xa2214c9670051 0x7ec014444388ba) (w 0x1146597802883f7 0xa2104c2090051 0xc942d0420b8416 0x84e109802888a7)))) (q (q (q (w 0x17ca10dc21b0051 0x88c014445d864a 0x11962c480288447 0xa2169c2d30051) (w 0x286c014446d8ab6 0x95612a802888e3 0xa2239cbd10051 0x2e7c014447998ca)) (q (w 0x11fe4ff802888f7 0xa2241cc9d0051 0x97c014425b84b6 0x986130802884bf) (w 0x1ac2242c60d0051 0xc94627448b864a 0x12966c38028893b 0xa213bc2770051))) (q (q (w 0xa0c01442818502 0xa1e14380288507 0xa2255c6190051 0x3564014428f851e) (w 0xa5e14b8028896f 0xa2260ce1f0051 0x15dc01444c38c6a 0xa961528028898b)) (q (w 0xa2154c2a90051 0x188401442af855e 0xb0e16180288997 0xa2266c9d50051) (w 0xc9473942cd859a 0x7600e802889a7 0xa2167c2cf0051 0xb7401442d785ae))))))) (q (q (q (q (q (q (w 0x41e083802885bb 0xa209cc1390051 0x1674014406580ca 0xbde17b802889ab) (w 0xa226fcc3b0051 0xc1c01444e199e2 0x13be1928858860f 0xa2186c30d0051)) (q (w 0x1b2c01444f38caa 0x13ee6be802889eb 0xa220cc4190051 0x8bc01444fd8cfe) (w 0xc6e18d8028845f 0xa2068c0d10051 0x10c014432f865e 0x13fe192886a8087))) (q (q (w 0xa215fc2bf0051 0xbc01443318662 0xde01b8028805f 0xa2055c0ab0051) (w 0xb1c01445039516 0xcd619a8028858f 0xa213fc27f0051 0x1e5c014434b8696)) (q (w 0xd3e1a780288a0b 0xa2284ce4f0051 0x187401441c7838e 0x145e19288088a23) (w 0xa228dc3251045 0x214c014451d8bc6 0x876192821c8053 0x3aa07ec32501f9)))) (q (q (q (w 0xc9404640eb864a 0x14d61928676811b 0x42027c325009d 0xe4c388432583e2) (w 0x119419243938fb2 0x1c429ec50308cb 0x15064f18af7022a 0x4d2028c05108a5)) (q (w 0x192c07b854d81f6 0x23b4277876281ef 0x13bc3b645518f9e 0x154407b87d91b22) (w 0x11bc20c40f78a72 0x1d5a277c335080e 0x1f5a1fec7dd07fa 0x4d407d87dd0fbe))) (q (q (w 0x278c07d80fc8ab7 0x218c4388d9101fb 0x15763ec879d10aa 0x1e3447680fd1095) (w 0x156c3e78843107e 0x5d4049855d148a 0x7ac29c82d50272 0x154207bc0f7037a)) (q (w 0x3f624080fb026a 0x3f209cc1d10655 0x37207bc53901ee 0x24f206ec5510a82) (w 0x37207ec31d0126 0x37607b85390c96 0x1f3a195c54107f9 0x37407b832b0a82))))) (q (q (q (q (w 0x3de22083e481bb 0x37215dcdab0575 0xc2c17640dd80da 0xc0413d82fe8657) (w 0xd241ee837909ce 0x19841a18599033e 0x4c442288811136 0xbc19a80990a12)) (q (w 0x6f40f5801d0912 0xf960de863884f7 0xbfa1fec0990012 0xcec46a84218842) (w 0x7fc1fe8115067a 0x39621fec099035a 0x6ec07b8e29143a 0x3de244801d07fa))) (q (q (w 0x12244228c671085 0xb5413d80f7103e 0xd1a07bc0dd003a 0xbc28482470262) (w 0xfec6e9427b801e 0x21121fdc099035a 0xfec421881f18ce 0x3dc13d8489003a)) (q (w 0x3765b182d501ba 0x3de1a8846b030d 0xde20c3c1b7061d 0x12c45e342d591da) (w 0x6dc68a84e4861f 0xd9c28986010802 0xea21a8c1bd0346 0xfee04984dd1466)))) (q (q (q (w 0x11a416a8175061e 0x10641a4845508de 0x1c0c29c81bd0686 0x124425d43fd8346) (w 0x61c1fd800b08d2 0x17ac32e8e0a8017 0x106624a8601036e 0x35c42838139183d)) (q (w 0xc3c22a84bb0832 0xff409881750016 0x9fc3818539037a 0x45453981a301ba) (w 0x226c0c8400b87fa 0x28ec38e4191908a 0x115418787cf103e 0xa3c09c8187176e))) (q (q (w 0xcf419b8539080e 0x3740d181bd0016 0xd2468983068017 0x255a183c341068e) (w 0x14743e743fd89c2 0x11c427b84c0880f 0x85c0d8832f1c1e 0xae4087854f036a)) (q (w 0x9fc29c83070566 0xc9220cc00b01ba 0x47c130444194b2 0x139429d85e8823f) (w 0xa7c0d8818b00c2 0x6d410b821304ba 0xacc15c810f0a9e 0x2c20c8539060e)))))) (q (q (q (q (q (w 0x2e5b180dd04fe 0x130c1868563069d 0xbfa15cc1a3055e 0xb4c0c78037035a) (w 0x11b41a083fd06da 0x4cc0988261185e 0xae60d1827d0572 0xf744218d451089)) (q (w 0x6dc68a8b230006 0x122415c8483002a 0x7fc0f582810a12 0x3c017827b02ea) (w 0x1cc07c815a860f 0x1c740a7837908ba 0x1e34422889b0322 0xcb46ad80710006))) (q (q (w 0x307a039c489005e 0xd240f580730332 0x5d418380b10502 0xbc13d81ff001e) (w 0x2d8c00580dd0572 0x141c45e837a80e7 0xa041a4807304c6 0x1ce06e800b005e)) (q (w 0xd44200847b0c71 0x6d20adc513037a 0xae4107815b09be 0x8540cc82fe8323) (w 0xad4265820f983e 0xae40ff81bd0c72 0x226c2e942158322 0xd1c0da81bf052a)))) (q (q (q (w 0x64615c8191042a 0x6dc2368b130685 0x12240c88263185e 0x2c06e807316c6) (w 0xbc0ba827a80e7 0x6b452c8d5a8323 0x2d8c08a8217066a 0x6fe00580730262)) (q (w 0xdf418088d505fd 0x1cc5b1811503be 0x6dc617846d04c6 0xa400580dd037e) (w 0x1cc0998131048e 0x2c0df81b7185e 0x12c3b1402981ba 0x8561a483408097))) (q (q (w 0xa44a68d710095 0x2d8c0df82630a0e 0x1cc09981310322 0x181a005c00b01ba) (w 0x24f419940298562 0x1ebc165404b8126 0x1ddc3e887cd0eae 0x20ea039c3490e0e)) (q (w 0x10d41d584b113e6 0x192c039834b0126 0x3746c8839a81bb 0x67c131820681bb) (w 0x1ed4269837d0e3a 0x211c41f878d11da 0x2d8c00580dd0f9e 0x14841a640dd8a72))))) (q (q (q (q (w 0x1c4438d871f0e32 0x6c409c8d8f0e16 0x1cc1a5828f089e 0x1b4c18740738896) (w 0x18ec21c8127087a 0x215441c87d91052 0x14e400580730f3a 0x2d5a039c16301ba)) (q (w 0x18ec0e6812305a2 0x210c3e782d50046 0x16c43998b630247 0x20bc6568e7b0b32) (w 0x1cc423881f108a 0x37400581eb0346 0x2d8c03982d481bb 0x1ce06e83450692))) (q (q (w 0x376258819b075d 0x2c03985390aba 0x15bc13482ba8323 0x2f8423185ad0962) (w 0x6441cf898f0cbe 0x11920cdc0730346 0x140c1a381830126 0x19412741b18886)) (q (w 0x211c47687b50e3a 0x10c0d881a30336 0x642032c5390016 0x143415f419182c6) (w 0x7ac0d18cb08337 0x12b43368656837f 0x2b9474383050c7e 0xd2414a80fb1446)))) (q (q (q (w 0x212c0df8345068e 0x211c421878d103e 0x1cc03281910f9e 0x12c40a040658016) (w 0x2c0a68071086a 0x392039c065022a 0x1cc03281150c96 0x1cc06e815680e7)) (q (w 0x1ce03281150016 0x3ec4f988b702a1 0x454039839f0962 0x18c3e5407380ca) (w 0x2542031c7d50f9a 0x252c10d40e58bba 0x100c42f82f68283 0xf8418f419180e6))) (q (q (w 0x14c25c867910ae 0x3c4134859715c6 0x113c22580e50616 0x9cc0284053803e) (w 0x7c4a880f100a6 0xe140a5814d0902 0x64403981570722 0x20e2028c065022a)) (q (w 0x504029c81d0ee6 0x142039c56308be 0x3574484405182c6 0x10d447683ab06fa) (w 0x210c08a814d00e2 0x396028884700ca 0x68c01b82d30219 0x3965b180e48323)))))))) (q (q (q (q (q (q (q (w 0x1ccc13981230439 0x23b40e6837d0c76 0x1f3c4228cad0046 0x207c4178843108e) (w 0x1c40cf82228047 0x504298814d0ab2 0x220442181150046 0x1440728b63108e)) (q (w 0xe4a011c00b00ca 0x13b4028c14f01f6 0x3961a4806580e2 0x872091c115095d) (w 0x377436641bf839a 0x4540388510840f 0x10210ec14b029e 0x68c4ab85c1099a))) (q (q (w 0x93e28e87cc8083 0x93c38b851d0fb9 0x17b2127c27f0082 0x1c5c3ee4269853e) (w 0x2c127802284f7 0x38f4157424f880e 0x41c2b1850d000a 0x160d189570b82)) (q (w 0xe6a083cb63049d 0xd9c147424f8616 0x45461581870c02 0x61e0a7814b00e2) (w 0x52c0c381150361 0x23ac2b0418781f6 0x61c14fc7570f9a 0x9fc021800b0a72)))) (q (q (q (w 0x288a0c3c023020e 0x16ac05886b90a6a 0x12c2f581eb0f1e 0x87c13182750956) (w 0x211438e82d512a2 0x210c41f878d11da 0x23c02181870f9e 0x122a0c3c023020e)) (q (w 0x18441688b310f4a 0x72432280710a92 0x17b460f856d04b2 0x25443838263043e) (w 0x61c4e041c98616 0xee416a42598016 0x23c45e818704b2 0x93c3e641878046))) (q (q (w 0x3ec25886b4849f 0x10e455f83ee84b3 0x1f2c475843d07c6 0x115c12c87770fae) (w 0x61c005830f049e 0x2bd4521424f820e 0x20f438385330c46 0x1e244188835106e)) (q (w 0x72212cc7cd103a 0x7e20e4c25904fe 0x188c69182190d4a 0x1f7430880630c76) (w 0x7243e887d70f96 0x2c127802304b2 0x2302031c107030e 0x1abc07881a50556))))) (q (q (q (q (w 0x28044df80eb1486 0x20f418587070c46 0x20743c48831106a 0x7341e7808c81d7) (w 0x20b41f18439087a 0x1e9442e886710da 0x2544383821f0e2e 0x1f32046c0eb0616)) (q (w 0x93c031808d04f6 0x18e08381870016 0x87c229891f1cf5 0x2544093863b04c6) (w 0x211416a8cad039a 0x18c3e7882f103e 0x41c0c380230016 0x2fd429981be8047))) (q (q (w 0x18e31d886710da 0x514419883f0135 0xf8c4f98b890a46 0x118c53c895b0766) (w 0x61c011839f131e 0xa011c00b020e 0x34c10d408d805e 0x1c426a409b811a)) (q (w 0x158c15f84a51662 0x246422f837081a7 0x2d8c3b180d305ae 0xbc16c85090682) (w 0x20bc2b181a30046 0x253c28840d38016 0x26c069821b0282 0x1224011800b0ac6)))) (q (q (q (w 0x2cc43b1409b8046 0x20bc0178c2b00e2 0x6f444e834681a7 0x210c5fb829501a6) (w 0x2345b18845105e 0x236011800b0136 0xd7a069caf10039 0xe141ca80eb8962)) (q (w 0x38a40698b81003a 0x319c4ad40d3803a 0x74069898f08c6 0x3c63c280ea81a7) (w 0xc9c0d3845b0f35 0x10f40e6828b082e 0xf8c11b84390c76 0x8ec5dc8bbb01e2))) (q (q (w 0x22f400183db0036 0x8c00580d307b6 0x207a04dc08d0136 0x20fc3c6882f00ce) (w 0x2c046809b1086 0x96a005c0230912 0x298a011c01506d2 0x13741d4408d89e2)) (q (w 0x34e285816a8137 0x6c438183fb09dd 0x2c069800f07f2 0x11c427b828481a7) (w 0x6d4118833081e3 0x1eec078832f0066 0x68c28882af0552 0x6f427740338016)))))) (q (q (q (q (q (w 0x3c428f834681e3 0x41e29c80330e06 0x139c030c0610a79 0x110c1a38183020e) (w 0x14e4019870301e2 0x149c2548bc6820f 0x5165db84550a1e 0x12a412b80450241)) (q (w 0x12dc2048d13178e 0x12a4293865101c2 0x241a18349178e 0x1c0a28bb708aa) (w 0x41c00580d30066 0x1c5db851f0a72 0x14e40698033020e 0x11657b84128067))) (q (q (w 0x181a069c10f04d1 0x39c1bc40e1866e 0xe9c41b40e79106 0x395a083c835107a) (w 0x7746ad41218396 0x20e20a2c5ed183e 0x24f41384107820e 0x61e1a480e682d7)) (q (w 0x123c61541a5809a 0x69e0de81a30096 0x1420dfc2550d65 0x30ac344834900e2) (w 0xcc02581a70696 0x14e400581a3037a 0x106c589866880a3 0x30ac219809b0a52)))) (q (q (q (w 0x14413181cb17fe 0x68c0e281bd0066 0xcd2028c5390016 0x120a0d2c34b034a) (w 0x1c402241a78566 0x6940288e690272 0x14e40d386010016 0x25440ea41a583fe)) (q (w 0x69413181d1008a 0x14e40d3860100a2 0x194615404583fe 0x6f429c834b0692) (w 0x1f72028c0330346 0x25440d2c7571202 0x14402581c584c6 0x49c6ef404b808a))) (q (q (w 0x14607d8cc70a2e 0x144038819f1ab5 0x6fc3ee405195ee 0x14e42ae80510f9a) (w 0x12c202804503d6 0x7140de81a30066 0x1a240ea4045808a 0x1d5c30f8b311972)) (q (w 0x31540db80510f9a 0xcc0d38601036e 0x2c02281ff0346 0x35b46d7404b8a72) (w 0x1460a7814d15ee 0xa3a093c14500e2 0x49c13181b71626 0x68c0ff80450096))))) (q (q (q (q (w 0x6c2022c5390066 0x153c286831b129e 0xd141a3850306d2 0xd1c019819b0a22) (w 0x6c2025c539008a 0x36540ab41278086 0x1f2a0a2c34901ce 0x1f5c3ab87dd149a)) (q (w 0x49c38381578f9a 0x12c0a283450692 0x1141a280330016 0x140c1a380d30a72) (w 0x39c3ec4033808a 0x1f7408287d8808b 0x5ac0f9404b8fae 0x34e019811514b2))) (q (q (w 0x39e0f081db0369 0x1102093c451026d 0x454093836706d2 0x68c1fc80430066) (w 0xfcc2a580de824f 0xb43c180110642 0x51c11181ef1972 0x53403881c703e2)) (q (w 0x68c08a800b043a 0xfe40218033188e 0x516056836c81bf 0x11441a080fd0f61) (w 0x10c09381a301be 0x149c5a1804881bf 0x311c0b7854b014a 0xd0416f8db906c2)))) (q (q (q (w 0x11040db82b305a6 0x104683808f04d2 0x68c1fc80df04fe 0x14e401981150016) (w 0x36e461540498086 0x10c08a814d00e2 0x11a44ec84ba8087 0xcd4049809b0a16)) (q (w 0xcf438181311466 0x2c01985390092 0x34c02480330086 0x12665c814a8087) (w 0x143c08485270a96 0xcc29c81150016 0x1240b681908127 0x2b416f8277005a))) (q (q (w 0x153a04dc23106da 0xacc74680ed03a2 0x1ec40d1809b0682 0x4cc09882610126) (w 0x14e401981150016 0x122049c0430346 0x135402e80970d12 0x14341a084e11b72)) (q (w 0x68c29c81150016 0x10c01980930282 0xb741ac82f08127 0x69204dc1a30402) (w 0x24c04d826313c6 0x5ba049c033022a 0x136c293852b0a96 0x98428383f50b52))))))) (q (q (q (q (q (q (w 0xb411140ad8346 0x294024402b8056 0xd0401b82df0056 0x97c286818518ba) (w 0x9841fa81b7015a 0xcc08a81330262 0x2c049827f0346 0x312c0e3402d8a72)) (q (w 0x1404d85071b72 0x10c0198093005a 0x3a341ec814a800b 0xcc0218115005b) (w 0x1a240ab40378016 0x3a340a589e31972 0x10c00280370093 0x1b40058033022a))) (q (q (w 0xce1d68866800b 0xde0a983a11241 0x7fc19a81390c01 0x231401988608087) (w 0x1e9a019c107040e 0x1d146f38ca3025e 0xbfa049cd8d1976 0x311c262819903b2)) (q (w 0x26e0d1834106ce 0x3141698b43150d 0x311c09b84c50a4e 0xd82056c54b083a) (w 0x9f4056808502de 0xd0411c809b057e 0x2dd416c8509050e 0xfe42448563059e)))) (q (q (q (w 0x68c002800b0062 0x14242b1894e8137 0xc428882af0986 0x34e0d180050016) (w 0x4cc3e080a70299 0x1400580310262 0xc606981150136 0xc40a085630911)) (q (w 0xc6069809b000a 0x15a204dc89105fd 0x29e287832908d6 0x10d426c83d30a4d) (w 0x11ac0e083a90866 0xcd451980d705fe 0x2c0078509068e 0xbc14082df0812))) (q (q (w 0x1c46ad40d3800a 0x38c17e80d7829e 0xdec131800501a6 0xa041a480a7096e) (w 0xcd40058a33180e 0xbc0078509068e 0x1ac01880050912 0x38c04d40a7800a)) (q (w 0xcdc6158071029e 0x26e1a4802f037a 0x26c1a3826f0a11 0x8bc1b384c50332) (w 0xa0405380310016 0x30aa04dc005005e 0xd1c0f581070746 0xdec13181e50a12))))) (q (q (q (q (w 0xa041a4809b0376 0x12240538031005e 0x1ae002806b000a 0xca41b380f70045) (w 0x24a40e585ea8137 0x28cc19a809b0116 0x3c1408509068e 0x22e0058005005e)) (q (w 0xbc0de81211855 0xd1a04dcba3000a 0x17b461780a788da 0x22c04d827d077e) (w 0x1ae018806b000a 0x27bc33185870a7d 0x2c28784e50a4e 0x1c92045c1bd176e))) (q (q (w 0x26e224872b020a 0x3902069c65118f9 0xe742ba84e9128a 0xbfc0cf809b01a6) (w 0xde41bd830104f2 0x132c284801d0016 0x6f45db833508d6 0x22c00282810692)) (q (w 0x2c230870301e2 0x1222045c03100d6 0x6f404580090c72 0x22e018806b000a) (w 0xad434080610c71 0x1ac04584c3068e 0xada030c0050062 0x35a045c2ad01c2)))) (q (q (q (w 0xc0413182ff01c6 0xf1c04dc37906f6 0x120c1a486010332 0x14005808b0686) (w 0x89a045c1ff0062 0x6ec0c48b310102 0x73c13980930582 0x26c1bc837b0332)) (q (w 0x8dc0ff801d0c76 0xd240f58107040e 0x2fd4033822c8127 0x50c07c84d7087e) (w 0x81c11b803308be 0x24c019c23b020e 0x122411d81eb003a 0x81c083834301b2))) (q (q (w 0x24e002848903d6 0x81c08380d90065 0x18404580928067 0x10c2049c03100d6) (w 0xa5423685090272 0x122410384450126 0x7ac0ff81bd0116 0x1400e803100d6)) (q (w 0xf1c005408b80c2 0xdec13181b48127 0xd2423681990126 0x2c1178345068e) (w 0x3902049c0050116 0xd24261819f0822 0x74c23640d3868a 0x21c28440d783a2)))))) (q (q (q (q (q (w 0x35c06984cf00b2 0xa5432984450862 0x130c0498053068e 0xc403580610116) (w 0x29a030c005003a 0x66404d4087845e 0x120c1a186010692 0xf24333408b83fe)) (q (w 0x11b42f586eb0a2a 0x22c156810f066e 0x18424480370c66 0x22e0ff80050016) (w 0x6dc008840905fd 0xad410781cb03be 0x12245db8639019e 0x460de81ff000a))) (q (q (w 0x7fc0cc81df183d 0x26c1a483428127 0x21840338836814f 0x17ac2d583f10f32) (w 0xab4087836f0ca6 0x4404980a7052a 0x122401b81eb0116 0x1ac002800b00c2)) (q (w 0x98c5f840118062 0xd14035c34906f6 0xc4008827d010e 0x140058061006e) (w 0x174428c84888023 0x7fc018800518ae 0x18600580110676 0x32c61581c10841)))) (q (q (q (w 0xc4002802f066a 0xcec19e81bd03fe 0x223a043c0610022 0xfc44e588610952) (w 0x52a045c5ab0ba2 0x19a200fc14d003e 0x21c029808b070e 0x1400e81eb022a)) (q (w 0x7fc0188bcb0c1e 0x18400580110676 0x356a030c0050912 0x21e17f830114a6) (w 0x5340a5807101c6 0xcd40d680e90117 0xcf408a800b0262 0x532053c0050022))) (q (q (w 0x30ac03884ed1242 0x4540188005005e 0x1042065c1bd0022 0x7c03181bb06c6) (w 0x41c06582070066 0x440f58115014e 0x1840188005003a 0x1e4a00ec0050912)) (q (w 0x31417186270cba 0xbd43b783350bd6 0x21c0cc81ad03be 0x5340a5807101c6) (w 0xcf40ff81150c66 0x7424480370676 0x7e00280110016 0xdc19e81150115))))) (q (q (q (q (w 0x2c00f80930022 0x760028031003a 0x4400e811f0681 0xab419c8606803f) (w 0x237c0a9801e8067 0x44005822f0066 0xbfa00fc0050062 0x66419281d903ea)) (q (w 0xd041b3801f0b4a 0xc400e80110066 0x12240058005045e 0x296412e401f800a) (w 0x45410a837b04c6 0x7c275801d0022 0xbc44e85088067 0x18600280330022))) (q (q (w 0x18e0a680711ba5 0x4400e811505f2 0x2fd2043c0050066 0x194c0398975127e) (w 0x18404380e900a6 0x4540058033052a 0x122400f80310022 0x1dbc04d401f800a)) (q (w 0x8bc1a0834906ce 0xd0413e806a8067 0x7c01b827d0066 0x2c0028031003a) (w 0xad408782168017 0x7400f800b055a 0x356a002c011000a 0x12a005c1b91a26)))) (q (q (q (w 0x180424180118e0e 0x140ff80650016 0x2d8c1a18349055e 0x23ac22f87a08017) (w 0x4200ec2f30daa 0x61c008401f8692 0x28dc41e40318692 0x6ec00883630fba)) (q (w 0xabc01883428067 0x2e1a9800b009a 0x2c029c0c90669 0x2e00280b7000a) (w 0x2bdc1bd807106b9 0x6bc005848116c6 0x1419a83430692 0x44383804480c3))) (q (q (w 0x18415783430692 0x120c02189208023 0xde2008c01109d6 0xd0c005834907da) (w 0x10e1f382268017 0x2c02682af0061 0x13aa005c3430022 0x2dc00580118e76)) (q (w 0x12005c347000a 0x68c070403180a6 0x7fc00580310562 0x1363cf87ce808b) (w 0x11ec05083dd0ab5 0x11d406e8d9080a7 0x741d58e830ada 0x68c0f5804d00a6))))))))) (q (q (q (q (q (q (q (q (w 0xef42bf8e8280a7 0xcc32884e280c3 0x14c06a81a300c2 0xac430081b9008a) (w 0xa5419b803103fe 0xffa018c0050016 0xa40d1833703fe 0xa60d1833703fe)) (q (w 0xc401486390065 0xce00581a3037a 0x3545db81d702ad 0xa5401880290066) (w 0xa60d1800b037a 0xe7a018c10d0139 0x2c14a802903ae 0xec2014c005016e))) (q (q (w 0x592019c173021a 0x35e40b7852d1446 0x35946828033014a 0x8340ec80e703a2) (w 0x1c414a80050046 0x33406385030a22 0x8e005802909e6 0xec4088854102c9)) (q (w 0x8c4149825f01ce 0x13b415f856503f6 0x31c154851100e2 0x6d2022c4f3019a) (w 0x5411880538aca 0xafc27985030552 0x18600280290046 0x25c03081d10419)))) (q (q (q (w 0x13cc0048023008a 0x2c00285110412 0x39429e40238052 0x153a022c029068a) (w 0xd12030c4fd0a06 0xa40058061003e 0x7446b2401f8046 0x6e410682bd1ba6)) (q (w 0x14022801f0326 0x13aa00fc0290016 0x7c014800b00c2 0x31c06680308047) (w 0x76407382bd03a2 0x54c0118193041a 0xa40058005003e 0x1f3a005c005016e))) (q (q (w 0x1f743ab88eb13da 0x3254487814a803f 0x24a2011c0fb1232 0x17b42f5855f089a) (w 0x10d42af83d68053 0x120c1a180290396 0x68c002859f0c02 0xcd415881ff0016)) (q (w 0x142cf86010192 0xf92014c1ff0016 0x1c5400f40318346 0x12a43ba8164808b) (w 0x11452486510a4e 0x145db835108aa 0xa40de81ff0016 0x167c30040458346))))) (q (q (q (q (w 0x1f2a032c1ff0906 0x1c1c035c7dd0f16 0x1941a18349008a 0x1400581a30052) (w 0x20f4075884a808b 0x3ec185834c80cb 0x1cc35987cc80e7 0x199419a85ab035e)) (q (w 0x56c300829d0562 0x7ac00580050b3e 0xcdc01481a303fe 0x75c0354073808a) (w 0x18041588031052a 0x7fc002800b0b3e 0x68c0148073008a 0xc601b8b628053))) (q (q (w 0xd1a014c00b0052 0x8c00f403780c2 0x11601483468047 0xd1428182030a9d) (w 0x3ac3e74061825a 0x112039c7d10eee 0xa4002800b00c2 0x1a52005c005016e)) (q (w 0x1f443e687cf11d6 0x278c0b2402993c6 0x154c0148195008b 0x4c408a80298846) (w 0x2c0d180c9066a 0x1f0c0254061800a 0x68c03081bb13c6 0x242025c00b022a)))) (q (q (q (w 0x12c08a802d805a 0x45402584af0016 0x4600881a30016 0x6bc06483571d19) (w 0x4540028131066a 0x1f3a025c0110016 0x3ec36d8757011a 0x1cc3e640878296)) (q (w 0x157c4e9407393c6 0x42c171408b9152 0x149c295862902de 0x31403080730116) (w 0x167c0648601066a 0x7fc08a8005011e 0x68c005833d0676 0x21a030c04b0022))) (q (q (w 0x1403081150092 0x126025800b0346 0x122025c9e300d5 0xf2008c0110062) (w 0x52c071814d00e2 0x1400880b6807b 0x4cc0c284f48023 0xca024c3f70262)) (q (w 0x764073818b018a 0x1314038805d09da 0x13f40248367064a 0x1417d800b11ce) (w 0x2c7c21b40338022 0x11440688479063a 0x3062030c2a50682 0x98c0628033014a)))))) (q (q (q (q (q (w 0x764073818b188e 0xc94262805d041a 0x18427e8d0506ce 0x2c00282fb0092) (w 0x8c40a240338022 0x15946e981b509da 0x124030803303d2 0x44005800505f6)) (q (w 0x60c38a83408067 0x4cc09880110ef2 0xd401e405d8016 0x1740d7802b1ba6) (w 0x440058115000a 0xf62b282228057 0x50408a856500c5 0x2c00880330056))) (q (q (w 0x278c3bc402b800a 0x4c4099802d05f6 0x440058115000a 0x4540158029005b) (w 0x2d2014c0050016 0x1f743e685ad09f2 0x6ec4f187d90fae 0xac00581150052)) (q (w 0x48c0054029805a 0xa60158029005a 0x2eca015c4fd0081 0x46444e80ad02de) (w 0x1246838085025a 0x2c008800505f6 0xbec024802b0046 0x1400880290016)))) (q (q (q (w 0xb62838e8c8057 0xa4005811504c2 0x10601580338022 0xac02080530281) (w 0x126002800b0022 0x1242838c4b0079 0x2c01580410282 0x1046dc8029000a)) (q (w 0x634220402b8016 0x4540988133031e 0x8aa01ec00505f6 0x60a020c21306ce) (w 0xd9c1a08451113a 0xbec08a84fd0882 0x1142934049800a 0x12408a80230116))) (q (q (w 0x44014800b007a 0xcc011c02b000a 0x13f401680408067 0xa4096800b022a) (w 0xa601180050022 0xac00581150095 0x8e01480330046 0x27944908113071d)) (q (w 0xa6011801116c6 0x88c098813302fd 0x54409f80711386 0xafc60d80fb0a62) (w 0x279449086890156 0x2c08a800516c6 0x1f02015c023073e 0x270c0a881310266))))) (q (q (q (q (w 0x6ec60d8c5901f6 0x8ca016c73b022a 0x16474188bd03c6 0x6bc10b8dd3006a) (w 0xa4015802d0012 0x54c008800b000a 0x8c0188023073e 0x1431b8005016e)) (q (w 0x4c4099818e800b 0x2e1e187d48013 0xbaa008cdcd1031 0xde2011c2990606) (w 0x18141a4837b07be 0x1ae42cc85ab081a 0x8fc08d40298c96 0x3504174402b848a))) (q (q (w 0x103420b8df2805b 0x93435c85990356 0x287c33c82ee8063 0x20843c2802312a2) (w 0x8e03d80831bbe 0x251432b84150965 0xce06184ff058a 0xcc0d5802717d1)) (q (w 0x17e40a7814d0afa 0x5643b440338ae2 0x9141d58160806b 0xf603886df13ee) (w 0x1dc385871f0151 0x234419d88008083 0x1162e189570b82 0x40a024c05f17d1)))) (q (q (q (w 0x103421b83eb0756 0x12e2cc859507ba 0x2d5c14c830305d9 0x1c410286c90096) (w 0x524041807f00f6 0x12e00281a1048a 0xdec025822506d5 0x141cc8243048a)) (q (w 0x2fc195404b8292 0x347a025c1490096 0x12c0bc817b02ee 0x2542025c00513c6) (w 0xbba011c0230486 0x38c418580538486 0x8c4f1804b0292 0x34f2025caf7000a))) (q (q (w 0xea464a83670c4e 0x17342e587cf04a6 0x32e46e785eb0d12 0x46c38882631a1e) (w 0x1ddc29c814f0422 0x166002804b0fa2 0x143e887770a6d 0x16402fc7d900bb)) (q (w 0x10a43bc40598096 0x1284274889f08aa 0x23ac1d58c9505e6 0x33d40ca84350f9e) (w 0x16460189b700e2 0x1402581650a72 0x11646c585008097 0x1f3c64a844b01d6))))))) (q (q (q (q (q (q (w 0x192c6bc83170d12 0x332416487d10eee 0x22202cc0051156 0x8c57b40618782) (w 0x1a240374023800a 0x46008800480c7 0x14e18580531831 0x1ae02585f10021)) (q (w 0x1f2c601802d00bd 0x1ce035804b000a 0x149202ec06b00b9 0x2163e788eb0f5e) (w 0x1f340a78cb900c6 0x1402e87d90072 0xe603580730096 0x17044be86bd0109))) (q (q (w 0x1843e680590fb2 0x1cc01c8071136e 0x14025806b02ca 0xc0c4df40398a72) (w 0x554126404b943e 0x1766e6800480b3 0x15ac1dd84bf084d 0x7436a83cb0932)) (q (w 0x12c48040618d42 0x1e2441e849d082e 0x8ec34e84a708be 0x52457d8c150756) (w 0x1c401c802313c6 0x1457b807f00f6 0x1cac20e80528097 0x396409d4063800a)))) (q (q (q (w 0x4d4422406b81f6 0x13415180a880e7 0x1cc7228135107e 0x1fc038843307ba) (w 0x1ac00280fb029e 0x121c54a89e2809b 0x182c32883a90a4e 0x182026c04d1492)) (q (w 0x1fc03d80fb0846 0x1c6c2b5804080c3 0x3fc031805302da 0x1fc03b804d00c2) (w 0x442a9814f00e2 0x8c02580fb0072 0x1d5a008c0050a72 0x280431540239662))) (q (q (w 0x154c174861111d6 0x143e587dd0eee 0x1c42020c7cf0bae 0xd540b6804b8422) (w 0x2de465c8041009b 0x143e587d10eee 0x10401187cc8083 0x14e40028c0300be)) (q (w 0x1d5a011c0390022 0x1f7400287d9091a 0x1f32020c0110072 0xdfc293875714ca) (w 0x3252029c165003e 0x18443e788eb07a2 0x149c32887fe80bf 0x175c029805f1492))))) (q (q (q (q (w 0x5943ee80230082 0x14e42a980390022 0x2092011c6370023 0xd6c1bc4039808e) (w 0x11dc01c40418626 0x22ac664826d02ba 0x11e07980568073 0x53c0a680671c22)) (q (w 0x21546fa882910c6 0x1432583650072 0x11da01cc0230b16 0x15a029c26d02ba) (w 0x215443180671c22 0x2de403480b900a6 0xec447405f8106 0x261c5ef8a0106fa))) (q (q (w 0x208441689971052 0xe41b2805f104a 0xe6011858b000a 0xee16682ad0c0d) (w 0x40401f83110aad 0x2ddc29986df0ade 0x14dc4128da900e2 0xe1404c836508ee)) (q (w 0x4431b839103ee 0x24ca01fc039000a 0x19d418f83130972 0x2642be801b082e) (w 0x2e421e863702ce 0x53c034826504ce 0x211c434870d0872 0x21543ce8df51052)))) (q (q (q (w 0xe40028011007e 0x3774344873c8037 0x8445ef83190e32 0x22ac029815d104a) (w 0x14011836504da 0x1d2a01fc01b0072 0x14e00286891afe 0x21c4019c0330bed)) (q (w 0x218c3a680530bfe 0x20a4434863702ce 0xfc42a879d1bea 0x1400882e50036) (w 0x6cc02c401b8072 0xe61338a1f0d32 0x287c113869905b5 0xfe401826714ce))) (q (q (w 0x330c12685910bf1 0x1aa40138025054e 0x93201cca1f0072 0x4012805383fa) (w 0x2e450f803f0d3e 0x200c01c400184ca 0x2fc49f40258106 0x53c03f80a90182)) (q (w 0x2f42fd40398296 0x1fc05440598176 0x7ac131824880bf 0x1860028957160e) (w 0x18e30a861305c1 0x2de40348067008d 0x219c42e87a50766 0x142b1808300c2)))))) (q (q (q (q (q (w 0x11b424140478b16 0x2ddc12440619946 0x7ac13180610512 0x20b44ab8045160e) (w 0x6c00884fb008e 0x11600280230ac6 0xb0c00180070c71 0x2fa2023c069022a)) (q (w 0xc42e78155076e 0x15f4020826504ce 0x210c44d87630e1a 0x200c023883f108a) (w 0x2de403480b90106 0x1c3403186848083 0x1c105829506de 0x200c0018439087a))) (q (q (w 0x243c03481150106 0x1902003c0690082 0x18cc194850f1332 0x20d474d87688083) (w 0x19c14d81ec808f 0x18600280831006 0x331407c8043106d 0x18430a8a6700ce)) (q (w 0x20c40182110e1a 0x145bc80690172 0x1c02080470476 0x142eb8069022a) (w 0xc411f8e40800f 0x1c3429982650afa 0x1c433885d10da 0x2de403488030172)))) (q (q (q (w 0x1e00285d70106 0x9c2fc861502a9 0x8fc1a38be9052a 0x994133803103d6) (w 0x1c3408a80b90afa 0x9e299814f029a 0xc612082430091 0xa431e802b1825)) (q (w 0xb3414a82ad0bf2 0xdec1be83490bb2 0x209c29980270062 0x20944108785105a) (w 0x175c0088045000e 0x1e01180050036 0x21343868a010001 0xecc02b40019006))) (q (q (w 0x1a404188030172 0x1a7c029401b96f2 0x1c341328a1f0b9e 0xedc27f40299006) (w 0x15142a1836f0aae 0x280400d863b0052 0x1a440180b90002 0x14172808316f2)) (q (w 0x155432140018b16 0xa9c49f85f90936 0x287c02a86a9049a 0x28040a6870d0052) (w 0x17c00dc03900b2 0x1e144c3803900b2 0x162c00088251042 0x6325800505ca))))) (q (q (q (q (w 0x213443080250e19 0x1a405c80831006 0x14cc019402596f2 0x6e30888030036) (w 0x304c2be81ab09fd 0x15142a1885106de 0x184450080250036 0x2de403488030172)) (q (w 0x16402f40258106 0x1e144c3801b0072 0x401288251042 0x1401180070c96) (w 0x2152000c01105ca 0x1e2a285470706 0x140078509052d 0xa60cb86dc804b))) (q (q (w 0x7ac0c08473013d 0x1466483490682 0xa4423402b8a12 0x158c57580990056) (w 0xac1ea4029805e 0xf429b402b801e 0x210c42388451136 0x8bc01d4033800e)) (q (w 0x21b4299803c8077 0x21a40188026807b 0xd241bd8cc910c6 0xee1b2864b0076) (w 0x277401e848d0375 0xcc01d85371992 0xac11d83650132 0x21c201ec0050052)))) (q (q (q (w 0xf441c8167027e 0xac11d80330076 0xa400283650132 0xbc00880010046) (w 0x192014c0110002 0xfc386402b8f4a 0x3cc07c80a9029a 0x5c2019ca010072)) (q (w 0x1d3a01dc17b02fa 0xf63958e8f083a 0xa0c1e28dd10029 0x5d404a813108f6) (w 0xfdc3f58b4d0866 0x2bac01784fb000a 0xfe02d882e802b 0xe040378ddb15b1))) (q (q (w 0x17041ee8003007e 0x158c017800511a2 0x3e4054801a807f 0xec01c88430037) (w 0x91c01580b10006 0xca020c23b05ca 0x184401c80590036 0x10401d8211007a)) (q (w 0xbc00a823b007e 0xa4172800515d6 0x4400080230ac6 0xbfc2248322802b) (w 0x62c12380e30032 0x240a58cd502fe 0x9428481150262 0xd02004c005001e)))))))) (q (q (q (q (q (q (w 0xa8401882951626 0x20bc07a802717ee 0xc3c68843108a 0xbc11d85d70c96) (w 0x226c09f882e8033 0xbc00c802b0006 0x30fc1a240038476 0x8d429d82a108a2)) (q (w 0x2dc42f685e50a4e 0x240018ba316de 0xa40118015005e 0x60008011000a) (w 0xdcc4204003867e 0x4621d88408013 0x3642538375095a 0x20b43d2845f1216))) (q (q (w 0x2d8a00ac83d10e2 0xdda001c0010006 0xc0dd40198a0a 0x2200dc00102b2) (w 0x12b43a980d90252 0x256c5f08a790c22 0x1cec00a8365003a 0xe7c07d80070bea)) (q (w 0x9b418580188013 0x134200cc0051072 0xf2c1da822d0b4e 0x6422f80d9094e) (w 0xd940a98753022a 0x17d42548005000e 0x124c057401981f6 0x191425682990342)))) (q (q (q (w 0x20741768cc706e6 0x377c4cb8829130e 0x1cec00a80090032 0x6c2fa8365000e) (w 0x154c000839f01f6 0xe940e14007800a 0x331c25684b50342 0x20fc47682e708ea)) (q (w 0x58c2eb85530cbe 0xe7c07d80db02b2 0x4264800308c2 0x3a52001c005000e) (w 0x12b41da884114fe 0x49409484a70476 0x270c0a8845f1216 0x399c04180db0006))) (q (q (w 0x41cf80fb000a 0x29e2001c6370a72 0x8ec231895b00ce 0x262338000800f) (w 0x270c401852f000d 0x399c1d980830012 0x40028003006a 0x1e5b180008007)) (q (w 0x270c60d8a710375 0x1c00083c70012 0x1c03a89e48013 0x600180090002) (w 0x405b40038912 0x1cf418487ca800f 0x565bc80048013 0x45bc851b0f95))))) (q (q (q (q (w 0x540044019800a 0xbba004ccb90032 0x32e46bc8ccf0352 0x140038009073e) (w 0x1d5a004c0010912 0x3bc11e40159d36 0x12240028d791156 0x1eca00cc0070002)) (q (w 0x424480191af2 0x428d80048037 0x7414887ce803b 0x35e465c80010912) (w 0x8e5f980010912 0x7439a815f0f99 0x42448d790046 0x10d4051816e8047))) (q (q (w 0x143c263879307a6 0x1ef43818989081e 0x400d8023084a 0x8e00c80070012) (w 0xeac00e80210e69 0x1c6bc80231746 0x122400d8cb90032 0x264f280010012)) (q (w 0x128c03f80c10151 0x2fb43ee814f0296 0x32e400e87770fa2 0x12246bc8009000a) (w 0x25cc66740098002 0x35e41cf8005000e 0x2600084890012 0x45bc804f1049)))) (q (q (q (w 0x10ac5b34019800a 0x402780048037 0x211c136824a803b 0x12010cb671996) (w 0xc2c6d94023822e 0x8c002802104da 0x211a010c481000e 0x20fc3c688ed09a6)) (q (w 0x4002801b0856 0x6c4fd87788037 0x841fb800f0816 0x6200dc0070002) (w 0x1200cc00701f6 0x1b143ee4021805a 0x1f2c3ea83b30042 0x400c87cf11d6))) (q (q (w 0x6e00d80070992 0x3c21589fb0f1d 0x6c00083f70816 0x1f3200dc0010912) (w 0x2a010c7cf07d2 0x162c02e87770fa2 0x2e3258007000a 0x43ec8d910a35)) (q (w 0x36841934023800a 0x12e44558cc9088e 0x1f343ee89f1097a 0x1743bb87d10f9e) (w 0x6c011800b000a 0x1d5a005c0010912 0x23ac3e687cf14ba 0x2e005801b0be2)))))) (q (q (q (q (q (w 0x210c41a871710cd 0x1c01080fb003a 0x2e001800b0036 0x242248b7715ed) (w 0x1f44026401b800a 0x24002801b0eee 0x5d40c28b4c8037 0xfdc007840b1886)) (q (w 0x6e00580010036 0x643e680150f95 0x1c2200ac01b000a 0x66666871b1aea) (w 0x5b424b854b0a59 0x8600080b70012 0x840a78dcd0441 0x3ec0058015000a))) (q (q (w 0x8420e80188043 0x6c004800501f6 0x12a00cc0150016 0x1f443bb80090d12) (w 0x1074388401b800a 0x6941b1826b1d3e 0x643ab801b0fba 0x2c0048005002a)) (q (w 0x331a005c0010912 0x58c0038b6711da 0x2a00ac39f000a 0x74421400b80da) (w 0x1c00cc0fb0a9a 0x13a41ee8a968037 0x1f2c2928b8900d2 0x1f543e780051806)))) (q (q (q (w 0x7600d88eb000e 0x103c30d8c010ef1 0x1c443ec84e9090a 0x3c10886e30a4a) (w 0x1f3c3ea88eb003a 0x192c00d87770fa2 0x2c00287030002 0x6400f400b800e)) (q (w 0x146a003c0070016 0x2e00280010616 0x1c005829f0f9d 0x424480150006) (w 0x1ddc3e8804a8007 0x1dc6c7851a800f 0x400280fb029e 0xc0048689001f))) (q (q (w 0x243448005000e 0x3c00340158006 0x11240044007800a 0x17a001c0070006) (w 0x1f443e687dd093e 0xc028800b0eee 0x12240368015000a 0xe00680018002)) (q (w 0x2002c3970001 0xe240004007871a 0x2e00980008013 0x2006c0170001) (w 0x1dfc000400f8716 0x5640280008027 0x2c001800d0165 0x6623f8000802f))))) (q (q (q (w 0x45431b819d0f91 0x1c007800109ce 0x2c0068df08037 0x14114401d8006) (w 0xa340088cc2800b 0x206c00c880f07c6 0x4940948153000a 0x3ec0a88051023a)) (q (w 0x4c3fe86dd05ca 0x340058001002a 0x107c00e83150006 0x16000801b0ff2) (w 0x22543cd847d0945 0x10fc21d83b51082 0xf8c0a8842d0252 0x5400980d901f6))) (q (q (w 0x67c1858cc68023 0x1f2400880711ba6 0x141638637101e 0x1b743fc801b0ffa) (w 0x2c00b80030002 0x5a40004005801a 0x1fe474584768033 0x4c00a80010dba)) (w 0x6e00680030016 0x1d7440d84e90d6d 0xb1c40783cd11c2 0x1f8002)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,194),(1,135),(2,16108019918),(3,211),(4,199),(5,139),(6,147),(7,203),(8,4169446095851568422926),(9,35),(10,101),(11,171),(12,235),(13,16107814959),(14,16107962574),(15,123709755891758),(27,9334872249898978459763),(91,1892466),(149,279804675381667571473770954758),(158,13087498254),(243,107212786229295),(296,1085460978416599086),(355,15772180526),(470,563013182521303119),(527,113262784274447),(580,1499250),(633,819748601005752435),(719,132506654679086),(878,1080944184179867760),(937,43433863626774),(1210,63228026109978),(1476,56630151036942),(1587,517976086736068687),(1798,107212048482320)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577496 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (w 0x3ec1d9812b094d 0x203c008807d0102 0x5400f87fd058e 0x1222008c0010026) (w 0x7400887c918ce 0x1fe400d82c7101e 0x4002880b0dba 0x16001800b001a)) (q (w 0x1c403c82511c19 0xc00080050ff2 0x79c2734003802e 0x3c00380010ff2) (w 0x1d4c08a84f28017 0x18dc3e480fb016e 0x1ff41f18b891016 0x64407841f0016))) (q (q (w 0x400b800d0ff2 0x409e84e68017 0xda003c00f000e 0xeb44ba881b022a) (w 0x202c2cf8637016e 0x1c3fe83e31712 0x64407800b0006 0x400b87f9000a)) (w 0x4800f085e 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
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
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  intro h15 h31 h32 h40 h43 h55 h59 h60 h61 h78 h79 h95 h96 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u107 := (R u43 Z2170 43)
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u64 := (R u63 (R u60 (R u32 Z3271 32) 60) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u43 (R u15 Z2401 15) 43) 63)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2577496 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4086,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1053,Z1901,(R u123 Z2941 123)⟩,⟨(R u15 Z318 15),Z1214,(R u34 Z2132 34),Z3375⟩,⟨Z546,Z1394,Z2344,Z3854⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 (R u1 Z1663 1) 34),Z2692,Z3991⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4106,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1088 18),(R u98 Z1950 98),Z2997⟩,⟨Z384,Z1248,(R (R (R (R u43 Z2191 43) u47 47) u59 59) u171 171),Z3521⟩,⟨Z628,(R (R Z1442 u96 96) u124 124),(R u40 Z2450 40),Z3911⟩,⟨Z922,(R u98 Z1737 98),Z2745,Z4011⟩⟩,⟨⟨⟨Z174,Z4134,Z174,Z174⟩,Z1132,(R u40 Z2019 40),(R u60 Z3091 60)⟩,⟨(R u1 Z424 1),Z1288,Z2262,Z3641⟩,⟨(R Z697 u142 142),(R (R Z1495 u95 95) u125 125),Z2541,Z3931⟩,⟨Z962,Z1791,Z2781,Z4031⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4153,(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1181 u95 95) u119 119),(R u43 Z2077 43),Z3223⟩,⟨(R (R Z510 u66 66) u78 78),(R u82 Z1332 82),(R Z2324 u111 111),Z3742⟩,⟨(R u32 (R u15 Z785 15) 32),(R u32 Z1515 32),(R u123 Z2629 123),(R Z3951 u78 78)⟩,⟨(R u82 Z1008 82),Z1855,(R (R (R Z2881 u55 55) u64 64) u184 184),Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4091,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1064,(R u40 (R u34 Z1906 34) 40),(R u123 Z2953 123)⟩,⟨Z330,Z1227,(R u98 Z2148 98),Z3417⟩,⟨(R Z590 u140 140),(R u32 Z1400 32),Z2354,(R Z3896 u78 78)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 (R u65 Z1689 65) 98),(R Z2699 u124 124),Z3997⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4110,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1103 82),(R u40 Z1965 40),(R Z3012 u124 124)⟩,⟨(R Z401 u104 104),Z1259,Z2223,Z3553⟩,⟨(R u15 Z633 15),Z1453,(R (R Z2484 u111 111) u128 128),Z3915⟩,⟨Z935,(R u98 (R Z1745 u66 66) 98),(R (R Z2752 u119 119) u125 125),Z4017⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4138,(R Z190 u66 66),(R Z190 u66 66)⟩,(R (R (R Z1153 u31 31) u55 55) u151 151),(R u40 Z2026 40),(R (R (R u60 (R Z3096 u59 59) 60) u64 64) u188 188)⟩,⟨(R u65 Z441 65),(R u18 Z1299 18),Z2276,Z3665⟩,⟨(R u15 Z735 15),Z1500,(R u34 (R u18 Z2561 18) 34),Z3935⟩,⟨Z970,(R u40 (R u34 Z1800 34) 40),Z2788,Z4037⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4158,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1189,Z2096,(R (R Z3227 u125 125) u128 128)⟩,⟨(R u15 Z518 15),Z1349,Z2329,Z3773⟩,⟨(R u32 Z793 32),Z1535,(R u123 Z2640 123),(R Z3955 u78 78)⟩,⟨Z1021,Z1872,(R (R Z2908 u104 104) u119 119),Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4095,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1072,(R u40 (R u34 Z1917 34) 40),(R u60 Z2966 60)⟩,⟨Z342,(R Z1233 u96 96),(R u98 Z2158 98),Z3491⟩,⟨Z615,(R u32 Z1406 32),Z2361,Z3901⟩,⟨(R u82 Z906 82),(R u34 Z1719 34),Z2719,Z4002⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4125,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1113 82),(R (R Z2006 u104 104) u111 111),(R Z3017 u124 124)⟩,⟨Z406,Z1267,(R u60 (R u43 Z2229 43) 60),Z3602⟩,⟨Z663,(R (R (R Z1470 u31 31) u61 61) u157 157),Z2488,Z3921⟩,⟨Z940,(R u43 Z1754 43),Z2757,Z4022⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4143,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1158,(R u40 Z2033 40),Z3196⟩,⟨(R u65 Z449 65),(R u18 Z1306 18),(R (R (R Z2297 u47 47) u61 61) u173 173),Z3690⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R u32 Z1504 32),(R u98 (R u82 Z2587 82) 98),(R Z3941 u78 78)⟩,⟨(R u18 Z982 18),(R u40 (R u34 Z1811 34) 40),Z2802,Z4042⟩⟩,⟨⟨⟨Z300,Z4164,Z300,Z300⟩,(R u32 Z1196 32),(R Z2111 u107 107),Z3319⟩,⟨(R u15 Z524 15),(R (R (R Z1367 u31 31) u59 59) u155 155),Z2333,Z3800⟩,⟨(R (R (R Z826 u78 78) u79 79) u96 96),(R u32 Z1618 32),(R u60 Z2655 60),(R Z3960 u78 78)⟩,⟨Z1032,Z1880,Z2920,Z4061⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4101,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u18 Z1081 18),(R u98 Z1936 98),(R u60 Z2977 60)⟩,⟨(R Z352 u79 79),Z1239,(R u43 Z2172 43),Z3498⟩,⟨(R u15 Z620 15),(R u60 (R u32 Z1413 32) 60),(R Z2377 u78 78),Z3906⟩,⟨(R u82 Z912 82),(R u98 Z1731 98),(R (R (R Z2726 u55 55) u61 61) u181 181),Z4007⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4129,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1120 82),(R u40 Z2013 40),(R (R u123 (R Z3068 u107 107) 123) u124 124)⟩,⟨(R u1 Z417 1),Z1280,(R u60 Z2235 60),Z3633⟩,⟨(R (R Z667 u78 78) u79 79),Z1479,Z2525,Z3926⟩,⟨Z950,(R u43 Z1766 43),Z2768,Z4027⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4147,(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R Z1177 u95 95) u119 119),(R u43 Z2067 43),(R (R (R Z3200 u61 61) u64 64) u190 190)⟩,⟨Z478,(R u82 Z1323 82),Z2307,Z3697⟩,⟨(R u32 (R u15 Z780 15) 32),Z1510,(R (R (R Z2616 u55 55) u59 59) u179 179),(R Z3945 u78 78)⟩,⟨(R u82 Z998 82),(R u98 Z1839 98),(R u40 Z2871 40),Z4046⟩⟩,⟨⟨(R u15 Z309 15),(R u32 Z1202 32),(R u34 Z2119 34),Z3325⟩,⟨(R u43 (R u15 Z530 15) 43),(R u123 Z1382 123),Z2339,Z3817⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R (R u32 (R Z1629 u31 31) 32) u64 64) u160 160),Z2670,Z3984⟩,⟨Z1044,Z1893,(R (R (R Z2934 u59 59) u61 61) u185 185),Z4080⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4088,(R u1 Z14 1),(R u1 Z14 1)⟩,Z1057,Z1903,(R u123 Z2942 123)⟩,⟨(R u15 Z320 15),Z1215,(R u34 Z2134 34),Z3382⟩,⟨(R (R Z564 u79 79) u107 107),(R u32 Z1395 32),Z2345,Z3866⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 (R u1 Z1666 1) 34),(R Z2694 u124 124),Z3992⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4107,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1089 18),Z1958,Z2998⟩,⟨Z387,Z1251,(R (R (R (R u43 Z2193 43) u47 47) u59 59) u171 171),Z3524⟩,⟨(R u15 Z630 15),(R (R Z1446 u96 96) u124 124),(R u40 Z2453 40),Z3912⟩,⟨Z924,(R u98 Z1739 98),(R (R Z2747 u119 119) u125 125),Z4012⟩⟩,⟨⟨⟨Z175,Z4135,Z175,Z175⟩,Z1135,(R u40 Z2020 40),(R (R (R u60 (R Z3092 u59 59) 60) u64 64) u188 188)⟩,⟨(R u1 Z426 1),(R u18 Z1290 18),Z2267,Z3642⟩,⟨(R u15 Z725 15),(R (R Z1496 u95 95) u125 125),(R u34 (R u18 Z2551 18) 34),Z3932⟩,⟨Z964,(R Z1793 u107 107),Z2782,Z4033⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4154,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1182,(R u43 Z2080 43),(R (R Z3224 u125 125) u128 128)⟩,⟨Z512,Z1337,(R (R Z2325 u111 111) u125 125),Z3745⟩,⟨(R u32 (R u15 Z787 15) 32),(R u32 Z1516 32),Z2630,(R Z3952 u78 78)⟩,⟨(R u82 Z1009 82),Z1866,Z2898,Z4053⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4092,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1065,(R u34 Z1910 34),(R u123 Z2954 123)⟩,⟨Z332,(R Z1229 u96 96),(R u98 Z2151 98),Z3445⟩,⟨Z610,(R u60 (R u32 Z1401 32) 60),Z2356,Z3898⟩,⟨(R u82 Z901 82),(R u98 (R u65 Z1692 65) 98),Z2700,Z3998⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4111,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1107 82),Z1971,(R Z3013 u124 124)⟩,⟨(R Z402 u104 104),Z1260,(R u43 Z2224 43),Z3559⟩,⟨(R u15 Z634 15),Z1455,(R (R (R Z2485 u104 104) u111 111) u128 128),Z3917⟩,⟨Z936,Z1746,Z2753,Z4018⟩⟩,⟨⟨⟨Z194,Z4140,Z194,Z194⟩,(R (R (R Z1154 u31 31) u55 55) u151 151),(R u40 Z2028 40),Z3177⟩,⟨(R u65 Z443 65),(R u18 Z1302 18),Z2283,Z3668⟩,⟨(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143),(R u32 Z1501 32),(R u98 (R u82 Z2577 82) 98),Z3936⟩,⟨(R u18 Z971 18),(R u34 Z1801 34),Z2793,Z4038⟩⟩,⟨⟨⟨Z277,Z4159,Z277,Z277⟩,(R u32 Z1190 32),Z2097,(R Z3228 u125 125)⟩,⟨(R u43 (R u15 Z519 15) 43),(R (R (R Z1363 u31 31) u59 59) u155 155),Z2330,Z3774⟩,⟨(R u32 Z796 32),(R (R Z1547 u78 78) u96 96),(R Z2643 u119 119),(R Z3956 u78 78)⟩,⟨Z1023,Z1874,(R (R (R Z2909 u104 104) u119 119) u128 128),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4096,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1074,(R u40 (R u34 Z1918 34) 40),(R u60 Z2968 60)⟩,⟨Z345,(R Z1234 u96 96),(R u98 Z2160 98),Z3493⟩,⟨Z616,(R u60 (R u32 Z1407 32) 60),Z2363,Z3902⟩,⟨(R u82 Z907 82),(R u34 Z1720 34),(R (R (R Z2721 u55 55) u61 61) u181 181),Z4003⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4126,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1114 82),(R (R (R Z2008 u104 104) u111 111) u119 119),(R u127 (R u123 Z3055 123) 127)⟩,⟨(R u1 Z408 1),Z1268,(R u43 Z2230 43),Z3603⟩,⟨Z664,(R (R (R Z1471 u31 31) u61 61) u157 157),Z2499,Z3922⟩,⟨Z941,(R u43 Z1763 43),Z2761,Z4024⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4144,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1161,(R u40 Z2034 40),Z3197⟩,⟨(R u65 Z450 65),(R u82 Z1316 82),(R (R (R Z2299 u47 47) u61 61) u173 173),Z3691⟩,⟨Z777,Z1506,Z2594,(R Z3942 u78 78)⟩,⟨(R u18 Z983 18),(R u98 Z1827 98),Z2804,Z4043⟩⟩,⟨⟨⟨(R u15 Z302 15),Z4166,(R u15 Z302 15),(R u15 Z302 15)⟩,(R u32 Z1197 32),(R Z2114 u107 107),Z3321⟩,⟨(R u43 (R u15 Z525 15) 43),(R u123 Z1371 123),Z2335,Z3810⟩,⟨(R (R (R Z827 u78 78) u79 79) u96 96),(R u32 Z1620 32),(R u60 Z2656 60),Z3981⟩,⟨Z1038,Z1881,Z2921,Z4062⟩⟩⟩,⟨⟨⟨⟨Z88,Z4102,Z88,Z88⟩,(R u18 Z1082 18),(R u98 Z1937 98),(R u60 Z2978 60)⟩,⟨Z353,Z1242,(R u43 Z2174 43),Z3500⟩,⟨(R u15 Z621 15),(R u60 Z1414 60),(R Z2380 u78 78),Z3908⟩,⟨(R u82 Z914 82),(R u98 Z1732 98),Z2732,Z4008⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4130,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1121 82),(R u40 Z2014 40),(R u60 Z3085 60)⟩,⟨(R u1 Z420 1),Z1282,(R u60 Z2239 60),Z3635⟩,⟨(R (R Z668 u78 78) u79 79),Z1481,Z2537,Z3927⟩,⟨Z951,Z1769,Z2776,Z4028⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4148,(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z1178 u119 119),Z2070,(R (R (R Z3201 u61 61) u64 64) u190 190)⟩,⟨(R Z483 u2 2),(R u82 Z1325 82),Z2311,Z3703⟩,⟨(R u15 Z781 15),(R u32 Z1512 32),(R (R (R Z2619 u55 55) u59 59) u179 179),(R Z3947 u78 78)⟩,⟨(R u82 Z999 82),(R u98 Z1840 98),Z2872,Z4047⟩⟩,⟨⟨(R u15 Z314 15),Z1205,(R u34 Z2122 34),Z3327⟩,⟨(R u43 (R u15 Z531 15) 43),(R u123 Z1383 123),Z2341,Z3823⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R (R u32 (R Z1630 u31 31) 32) u64 64) u160 160),Z2679,Z3985⟩,⟨Z1046,Z1894,(R (R (R Z2935 u59 59) u61 61) u185 185),Z4083⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4089,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1058,Z1904,Z2946⟩,⟨Z323,Z1218,(R u34 Z2137 34),Z3385⟩,⟨Z565,(R u60 Z1398 60),Z2349,Z3868⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 (R u1 Z1668 1) 34),(R Z2695 u124 124),Z3993⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4108,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1094 18),(R u40 Z1959 40),Z3001⟩,⟨Z396,Z1254,(R (R (R (R u43 Z2195 43) u47 47) u59 59) u171 171),Z3525⟩,⟨(R u15 Z631 15),Z1447,(R (R (R Z2458 u47 47) u64 64) u176 176),Z3913⟩,⟨Z926,(R u98 Z1740 98),(R (R Z2748 u119 119) u125 125),Z4015⟩⟩,⟨⟨⟨Z176,Z4136,Z176,Z176⟩,Z1141,(R u40 Z2021 40),(R (R (R u60 (R Z3093 u59 59) 60) u64 64) u188 188)⟩,⟨(R u65 Z437 65),(R u18 Z1293 18),(R (R Z2270 u107 107) u124 124),Z3644⟩,⟨(R u15 Z726 15),(R (R Z1497 u95 95) u125 125),(R u34 (R u18 Z2557 18) 34),Z3933⟩,⟨Z966,(R Z1796 u107 107),Z2783,Z4034⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4155,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u32 Z1184 32),Z2083,(R (R Z3225 u125 125) u128 128)⟩,⟨(R u15 Z513 15),Z1341,(R (R Z2326 u111 111) u125 125),Z3756⟩,⟨(R u32 Z789 32),Z1525,(R u123 Z2635 123),(R Z3953 u78 78)⟩,⟨(R u82 Z1011 82),Z1867,(R (R (R Z2906 u104 104) u119 119) u128 128),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4093,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1069,(R u34 Z1911 34),(R Z2963 u125 125)⟩,⟨Z333,(R Z1230 u96 96),(R u98 Z2154 98),Z3488⟩,⟨Z612,(R u60 Z1403 60),Z2357,Z3899⟩,⟨(R u82 Z902 82),(R u98 (R u65 Z1694 65) 98),Z2706,Z3999⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4113,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1108 82),(R (R (R Z1984 u47 47) u55 55) u167 167),(R Z3015 u124 124)⟩,⟨(R Z403 u104 104),Z1262,(R u60 (R u43 Z2226 43) 60),Z3560⟩,⟨Z638,Z1464,(R (R (R Z2486 u104 104) u111 111) u128 128),(R Z3918 u78 78)⟩,⟨Z937,(R u43 Z1751 43),Z2755,Z4020⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4141,(R u1 Z195 1),(R u1 Z195 1)⟩,(R (R (R Z1155 u31 31) u55 55) u151 151),(R u40 Z2029 40),Z3194⟩,⟨(R u65 Z446 65),(R u18 Z1303 18),Z2285,Z3670⟩,⟨(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143),(R u32 Z1502 32),(R u98 (R u82 Z2583 82) 98),Z3937⟩,⟨(R u18 Z972 18),(R u34 Z1802 34),Z2794,Z4040⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4161,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u32 Z1191 32),Z2100,Z3317⟩,⟨(R u43 Z521 43),(R (R (R Z1364 u31 31) u59 59) u155 155),Z2331,Z3794⟩,⟨Z821,(R (R Z1552 u78 78) u96 96),Z2647,(R Z3957 u78 78)⟩,⟨Z1025,Z1875,(R (R (R Z2910 u104 104) u119 119) u128 128),Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4097,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1076,(R u34 Z1922 34),(R u60 Z2969 60)⟩,⟨(R Z347 u79 79),Z1235,(R u98 Z2161 98),Z3495⟩,⟨Z618,(R u32 Z1411 32),Z2367,Z3904⟩,⟨(R u82 Z909 82),(R u34 (R Z1729 u2 2) 34),(R (R (R Z2722 u55 55) u61 61) u181 181),Z4005⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4127,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1115 82),(R (R (R Z2009 u104 104) u111 111) u119 119),(R u127 (R u123 Z3057 123) 127)⟩,⟨(R u1 Z411 1),Z1273,(R u60 (R u43 Z2231 43) 60),Z3613⟩,⟨(R (R Z665 u78 78) u79 79),(R (R (R Z1473 u31 31) u61 61) u157 157),Z2511,Z3923⟩,⟨Z948,(R u43 Z1764 43),Z2762,Z4025⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4145,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1167,Z2064,(R (R (R Z3198 u61 61) u64 64) u190 190)⟩,⟨(R u65 Z452 65),(R u82 Z1319 82),(R (R (R Z2300 u47 47) u61 61) u173 173),Z3692⟩,⟨(R u15 Z778 15),Z1507,Z2598,(R Z3943 u78 78)⟩,⟨(R u18 Z985 18),(R u98 Z1828 98),Z2805,Z4044⟩⟩,⟨⟨(R u15 Z305 15),(R u32 Z1199 32),(R Z2116 u107 107),Z3323⟩,⟨(R u43 Z528 43),(R u123 Z1376 123),Z2336,Z3813⟩,⟨Z830,(R u32 Z1623 32),(R u60 Z2664 60),Z3982⟩,⟨Z1039,Z1886,Z2922,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4104,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z1083 18),(R u98 Z1938 98),(R u60 Z2981 60)⟩,⟨Z356,Z1245,(R u43 Z2179 43),Z3506⟩,⟨(R u15 Z622 15),Z1423,Z2435,Z3909⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1735 98),Z2733,Z4009⟩⟩,⟨⟨⟨Z139,Z4132,Z139,Z139⟩,Z1129,(R u40 Z2016 40),(R u60 Z3086 60)⟩,⟨(R u1 Z421 1),Z1285,(R u60 Z2240 60),Z3637⟩,⟨(R Z694 u142 142),Z1490,Z2538,Z3928⟩,⟨Z960,Z1778,Z2778,Z4029⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4151,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1179 u95 95) u119 119),Z2074,Z3220⟩,⟨Z488,(R u82 Z1329 82),Z2320,Z3704⟩,⟨(R u32 (R u15 Z783 15) 32),(R u32 Z1513 32),(R (R (R Z2620 u55 55) u59 59) u179 179),(R Z3948 u78 78)⟩,⟨(R u82 Z1000 82),Z1852,(R u40 Z2875 40),Z4049⟩⟩,⟨⟨(R u15 Z315 15),Z1211,(R u34 Z2128 34),Z3328⟩,⟨(R u43 Z532 43),(R u123 Z1387 123),Z2342,Z3848⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R (R u32 (R Z1631 u31 31) 32) u64 64) u160 160),Z2680,Z3986⟩,⟨Z1048,Z1898,(R (R (R Z2938 u59 59) u61 61) u185 185),Z4084⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4090,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1063,Z1905,(R u123 Z2952 123)⟩,⟨Z329,Z1224,(R u98 Z2145 98),Z3415⟩,⟨(R Z588 u140 140),(R u32 Z1399 32),Z2351,Z3895⟩,⟨(R u18 Z891 18),(R u34 (R u1 Z1669 1) 34),(R Z2697 u124 124),Z3994⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4109,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1095 18),(R u40 Z1962 40),Z3010⟩,⟨Z400,Z1256,(R (R (R (R u43 Z2196 43) u47 47) u59 59) u171 171),Z3546⟩,⟨(R u15 Z632 15),Z1452,(R (R (R Z2482 u104 104) u111 111) u128 128),Z3914⟩,⟨Z934,(R u98 Z1742 98),(R (R Z2750 u119 119) u125 125),Z4016⟩⟩,⟨⟨⟨Z184,Z4137,Z184,Z184⟩,(R (R (R Z1151 u31 31) u55 55) u151 151),(R u40 Z2025 40),(R (R (R u60 (R Z3094 u59 59) 60) u64 64) u188 188)⟩,⟨(R u65 Z440 65),(R u18 Z1296 18),(R (R Z2273 u107 107) u124 124),Z3651⟩,⟨(R u15 Z729 15),(R (R Z1499 u95 95) u125 125),(R u34 (R u18 Z2560 18) 34),Z3934⟩,⟨Z967,Z1799,Z2787,Z4036⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4157,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u32 Z1187 32),Z2089,(R (R Z3226 u125 125) u128 128)⟩,⟨(R u15 Z517 15),Z1344,(R (R Z2328 u111 111) u125 125),Z3765⟩,⟨(R u32 Z791 32),Z1533,Z2636,(R Z3954 u78 78)⟩,⟨(R u82 Z1012 82),Z1868,(R (R Z2907 u119 119) u128 128),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4094,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1070,(R u40 (R u34 Z1916 34) 40),Z2965⟩,⟨Z336,(R Z1232 u96 96),(R u98 Z2157 98),Z3489⟩,⟨Z614,(R u60 Z1404 60),Z2358,Z3900⟩,⟨(R u82 Z903 82),(R u98 (R u65 Z1695 65) 98),Z2710,Z4000⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4124,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1109 82),(R (R (R Z2005 u104 104) u111 111) u119 119),Z3016⟩,⟨(R Z404 u104 104),Z1264,(R u43 Z2228 43),Z3561⟩,⟨Z643,(R (R (R Z1469 u31 31) u61 61) u157 157),(R (R Z2487 u104 104) u128 128),Z3920⟩,⟨Z938,Z1752,Z2756,Z4021⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4142,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1156,(R u40 Z2031 40),Z3195⟩,⟨(R u65 Z447 65),(R u18 Z1305 18),Z2294,Z3689⟩,⟨(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143),(R u32 Z1503 32),(R u98 (R u82 Z2586 82) 98),Z3939⟩,⟨(R u18 Z981 18),(R u40 (R u34 Z1810 34) 40),Z2800,Z4041⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u78 78),Z4162,(R (R Z298 u66 66) u78 78),(R (R Z298 u66 66) u78 78)⟩,Z1192,Z2109,Z3318⟩,⟨(R u43 Z522 43),(R (R (R Z1366 u31 31) u59 59) u155 155),Z2332,Z3799⟩,⟨(R (R (R Z824 u78 78) u79 79) u96 96),(R u32 Z1617 32),(R u60 Z2652 60),(R Z3958 u78 78)⟩,⟨Z1027,Z1877,Z2912,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4098,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u18 Z1077 18),(R u34 Z1924 34),Z2971⟩,⟨(R Z348 u79 79),Z1236,Z2166,Z3496⟩,⟨(R u15 Z619 15),(R u60 (R u32 Z1412 32) 60),Z2369,Z3905⟩,⟨(R u82 Z910 82),(R u98 Z1730 98),(R (R (R Z2724 u55 55) u61 61) u181 181),Z4006⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4128,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1119 82),(R (R Z2010 u111 111) u119 119),(R u127 (R u123 Z3062 123) 127)⟩,⟨(R u1 Z414 1),Z1274,(R u60 (R u43 Z2233 43) 60),Z3632⟩,⟨(R (R Z666 u78 78) u79 79),Z1478,Z2513,Z3924⟩,⟨Z949,Z1765,Z2767,Z4026⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4146,(R u1 Z212 1),(R u1 Z212 1)⟩,(R Z1176 u95 95),(R u43 Z2065 43),(R (R (R Z3199 u61 61) u64 64) u190 190)⟩,⟨Z455,(R u82 Z1322 82),(R (R (R Z2302 u47 47) u61 61) u173 173),Z3696⟩,⟨(R u15 Z779 15),Z1509,(R (R (R Z2615 u55 55) u59 59) u179 179),(R Z3944 u78 78)⟩,⟨(R u82 Z997 82),(R u98 Z1829 98),Z2859,Z4045⟩⟩,⟨⟨(R u15 Z308 15),(R u32 Z1200 32),Z2117,Z3324⟩,⟨(R u15 Z529 15),Z1381,Z2337,Z3816⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R (R u32 (R Z1628 u31 31) 32) u64 64) u160 160),(R u60 Z2665 60),Z3983⟩,⟨Z1043,Z1892,(R (R (R Z2933 u59 59) u61 61) u185 185),Z4079⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4105,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1087 18),(R u98 Z1948 98),Z2990⟩,⟨(R u40 Z363 40),Z1247,(R u43 Z2185 43),Z3517⟩,⟨Z627,Z1428,(R u40 Z2446 40),Z3910⟩,⟨Z917,(R u98 Z1736 98),Z2736,Z4010⟩⟩,⟨⟨⟨Z172,Z4133,Z172,Z172⟩,Z1130,(R u40 Z2017 40),(R u60 Z3087 60)⟩,⟨(R u1 Z423 1),Z1286,(R u60 Z2242 60),Z3639⟩,⟨(R Z695 u142 142),(R Z1494 u95 95),Z2539,Z3930⟩,⟨Z961,Z1779,Z2779,Z4030⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4152,(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1180 u95 95) u119 119),(R u43 Z2076 43),Z3222⟩,⟨Z501,(R u82 Z1331 82),(R (R Z2323 u111 111) u125 125),Z3706⟩,⟨(R u15 Z784 15),(R u32 Z1514 32),(R u123 Z2628 123),(R Z3949 u78 78)⟩,⟨(R u82 Z1007 82),Z1854,(R u40 Z2878 40),Z4051⟩⟩,⟨⟨(R u15 Z317 15),Z1212,(R u34 Z2131 34),Z3372⟩,⟨Z541,(R Z1388 u95 95),Z2343,Z3849⟩,⟨(R u82 (R u65 Z859 65) 82),Z1659,Z2683,Z3990⟩,⟨Z1051,Z1900,(R u123 Z2940 123),Z4085⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
