import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s2576592 : Store4 := (node (node (node (node (node (lf 90119) (lf 1098981675520901268) (lf 14967087321) (lf 3309875)) (node (lf 44533509398543) (lf 1630403) (lf 1630362445917274154) (lf 3309929)) (node (lf 6107127827) (lf 15906513101) (lf 1666395641519816754) (lf 12482723864)) (node (lf 32438747488267) (lf 1540279456911474710) (lf 3129472) (lf 13087752250))) (node (node (lf 4764852231) (lf 100617260679318) (lf 133056343859394) (lf 3227973)) (node (lf 10403111059) (lf 6912794631) (lf 62129722712109) (lf 3359091)) (node (lf 51131384569869) (lf 62127843418129) (lf 68727329415253) (lf 548892)) (node (lf 4094042157) (lf 66526426882121) (lf 3482023) (lf 15436636262))) (node (node (lf 2885787659) (lf 1414163272303001642) (lf 131407277777063) (lf 3244369)) (node (lf 5838675991) (lf 14564270279) (lf 16175194343) (lf 3391869)) (node (lf 1315106069726691362) (lf 102158438020455122562727954) (lf 70926621024345) (lf 15435874339)) (node (lf 1450033) (lf 50033349713947) (lf 3424537) (lf 133055269191766))) (node (node (lf 15944059559947) (lf 68723570860061) (lf 66527500754985) (lf 3473755)) (node (lf 48929945329673) (lf 129206375243915) (lf 132507192107185) (lf 12214255632)) (node (lf 100067236438150) (lf 7852433491) (lf 2072701) (lf 133052584837166)) (node (lf 12550856883) (lf 68725718605853) (lf 3326245) (lf 128658296356966)))) (node (node (node (lf 1138823) (lf 30239992635415) (lf 1827025) (lf 3506487)) (node (lf 10035389090457605750796) (lf 11953940565911115726914) (lf 131407546245291) (lf 3457387)) (node (lf 50031738707987) (lf 5436399631) (lf 134706483716275) (lf 14630469656)) (node (lf 90067113590792198824411146) (lf 119311441748167) (lf 8658067569) (lf 126456320278586))) (node (node (lf 11208351879) (lf 66524279136281) (lf 893029) (lf 3162439)) (node (lf 14161240211) (lf 127008023044231) (lf 68727060930605) (lf 3506547)) (node (lf 10478164998020038606860) (lf 16174948553) (lf 136905641320661) (lf 827420)) (node (lf 25841409253391) (lf 66526426767385) (lf 3424519) (lf 16107724912))) (node (node (lf 5033385995) (lf 103916399648939) (lf 127008828350631) (lf 3342675)) (node (lf 3691175943) (lf 15638143177) (lf 16040911023) (lf 3383707)) (node (lf 56628540153895) (lf 120410819158163) (lf 13872528070710125199448) (lf 16643981347)) (node (lf 62125695688721) (lf 1558295504352788506) (lf 3522845) (lf 126458467762266))) (node (node (lf 1140973575) (lf 1548475) (lf 136905372803303) (lf 3318163)) (node (lf 10330573028832560988180) (lf 1679437) (lf 132507057856689) (lf 14362001424)) (node (lf 3288670247) (lf 14564368595) (lf 14020102025498824900700) (lf 12214362166)) (node (lf 16308920467) (lf 12839492372788570325020) (lf 3326247) (lf 138553901154406)))) (node (node (node (lf 1597579) (lf 1396146124410372118) (lf 122060556402896) (lf 3440955)) (node (lf 5570207763) (lf 1745097) (lf 131407411962027) (lf 3342701)) (node (lf 119857170497674) (lf 183623811121166) (lf 134156727894194) (lf 16107044888)) (node (lf 129205167055019) (lf 999917878962176198) (lf 3187075) (lf 136351925076026))) (node (node (lf 13356032135) (lf 1515703) (lf 56631493189671) (lf 3244363)) (node (lf 46731190542357) (lf 1646665) (lf 139104127639757) (lf 3375481)) (node (lf 19193348118) (lf 47834460741651) (lf 16443662549) (lf 16241279004)) (node (lf 1360112928808026126) (lf 14564384969) (lf 3457297) (lf 16644595832))) (node (node (lf 10403045515) (lf 846779546229620890) (lf 1044962122311188646) (lf 3424599)) (node (lf 118209782145159) (lf 7181279307) (lf 62129722695729) (lf 3506559)) (node (lf 56628540137479) (lf 133605361344659) (lf 136905641238745) (lf 11677491246)) (node (lf 16107577518) (lf 999920078253867210) (lf 3473695) (lf 136354072559706))) (node (node (lf 3154239499) (lf 1548473) (lf 131957033582792) (lf 3342691)) (node (lf 1946378259) (lf 5167996941) (lf 1085498367919390896) (lf 16107044880)) (node (lf 7046832169) (lf 16443449557) (lf 14020088509751603462204) (lf 12214640694)) (node (lf 133603213598867) (lf 139103053766869) (lf 3359023) (lf 138554169589866)))) (node (node (node (lf 2617319431) (lf 828762948696850582) (lf 106994141352965631956762658) (lf 3350935)) (node (lf 5570256915) (lf 5839069255) (lf 1062978719843958954) (lf 3441009)) (node (lf 51129237069845) (lf 5436448785) (lf 133605831098546) (lf 286748)) (node (lf 128655344099466) (lf 999917328870719638) (lf 3293443) (lf 14630469699))) (node (node (lf 40133852274697) (lf 1531963) (lf 1612345298024710182) (lf 3408207)) (node (lf 1237015) (lf 5973352521) (lf 131957302051020) (lf 3539321)) (node (lf 319523) (lf 63227757748243) (lf 16980549845) (lf 12214255651)) (node (lf 1071953480082866342) (lf 16711885001) (lf 3424531) (lf 14362124374))) (node (node (lf 13624369291) (lf 102816283967642) (lf 66528037642343) (lf 3277145)) (node (lf 117659959222406) (lf 58829979607051) (lf 13577312604388730732592) (lf 3342721)) (node (lf 100617059360903) (lf 8929206032956583854226) (lf 136905574121656) (lf 11677769774)) (node (lf 63225610002451) (lf 999919527894007962) (lf 3195173) (lf 16107044965))) (node (node (lf 385039) (lf 581699) (lf 59930564976683) (lf 3506535)) (node (lf 50029725442067) (lf 14027432139) (lf 64329148555347) (lf 229400)) (node (lf 25841543503883) (lf 48934106587207) (lf 139104597410012) (lf 133053121708086)) (node (lf 1548473) (lf 1135028616763703500) (lf 3506479) (lf 136355683172466))))) (node (node (node (node (lf 155655) (lf 1499191) (lf 14967087313) (lf 3359031)) (node (lf 44531361882121) (lf 1663171) (lf 1630361895557480490) (lf 3342697)) (node (lf 3959644171) (lf 15906611405) (lf 1666395641519685682) (lf 548888)) (node (lf 58827831894059) (lf 1540279456911376406) (lf 1958111) (lf 117660227125306))) (node (node (lf 79187223900077411688054791) (lf 1515577) (lf 133056612294850) (lf 3260741)) (node (lf 12013723795) (lf 98531217821732469624815622) (lf 68726792478797) (lf 3391859)) (node (lf 10478020865789331144716) (lf 62127843385361) (lf 68727597867093) (lf 1597468)) (node (lf 7315365933) (lf 48934106505241) (lf 3514795) (lf 15704342595))) (node (node (lf 1812062219) (lf 1414163272303001626) (lf 128108608413863) (lf 3162451)) (node (lf 47832447000599) (lf 15638012103) (lf 16175194287) (lf 3416479)) (node (lf 1368103) (lf 120410953392339) (lf 70926621024313) (lf 15704342563)) (node (lf 26941189365777) (lf 1558296054712647754) (lf 3522841) (lf 136353804124246))) (node (node (lf 24740957921293) (lf 68723570745373) (lf 66528037642313) (lf 3490139)) (node (lf 48932092846101) (lf 129207314768011) (lf 132507192074449) (lf 12482723856)) (node (lf 126456052433063) (lf 5704933397) (lf 70926889558125) (lf 136351119769646)) (node (lf 12282388627) (lf 68725718556701) (lf 3162407) (lf 131956831289446)))) (node (node (node (lf 1204359) (lf 1396146674501828646) (lf 1810649) (lf 3522871)) (node (lf 10035389090457605750792) (lf 1646787) (lf 130307900334251) (lf 3539307)) (node (lf 120409073868947) (lf 5033746447) (lf 134706483585203) (lf 827416)) (node (lf 90068884478223274941366282) (lf 119311441748119) (lf 8658034801) (lf 128655343566906))) (node (node (lf 13355835527) (lf 66524279021593) (lf 958565) (lf 3211591)) (node (lf 14161436819) (lf 1035945575462789314) (lf 110016824881924623227781164) (lf 3539315)) (node (lf 1812127759) (lf 131955422757064) (lf 16712114419) (lf 15435874332)) (node (lf 1360113478899417126) (lf 12691900403601495457864) (lf 3391755) (lf 16241279043))) (node (node (lf 5033517067) (lf 103916399648923) (lf 1071984270166999238) (lf 3539285)) (node (lf 5838659591) (lf 8560262142083443769480) (lf 1080995317913796782) (lf 3408255)) (node (lf 30239724199943) (lf 133605361377491) (lf 13872528070710125199416) (lf 16912449571)) (node (lf 62125695672337) (lf 121510733439131) (lf 3359007) (lf 128657491050586))) (node (node (lf 3154255887) (lf 16980091067) (lf 132506789404873) (lf 3514795)) (node (lf 10330573028832560988168) (lf 5436448843) (lf 132507057660081) (lf 14630469648)) (node (lf 3825541159) (lf 14832804051) (lf 14020102025498824900668) (lf 13087719478)) (node (lf 102816619585683) (lf 14832853205) (lf 3195179) (lf 131957099724906)))) (node (node (node (lf 1597587) (lf 101717107957927) (lf 1859683) (lf 3506491)) (node (lf 1812127763) (lf 1745101) (lf 1071986469458690250) (lf 3285391)) (node (lf 119859250946194) (lf 183623408467982) (lf 134156727763122) (lf 16241279000)) (node (lf 129205167022219) (lf 999917878962176150) (lf 3195139) (lf 138550948364346))) (node (node (lf 7305658333200028598407) (lf 16711622839) (lf 1612345848116297798) (lf 3293515)) (node (lf 1243039678253408274) (lf 5436416071) (lf 139104396091597) (lf 3408249)) (node (lf 19193348110) (lf 63228026200147) (lf 139104933028053) (lf 16643981340)) (node (lf 97318524510375) (lf 16711885015) (lf 3490065) (lf 16912449603))) (node (node (lf 11476787339) (lf 103366643826858) (lf 1071984270166769830) (lf 3473751)) (node (lf 100065692762246) (lf 7181393995) (lf 70926084153425) (lf 3539327)) (node (lf 88858040197222780681601030) (lf 8929206034056162730178) (lf 136905641107641) (lf 13087653934)) (node (lf 1466419) (lf 8191345281055680184474) (lf 3490079) (lf 138553095848026))) (node (node (lf 122891) (lf 1548465) (lf 136355080093896) (lf 3408231)) (node (lf 1946378251) (lf 6241787981) (lf 1085498367650955440) (lf 16241278992)) (node (lf 7046897705) (lf 16443482325) (lf 139104664527069) (lf 126456051843126)) (node (lf 1515699) (lf 139103053766861) (lf 3408175) (lf 133057014022256)))) (node (node (node (lf 4764803079) (lf 101167352135846) (lf 106994141370980030466244642) (lf 3547567)) (node (lf 5570453523) (lf 6912811079) (lf 1071985919098699946) (lf 3457393)) (node (lf 33537051025421) (lf 7583965257) (lf 2007157) (lf 11677319196)) (node (lf 4094009387) (lf 1777753) (lf 3326211) (lf 14631329882))) (node (node (lf 1122438) (lf 33539064487979) (lf 128108608643271) (lf 3440975)) (node (lf 1677910035) (lf 7047094345) (lf 138554371817676) (lf 3187075)) (node (lf 352291) (lf 63228026183699) (lf 2039929) (lf 1597475)) (node (lf 1071953480082866318) (lf 1117012018962530504) (lf 3178773) (lf 126458199326806))) (node (node (lf 13624500363) (lf 1548349) (lf 62129454243913) (lf 3359067)) (node (lf 31337759301653) (lf 99740291233316286277107722) (lf 13577380161132188794928) (lf 196624)) (node (lf 127005875364007) (lf 1744981) (lf 136905573990584) (lf 126455514972206)) (node (lf 63225878437907) (lf 1810525) (lf 3227941) (lf 16241279077))) (node (node (lf 9597698182) (lf 614467) (lf 58830516477995) (lf 3539303)) (node (lf 32437539397643) (lf 14832738507) (lf 64329148424243) (lf 286744)) (node (lf 58827026571307) (lf 48934106587159) (lf 139104597409980) (lf 136351656640566)) (node (lf 2007225) (lf 1827035) (lf 3522863) (lf 138554706460786))))) (node (node (node (node (lf 155659) (lf 31339772796967) (lf 1827037) (lf 3408183)) (node (lf 44533509398537) (lf 1728707) (lf 131407546245347) (lf 3359083)) (node (lf 6107127819) (lf 8707854109071898132620) (lf 1666395090623021106) (lf 1597464)) (node (lf 58827026554891) (lf 1540278906820018198) (lf 1949918) (lf 119859250413626))) (node (node (lf 11208302727) (lf 31339772715033) (lf 827491) (lf 3293509)) (node (lf 14161207443) (lf 127008023060679) (lf 68726792478765) (lf 3424627)) (node (lf 10478164980977407000588) (lf 12396716465226405969936) (lf 13724936103172250566740) (lf 14362001436)) (node (lf 1433647) (lf 66526426882073) (lf 3547567) (lf 15705071722))) (node (node (lf 2885804043) (lf 1414163272302936090) (lf 131407143526599) (lf 3277139)) (node (lf 3691175955) (lf 14564335817) (lf 16040943847) (lf 3539325)) (node (lf 30239724216359) (lf 133605092925651) (lf 70926620893241) (lf 16107044899)) (node (lf 26941189333009) (lf 1558296054712647706) (lf 3375389) (lf 138552827412566))) (node (node (lf 42333143965709) (lf 1423205656064114732) (lf 66528037642281) (lf 3539291)) (node (lf 10330428896601853558792) (lf 981896882577490058) (lf 132507192074417) (lf 548880)) (node (lf 126455515504774) (lf 6241820693) (lf 70926889558077) (lf 138550143057966)) (node (lf 16308953267) (lf 68725718491165) (lf 3211559) (lf 133056342933606)))) (node (node (node (lf 1597575) (lf 1396146674501828630) (lf 1810641) (lf 3211577)) (node (lf 1204243) (lf 1679555) (lf 130307900137643) (lf 3244397)) (node (lf 120409073868939) (lf 183623811153990) (lf 133605898215603) (lf 15435874328)) (node (lf 90068884532266470469812234) (lf 119311441649815) (lf 1729453183732744304) (lf 131953878499386))) (node (node (lf 11208417415) (lf 1405154423445192728) (lf 1892455) (lf 3342663)) (node (lf 7748434236364146507923) (lf 963880284776317062) (lf 139104396091627) (lf 3342709)) (node (lf 157231907782670) (lf 1728595) (lf 139104664576213) (lf 15704342556)) (node (lf 1360113478899417102) (lf 14564384981) (lf 3457291) (lf 16241942642))) (node (node (lf 80396297311661228071944203) (lf 103916399583387) (lf 1071984270166999206) (lf 3359063)) (node (lf 5838921751) (lf 1663051) (lf 1974385) (lf 3441023)) (node (lf 56628540203047) (lf 120410953375891) (lf 13872528070710125068344) (lf 100067235512366)) (node (lf 62125695639569) (lf 121510733373595) (lf 3408159) (lf 131956025983066))) (node (node (lf 139279) (lf 16980091067) (lf 136904835915977) (lf 3162467)) (node (lf 10330573028832560971784) (lf 6241755211) (lf 1085498367919587536) (lf 15435874320)) (node (lf 7046766631) (lf 16443416787) (lf 14020102025498824769596) (lf 117659958689846)) (node (lf 133603213631667) (lf 14832853197) (lf 3244331) (lf 133056611369066)))) (node (node (node (lf 106662426919046) (lf 101717107957911) (lf 63229100089443) (lf 3522875)) (node (lf 3422740499) (lf 116561924391106) (lf 1071986469458690218) (lf 3375473)) (node (lf 119859250946186) (lf 1712209) (lf 1099011914909499570) (lf 16643981336)) (node (lf 102266259726474) (lf 972895731106496662) (lf 3227907) (lf 14362001475))) (node (node (lf 13745036271623) (lf 16711622839) (lf 1612345848116297766) (lf 3342667)) (node (lf 1243039678521843730) (lf 7047028807) (lf 1135039063399416012) (lf 3424633)) (node (lf 19193315342) (lf 63228026216531) (lf 16980582645) (lf 16912449564)) (node (lf 131403519221931) (lf 136903762043081) (lf 3522833) (lf 16913031292))) (node (node (lf 13624270987) (lf 103366643826842) (lf 1071983720075411622) (lf 3490135)) (node (lf 117657878806662) (lf 6107521035) (lf 13577380161132188991568) (lf 3277185)) (node (lf 88859811084653856798556166) (lf 8043744303020015894674) (lf 136904835801273) (lf 117659421818926)) (node (lf 32439284424723) (lf 999920078253867162) (lf 3522847) (lf 15435874405))) (node (node (lf 3154239495) (lf 1515697) (lf 136355549880520) (lf 3424615)) (node (lf 3959660571) (lf 7315529805) (lf 1085497268139327664) (lf 16643981328)) (node (lf 1400875) (lf 14832803989) (lf 139104664527037) (lf 128655075131446)) (node (lf 1548467) (lf 16980353237) (lf 3440943) (lf 136355548954736)))) (node (node (node (lf 1543626759) (lf 101167352135830) (lf 133606435250403) (lf 3178821)) (node (lf 82814444134824463330082835) (lf 6912925767) (lf 1941613) (lf 3482023)) (node (lf 51131384569883) (lf 5436416017) (lf 68727597867123) (lf 12214255644)) (node (lf 3020251149) (lf 66526426882133) (lf 3350935) (lf 1597541))) (node (node (lf 1638537) (lf 33539064487963) (lf 128108608643239) (lf 3457359)) (node (lf 1677910023) (lf 7047159881) (lf 138554573168844) (lf 3219847)) (node (lf 417827) (lf 102157552558725185994768402) (lf 70926621122665) (lf 14362001443)) (node (lf 1071953480082833550) (lf 1794139) (lf 3277077) (lf 128657222615126))) (node (node (lf 7453250302387237781643) (lf 33539064438813) (lf 62129454243881) (lf 3391835)) (node (lf 31337759301641) (lf 129207314784459) (lf 13577380161131920359472) (lf 229392)) (node (lf 127005338427527) (lf 5973385299) (lf 136904768684216) (lf 128654538260526)) (node (lf 11289668611578869858322) (lf 51133398294557) (lf 3260709) (lf 16643981413))) (node (node (lf 11678113930) (lf 680003) (lf 1630362445917470794) (lf 3211625)) (node (lf 50031738724379) (lf 15906480331) (lf 63228563054643) (lf 11677319192)) (node (lf 58827831877675) (lf 47834326425623) (lf 139104597278908) (lf 138550679928886)) (node (lf 2007229) (lf 1827031) (lf 3162419) (lf 138555109113976))))) (node (node (node (node (lf 9518817198302440800262) (lf 31339772796951) (lf 1827033) (lf 3424567)) (node (lf 10035244958226898321416) (lf 1859779) (lf 131407546245323) (lf 3391851)) (node (lf 6107389979) (lf 5436432455) (lf 134706483716307) (lf 14362001432)) (node (lf 58827831861259) (lf 122610110882003) (lf 8658067577) (lf 12483076154))) (node (node (lf 10134610055) (lf 66524279136297) (lf 860261) (lf 3342661)) (node (lf 12013756563) (lf 118210990497927) (lf 68727060930637) (lf 3473779)) (node (lf 10478164998020038606868) (lf 16174948557) (lf 139104933028083) (lf 14630469660)) (node (lf 26941189349415) (lf 66526426865689) (lf 3383707) (lf 16107044931))) (node (node (lf 5033287691) (lf 1414162721943142426) (lf 131407143526567) (lf 3293523)) (node (lf 5838659603) (lf 15638077641) (lf 16040943791) (lf 3359103)) (node (lf 56628003282983) (lf 133605361361107) (lf 66527500640313) (lf 16241279011)) (node (lf 62125695688745) (lf 1558296054712582170) (lf 3391773) (lf 14630559834))) (node (node (lf 1171471) (lf 1423205656064000028) (lf 108807751488355205353373736) (lf 3244381)) (node (lf 10330573011789929414664) (lf 1053954476615417994) (lf 132507057856721) (lf 1597456)) (node (lf 126456052375686) (lf 102762974726248130400632852) (lf 70926889361469) (lf 102266795671606)) (node (lf 16308986035) (lf 12839492372788973043788) (lf 3309863) (lf 136354877866086)))) (node (node (node (lf 1204363) (lf 1396146674501730326) (lf 1777873) (lf 3391803)) (node (lf 3422724115) (lf 1679561) (lf 131407411962059) (lf 3309933)) (node (lf 102264984453258) (lf 183623811153934) (lf 134156727894226) (lf 15704342552)) (node (lf 102816082649227) (lf 122609976631495) (lf 3162371) (lf 133053390143546))) (node (node (lf 13355901063) (lf 1405189058262908968) (lf 57731273252903) (lf 3162443)) (node (lf 15944596496403) (lf 1035937878814244998) (lf 132507057873101) (lf 3252619)) (node (lf 157231907782670) (lf 50033618231379) (lf 16980549875) (lf 16107044892)) (node (lf 1360113478899384334) (lf 136903762043093) (lf 3375377) (lf 16643981379))) (node (node (lf 11476770955) (lf 102816351084699) (lf 8781695141208057757862) (lf 3408215)) (node (lf 118209782145171) (lf 6107537483) (lf 62129722695761) (lf 3473791)) (node (lf 56628003266567) (lf 133605092909203) (lf 13872528070709319761976) (lf 102266258800686)) (node (lf 16174686383) (lf 122610245066907) (lf 3440927) (lf 133055537627226))) (node (node (lf 3154255887) (lf 2072765) (lf 136905372803273) (lf 3309923)) (node (lf 1269787) (lf 7315497035) (lf 1085498367919587504) (lf 15704342544)) (node (lf 3825606697) (lf 14832836821) (lf 14020102025498287898684) (lf 119858981978166)) (node (lf 133602945163411) (lf 16980353243) (lf 3309867) (lf 136355146301546)))) (node (node (node (lf 1105927) (lf 101717107859607) (lf 106993846205060452603936802) (lf 3277117)) (node (lf 5570224147) (lf 1630279) (lf 1071986469458493610) (lf 3408241)) (node (lf 33537051025429) (lf 7583965261) (lf 1099011914909499570) (lf 16912449560)) (node (lf 128654538793098) (lf 999917878962077846) (lf 3260675) (lf 14362894422))) (node (node (lf 22541666230281) (lf 2039993) (lf 1612345848116068390) (lf 3359055)) (node (lf 14228299922) (lf 4899528713) (lf 138554573168874) (lf 3449251)) (node (lf 157231907782670) (lf 50033618214931) (lf 16712114389) (lf 11677319203)) (node (lf 131403519221927) (lf 16711885013) (lf 3391763) (lf 119861129461846))) (node (node (lf 11476885643) (lf 103366643761306) (lf 1908841) (lf 3539287)) (node (lf 117659959222418) (lf 7181262859) (lf 13577380161132188991536) (lf 3309953)) (node (lf 88859811120682653817520134) (lf 8929188018558074372242) (lf 136905574121688) (lf 119858445107246)) (node (lf 63225878470707) (lf 999920078253801626) (lf 3178789) (lf 15704342629))) (node (node (lf 122887) (lf 12617973936) (lf 1925227) (lf 3457383)) (node (lf 6107144219) (lf 7315628109) (lf 1990771) (lf 16912449552)) (node (lf 32438747504683) (lf 1761367) (lf 139104664395965) (lf 131953610063926)) (node (lf 2007219) (lf 16980353229) (lf 3457327) (lf 138554572243056)))) (node (node (node (lf 2617368583) (lf 101167352037526) (lf 128658297348290) (lf 3195205)) (node (lf 10403094675) (lf 5839052807) (lf 68727060930667) (lf 3539313)) (node (lf 51131384569877) (lf 7583965201) (lf 66528306159701) (lf 12482723868)) (node (lf 7315234859) (lf 48934106603545) (lf 3449251) (lf 15435874371))) (node (node (lf 1138699) (lf 33539064422427) (lf 131407277777095) (lf 3490127)) (node (lf 3691192343) (lf 14027399367) (lf 16175194347) (lf 3375485)) (node (lf 811043) (lf 102158438002440724053245970) (lf 66528306077785) (lf 14630469667)) (node (lf 1071952929991475342) (lf 51133398278171) (lf 3375385) (lf 131955757547606))) (node (node (lf 1155085) (lf 68723570860077) (lf 66527500755017) (lf 3440987)) (node (lf 48929945346057) (lf 120410282221707) (lf 132507192107217) (lf 11677319184)) (node (lf 127005875298439) (lf 6241820755) (lf 1121530463204868280) (lf 131953073193006)) (node (lf 11289920813158002606098) (lf 51133398229021) (lf 3309861) (lf 16912449637))) (node (node (lf 11678113926) (lf 811075) (lf 1630362445917470762) (lf 3228009)) (node (lf 3959644179) (lf 14832771277) (lf 1666395641519816786) (lf 12214255640)) (node (lf 58826892337163) (lf 1540279456911474758) (lf 139104060407996) (lf 12482797626)) (node (lf 2007189) (lf 14967070935) (lf 3277107) (lf 2007189))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10ca3ffc34b0721 0x10d2400c27904fe 0x6b2401c139027e 0x1b242e5480580d6) (w 0x202635b85f4900f 0x952405c1070261 0x1adc2e7480d8142 0x1adc35a480f8cea)) (q (w 0x1ad435b86989023 0x205620e844a9027 0x15222f8c6c90be1 0x1b442c0481788b2) (w 0x174c40dc5a31033 0x160240fc135103b 0x1ac4410c5a70d8e 0x209636486b09047))) (q (q (w 0x50431286690bbd 0x208c2a648278512 0x20ae2d086769053 0x208c40b482d8872) (w 0x180e4128602905f 0x124a412c8230a95 0xf42418c283050e 0x1b2434a48338696)) (q (w 0x20de2d285d4906b 0x160436981070266 0x16ce33585b29073 0x95a41dc14d0355) (w 0x17c434a483d82ea 0x21060f68252907f 0x210e2fb869d0ba1 0x4ca422c8230a91)))) (q (q (q (w 0x60c0d64847820e 0x212e0f880149093 0x77c2eb86bb0bf9 0x119426b45fd8282) (w 0xb141cb41c7838e 0x210c099484d857e 0x214605f8134909f 0x6ba429c4ad09d9)) (q (w 0x174442ac5a10bee 0x161242cc13510af 0x1e5c00a485b897e 0x217e2d386be90bb) (w 0x1b3c430c69d0c79 0x18fa431c5810622 0x21962fc863f8cd6 0x196a2cfc59f0c0d))) (q (q (w 0x168c309465b8d92 0x21a6361860e90cf 0x219c331486b8b9a 0x21b632d86be90cf) (w 0x189a437c7b50029 0x1b342c048718b3a 0xfdc1fa829490e7 0x21de0ad81b890eb)) (q (w 0x44a43cc5a10bed 0xf42089c115001e 0x90a08ac283050a 0x10a423e487b83a6) (w 0x168c304487d884a 0x22062e9820f10ff 0x173c441c6b70ca1 0x1932443c383110b))))) (q (q (q (q (w 0xe0c358864d8d92 0x172e41a85ca9113 0x1a7a445c59f0b9d 0x842446c4dd0b4a) (w 0x223e0eb85d310fe 0x52448c81d0259 0x1a7436748938ed6 0x6bc44ac5810bee)) (q (w 0x22662d285fa912f 0x18ea44dc657035e 0xfcc14a463b9106 0x227e36186c0913b) (w 0x1e0a2d1c5a30ba5 0x221c09748a184d2 0x229630e82889147 0x16760a0859d0bc1))) (q (q (w 0x156a2f0c3fb0b09 0xff42c248a78a4e 0x22ae295855a9153 0x94a456c26b04a9) (w 0xe62457c25500ae 0x125a458c281050a 0x73c13b48b38322 0x22de42f8636916b)) (q (w 0x125245cc1d304a9 0x1b0c32e48bb883a 0x4b245fc64f117b 0x13242c248c19116) (w 0x195c41b812c9187 0x1d940e787f6918b 0x232643085d0918f 0x11a43dd48cb8622)))) (q (q (q (w 0x20ac32948cd8f7e 0x215e42b812c919f 0x1c42303c8090c0d 0x4d2404c7170b12) (w 0x174409a48d19196 0x4d22fbc5f70b42 0x23563aa88d3910e 0x1f2246bc15b037d)) (q (w 0x115246cc7e5066a 0x5246dc281050e 0xb1c23948dd8ea6 0x1caa46fc4f109de) (w 0x1b42470c78901ea 0x174e2e988e38cd6 0x239613481e104a5 0x239e16282c909e5))) (q (q (w 0x1a122d0c5a10d35 0x60c12248e98d92 0x1adc35248eb84c2 0x1a12308c6110d4b) (w 0x1f22476c47f106a 0x94a477c76f029a 0x1a82478c17503a6 0x7e412a46a190be)) (q (w 0x181c0d8485f83e6 0x23d60cb825891e7 0x175c47bc6bb0b1d 0x61447cc141000e) (w 0x115c2a548fb82f6 0x1a8e36186a291fb 0x163e2c8858f000d 0x16462d3868508fd)))))) (q (q (q (q (q (w 0x140a2d3c89f0d2d 0x180c2a746858a3a 0x1b0c2f94603841e 0x1d8a47fc60f0d2f) (w 0x91a480c7910306 0x169430a490383ae 0x241628e856c8b4b 0x241e02b80590935)) (q (w 0x6ba484c49d0ad5 0x12b424a490b907e 0x18de41a8636921b 0x74c0eb88ad0f09) (w 0x146c12d857c906b 0x24462568578921f 0x8321f8c3f11139 0x227611480bf1182))) (q (q (w 0xf52460c1f70af9 0x1a7434449138216 0x245e0eb8242922b 0x1a1a48cc1830901) (w 0x2476302891b8d86 0x12e248fc36d06ad 0x11ac27644eb89d6 0x20fe41f81ac9243)) (q (w 0x1a1a227c143089d 0xa141ec46878d2e 0x1aec32146978506 0x1aec31746438c3a) (w 0x248e135857c8c5f 0xf62492c49f0add 0x127c26d49278696 0x24ae20583929253)))) (q (q (q (w 0xf5a496c6b70ce9 0xfb414a492f87da 0x24ce1f683d09263 0xf5249ac0a10725) (w 0xbec1ea492b9256 0x24e623984ec926f 0x24ee1d683b10529 0x24f614a836f07a9)) (q (w 0x181e10786070355 0xa5249fc3b90529 0x7ec2ae494186d6 0xfac49849438aae) (w 0x251e1d2854c928b 0x6b24a4c4710aad 0x22342fd494b90f2 0x22360b282208bf7))) (q (q (w 0xa2400388f70c39 0x2bc01c80350c3b 0x23de07480eb0162 0x253626484c7083d) (w 0xa524a7c1d511f1 0x104c28849518652 0x25560f6822092a7 0x1c92481c8ff1205)) (q (w 0xab24abc7b701fa 0xd2c1c949598582 0xfcc16e83d692b7 0x257e1b9850e92bb) (w 0x1b824b0c3ef0af9 0x22ea4b1c74d00d6 0x24dc1ec48bb898a 0x29c125810e926f))))) (q (q (q (q (w 0x259606081308497 0x17324b3c1ed0a31 0x21ac09949698d86 0x1474414496b8486) (w 0xf0c45e86ca92db 0x8ac075496f8b02 0xb5430e4971806e 0x21ac1224973859e)) (q (w 0x25de07a896512eb 0xf541e8805905cd 0x834445813492f3 0x25f60fc855a92f7) (w 0x11f24bfc3030975 0x25a432e4981893e 0x41c1e3880b12d3 0xcdc197861c9307))) (q (q (w 0x10cc22e81528c3b 0x1b3c2c049858872 0x19dc4c4c69d130f 0x19a42f389850cef) (w 0xa7406580070b32 0x18741c280c705aa 0x10cc188801f08b6 0x194433a863d0872)) (q (w 0x1b3436786b70d3a 0x7e16782d5053a 0x25422f3c3b7127d 0x3dc1e3493f864e) (w 0x9d42ae495185a6 0x262e4bf84ec930b 0xf0c344869d0cc1 0x94a344c2d30906)))) (q (q (q (w 0x4c24c6c1f703fa 0x174c099498f81ea 0x264603c85d38b02 0x198c27f866b0d51) (w 0x264e25884928d53 0x14624cac1ed0a21 0x143a4cbc50f03ee 0x1952298c41d0a62)) (q (w 0x2074098487f90fe 0x266e036881e9333 0x4c4445c88b0419 0x267e2568764933b) (w 0x1d7a4d0c1f30ab5 0x267e2c58587133e 0x268e1c088850269 0x2682443c8870261))) (q (q (w 0x269629485130bce 0x1d8a4d3c7530526 0x16024d2c99f134a 0x26ae36189a98d96) (w 0x26be2b589ad8d82 0x1c6a4d8c1071331 0x26d62b489b387c2 0x238e2c088e30ca9)) (q (w 0x26e614e89b78706 0x269614987531349 0x1b0636086c30d95 0xa224ddc9ad0ad1) (w 0x30437e46278c4e 0x1adc32889bd8706 0x1bf24dfc5810d9a 0xa744df89c1874a))))))) (q (q (q (q (q (q (w 0x269c3b183fd0eaa 0x14c629889a50eb6 0xf2440dc81b0cc5 0x269e33b8432934b) (w 0x27163af89c388b2 0x1d6a4e3c3150821 0x139c2ab49c9938a 0x2736066881e9397)) (q (w 0x143c4e7c4850b09 0x274e335865493a3 0x15ba4eac0cd136d 0x1042360c5810d82) (w 0xa4c25f89d78656 0x14c42c2837306e2 0xc32298c53113a2 0x169436949d9862a))) (q (q (w 0x182a4edc581048e 0x834369860b8c36 0x98436049dd8b02 0xe4401783928d83) (w 0x273e4e7851893bf 0x197a4f0c2610485 0xe4235ac6b50d6e 0x1a6a4f1c9df055e)) (q (w 0x262626a869b9312 0x10424f2c3b31291 0xe4c3aa49e78766 0x27460fb89d093d3) (w 0x86c10e802d02c9 0x273e4e889ce93d7 0x15a409883bf0709 0x1adc35f85d50ca2)))) (q (q (q (w 0x1b4c36686c90c36 0xefe06685810d8e 0x7b43a7810713b5 0x146c0ba83bf0e9a) (w 0x27460e9850f0936 0x26fe4a4839b137d 0x14244df89c30ec5 0x1d7c2c489d10826)) (q (w 0x7ec4f549bf8eb6 0x144c28d83bf0e9a 0xff43aa829d137e 0xbf424e89cf0b06) (w 0x12c43b2875f0b12 0x14c414a84af0eb6 0xfec1e849bf8ea6 0xc0c17e89bf0eae))) (q (q (w 0x14c63a98531052a 0x14c44dfc41d132d 0x270e1b689488a63 0x10424e7c0cd0261) (w 0xa544e8c3030602 0x27be1a283b313db 0x1b4636885890b01 0xe6c1bf86550cd6)) (q (w 0xc0c18087650822 0x19563aa832d0962 0x270e14a85e71385 0x19563aa829d0ca9) (w 0x270a4f8c8e306fd 0x14c44f7875f0caa 0x104232ac75b0ea6 0x179c1b6836b1396))))) (q (q (q (q (w 0x1d4c32a84af052a 0x208c2a746558a62 0x27ce18f86de93df 0x1b2434a89f589aa) (w 0x1d8c22c85810d8e 0x1d7c3b1899f093a 0x195642d875b0caa 0x104c4fbc4590865)) (q (w 0xe6c4a485110ec6 0x19d44da837f0a36 0x1b2435b86bf0ca2 0x2ac2c086c70d9a) (w 0xa4c25883550eca 0x14c4196849d0ea6 0xa741fd87570ebe 0x1d6c32a83fd0eaa))) (q (q (w 0x238c4e0837e936b 0x1d4c4da89c30ec6 0x1d5414e8531065a 0x19563ad865507fa) (w 0x1d8c3b284b11385 0x1d7c32a899f0b12 0xe0232ac5310ea6 0x104c4d349b59106)) (q (w 0x155c4d084570a22 0xc4c09583c893f3 0xe1406580c712e6 0x1a7432e86510c7a) (w 0x1b3436786c30d6e 0xe842c089fb8d96 0xa744fc876313e2 0xcb43ac87370ea2)))) (q (q (q (w 0x1d5c1b6836906b6 0xa541a28755068e 0x14c43a98655095e 0x8dc2ad49f98eb6) (w 0x27e44cf876313fb 0x12bc14a836906da 0x195629887530caa 0x126a4fcc0a50439)) (q (w 0x25f42be49ff832a 0xa541b4836b1403 0x1612501c4b10a4e 0x281e32a8a05898a) (w 0x832310c6210511 0x14ac2884a09819a 0x283620e80ab1417 0x28341aa82930979))) (q (q (w 0x280c32a83bd07fa 0x280e50387530a62 0x280c506c3fb0ead 0xc41564a03940e) (w 0x112a503c44b089a 0x26ac3074a0f88ea 0x27b24d5c2450c1f 0x1d4c1c783450712)) (q (w 0x7f412a43898a62 0xe2423a8a06871f 0x13145018a0f0ea6 0x155a1c4c655083a) (w 0xb944ff49ed88d2 0x280e0b0845493ff 0x79c4ff8009055a 0x1444262841d03ca)))))) (q (q (q (q (q (w 0xa541a3834506da 0x14c43a98389095e 0x155a1c4c655083a 0x8a437e453186da) (w 0x149c2bc46558e9a 0x283e1d989e293ff 0x41c1234a118ea6 0x28461fe8a109427)) (q (w 0x16243b2887513fd 0x27cc3af4a158ea6 0xe141e08130942f 0x175414e830d019a) (w 0x1adc32886d30c36 0x1b3c34e863d0d9a 0x1d5450b875b0b02 0x1d7c50a8a110e9a))) (q (q (w 0xb7449943c18712 0xf0450cc7571267 0x27fa1e0c753052a 0x284a50dc76507ee) (w 0x12640e9874f02ea 0x7c209851912ce 0x1d4450b830d059a 0xa7410187590e6e)) (q (w 0x18f4369861b0c2a 0x1d6c2c086cf0d3a 0x18561c4875f142a 0xf0250bc06d0dbd) (w 0x286450887550c2a 0x10ca1e0c753052a 0x25cc24982bd0826 0xc441868077059a)))) (q (q (q (w 0x10cc26783be8c2b 0x1894334866f0836 0xcbc30a831b0512 0x19d431e8385066e) (w 0x1adc34e851b0ca2 0xe6c36686cf1292 0x11dc06689d50b02 0xe6c4de43bf853a)) (q (w 0x1d3c08383c68c2b 0x160c2498967059a 0x133c00f830c937b 0x15a44de84130866) (w 0xa743ac87370ea2 0x1b1c36486bf0e9a 0x19d436586c30cba 0x1a7431e86cd0d6e))) (q (q (w 0x252428d89b30d9e 0x1b3435b86510c2a 0x1d4414e83bf0b02 0xba427b87590e6e) (w 0x28443aa8753052a 0x1d6c1c4875f142a 0xf0450683c10b06 0x1d4c14a83891436)) (q (w 0xefe3128288803f 0x143a1e0c22913dd 0x10cc28d86158826 0x1adc3588675102e) (w 0x162c36386cd0d92 0x162c4dec58108b2 0x1d7c506c76313ab 0x21c42f44a118eb6))))) (q (q (q (q (w 0x148c11581530512 0x19d440b854f086a 0x1b3436486b70d62 0x1d441e085810d8e) (w 0x11642c587590e6e 0xa844cb84130ec6 0x1d6c3af8a110536 0xba44f1839b0dfa)) (q (w 0x54e00f8753052a 0x11642c5829d134d 0x104c3ad875f0ec6 0x54c3aa801f132e) (w 0x278c1cd884482a7 0xe2443a85790a36 0x1d8c22c858b0ea6 0x1d943ad875f003e))) (q (q (w 0x2704506415382a6 0x1d5414e87550ec6 0x1d7c00f875b02a6 0x19bc20d89a682a7) (w 0xe7414486250cd2 0x1d4414e89d50742 0x11dc27b87590e6e 0x1d8c22c858b05d2)) (q (w 0xff43aa875b0ebe 0x1d4c14a801f02a6 0x10e40b68466803f 0x216c00f41538866) (w 0xf06193893882db 0x8dc2f4c4070ab5 0x5b60b686258a56 0x24e2363c0f70e35)))) (q (q (q (w 0x1d4c1c4816d127e 0x4ca00fc01f097e 0x5b631e869d0ba2 0x1782364c06d0622) (w 0x190c1444845897e 0x198a438c3410c87 0x216c4a446638cd6 0x14a414987530bce)) (q (w 0x4341ec466b803e 0x275620484f0934f 0x1d7a335c6250cd5 0x24e2506c75b105e) (w 0x1d4c4f14a11897e 0x30444485489433 0x1bf414e8459074a 0xcaa444c4bf0ebe))) (q (q (w 0x28762088a1b8526 0x28643aa88890b09 0x146c3ad866b0ec6 0x7a444c01f06e2) (w 0xa744de4a19875a 0xe6c3ad84bf0ebe 0x1d8c50c87550b0a 0xa744e249bd8cd6)) (q (w 0x104c3b1875b0eaa 0x1d4c4f184bf0a1e 0x22264de88890cd6 0x1612307c60f0485) (w 0xeb44f148899112 0x124c02d82e4937b 0x27dc3af49c5892a 0xfd42bc4a198eb6)))))))) (q (q (q (q (q (q (q (w 0x161c3b2852d143f 0x1d6c14e89c89443 0x218e03688629393 0x272449c83150dbe) (w 0xfec4e2829d0826 0x160c3ad87630ea6 0x1d8c51088890eaa 0x19ac1c4801f0526)) (q (w 0x288e12d82769393 0x288444483fd1391 0xe2400f866b0ec6 0x19ae43a8578803f) (w 0x7a444c29d0619 0x11a4276401f937e 0x27260a18434937f 0x1b0c32e80f70789))) (q (q (w 0x4ca365c5810d96 0x1b0c2e68a25942e 0x1c6c07b83c50cba 0x289e03681328cbb) (w 0x186c2ea871b01ee 0x1d5c2c086df0da6 0x18f414b83108bab 0x1b3c05c869d072e)) (q (w 0x18f60368581103e 0xc543ad829d10c5 0x1b3e1f684110dbe 0xa74367839b13e1) (w 0xd2c1a38755052a 0x7c19687530baa 0x1d8a367c5830eb6 0x1b3c431ca150b16)))) (q (q (q (w 0x1b3e1c484bf0ebe 0x27124f8c2350ab5 0x1d4c36783890a1a 0xaf42194a15803e) (w 0x1adc328867506fe 0xa742c089fb0d9a 0xdb450a85110826 0x1cdc3a8829506b6)) (q (w 0x7c19687530eb2 0x19463ab875b0eaa 0xd52210c2870841 0xa041554355850a) (w 0xab614082ac8557 0xb921acc28506b1 0xa141a942e58506 0xd5e142835686a7))) (q (q (w 0xb9a157c281055d 0xffc49342e78506 0x1b36142891e8ceb 0x279a48fc28112b1) (w 0x4ec0c5492787fa 0x205e2c588168317 0xb6a151c2790545 0x4ec0c642db84f6)) (q (w 0x119e2138466831b 0x77a292c42b0a49 0x4f40ee41df827a 0x12ae21484aa83bb) (w 0xcf21a0c27d0681 0x9f419f433d84fa 0x62609d8188867f 0x5520abc13902ad))))) (q (q (q (q (w 0x4fc20c41558272 0x105e09f84168833 0x71a09fc13f0835 0x4f42fe41c78b16) (w 0x17f61ff892a8837 0x25ca47dc13b11f5 0x9f430e495984f6 0x16662cc80068c3b)) (q (w 0x1a2cdc59b000d 0x165400345938b26 0x1e2cb80068b2b 0x132011c5a90045) (w 0x16ac02645978b5a 0x16a62db809c809b 0x50204ec5b90139 0x17640a045ab8bae))) (q (q (w 0x16de2ed81408b5b 0x5022dcc5dd0281 0x187c14441418bbe 0xa2631182888baf) (w 0x16021b3c64b06cd 0x1b542c645818da6 0x176e36b858c8bb3 0x171a2c6c6d90b19)) (q (w 0x1b0c02645c78d86 0x16a636185a8809b 0x8a2e0c6b70b81 0x1adc04e40238d6e) (w 0x16c634e85b0813b 0x16d22cbc69d0b2d 0x186c2e145b58c36 0x172630d85c88b87)))) (q (q (q (w 0x18a22eec6bb0cd9 0x1aec2f145df8d76 0x17ae35e85ea8bc7 0x16b22c9c6bd0b25) (w 0x1af42eb45ad8d7a 0x186e357867e8baf 0x16da2cac6af0b29 0x1abc31045b78d5e)) (q (w 0x1e34980068c3f 0xa222dcc6930b71 0x19a431942898d26 0x188e33486468c43) (w 0xefa2ccc6690b31 0x18642cd43bf8cd2 0x106613f84188b37 0x4fa20bc27f082d))) (q (q (w 0x109420c413f84fe 0x105e21284168833 0x107a09fc425027d 0xa1c00a4619850e) (w 0x13ae18084ea8c53 0x52319c7a10029 0x1ea400a46478f5a 0x19a637380148c97)) (q (w 0x30c1c288cf0865 0x1bf43a6829d0826 0x156c22b8235138a 0x19442c387630aae) (w 0xd1c1b4832d0d9e 0x1d943ad83450eaa 0x7c14a836d0cd6 0x2862328c7530712)))))) (q (q (q (q (q (w 0x115c2ab87630782 0x24b41bf84330736 0x144420988731106 0x1944367832d0712) (w 0xefa1e0c75b003e 0x1612336c3a1073a 0x4ac189467f8d9e 0x2184349c3c9070a)) (q (w 0x21cc4c388bd1106 0x141c24982cd1352 0x1b3c19683890782 0xa4c1aa80ab0eae) (w 0x1d5414e801f0ca2 0xf063ad867f07fa 0x20ac21984131415 0x1d3406683850ca6))) (q (q (w 0x13b422b81650442 0x218c3af83271272 0x294055829d0782 0xff43aa83550016) (w 0x7c19683890cfe 0x1b3c32882930eb6 0x28141e0c6cf0bc2 0x5840fd821c8ca3)) (q (w 0x2ac156851108aa 0xa4c1aa800b014a 0x19441fe83fb05ca 0x22ec262849300b6) (w 0xe2400f83c1083a 0xf0616988888713 0x1d54328c98710c2 0x1d6c18a875d0eae)))) (q (q (q (w 0x1d943b189e30b0e 0x14b429483730822 0x1d4c20f850f06e2 0x19443ae467f8712) (w 0xa541a287550712 0x1d7a34ec75b0ea6 0x1abe510858b09be 0x1d8c4e184e30aad)) (q (w 0x104418a869d0d5e 0x19fc1b5836906da 0x19fe3ab8753052a 0xf0234ec8bd0c71) (w 0x3f44f043c1862a 0x1d4c20f850e8d5f 0x19fc2c246b78712 0xd1c1f589788cff))) (q (q (w 0xe243a982950cfe 0x195405f89dc8cff 0xb4c1e446bb8e9a 0x1d3c361c1070d7b) (w 0x206433186bb03da 0x107c28886fd03a6 0x1d5c1c4875d0ea6 0x1c6a35dc6b7065a)) (q (w 0x1b3e1ed83c501fa 0x25ba35dc6bb0ec5 0x10441ed86d385a6 0x19fc4a4832d064e) (w 0x144236ac3890eba 0xecc36bc3550156 0x1aec35b86d50db3 0x19fc1498753083e))))) (q (q (q (q (w 0x19aa35bc3890eae 0x162c3b2875f0966 0x25ea35dc7530b0e 0x1bf43a680bf00da) (w 0x88c0e982350dbe 0x144435d87630ab6 0x1adc1c48753083e 0x1aec3b186d90cfe)) (q (w 0x1d4c20f86b70a1e 0x1ade1c4867f0526 0x132a36ac2b9104d 0x118441346d9864e) (w 0x15c0cb445f88be 0x2c052888c88c3 0x95402b81108dcf 0x223608882549113))) (q (q (w 0x233e00780a911e9 0x1b6620886d90b09 0x8724b7c69b09b5 0x1b44b549738716) (w 0x96c135874f020e 0x14642bf86df03a6 0x1d943af83f70966 0x107c3b185870b16)) (q (w 0x25ae1c4867f0ea6 0x3dc4a8896912c9 0x270e38d83db0dfa 0x1bf405f806d11a9) (w 0x270c20886df0736 0x1d345078755053a 0x107c3ad875d12ce 0x19fc19383890ea6)))) (q (q (q (w 0x259405c89e89387 0x11e42b849e1931e 0x22f444f8245078e 0x278437e49e790d2) (w 0x9844f385cd0816 0x1d741ed871b01fa 0x27863a787650a36 0xf8413089e70b99)) (q (w 0x1bf438d810712ca 0x1d3c4f089270eaa 0x16243af83271386 0x1d744b585270eca) (w 0x25ae28d867f0712 0xf244e1c9690265 0x1d3c08382d300da 0x12cc2bf86df04d6))) (q (q (w 0x162c3b2875f07ee 0x270a4f0c7630b0e 0x1c6c36f80f700da 0x249c16983db0786) (w 0x1d5c14988cf06aa 0x27a6193832d0eba 0x2f40ef85990c01 0x1bf44c1808f017e)) (q (w 0x3f439b8751024e 0x9142b8818708f2 0x17242d286bf0d5e 0x199432d80fd04c2) (w 0x1d5c1ed86cf0e36 0x1d94196851b0eba 0x279c327838083bf 0x41c06083e104c2))))))) (q (q (q (q (q (q (w 0x1d541cd86fd0e36 0x1d3c0ef89270822 0x16243af832713d2 0x142c4f085270eca) (w 0x146c2ea896b065a 0xe243ae84f70d6e 0x25920efc7570cfe 0x265a23cc8190b46)) (q (w 0x90a2b8c753083e 0xa741bf45c981ea 0x1ade1f686d88c9f 0x238c367c0c10701) (w 0x1adc36cc39b0dfa 0x15c4196834b0eaa 0x15c633f81df0712 0xeec35bc34b132d))) (q (q (w 0x162c3af83270822 0xe243a9841f0ec6 0x19fc0ef83ed0526 0x218c3af48e38ae2) (w 0x143a4b5c301064e 0x1b409a49e18a56 0x279a4f4c6df13cf 0x20dc36f89fb8182)) (q (w 0x278419686cf0cae 0x249c1cd87550dfa 0x15c4471896b0822 0xfb41c48753083e) (w 0xc4a0efc67f03be 0x3dc4e745718c76 0x19fe25989388c77 0x1462471c36b12bd)))) (q (q (q (w 0x1d8a4afc51106da 0x14b429487650b0e 0x28560b6831293c3 0x1b7c38d806d01ee) (w 0xfec3ab82d31433 0x1d5414e83890eba 0x77e3ad81df07fa 0x1d7c510c4c10b09)) (q (w 0x2454515c9811453 0x104c3b282d3130e 0xfd4471875d0eae 0x4240c44a2d87d6) (w 0x287c51587648213 0x261c48a847d093a 0x2872515c2d30826 0x28761b881df1442))) (q (q (w 0x1d744bc87571456 0x77c3a98295145a 0x12ec2764a2b8712 0x260448a8986945f) (w 0x2872518c75d0ebe 0x77c515850f145a 0x28761c48753052a 0x22942f781090b1d)) (q (w 0xa640cf82f7077e 0xf0c1e48045053e 0xc3c186847d0906 0x206443089150cc6) (w 0x1cdc3a88759130e 0x25a41e4410985a6 0x28ce25c8a1e9457 0xa7c02181010b31))))) (q (q (q (q (w 0xc3c18683c90cde 0x42443086630832 0x1cdc3a889871032 0x10b43ae84f705a6) (w 0x104418a875506b6 0xd141b48757145a 0xa5450e832d068e 0x10e1c481df0ea6)) (q (w 0x4d406580c70b35 0xd1e29489ec8213 0xc3a294c4571311 0x254250bc315142e) (w 0x22f438d8a1d87c2 0x10c1fd87571352 0x1852516c3890eba 0x246c1e4847d065a))) (q (q (w 0x1b1c24e89a9117a 0x28b43b2852d143e 0x1d5c1698753052a 0xe243ae804307f6) (w 0x185605283548087 0x1b7c50fc0c11335 0x10642cd8670945b 0x28de2038584946b)) (q (w 0x266251cc32d0a25 0x28ee37e80c10d8e 0x5b41874a3d8eaa 0x1b1c51fc06d02db) (w 0x8a44144a418dbe 0x29061698a409487 0x2916036831f02d9 0x1c6c07b8a479452)))) (q (q (q (w 0xe243ae82d30dbe 0x3dc4b24a4983be 0x293637e871b1497 0x2924527c3fd1479) (w 0x11f40e989529493 0x1734434891b0486 0x96c135874f12ca 0x262e234898a92a7)) (q (w 0x26d62e783a51369 0x255405c812f0dfa 0x43446e806d02be 0x9ac2bf415f81de) (w 0x1d3403689cc94a3 0x88c511415f82be 0x148c414856b139b 0x16740a086270cda))) (q (q (w 0x7040e5817108c6 0x227c24f84db09aa 0x5c641086951352 0x81c04a84650835) (w 0x1ac41c088290a92 0x5f440c89d31042 0x146c12d82450486 0x5c43b2866b0afe)) (q (w 0x1d3c4d488691382 0x1d443ac875302be 0xe243ae84f70e6e 0x1d5c1f682e903be) (w 0x1b7c07780431492 0x5c624f896e82bf 0xd2c1a8815f0ea9 0xf441eb875f065a)))))) (q (q (q (q (q (w 0xc5417c8301064e 0x29243ab83ed07f6 0x291a0afc7630086 0x24dc1e880ef059a) (w 0x77c36f83bb0696 0xfec1f684110526 0x57c0218a490eae 0x1b7c50f86fc82bf)) (q (w 0xd2c17c83d0840f 0x19b61f683fb124e 0x1d524b7c0ef08f1 0x57c3368207840e) (w 0x10e0218a490eae 0x161c3af83470ec5 0xdbc1fa87650b12 0x28cc25a886282bf))) (q (q (w 0xa544f083890ebe 0xd1a25ac0430ea6 0x288425a466d876e 0x19b43b144b583be) (w 0x27062c485870ebe 0x254e36389530df9 0x12d41fe875505a6 0xe24335849d0eba)) (q (w 0x1d944f0815f0afa 0x10c3a982951382 0x17843ab415f83be 0x1d9451984c102be) (w 0x1d4c14a89e11382 0x57e02181df0712 0x161c260898b0ec5 0x21d443187650ebe)))) (q (q (q (w 0x77c1c487530606 0x12d6021815f12d6 0x15f24e0c58b1451 0x288e29389e184de) (w 0x27043b185890eca 0x28a402184b503be 0x14bc3b249c183be 0x10c0af85870d76)) (q (w 0x149c4a9857c8d77 0x16244318765093a 0xff43aa84b50086 0x27041fd875705a6) (w 0x1aec3b183890eba 0x1a2c41b8a4c896b 0x281c24e841308fa 0x12d43af846909da))) (q (q (w 0x1d5c16986bb0ec6 0x160c1fe83fb0eaa 0xe243ae87531382 0x10c0af896b03be) (w 0x13fc35085688087 0x57e28e8415093e 0x1a603482a10621 0xf1c1c4c33b12b1)) (q (w 0xa5c18644b5878a 0x12fc1e0875c8d43 0x1d4c4f185850eaa 0x1ad440b43c18eb6) (w 0x1ad619a83a5078a 0x1ad435dc9e30ea9 0xdbc1ed86fd01ee 0xfac3ab871b06d6))))) (q (q (q (q (w 0x1d9402187610a3a 0x1d6c3a9829507ea 0x12742b446b58ebe 0x1d7432d89c50d7e) (w 0xcd407b815f078a 0x1ad42c183fd0eaa 0xfac3ab871b07b6 0xfd43b287610a3a)) (q (w 0x10c2108753052a 0xf120afc75b0ebe 0x3dc2b486b590da 0x24e43aa849d066a) (w 0x1d8c28e858307fa 0xe02431c0430ec2 0xe9406083c5117e 0x1bf407b86bb066a))) (q (q (w 0x218c021876106d6 0x1d5c1fa87650e36 0x1d8c0af83db07d6 0x10343a9829506de) (w 0x15a443683c282bf 0x13143ae849f05a6 0x22dc18646bb8b0a 0x218e24f82d30ad2)) (q (w 0xa5c4318a050eb9 0x1aec19a87550722 0xf6c3b2851d13e6 0x1d7c02187610ec6) (w 0x127c4e2875c8d77 0x13fc2b48413093a 0x197c32d86a50d7e 0x1d5419a80f7078a)))) (q (q (q (w 0xf6c35d858307fa 0x1d5c38d836b06de 0x1d843b1851d07d6 0xa541fa87650086) (w 0x196e3af815f0ea6 0x57c32d84051441 0xdcc1b7894882bf 0x196e0af8753052a)) (q (w 0x1bf435dc0f708f1 0xe4421f858490c7 0x1b2a21fca3b0eaa 0xff43aa86cb866a) (w 0xf6c32d8557087e 0x1c6c1b9836b06de 0x1d4c14a83eb0eae 0x10fe0af80430ec2))) (q (q (w 0x10cc1e186630cf1 0x283a32dc2d3053a 0x1b2c3aa886d87fa 0xdac1ed80430ec2) (w 0x27b438d83eb0eae 0xa541b9836f087e 0x15b20afc15f0ea6 0xe841bf43738d6a)) (q (w 0x31c065830b12b2 0x274c2d189990266 0x26a445e83c91032 0x1d6438d80f7087f) (w 0x1d4c14a835b0e6e 0x10c3b083350ec6 0x57c1fe89d68d6b 0x22de0eb899c8d97))))))))) (q (q (q (q (q (q (q (q (w 0x1ad635a86cb0ea9 0x26d2365c0b9072d 0x1bf419a8a4d0182 0x254e0148014917f) (w 0x25ae1d688bf0ea9 0x1d8c3a982950d6a 0x13fa35ac0430ec2 0x1a024cec4130a36)) (q (w 0x3044d14681877e 0x1a8c27f49b5874a 0x1a9c4308a169383 0x15e43b2851d09fe) (w 0xb4c20a832d06da 0x137c3ae875b13c6 0x1d4c2c284bf0982 0xff420880430ec2))) (q (q (w 0x28a607b85d28d4f 0x291e38d8a3380da 0x1d6a524c06d0ba5 0x1a9c3aa4a4d9442) (w 0x57c3a98295117e 0x1ad44b580430ec2 0x1d843b18753052a 0x28143ad46a78086)) (q (w 0xa7403688a28d6b 0x277c05088dc9147 0xf441ea80590726 0x29224b5c34311bb) (w 0x1b44da4a5381de 0x18fc50b4a558dfa 0x294c1eb82cd1032 0xfec0af84110dbe)))) (q (q (q (w 0x295e4b58754942f 0x285e3538a170ead 0x283628e8a051419 0x1bf41fd896f07a9) (w 0x285c1d683690eaa 0x1d4c14a86a70eae 0x3d451346a782be 0x285e36f871b12df)) (q (w 0x296625484a7104d 0x10442c284bf0655 0x18e419a89c094b7 0xdb450783c10eaa) (w 0x1d6c2ab84150a36 0x161419584c109c6 0xedc02187610822 0x14c21e0c753052a))) (q (q (w 0x296c195897909c6 0xfec2c283b70822 0xedc0af8a5a8c73 0x27063538753052a) (w 0x2802507c5a50d5d 0x30440f4a5b8a66 0x1d5c52789c094bb 0x1a9c0af83c09383)) (q (w 0x1d5c4e08a4f0eba 0xb3407783d68783 0x1a9c0af86389383 0x57e1e08753052a) (w 0x281a1e0c5330af1 0xcb41c9463988d2 0x3dc1f083c48d4f 0x1b9e05586e6949f))))) (q (q (q (q (w 0x197252fc1fd0afd 0xf1232ec71b07c2 0x26a421f88bd07ba 0xcd438d843f81ee) (w 0x298e07788b894c3 0xf0a32fc6a50cbd 0x297c2bc46a98d52 0x190e321833e94cb)) (q (w 0x152a533c59d0d21 0x29a623284dd02de 0xd62535c49f0ad1 0x29b61cb8391014a) (w 0x13ba537c2a50895 0x2052538c4f1058e 0x741894815898a 0x124a539c29f0706))) (q (q (w 0xd142874a75883a 0x14bc2884a778a5a 0x29ee17e82e694f3 0x29f625782dd0925) (w 0xc44186804705b5 0x214e25f885294ff 0xbb617b82ed08f9 0xbde1ff834b11b9)) (q (w 0xe4230dc61b0d19 0x1474535468d854a 0x2a06166830e91bb 0x2a0e22a82c30899) (w 0x2712542c26b04ad 0x2a1e20e8a7505f6 0x2a2612c81f504ad 0x2a2e16282c910a5)))) (q (q (q (w 0x2a3629781e70a21 0x2a3e1eb80a906ad 0xa4c1f682dd1266 0x29c10e4a9187f6) (w 0xd5c1e84a938142 0x144c077887a952b 0x13442a5487b87aa 0x197619a865c952f)) (q (w 0x233a065c0cb12b1 0x952467c3570156 0x177420c4a9988c2 0x145e24585169537) (w 0x2a7618b84a709a9 0x1044194832702bd 0xa441528a6c953f 0x1a9e05c86a69543))) (q (q (w 0x57c2ea83ed153d 0x2a9619685029547 0x87407781d307aa 0x2e41118655144e) (w 0x207c4b686a50b46 0x14741fe88731032 0x1b43b187650ec2 0x291c3ab4655840e)) (q (w 0xe6c36f8655148f 0x102c10383fd1546 0x195610383fd1546 0xe4c551c1d31549) (w 0x96c3a780ef04aa 0x2e42b68a17144e 0x207c352889f0b46 0x1b443989a91032)))))) (q (q (q (q (q (w 0xec454f83db0dbe 0x147410383fd0caa 0x19563b187650ec2 0xc3a50bc2cd07ad) (w 0xff40368a271382 0x206431f85a3040e 0x291c32a875f063e 0xfb42ea49c18dbe)) (q (w 0x2962523c15f1382 0x28341d3831f14d2 0x1d443ac86fd0dbe 0x21cc40883fd0e6e) (w 0x291c15889870b42 0x23743ae8569040e 0x26a444f89c107b6 0x1d8c28e86550ebe))) (q (q (w 0x293a32ac7650ec2 0xcb44e0c5cd117a 0xafc07b8391144e 0xff417b84110eae) (w 0x207a506c0430762 0xd2c1c98a478172 0x1b7c0368a0d07f2 0xa3c14883b10e36)) (q (w 0x81c1fe86550086 0x168c51246558eca 0xbf41eb881901de 0x2992506c65514ca) (w 0x28342ea4a258966 0xb9c1eb4a0d82be 0xd5c00780a914d3 0x29843ab4aa592f2)))) (q (q (q (w 0x1b7c18a863c94c3 0x81c1d88aa78822 0x11ac2104a0d941a 0x12b425f8853138a) (w 0x28341f785d49553 0x29843aa45d58caa 0x1d842ea83fd07f6 0x17563b187370eb2)) (q (w 0x1d52506c1ed0435 0x28b637e83b1145a 0x81a530c32d14a9 0x10c51685d505ee) (w 0x218c3ab42078baa 0x1b7a17bc71b040e 0xff455348638c7a 0xc3a17bc2f70eaa))) (q (q (w 0xec451e4a2d9192 0x10c103875705ee 0x32c1e342078baa 0x3dc19783371332) (w 0x1d644d488bd087e 0xf6c15887630e6e 0x81c1f787570e36 0x32e32a85d50086)) (q (w 0x3dc4cc86a70789 0x10141ed89a9117a 0xfbc3ab871b0816 0x32c3aa8655040e) (w 0x16dc2f6818a8197 0x81e15383968317 0x58217bc23504ed 0x10fe226844b0062))))) (q (q (q (q (w 0x175611081f3043d 0xe1232ac4c11315 0xa52063c339018e 0x6521d7c3b5075e) (w 0x11b4537498b80ae 0x112c1608a06947b 0x2a9e234894294df 0x278a555c46f1285)) (q (w 0x12bc27649419282 0x2abe2368942955b 0x4d2547ca8f07a1 0x582558c08b01be) (w 0xe5c228802d042e 0x14d41198558842f 0x264e16e89929567 0x126255ac5351245))) (q (q (w 0x2574258857f049a 0x13543af495d85ba 0x27a255bc45708de 0x27a616183970172) (w 0x25764c9858312b9 0x250a55cc4c50841 0x218c5484abb858e 0x104418a8abb02be)) (q (w 0x218e065875707f6 0xc3414882cd151d 0x1d54548829d02be 0x14a44a14abd87f6) (w 0x127c0658411062a 0x1d7c3b288630eba 0x14a63ab83fb153e 0x1cc03b859b0c69)))) (q (q (q (w 0xa74063831114fe 0x31c4f48754818f 0x115c3af8a9d13e6 0x1cdc3a889431556) (w 0x208434a876507f6 0x20644e9863f0b46 0x57c557875b0ec2 0x32c3ab852907da)) (q (w 0x127c55b40c788ee 0x250c555875f13e6 0x208434a87650eba 0x1d5c29483ed02be) (w 0x1ad2063c0c70196 0xc5440c863f157a 0xfec06383ef0822 0xc5436f863d0eae))) (q (q (w 0xfec06383ef0822 0x18f454745298eae 0xc5414982f90dbe 0xfec06383ef0822) (w 0x1a9427f46358eae 0x1d6c20a86b590e6 0x155c2ae851b042e 0xb1c15f832d154a)) (q (w 0x18d40af89790522 0x1044294875d0846 0x1d843a980c707de 0x31e3ab83fb0196) (w 0xe04077832d126d 0xe6c1fd80c10262 0x20644e985a30dfa 0x1d543ab87530bce))))))) (q (q (q (q (q (q (w 0x31e06580c70766 0x2442294c0ef1331 0x124c4e282fb0a6a 0x18d63a984ad097e) (w 0x218e148829302bd 0x208434a849d13e9 0x27a651d80c6938b 0x12bc17d84210925)) (q (w 0xff425f8a9f08d2 0x249a4f9c2c302be 0x124a17cc2f905f6 0x27cc3af8457138a) (w 0x57c262843b05f2 0xef453689430586 0x27a43aa83fd10c6 0x27cc23880c70196))) (q (q (w 0xff44a18a6d0586 0x31c1de89e90eaa 0x155a0afc8630196 0xc5435042f98a6a) (w 0x2a842c18a3c8877 0x1b4c27c85688d43 0x208451886bf1366 0x127c06382d30ec2)) (q (w 0x11a40af875d0ebe 0x13e63b280cb1286 0xa743aa83fd14d9 0x115c4a149b3852e) (w 0x21cc49689b30866 0xef427c875b082a 0x31c0af875d0ec2 0xf2227cc8630196)))) (q (q (q (w 0xb4c3b083350d8e 0x1b1e063815f0eba 0xff4493843b14d9 0x18fc33186c70eaa) (w 0xb4c1de80cb1032 0x218c063815f0eba 0x11b43a984f910ea 0x2764493443b8196)) (q (w 0x1a8410b8875052e 0x18fc4f4875507fa 0x1d4c21183bd1032 0x31c0af875d05a6) (w 0x32c21d855d09f2 0x54c30d84aa842f 0xaec17a84cf033e 0xc34219847d0906))) (q (q (w 0x26a431f892d1236 0x10544d9881910e6 0x13e42b082170eb6 0x57c3ae82d310c6) (w 0xef4065853b0eb2 0xe220afc761018e 0xbc48f42178666 0x10ee19a864e8713)) (q (w 0x1b6227cc93f1559 0x32c1d98755066a 0x31e063876102be 0x7e00f82c30721) (w 0x4c20afc0d102c9 0xbf41e8461b817e 0xbfc14a464f8606 0x1b1e0f682548d43))))) (q (q (q (q (w 0x27f236bc6d70a1d 0x32c06380430772 0x31e06580c70a56 0xa52065c1ed13d5) (w 0x3bc09946d9895e 0x271620a843290c7 0x252229bc5370ab5 0xa524ecc2910a66)) (q (w 0xb1c2ab49e98a66 0xfc41e0829493e7 0x4cc07981088783 0x27d60fb838e8213) (w 0x28c614a84b114c9 0x4d251dc26b04a5 0x70426b4a3d819a 0x4da53fc27708ae))) (q (q (w 0x41c1e38a9d92d2 0x2a864e183c4953f 0x120a2ffc5ff03b9 0xcd41c04aad8832) (w 0x30419a89a2956f 0x219e43382449347 0x28c255ec0c10269 0x74c10d4a3190ea)) (q (w 0x2b0643a8a24957f 0x15f2561c5350ab5 0x12cc4f44ac58a6a 0x11bc137857f0afa) (w 0x14d42ac49e98ea6 0x1b44d14ac7846e 0xa6c45e84b49593 0x289c36485cd0542)))) (q (q (q (w 0x1d6438d83e101ee 0x3dc52244b58e6e 0x1d6638d86df0e6f 0x15e2565c3b910e9) (w 0x15442058acd8962 0x7c3aa4acf8bce 0xcb43ad829d1366 0xfd443a83c508da)) (q (w 0x1d5c567841107b6 0x26cc3ad401f8ea6 0x2b4605f897a959f 0x15ea569c52f0af9) (w 0x139c2bc4ad58a5e 0x1d4c49f853307ea 0x1d4c49f85330aae 0x2b664e18a1c95af))) (q (q (w 0x1c6c56dc06d01ee 0x1d7c25f875d0dbe 0x1b7a56ec0c70b12 0x1d5437e87611592) (w 0xe6c1dc83b30086 0x1d54512893a95bf 0x1d7c3a98a19053a 0x2b8606387630b16)) (q (w 0xcd432d853d0d51 0x1b5a29ec2d3082a 0x1d5429e87610a5e 0xf6c1fa88750762) (w 0x1d7420f82d315c2 0x1d7c26084bf0eb6 0x1d4c56f87630b16 0x31c2c28add0eca)))))) (q (q (q (q (q (w 0x7c2ab441f8eae 0x17344d988bd0a4e 0x3dc3ad81330d92 0x1b7c262831f00da) (w 0xfd43ac82d30eba 0x1d9420f84110e36 0x7e3ab858515ba 0x1d7c29ec46f158d)) (q (w 0x10443a98875003e 0x161456e8765083e 0x270c4a8401f8eae 0x26ce036865b81ee) (w 0x12fc4e1c6df0eba 0x7c3b1858b0ebe 0x107c20883db0e36 0x7e2c280c70eae))) (q (q (w 0x1b7c02184b50ec1 0x24fc194875b06b6 0x1d4c2c4875f0982 0x27ca1adc315018e) (w 0x2b3a20fc0430a4e 0x1b243ae84c514b6 0x1c6c16986df01ee 0x2b5c3af83150eb2)) (q (w 0xd6c3b2840f083e 0x10342c2801f0eae 0x29043ae435b803e 0x1d8c2c5875f097e) (w 0x161400f831506b6 0x15e200fc757018e 0xd6e25984ed0aa2 0x25e220fc9e9158d)))) (q (q (q (w 0x12cc256829506d2 0x1304234844a896b 0x235414b829d0eb6 0x108c36f806d0182) (w 0x10c3aa8a910dfa 0x1d8c1dc85e70766 0x1d4c2c485870ebe 0x3d452245518736)) (q (w 0x1c6c36f875f0e9e 0xbf42bf841f04d6 0xedc0218a8f059a 0x1d4c1dc85e70766) (w 0x7c2a8876507de 0x12d4532441f818e 0x1d5225ac3ef0ea6 0xec4545897914c2))) (q (q (w 0x1d7c36f84b5051e 0x1d4c20f87630b16 0x31c2a8876507de 0x2aac3b1441f803e) (w 0xa542c485870ebe 0xfbc1f583ed0eca 0x7c06387530822 0xa7446844b5883e)) (q (w 0x1d5452680c10aa3 0x1b7c37e806d12d6 0x16243af893f07d6 0x7c06387530eca) (w 0xfae25a8315083e 0xb1c19589d114c9 0xfac25a894307de 0xf023a7c41f003e))))) (q (q (q (q (w 0xc9c19485331396 0x1d4c1f5874f127e 0xf0625a841f003e 0x17441e888611501) (w 0xc5452a8abd065a 0x1d941f7806d0dfa 0x12d436f801f0b0e 0x295c06383c10ec6)) (q (w 0x1d943af83ef127e 0xf043b185870b16 0x7c0638753096a 0xf06203801f883e) (w 0xf041f5c2371585 0x107e06385890eca 0x11bc0ef865d0ec1 0x1d5420f875f08d2))) (q (q (w 0x7c1fd875707fa 0x197620484f2896b 0xf043b284b51285 0x274c3318692896b) (w 0x105421986790c7e 0x18d419a875d05a6 0x77c210829d0ec2 0x115c234846f0eb6)) (q (w 0xfec3ab83fd0eaa 0x7c20f875f096a 0x77e1e084b505f2 0x10c451846b0eb5) (w 0x1d8406083a501ee 0x22fc37e86df0e36 0xff43aa858b0ebe 0x77c3b183fb0eae)))) (q (q (q (w 0x114a17cc01f018e 0xb2c3ad803b004a 0x1d8414b829d0086 0xb4c20488bf1432) (w 0x160c532899f0eba 0x1d542c387650782 0x1d8c1fd875707fa 0xbe400f80c703be)) (q (w 0x214c4e1871a804b 0xbe401283db0806 0x1d943af83fb0eae 0x77c3b185870b16) (w 0x9da00fc0c7003e 0x4fc21940258382 0x31e20e85108077 0x9620efc0fd0789))) (q (q (w 0x15c00a42cb8322 0xf0620e849a85f3 0x2962201c2610add 0x1dba20fc46308ca) (w 0xbd425544b585a6 0x19e61fa857e8c6b 0x1a4e1b883690a1d 0x24c238dc19104ad)) (q (w 0x6640df436f86de 0xf5c05483d08e9f 0x1d5e06088d28ea7 0x1d661db84f90bcd) (w 0x10ea30ac3690c29 0xb9221dc29d0ae2 0x1d6e24d849505fa 0x29d23aec1f104a9)))))))) (q (q (q (q (q (q (q (w 0xb2414a4765897a 0x22fe0f38a0a90a7 0x234612b80a704a5 0xf5246ac0f70265) (w 0x50c0d7493187e2 0x17ec0d7496b9132 0x24a40c1883e8bf7 0x24f649b893c907f)) (q (w 0x1a824cfc0a30029 0x1a861ec83d706d6 0xaba4e1c4a50ad5 0x272e1cc83930582) (w 0xd2c28c49e9869a 0x282e0c78a8893e7 0x87a50cc4c30b09 0x23fc1224a4182b6))) (q (q (w 0x23fe47f8240949b 0x1202481c9030359 0x175252ac1ad0d0e 0x51c47c416582ca) (w 0x105427f4a57829e 0x29d60e486e294c3 0x6aa540c1d70a05 0x7dc2bd4a8b9132)) (q (w 0xb2416183969523 0x2b1e03781ae957b 0x2a4247fc8ff0361 0x122612b82550912) (w 0x2b3e014802b08a9 0xe641c982a51279 0x50c55f493d9162 0x1b6647386d8957f)))) (q (q (q (w 0x55a473c49f0ad5 0x23e22c9c5930bca 0x49a56bc06100c6 0x140207cc0f9015e) (w 0x214c2ac4add882a 0x7d42bd485383e6 0x7cc2ac4adf8962 0x2b7c142885295c3)) (q (w 0x1a4c29385110a1e 0x2b8e135857a95bf 0x149c2888adf1341 0x125417e849a95bf) (w 0x2b9e18f86c895cb 0x1b5a574c5f70361 0x207a575c38707f6 0xa741884aed817e))) (q (q (w 0x2bc618f84dc95df 0x11c244ac8950361 0x1e440f4af38592 0x225a57bc0bf15eb) (w 0xa743ab4897829a 0x2bee066838095f3 0x2be63b98af90dfd 0x24be1fd82dd125d)) (q (w 0x2b862888af315c1 0x2bf63c680f50e5d 0x1a4c2878aeb1409 0x29f44294ae195c2) (w 0x216c25f83870dae 0x143c142869315c2 0x3344bd43878a22 0x1f8c14e83128d27))))) (q (q (q (q (w 0x14441c389a090a7 0x6242cc85ee870f 0x17be34e830e8313 0x6ec0dc805112a5) (w 0xc3a34ec25711a2 0x7ec28846378c6e 0x268626181b892a7 0x13bc27983010975)) (q (w 0x2b8654182ac94fb 0x1132575c41d08a9 0x7e41294aff883a 0x2c0e05485129603) (w 0xd52582c29708a9 0x130c25c4b0786d6 0x15f42bd81970606 0x2c2e26385849613))) (q (q (w 0x1442580c1f31601 0x24fc2794b0d929a 0x2c4601b8ad6961f 0x1062589c4c91395) (w 0xb4c1864b158ce2 0xf6449b82e6962f 0x2c660ac822085cf 0x24ea58dc4c70eb5)) (q (w 0x13142294b1d85fa 0x2c7e28e87ec88a7 0x2c8637b851d0de5 0x1862591c4e10af5) (w 0x1dca592c4bf0982 0xb3c30e4b27882a 0xc0c25c4b2985aa 0x2c6e0c88b1a9657)))) (q (q (q (w 0x28e2596c1910935 0xa441fc4a398a36 0x2c0c3ae4b2f851e 0x15ec595857c8ebb) (w 0x2c1e1e58b069607 0x2cae1c989df01a5 0x9e013802d0379 0x1564598caf30ab5)) (q (w 0x5bc17986d49667 0x15ac2b484d50342 0x952179c58909ae 0x7dc0fe898d00ae) (w 0x15a622c84d689ab 0x244236ac26b04ed 0x2482488c4ad14be 0x21d42bf49218982))) (q (q (w 0x11a426084ee94bf 0x2cde02c810e966b 0x13c427a84c108e5 0x2cee29a8ae29673) (w 0x104259ec46110bd 0x12b42bd4b3f927e 0x2d0e16983c69683 0xaba43bc17510ed)) (q (w 0x2d161ac8a6d0016 0x26262c4849f1311 0x20525a3c18308fd 0x24f2164c2c90582) (w 0x11ac14a481587fe 0xdc413493d895e 0x20b44c34b498072 0xe94380482d882a)))))) (q (q (q (q (q (w 0xe9437f4b4b8f22 0x8d42ae4b4d8ef6 0x286e1488a1a969f 0x86a5a8c2d30fe1) (w 0x7dc10e4b5383ee 0x2d5e11a89f116ab 0x161246bc4c911ad 0x14c0dc4b59836e)) (q (w 0xdc436c4053837a 0x1b662ae8a7d0ab2 0x2d6e1c882c30ab9 0x267a5aec42f035d) (w 0x2d7e12a8257031e 0xdba5b0c1911319 0xa1c211436f8762 0x2536143894c8847))) (q (q (w 0x1ffa1c5c38b0c29 0x131c459461587fe 0x22ce26089be8fff 0x2412494c5891251) (w 0x162449249058b0e 0x26fe0688b18924b 0x2d6a589c5831625 0x4544bc43b5876a)) (q (w 0x190e13e864292f3 0x1a823acc4bf0eb1 0x4ec0c446978d2e 0x1a862c5882e8313) (w 0x13e2417c58712d9 0x10a452c44f9897e 0x29661458aa892db 0x295a20fc427083d)))) (q (q (q (w 0x109c22f4a578272 0x2a9608a8aa488bf 0x1f603e800900fd 0x1fe06b800b01b1) (w 0x124c24a805b05c9 0x3661fd893281af 0x2372172c1f10eb9 0xfcc4ae475d8b16)) (q (w 0x1d96262876491bb 0x2962499c4c5150d 0x162441f495d851e 0x24005810e907f) (w 0x2a1e20a843494b3 0x8c4554c26f04ed 0x6e402981989633 0x2d8e118827696b7))) (q (q (w 0x10da5b2c28f0975 0xb4c21d4b67853a 0x2da614e87e88877 0x11ca5b5c4090b09) (w 0x56c5994b6596ca 0x11d25b7c21f16db 0x8b223ac44d1506 0x1ff25b8c5ad0c1a)) (q (w 0x275a5b9c7e908b2 0x275e148829306d6 0x2a6e2d58a9b08fd 0x15645bac4e50b09) (w 0x2d565aa855896ef 0x86a5bcc2611209 0x2b9425e4b7b83ca 0x11643fc4b7d892a))))) (q (q (q (q (w 0x2b8422a4b7f8fca 0x1f0428e87c495c3 0x2e0e16984829703 0x28b25c2c3fb1185) (w 0xf5a516c12f05a6 0x2a644724b8787f6 0x8ac4134b8984d2 0x2e361f78a509717)) (q (w 0x2daa5c7c4ad14a1 0x7b44a94b6b897e 0x2e461fe8a2092a7 0x12622e5c5cb025d) (w 0x2e4e171892f097a 0x5025cac32312d9 0xc7c3794b9784c6 0x1fdc28e87f29733))) (q (q (w 0x1ccc1f087d09737 0x2e7e0d98276973b 0x16125d0c26911ca 0x14743bd4ba3836a) (w 0x95c02c8110974b 0x30455b4ba791a2 0x2eae5a6876c9753 0x152a5d6c98d0ab5)) (q (w 0x131c34e4baf88b2 0x2bc56b4bb18322 0x143a5d9c129024e 0xd2c4ef4bb58696) (w 0x3cc078859a976f 0x12403081289773 0x2ef628d8bb49777 0x24a24d3c2e3134d)))) (q (q (q (w 0x24a22d3c9250b4e 0x2ae424c4bbf8b42 0x78410e4ab9892e 0x2ada5e1c02d1783) (w 0xb142ae4bc5874a 0xecc06a42c7858e 0x2f260f58252978f 0x8725b2cb6514f9)) (q (w 0x56c10d4bcb819e 0x161c4d68904979b 0xf1451c856c935b 0x208433186bf1473) (w 0x30c3014bcf9032 0x832301c229074a 0x8dc2ac4bd183ae 0x206431f831297a7))) (q (q (w 0x15c02d867497ab 0x15ec274855897af 0x2f6e07a872697b3 0x9da5eec133108e) (w 0x2f66137853517b2 0x1cb25efc6a50b9d 0x90c0c18be181ea 0x2f742e688690482)) (q (w 0x2f96293855897c7 0x1e243c2843b0f05 0x119a21dc78b0f1e 0x41c5ed46818d02) (w 0x2f6611b8bd897b7 0x5345a3891d0415 0x2f9e1698982923b 0x24760eb84151239))))))) (q (q (q (q (q (q (w 0x243221fc4c1087d 0x11a421f4be9897e 0x2fb6261801e97d7 0x2fbe06680bf0e0d) (w 0x2fc63b381830ee9 0x2401481990375 0x2fd607b871e97e7 0x2fde38080c10f05)) (q (w 0x2fbc37f80c10ed9 0x53405f870c97f3 0x6b4421884697f7 0x2ffe0a6885897fb) (w 0x1b8c3c480bf00d6 0x21941874c018e02 0x1ac3774865835a 0x1ac1d289a29807))) (q (q (w 0x301e0e989ea980b 0x16025fec06b17f9 0x1f9a545c14d1516 0x211a604c77b029a) (w 0x60c5fe4c0b80d6 0xafc162861497fb 0x303e2c48986981b 0xa74608c0790625)) (q (w 0x3056066820e9827 0x186a60bc0f50c35 0x8d410d4c199102 0x307603c88589837) (w 0x1e409a4c1f8382 0x1c603885989843 0x1f82540c3351501 0xc44187829d05a6)))) (q (q (q (w 0x1dd40a687e09847 0x265a612c1af1092 0x262a613c287050a 0x124c24c88dd098e) (w 0x262e0f6851291bb 0x5c2614c0a30725 0xf1a615c589063e 0x2fe445b486790ce)) (q (w 0x1ac09948b78eda 0x1d545fe86e8985b 0x1a72617c1c1039e 0x22e42814c318322) (w 0x30ce5c0854a9173 0x39261ac32d09fd 0x78410d4c378172 0xd461a889129873))) (q (q (w 0x11fa2c8c5910d61 0x2b3c5704c3b922a 0x18b631682a2959f 0x1562081c1030b1d) (w 0x3d43924c3d88d2 0x127c61d8c0e987f 0x310e22f84349883 0xdca622c51b11cd)) (q (w 0x26921b9c32d0a36 0x1ef42c4832d05a6 0x253426387bf0a32 0x269608385850986) (w 0x28e644f88bd1471 0x173451c83e10e49 0x31265fc880a988f 0x311e6248107188d))))) (q (q (q (q (w 0x50c625cbf9041d 0x16243df81cf0372 0x167c1228175188e 0x31242e685cf10d2) (w 0x26942c181070eda 0x313613087249893 0x1ef2624c7b71892 0x131c58687bf188a)) (q (w 0x2662622c7970986 0x31142c24c4f97f2 0x1efa622c9a9113e 0x311662285891432) (w 0x4c2628cbf9103d 0xfec6224c5397f2 0x31263c18c49188b 0x312462acc4d0f05))) (q (q (w 0x101c0fe897c9893 0x16243e187bf116a 0x31344d28c470b0e 0x315462249a58f6e) (w 0x31241118783134a 0x184c2d18c52934b 0x75c622cc3f0486 0x31343c187c10eda)) (q (w 0x4da4d2c9a50f06 0x27f2623c24510d6 0x3242c74c498a56 0x315e5fc899a98a7) (w 0x1e0c39282611889 0x22d24d2c9a503a6 0x23f2622c1f503e6 0x31c3dd48fd8a36)))) (q (q (q (w 0x31662028584818f 0x190a62dc96912a1 0x3e40ef82f10162 0x171c45e8129024e) (w 0xbc61b0852481f3 0x2302059c3650165 0xfec1ea436183ea 0x14962378b0e86cb)) (q (w 0x1f02460c5270af9 0x9bc2be852f116e 0x317e114870698bb 0x317c39280f518b9) (w 0x313a62ec76d0f86 0x162c62e83ef12ae 0x1e0c3e181cf0f7e 0x15f2627c9a50f8a))) (q (q (w 0x9bc62ec27703f6 0x318e2c58bae98c3 0x313c4d28c610f89 0x260c45b80f8989f) (w 0x1ee430d8bf90b9a 0x3e638383db0eda 0x49431180b1067d 0x5440a48ad70282)) (q (w 0x83410787bb03aa 0x22f42cf88c303be 0x9742e685cf0b8e 0x1ba430d8bf9116e) (w 0x255c62f80f90e0e 0xfbc39282b10f6e 0x1e5462783db10ea 0x1e0c3cb873d0f72)))))) (q (q (q (q (q (w 0x1f0c4d287c50eda 0xcfe07a8a4881f3 0x313a311c837144d 0x2b1207cc0f9080a) (w 0x26943e280f904de 0x21d41dc83ea916f 0x3e44d287c50f2e 0x32409a40f9916e)) (q (w 0x19b42608b0e8193 0x1eec3cb87bf119a 0x10e415a846687d7 0x3fc08142b5886a) (w 0x40e3ac855c81ff 0x174a233c06b0dd1 0x19b661f84670b0e 0x1ba245bc0c518a5))) (q (q (w 0x19b43e149578392 0x1e0c07c87c50eaa 0x7040a683ea8cdb 0x6b40e481ad0362) (w 0x260c1308a4c9307 0x1db4374806b0e4a 0x2fe409b4983987e 0x293640c89a58b46)) (q (w 0x19c4341813f0569 0x7040e283eb0b3a 0x13dc39e87b9035e 0x5144a743eb8a76) (w 0x2b160bb81810296 0x16ac41b88b7026d 0x1e541f581c50cf6 0x1ba40d7873d0f72)))) (q (q (q (w 0x1e545268589158a 0x30fc3b6873d0f72 0xfae0c181770302 0x30fc12189a50c25) (w 0xfac4d285f88cf7 0x260c6268c3f0cf6 0x1d543c187c50cda 0x3e43aa846701f2)) (q (w 0x21a4626824287d7 0x1f1461f81330b9a 0x1db423387c103ae 0x3e43c183eb0eaa) (w 0x19b60a68ac687d7 0xbc628082f10a09 0x16742ee86ad082e 0x107456f467b8b56))) (q (q (w 0x144447e844c9307 0x1efa47ec4c5083a 0x243424e845709ae 0x131420e88bb089a) (w 0x1c603a8070921b 0x12045a380471469 0x1d60d081a31092 0x12ac424851b152d)) (q (w 0x127417780470af6 0x1a4420c8b470906 0x253c2d5859d0bba 0x81447e87bd00ea) (w 0x1e540e981d50476 0x96c2b0873d0f72 0x5140a581430f76 0x14b42be404789ee))))) (q (q (q (w 0x1edc4c983f1052a 0x131420e8a83020e 0x1344255452d8f2e 0x166c28d86910a96) (w 0x127417780490af6 0x13462b08b470906 0x134207dc0fb0e49 0x212403a859b162a)) (q (w 0x1e54106812b0126 0x317c12d80fb0e7a 0x96c4ed852d0f7a 0x22644d4891b0f76) (w 0x21cc40885810c16 0x24343de407589ee 0x1d40ba8183034e 0x26a448d87bb008e))) (q (w 0x21cc40885811132 0x52c0a188210d2a 0x12b425f84f0808f 0x21a461f824480eb) (w 0x4ac10740fb8be6 0x1604434860b048a 0x12b9352 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372562438),(15,1425454),(17,127242025229758921382625287),(18,12617973809),(19,1071953480082710663),(29,108211921663782136115421254),(33,133604085973038),(35,2821375057634216314878842064176477784011825191),(38,126033247002113479417102347),(41,1071953480082833547),(52,1504258905759424519),(56,14942159963120948363279),(58,1139543212648169648),(62,1425551),(63,14362787991),(78,127242468005662085500534803),(89,1243044626055733266),(99,73753441172575774621614166),(100,157233853874183),(101,8966153550553824026798),(107,8781713157805590659276),(108,129207314825421),(124,963872587053916246),(125,11179690726271272575018),(127,14351864159359312551942),(129,9187564045425740103864),(132,123623216985055448724119566),(137,14631256219),(138,122060556427459),(149,316930786121319602328044879887),(159,194621209395299),(160,1819509227992186914),(169,7302553858654636807934968194465862),(170,10847144907794660253702),(171,10847144912192706764806),(175,8486470648443270652055),(178,1035928531287326854),(182,43985431379982),(184,4722929494952654798896),(196,163425616307353245215308726278),(197,262473513171289620815049670666),(198,10994736881380184383498),(227,13577348635934796931113),(238,1378133375436873746),(239,12765561280206010277917),(259,8191327264457543041159),(267,284756435538809090376894529542),(293,103915862581386),(324,14794739153262386675778),(337,12027736550504451858438),(341,126458200129735),(342,117661167575174),(343,126457260597382),(346,891425031574052344718489354278),(355,136903225057464),(356,1094503917571219657),(357,1058448728716075162),(365,12175328519691929477130),(370,1099011912359174291),(371,8634076146023963771018),(374,1630361895557636173),(376,112443752373287390525800498),(377,34714767393885933500583382057903757640672481845282),(379,136901815623856),(380,873792346357121158),(414,12470404365078758055954),(415,70372703838225),(416,12470512453668838203410),(419,9187573055923462799573),(424,8966117539901095764115),(425,1089990970954121427),(426,981902380739747986),(427,1089988771796639890),(428,1089990970819895442),(429,626472924403076050965243756749),(432,16980345011),(434,120960977617050),(435,130568268577384601418874900),(439,995415928736506050),(441,606654394809750489796245422106),(451,1121530463943221474),(452,119311374540951),(453,119861331779735),(455,134702725218458),(471,1121515618656944322),(474,9187478466036227449016),(479,14942313105852063088706),(480,8966189605742276329642),(501,1135024766325276758),(504,1139532216458084546),(513,114852675792881974466011165),(523,194620672491619),(524,194621209362531),(525,34458075451054093767082002),(527,309521583996843522005056110626),(528,16242229475),(529,16242262243),(541,4908922549543368172693783256186894),(543,8892375605650314936494),(551,8781695141208057757735),(553,1058473471284658342),(559,299613227610234533880162254882),(560,128654538793115),(563,117653515919375),(570,9150666055327894225062),(572,70374582861849),(580,9335128990813208928410),(597,13429788193594314162220),(602,981884781506158646),(618,16443203723),(629,130307833077937),(636,8892389116998013526210),(651,73753441181594520896553131),(658,75264524673627467166531760),(660,10402922518),(664,1121523865061335251),(667,136903694917816),(670,139104932995273),(680,463918595743858702),(692,111225898316026438285582384),(696,188571210792974),(704,3539072),(710,1837539574789636208),(711,14351864145614343323654),(712,1697916440328028202),(713,2068969203979630533421375311396870),(714,14647012050793696149510),(715,128451098641342737766514699),(716,14942159955973048975366),(717,15089733908562725388294),(718,1842027226129039394),(719,3449143),(720,3481969),(721,3514655),(722,3547451),(723,37783101309053563100954672),(724,126033542186047456325828627),(725,1747451633954258978),(726,1769969632091111458),(728,3481873),(729,3514641),(730,3547409),(731,1787984030600593442),(732,1805998429110075426),(736,3449113),(737,3547417),(739,3416349),(740,1414163272303001629),(741,202861640335374),(745,8590147598),(746,12282282134),(747,14499591248083033849922),(748,1801510777770672240),(749,1819525176280154224),(750,3187043),(751,3187015),(752,1949915),(753,3186983),(755,136903761952962),(756,136905574047928),(757,3219755),(759,190770636734478),(760,3383599),(763,20334166030),(765,316946806048744545341571121166),(766,986406529988247702),(767,1801471740409700370),(769,38690090808156164995727385),(771,16926990832651539952484374),(773,3547447),(775,576493741612089370),(776,3039547),(778,1094495120471548102),(780,15705358563),(781,157233853972505),(782,2028466291749516060052333485178886),(783,14647165200672710262850),(784,3318091),(785,29058351121),(786,16712098015),(787,15052993570294320398402),(788,124804368777350),(790,15053002578592818323462),(791,3187019),(793,1035908187906162790),(794,13429788193594314203180),(795,202865264640014),(796,616566986126441793166385938626),(797,1288079527045947421),(798,8191327264452643520529),(799,3514703),(801,282280555275775397087943393298),(803,1089951383434608754),(805,1080944184179867760),(806,3383639),(807,1067475172176052429),(808,4722848424660730306640),(810,76171514199766513923891408),(813,481935743770664974),(814,1085498367651078320),(815,3039579),(817,3514715),(820,80273610948624),(821,1139544861982654658),(822,11142297321521979711505),(826,1094495120404332698),(827,2941056),(828,139104060350652),(829,503638508511097502809358322311511610294306),(831,626472622171621152804904214728),(832,2434166482744992868098160277864488),(834,13651153631026661179442),(835,2973999),(836,3948044635120968810538),(838,8523395679932775022793),(841,391843957598208014),(843,8191340771957957787802),(845,3022976),(846,71938244450550581296488618),(848,544999334170386520),(849,3416435),(850,3449203),(851,999917878961135639),(852,35063091961364546388115530),(855,11585118278274758623261),(858,576524531696156754),(859,133605831172311),(861,576510785921196057),(862,1558304301049856026),(864,4722929492202868924445),(865,1558304301049856059),(867,1094478076094898330),(868,43985162944529),(869,999917878962077719),(870,1103514963975757970),(871,1540279456911474713),(872,28723617905),(873,576519582350270546),(874,139100771778736),(875,9003105606939157643476),(876,5111783787106347415652768666812592),(883,1035943925054292115),(909,1058449279075868826),(923,508956790638223377),(935,71939720181062681064751242),(937,999920078253801619),(939,396364600662237198),(940,9187564045425740292290),(941,8781708649257623699594),(942,114852565094406983399596124),(946,76171292834334579537576138),(1023,1062978718233223343),(1024,196819561537603),(1025,196819561537571),(1026,1360113478899417105),(1027,3383583),(1028,138554572283928),(1029,157236270161942),(1030,846779546229465235),(1031,2941215),(1032,3449209),(1033,3088753),(1034,8523382168583801094294),(1035,13872496542763753201752),(1036,3506304),(1037,2842752),(1038,2351232),(1039,8590114830),(1040,3383424),(1041,3088512),(1042,576527280542384184),(1043,247613398103517356856353030178),(1044,576527280542253112),(1045,3481959),(1046,4722884455657577693222),(1047,563016481593032760),(1048,130857723322563),(1049,8966117539901095993546),(1050,76472601564659003238572083),(1051,3547423),(1052,70374851567630),(1053,11142297321521979711530),(1054,103366643630123),(1055,309519165923712734181814820878),(1056,1094478076094898346),(1057,2482463),(1058,16175161563),(1059,157236270161934),(1060,11142315338119512449038),(1061,8965991420966902775942),(1062,999917328803635350),(1063,20334198798),(1064,157233853964302),(1065,100954161410866409458188302),(1066,1914056233065955342),(1067,1771099121151069306894),(1068,216198623187353614),(1069,16175161566),(1070,963850593868234838),(1071,12550873242),(1072,3481935),(1073,19194404878),(1074,2951812344557387202574),(1075,27808651491857247890653210),(1076,3416379),(1077,2580767),(1078,9187514494833246404802),(1079,1134987379708313724),(1080,2312442310028077872559061452996626),(1081,3440768),(1082,139103053611202),(1083,8781690611216795689003),(1084,3481903),(1085,6369280803736230665563365718851643),(1086,199018786103370),(1087,2810167),(1088,1292563883072208918),(1089,3449175),(1090,2810143),(1091,396364600662245398),(1092,8043627195683594133650),(1093,1292563883072307222),(1094,8043627195683593928842),(1095,10588949044705714552854),(1096,70370489188366),(1097,819735405792378934),(1098,576486593645559822),(1099,4722830383871055749134),(1100,3547439),(1101,1544761063621574670),(1102,4464359791306752598030),(1103,3416445),(1104,117660428451898),(1105,3800425643781877055505),(1106,14315123807345938333762),(1107,1139547611231617208),(1108,1949911),(1109,136905506881720),(1110,139100771729562),(1111,103366643826827),(1112,122060220686486),(1113,1121528814205984976),(1114,132503769120943),(1115,14351864157160289263626),(1116,111832575132382713950920786),(1117,1094504467595583658),(1118,3416411),(1119,136905506963643),(1120,1139547611231649980),(1121,15503966383),(1122,188567989174286),(1123,1135004421198839854),(1124,2744607),(1125,157785287868430),(1126,9187528005075795230806),(1127,73148646126798443791212718),(1128,103366643761299),(1129,396364600662212622),(1130,157236269916174),(1131,1040432130981970062),(1132,8929260079443331440723),(1133,130857387450534),(1134,626468995172747330789821726875),(1135,9150670558927857172656),(1136,126456320278555),(1137,133605831188693),(1138,12550856874),(1139,114852675792886373922201660),(1140,3383659),(1141,94905289007684416478355482),(1142,1661887643309064234),(1143,8486484158686758821927),(1144,103366642786347),(1145,1400645325454360590),(1146,8633918497494601515146),(1147,3122240455364105195389349438561857214248787978),(1148,247607956756593337525648572422),(1149,264949393987743655112111964166),(1150,7626787720865035874071287012728888),(1151,18136064235225958058344462),(1152,9150422825756194070571),(1153,284744042720834825738631987214),(1154,14020088512500852293692),(1155,1071985919098314891),(1156,14020592919508079771708),(1157,1661854653933207566),(1159,139102985822269),(1160,139104396075228),(1161,8191345281055680061587),(1162,3481963),(1163,11585073225236054728730),(1164,13355929156954310008879),(1165,3416427),(1166,284758853980834193189330411567),(1167,119311374540934),(1168,1085497268072218825),(1169,139104597278907),(1170,14020088508102268911676),(1171,136903963369680),(1172,13577366650333239574576),(1173,8191340775257029165206),(1174,3449191),(1175,129207314784410),(1176,76472749431397802879500442),(1177,73450951463264434129682626),(1178,8191327264458147061907),(1179,999919527894032538),(1180,74962293218737005958660296),(1181,119311441690818),(1182,72846525446946367144100034),(1183,132505379938498),(1184,569519521608697314683119009986),(1185,16712007896),(1186,121510733349058),(1187,113643749955257344492765209),(1188,9187577558973267247304),(1189,1914056233065988110),(1190,16040878255),(1191,16616688732438838669006218255830958086),(1192,1558304301117038621),(1193,1094498966815842487),(1194,1094477526070509718),(1195,963832448436019247),(1196,247615514018863101733507317766),(1197,8966117539351138853014),(1198,76473487400253688167137481),(1199,133605831123122),(1200,139104597270716),(1201,100067235512335),(1202,157236001456153),(1203,1094498968359362743),(1204,2842911),(1205,1950150451093954574),(1206,309519165997517732023195992098),(1207,157234122432529),(1208,84629271881429188815798289),(1209,8006855317920656318642),(1210,1292566082363932698),(1211,3210003717241516040217),(1212,8634076146574324023500),(1213,252231819058135054),(1214,136905573990589),(1215,138554371817693),(1216,13356005721448725102666),(1217,1139547611231772903),(1218,136904768684209),(1219,3473536),(1220,563012083009781840),(1221,1099011913835569335),(1222,16443203754),(1223,157234122432534),(1224,8590319642),(1226,1099011914909311159),(1227,16309305554),(1228,8590147606),(1229,8590114833),(1230,1666466567536140370),(1231,873796744135131270),(1232,1085464278964977830),(1233,4243161012903637884942),(1235,8670969634171383144587),(1236,3408000),(1237,576493741612023834),(1238,563016481593065532),(1239,576529479565672508),(1240,70374851567638),(1241,481935743770664977),(1242,544983389170769934),(1243,576509136654090262),(1244,576517383058546710),(1245,576529479565672540),(1246,69521425950600936554037442),(1247,968374537145409671),(1248,1292601818639646749),(1249,114852675792886373519163437),(1250,13208386729564038815814),(1251,122060556402769),(1252,1612380482799722594),(1253,8486502191235264069766),(1254,11811659833),(1255,157236001693722),(1256,130307027828941),(1257,3514711),(1258,1085498367919513776),(1259,1080985970856861907),(1260,9335174029561080512725),(1261,576493191252230170),(1262,576491542320398358),(1263,999917878962176135),(1264,16980541660),(1265,69521425955105635693035714),(1266,9187577558973267239112),(1267,19193315345),(1268,69521425968616430548181126),(1269,1035929081647349934),(1270,1121530463808970968),(1271,576527279736946744),(1272,136905573990583),(1273,1094498968963571890),(1274,16443203738),(1275,13208413754460270772294),(1276,950360688727310483),(1277,157236001447953),(1278,16712106200),(1279,1139547611231781084),(1280,1139547611298758872),(1281,71939609680754869359984774),(1282,15772475614),(1283,71939646596776410226426050),(1284,1396163716999209010),(1285,102816082509963),(1286,1094477526137757862),(1287,15975443367817631907869),(1288,74962293209729256948105416),(1289,1414180314733232170),(1290,40686628061198),(1291,999920078253408331),(1292,16175055023),(1293,16107872465),(1294,1558314197728321565),(1295,70374582853649),(1296,16175128798),(1297,139104933011676),(1298,139104395952333),(1299,19193348113),(1300,70374851321870),(1301,1292583126337929242),(1302,3948013103322144882702),(1303,76171219038350535755956428),(1304,1139539912569716930),(1305,70374851321873),(1306,282281160218219458583758716934),(1307,1949913),(1308,8458366497383761163934009743867930),(1309,139100771729578),(1310,157236001693710),(1311,43985431379985),(1312,1040432681274695830),(1313,4722911482202137485337),(1314,62127373238289),(1315,10134487054),(1316,8590147601),(1317,1288079527045734425),(1319,1558314196654506013),(1320,139104060407995),(1321,10402922513),(1322,32644945066119525420056590),(1323,255045873673460613462607675402),(1324,12483518599),(1325,1139547609688113365),(1326,70374582853646),(1327,1139540461520175292),(1328,13651113095330943262802),(1329,103366642786331),(1330,16980476124),(1331,1643868842524737570),(1332,70730351792736861997449354),(1333,114852675792886373922201692),(1334,73148203422957272563351750),(1335,71939646596776410427867330),(1336,1085498367919333552),(1337,12619077197077225750535),(1338,837731656990597167),(1339,1139544311555875029),(1340,139104530219186),(1341,130307833028746),(1342,9298244511517399384240),(1343,111229772434062126330290284),(1344,111829918476942290041921591),(1345,1071983720075436198),(1346,139100771664026),(1347,13208386729564038815782),(1348,12550750362),(1349,4722830383871055749162),(1350,139104530219195),(1351,73148203431966121018425546),(1352,139104060145843),(1353,101167351947411),(1354,599230082514666463382942072978),(1356,8633923006042299809963),(1357,60149879271389650554228605364526710818),(1358,190767012429838),(1359,3394610777814538043406),(1360,414381199000289294),(1361,1666447872617250931),(1362,599233709365916789913845137612),(1363,136905372786904),(1364,16980050096),(1365,136905372664009),(1366,109420847483397314911485994),(1367,136904701575369),(1368,708183912710852071506625830926),(1369,139104932921527),(1370,139104932823227),(1371,12618090910408166268950),(1372,1090000867967975594),(1373,136903694885065),(1374,1049460773398061206),(1375,101167351095335),(1376,1139543210634838210),(1377,139104932790456),(1378,2028404386284037923464322595741730),(1380,4243161012903637884945),(1381,1139547609755230402),(1382,1139544861915709645),(1383,8781690634858845749391),(1384,252231819058159630),(1385,139104530170044),(1386,139104530301116),(1387,2028404380540865417948601748922374),(1388,4612167953617241980942),(1389,563008783400542225),(1390,13651113095330943262770),(1391,1139547611231772898),(1392,8781690634858845749382),(1393,139104597409979),(1394,1071985919098724522),(1395,62127104802833),(1396,211692274780913678),(1397,8966189605742276296870),(1398,70372435369998),(1399,1504258906229702670),(1400,13577380161131920097297),(1401,131957033582809),(1402,8590319638),(1403,70372435550233),(1404,8486321977422925709326),(1405,1540279456911474743),(1406,131953878499355),(1407,8966189605742343676070),(1408,12550873258),(1409,1139544862251368636),(1410,1071983720075149383),(1411,995413179554291858),(1412,76473561178222231981219978),(1413,15772401839),(1414,9003105614084372316335),(1415,8892402627796895547568),(1416,16616688670533977727561911352237826054),(1417,8818512056613516525702),(1419,1504261105521393734),(1420,16980041904),(1421,8670987648018593210506),(1422,1067472423128490178),(1423,8929278042715825545322),(1424,1135040155125456912),(1425,9335151512113303224497),(1426,16175194339),(1427,8486321992267675230262),(1428,247615514129579596624601300998),(1429,8191327264458147283090),(1430,8781708649256550097071),(1431,138553297944777),(1432,9187577558973468688568),(1433,1121530463741853880),(1434,1121528814205984944),(1435,111612913737874),(1436,9150670557826466250928),(1437,139104932954299),(1438,1053945129558458539),(1439,8892330563606056435906),(1440,1139544862318485692),(1441,1558304301117038618),(1442,4908912643605202259445476209877192),(1443,13355929156955920621615),(1444,2028448957263792727353669141536777),(1445,1116994968142667834),(1446,1116992769119412278),(1447,136904768684215),(1448,1135035757280059467),(1449,134702523932838),(1450,1121523862913605782),(1451,136903694672022),(1452,122057670385831),(1453,8781704123664945242278),(1454,91277773661069779199713294),(1455,58639839069350577686372486),(1456,134705946517679),(1457,12617965744),(1458,623996742093050396105141698736),(1459,1612345848116207654),(1460,1135033558256771143),(1461,16175161553),(1462,75264635363083714307678375),(1463,75264635363083714307678358),(1464,30225248662408704074989592),(1465,9298276032309361516649),(1466,132506789331121),(1467,9187577559522485928113),(1468,114852565094406981989916701),(1469,133603012305062),(1470,9298240007917839073450),(1471,9150675058121249792105),(1472,9298249001915302977622),(1473,1630361895557619754),(1474,15503941807),(1475,120960977551514),(1476,1053945129424273582),(1477,20106601885204116591857456177857445913),(1478,139104060399803),(1479,1139543212648267963),(1480,16175128791),(1481,623994324019996184866848981131),(1482,2535581007851665301266418213601297),(1483,122106119917489474559557661),(1484,133048558297169),(1485,9298249016208954138736),(1486,1117012562744901725),(1487,846777896760860839),(1488,842274297670394023),(1489,122057670385835),(1490,9150404784419448447030),(1491,981896331814985898),(1492,12618090910408166268953),(1493,1117010367546597430),(1494,1121515067021918378),(1495,113643749955257346237980728),(1496,8670843516337842946223),(1497,3166841946425577600608726120151796729356886022),(1498,1099011914909573335),(1499,8966117539351138852999),(1500,15089733908563463725062),(1501,85837127731351193309552651),(1502,1094498968963571829),(1503,15680295474736128458800),(1504,102816686727318),(1505,842274297670328455),(1506,103367622207080622914215958),(1507,1121515614361501830),(1508,846779546565165203),(1509,968375087236792467),(1510,1040432681274720431),(1511,601692661014597148005957599258),(1512,11437499272096421175318),(1513,16712106216),(1514,70373710807054),(1515,1094495120404078731),(1516,16980582641),(1517,14630215707),(1518,157244792987662),(1519,3039519),(1520,128649974472731),(1521,70730203498120360675893262),(1522,1139547611231748280),(1523,481935743770910742),(1524,1139543212648317098),(1525,9187564043226314096814),(1526,16175194158),(1527,14361747479),(1528,8633913996085943459883),(1529,71939720181063231424749703),(1530,102260688764955),(1531,117660226895895),(1532,14362787863),(1533,1035858154019414039),(1534,3948013091778749390865),(1535,3800277003555106373646),(1536,8486339975326613241903),(1537,128649974374415),(1538,36574249204354883732578321),(1539,1035929081647317043),(1540,9150620988537844391975),(1541,1288079525166833681),(1542,1094495120404390089),(1543,28455182449),(1544,183623408468015),(1545,1504258906229653551),(1546,1396163716999208998),(1547,1288061932712206361),(1548,2066283055127441121302),(1549,136901480038566),(1550,26391433494550),(1551,97309933486102),(1552,19193520150),(1553,100953940049925980071526414),(1554,747786514375139103323181146126),(1555,1990851),(1556,8191327264458147258515),(1557,563012083009323025),(1558,157233317101585),(1559,72845676635440919488413755),(1560,71939757110586773737963695),(1561,7626810005900735780738608136896568),(1562,1666447868389384290),(1563,10330856755609085313032),(1564,102816686727334),(1565,1914089222441812010),(1566,1121530463808970936),(1567,117653516017691),(1568,563012083009732650),(1569,59485407237982297039330872850672566306),(1570,16174702767),(1571,2213875024314650247182),(1572,16712098008),(1573,11437945196079495962662),(1576,117659959033870),(1578,963872583227981885),(1579,117659959033873),(1580,1949917),(1581,1292591923102179357),(1582,139102986404016),(1583,963836846482595895),(1585,13872496542763753201720)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576592,get4 s2576592 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576592 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5343dd882311f9 0x312a0d3c7c10286 0x69c2c084d18c16 0x9bc56a452d8eda) (w 0x14b43de4691895a 0x14b63b681d703a6 0x60c07d812b0361 0x1ba4035812c8257)) (q (w 0x91430988238b46 0x4ac47ec209187e 0x4ae3b6852d0306 0x3ec296c4670361) (w 0x1ef40c188fd0306 0x4ac2c587bf0d22 0x3ee3b681d70f82 0x255c3b68bf90c0d))) (q (q (w 0x1a443df858b034e 0x1db2095c7c10eda 0x11a0d3c58109a2 0x3ec3e081a7029a) (w 0x3062023c76d03ae 0x69e3b6870717f2 0x11ac3db8c2f09e5 0x2b4c43a83ef0652)) (q (w 0x69c0a687bb0982 0x1ef4023858b0f7e 0x96c11e823b0256 0x74c3e1879701f6) (w 0x317c3b681d70f82 0x3e43aa876d0f06 0x2272023c7c307d6 0x30fc38386e900d6)))) (q (q (q (w 0x11c3aa87c30eda 0x288a023c0f90f06 0x8dc45385e707ee 0x3ee02383eb0f2e) (w 0x2fe45e888230c11 0x19ea095cc3f0eda 0x60c0bb8211029a 0x173c48186a30b3e)) (q (w 0x1ac0e4812d0b9a 0x2fe411286e903ae 0x1cf43dc812b0e0e 0x2f643df853b0ac2) (w 0x1142095cc3f0eda 0x1f02096c4530846 0x1e0c02380fb0256 0x11e1f580f90eaa))) (q (q (w 0x202a07cc8430359 0x9c4cf40fb8172 0x56c520821b00a6 0x69e20a8c408257) (w 0x15ea11dc1f71665 0x141211ec1fb03f2 0x146c35043eb882a 0x229c5798be488a3)) (q (w 0x2acc29a8b3089a3 0x18260f28a788c0f 0x1e0a348ca670955 0x14d45814823987e) (w 0x7d40fc821a9087 0x211e03c884683f3 0x246247ec0390115 0x20dc423490385a6))))) (q (q (q (q (w 0x1b6636c84ee921b 0x8d423481cf13d5 0x1cc428e87349233 0x264e0368a3c92af) (w 0x17324d2c0791479 0x1ac42c4a239472 0x9e413e8384949b 0x33444589ce94cf)) (q (w 0x29e620e8ae4939f 0x156a54bc06b103d 0x2fe457a4ab383fa 0x70403c81ac958f) (w 0x2cc61bb8bf8962b 0x189a599c0c11841 0x1ac3784be59772 0x1fd425687ee9833))) (q (q (w 0x30fe54c8252985f 0x123602d848d14f5 0x29ee39780f70f99 0x87a427c84f0359) (w 0x20dc46a496b92d6 0x312e07a89989883 0x207c2c080b912d5 0x183e0e9860e92d7)) (q (w 0x25aa626c07912d5 0x60c4d54c4f80d6 0x10ac21385489357 0x314e18a830e8857) (w 0x318614382810895 0x27aa632c1e7187d 0x2c0884c6783c2 0x14cc2ad4c698012)))) (q (q (q (w 0x240648087ee8a67 0x31ae13c827b1429 0x6ba479c8f30421 0x19041924abf957e) (w 0x50c57043258c3e 0x2b3e2c18ace8c83 0xf123adc5830eb5 0x2d9a636c3c7042e)) (q (w 0x79c12a4c6f829a 0x44009863298e3 0x31ce14e872a8c67 0x141263ac29d0f11) (w 0x209a63bc1d7066a 0x31e63e3873f0f32 0x1d143ec87a7104d 0x31f6054825498f7))) (q (q (w 0x156263fc1d30421 0x31fc1294c818a56 0x2c160a18b0498ff 0x18462828611048d) (w 0x2a1a509c1831425 0x3d40994c83829a 0x31066208664990b 0x1fba643c07911a9)) (q (w 0x32263f887eb17b2 0x1bba39bc2d30e6d 0x2f72605c78b1816 0x9bc5814c8b80f2) (w 0xe562838394991b 0x141e0fa81fd0a21 0x1ccc647c0f511d5 0x1faa648c7910ffa)))))) (q (q (q (q (q (w 0x23fa649c78d0306 0x29d43c648ff8306 0x1b8c07a86dc94eb 0x325e57e81c9192b) (w 0x326605c814310b1 0x1f2a308c4150c21 0x74c51d4c0b9816 0x327654b86e89937)) (q (w 0x6bc23281390b25 0x3132232c1c909ba 0x16d455845938382 0x8cc5614ab1906e) (w 0x32865998716993f 0x4d2651c0c1131d 0x50c5bd4ca580d6 0x50c05c8c1c96f7))) (q (q (w 0x4c2653c21b043a 0x3292654c665106e 0x1ac36d4ca58182 0x1ba2655c13312ca) (w 0x32843e24cad985a 0x321e64387349943 0x6ba657c06f0dd5 0x1f343758caf0392)) (q (w 0x1f0c5c0856c995f 0x25a45a14cb18f8a 0x1ac4d14cb38266 0xe6401889ca996b) (w 0x7ec2894cb7843e 0x11241cc4cb98696 0x32ee08387d28893 0x111c30c4cbd8f26)))) (q (q (q (w 0x7b410e895512a6 0x33c0688628888f 0x324664887ee92ab 0x1fca5aac23516a9) (w 0x1caa65fc7f7105e 0x1fc24abc957102e 0x592660c7930306 0xc61cb85d50062)) (q (w 0x2e220b2c23518cd 0x319e5028b8983c2 0x182265fccbf0fe9 0x9ac42084cb0922) (w 0x330e11186d48997 0x247a662c1070485 0x32b2017c02f071a 0x3dc3c2438d9046))) (q (q (w 0x1ac2e9491f8e3e 0x331e2348b4e8ba7 0xbda664c49d1571 0x2bc2665c1d103fa) (w 0x321234dc1c90d36 0x1a5426e4ccd80d6 0x1bc424f8568999f 0x2b72668c6f70dde)) (q (w 0x2b763f987eb1736 0x239a58fc49f163d 0x1fa43f287e10a3a 0x202c3934cd38fc6) (w 0x127c4dd4cd5931e 0x3366510871099af 0x156266dc9250f99 0x14743504cdd9996))))) (q (q (q (q (w 0x1c9c481872c99bf 0x338e03786f299c3 0xf025dbc3ff176d 0x80c59843c1898a) (w 0x28e051880c9663 0x15a2095c4c90255 0xda44eb45698b16 0x14961488524901b)) (q (w 0x1a424ebc13d1589 0x4f44a746918852 0x13e614684f8929f 0x149255dc2c51575) (w 0x8c45d045258516 0x5c62c48170958b 0x1f8a46ec4b111b9 0x29a256ec7f515ba))) (q (q (w 0xb9c1ab836b0526 0x1efc5cd894686af 0x2d8a4a3c7110fea 0x1862534c26f03a2) (w 0x216c5c44ba1890a 0x2a462708a9099cb 0xf8c2a4841f0ad5 0x26a44d68811113e)) (q (w 0x107e28e826110e6 0x1374291822b1729 0x2e562a4854f09ae 0x2e430080710269) (w 0xce40e9821d03ba 0x20dc10186b50a02 0x88c43986a50b02 0x1ac52e871680e3)))) (q (q (q (w 0x1bc2673cb210a3a 0x2972674c711194a 0x1b7437c8ceb80d6 0x1d7408e856a99db) (w 0x33ac387411d893e 0x474650475d8dde 0x33a46558ced0eba 0x160435f883719ce)) (q (w 0x33ac3864ca19042 0x1a845028cef8dda 0x1604673883719d2 0x33ac3894ca19942) (w 0x32866508cf18de6 0x2ec1158ad7010d 0x20bc2d780dd017a 0x1ac0e48821193a))) (q (q (w 0x1c943e086e90f7e 0x1f1439e87b90f2a 0x1f0a2d7cca10e0e 0x328637a871519d6) (w 0x9645a545af8b5e 0x5d407780f503a6 0xdec0d68cab0a06 0x207c43c88370d4a)) (q (w 0x7244c3858110e6 0x1c4436d851d00d6 0xe9437c87130e2e 0xc845f28cac99d7) (w 0x32745588837017a 0xea403581c90b02 0x1c9437487bf074e 0x1c1c39e87b90f2a))))))) (q (q (q (q (q (q (w 0x16be65085af19d6 0x140413e813d00e1 0x1c643986a50d6a 0x1d7420a8a2119dd) (w 0x32ac07a807110b6 0x339c41b882919da 0x1c667885af0b02 0xf9412a825b1359)) (q (w 0x3bc07a86271696 0x140c655810903a6 0x21cc1bd85a30d4a 0xe841ce881f1032) (w 0x147437d870b0e06 0x1c5c1d286db00d6 0x1c41d286f90e26 0x70c07988f880e3))) (q (q (w 0x168c56b8087195a 0x2f405d80dd0b66 0x20bc40f88190456 0x1ac3ca87b90e7a) (w 0x77428141098dd2 0x16643248601067a 0x235407980f51772 0x168c35283a7195a)) (q (w 0x21cc08480bd0176 0x1ba4035881f1032 0x1e545c087250f82 0x1c438387c50e7a) (w 0xe3a038cca10406 0xcb4371898b03da 0x168c09a838100d6 0x872084c81913a6)))) (q (q (q (w 0x7b419ec25504e2 0xe3e05c8bf706f7 0x1ac37a83a50db5 0x3d41c781350212) (w 0x33b42d18cab01de 0x32a084c0711032 0x161426280cb8462 0xe761d28716871f)) (q (w 0xe342c2838f088d 0x206440f85a30172 0x424374806b034a 0x6945c4407180e2) (w 0x2fdc54b86e28213 0x32ac676838f81ea 0x42440c85a3071a 0x69442d8a688213))) (q (q (w 0x32aa038c0710212 0x206467685a3071e 0xe3e4b481de8213 0x5921d0c3db138d) (w 0x111e0848071034a 0x42422381a518cd 0x2e45e0838c8213 0x1ac40c881f0b46)) (q (w 0x1c411a81090dd2 0x426142850e80e3 0x60c64981c90ddd 0x303c43c8848871b) (w 0x1e3c3fd87f30fda 0x16be5a58782888f 0x16ce4f7882f16e5 0x1cd4324c06b11a9))))) (q (q (q (q (w 0x1cc23aec6f70fa6 0x23e637987cf0c92 0x2adc4c5c29d0f91 0x168c5ee4a978706) (w 0xc7c5774be59032 0x20fe18f883e95df 0x1c3a533ca670f29 0x205a633c7bd074a)) (q (w 0x2312409c5691026 0x147440948c581ee 0x132423a4813893e 0x120264ec15b08eb) (w 0x23a409783830616 0x1a7c34a88370c9a 0x228c37b48e98ad2 0x136a474c8e9093e))) (q (q (w 0x127c036831f0b96 0x2e447487e90dda 0x127c20a85908b97 0x1f143e087bb102e) (w 0x17fa2c8c5cb1702 0x228c3784007800e 0x2e42c887e30f7e 0x1bbc45187e08b23)) (q (w 0x164605c85910f7a 0x105424f88ed0ad1 0x1c3438987170b97 0x1f042e587ba8bff) (w 0x172e2ff83a50f8a 0x17fe3df83a50e21 0x6cc07785910431 0x784129825502ea)))) (q (q (q (w 0x5d447245918382 0x319c2ff81c10b96 0x2dfa2c8c2750b22 0x1c322d9c9ef0b66) (w 0x1c5a2e5c7bb074a 0x2e041d287130a3a 0x16cc2e584590a96 0x9dc11188e9928e)) (q (w 0x7c41086b10b22 0x1b4097459180e2 0x3bc23f868b106e 0x784129825502ea) (w 0x1f0c38a80c1093e 0x1fbc3f386f5082a 0x16443fc87fd0fea 0x1e241d288128b23))) (q (q (w 0x1e0c3c9878f0f1a 0x1c5a409c78b0e02 0x1a8424f8b811946 0x98466948ed8ad2) (w 0x2c7c3f849478fd2 0x251c2b486a111da 0xe743e248ed92ae 0x319c2e58569093e)) (q (w 0x2bf44b2439d91da 0xe74476c7bf0e22 0x1a5435886bf0b46 0xe7640988211032) (w 0x88c41086b111d1 0xe761ce81c104ee 0x204e39980c11895 0xe743e187150f22)))))) (q (q (q (q (q (w 0xa741c1439d8b22 0x147440b86b10c9a 0x1e343c48bf7074a 0x1c043c187930f1e) (w 0x1a5457845918f22 0x116435088211642 0x238452486ec8c9b 0x228a326c64d102f)) (q (w 0x1bc43888afd0182 0x193632687e30f7e 0x1be43898b790e2d 0x1c941308cb091d3) (w 0xf6c47483a50f8a 0x1afc26e83150822 0xe6c22c88210d2a 0x164432685cb0bfe))) (q (q (w 0x17fe585801e89bb 0x204c38a464d80e2 0x19341ce48138f86 0x108c64e801e873b) (w 0xe76038839d140a 0x193638b8ca30f25 0x16b43068ca30459 0x5bc5c08b210396)) (q (w 0x16cc350842b12ae 0x20642d188210d62 0x21cc49684591006 0x1fa420f87e48397) (w 0x255c0e587410f3e 0x1be20e5c8210d62 0xe94116c6db067e 0xe9c1d4896c883f)))) (q (q (q (w 0x1ba4383856b039a 0x200c4008b810f8a 0x72c2e58459083e 0x208443986bf125a) (w 0x2bf423c41cb8b22 0x13740e587bf0e22 0x96c13485911026 0x132446d812a8397)) (q (w 0x72c00f81cd82b6 0x80c1ce827104e6 0x2d9446f41cb80e2 0x107e50c801e873b) (w 0xe94215c2610df1 0x107a23ccc551696 0x72e0e584dd80e2 0x1c5c5b4806d0ead))) (q (q (w 0xe942c8c7c50dee 0x204e26384948b97 0x28322d9c5b3197d 0x7c4a68953158a) (w 0xe8449248e98b0a 0xe6c23c83a19312 0x1c34651872a88f3 0x1cca4abc7bb0f12)) (q (w 0x1f0c38a87911946 0xc8e19183be92cb 0x4d24b6c0811311 0x2fdc4c48b950102) (w 0x2836380878b0dc6 0x1b74396896d1729 0x1a540608ca3103e 0x20642d188210d62))))) (q (q (q (q (w 0x2e54040813292db 0x1ef437488231312 0x2084358869512da 0x15a24b6c8190b46) (w 0x127c4c481330102 0x1b6c37c870f01ea 0x1ac434a8a0d12da 0x200440c85a31042)) (q (w 0x21cc49684591006 0x1f1432687348103 0x20423c8c668c9b 0x23b4326896508b2) (w 0x206435f85a312ae 0x23a400f8b0b1042 0x7c46181cb00e2 0x130c4f5407180e2))) (q (q (w 0x18642c281ed12a6 0x1374038408190b6 0x72e601896a80e3 0x1bb223ccc4f0de9) (w 0x313c66844dd989e 0x208434a847909ba 0x19364e4821a88f3 0x70413a8479003d)) (q (w 0x2c8447386ee9003 0x872401c1c90dee 0x1bc40e9806b148e 0x1afc23c880315ba) (w 0x200e4d486a31042 0x200c3fa81c90de9 0x11e623c827704b6 0x1cac035811d0265)))) (q (q (q (w 0x116429f87e10dda 0x2c7c2a5453f96fe 0x1ac434a853f09ae 0x20642d188210d7e) (w 0x2dcc57886f68a7f 0x208434a853f1007 0x1ad4353881e8a7f 0x1f8c378841500d6)) (q (w 0x1a9e3f98b9b0fd6 0x7243768b21175d 0x1ac41cd86a70a7e 0x14fe11188210b66) (w 0x1bd42d9c1c91855 0x1ff43fa86a78fde 0x200403884790a7e 0x3742a7453f803e))) (q (q (w 0x2ac440881350116 0x1a7c34c88370b6a 0x1bcc5bf831f15e2 0x2f0c00a454f8e26) (w 0x7ac40683591726 0x22c465b80ef0492 0x2e4099821f043a 0x108440c881f0b46)) (q (w 0x14fc2c9827700f2 0x14fe00f823100e2 0x164e3f181c90dd9 0x28b2065c0cb0a7d) (w 0x14a4128453f81ee 0x86c05c81b304d2 0x9da128c1e1043a 0x32c128852984d2)))))))) (q (q (q (q (q (q (q (w 0x11e400f40cb8462 0x251c39542519002 0x263c39644798f12 0x15a424f86998f16) (w 0x1a542c0883708f2 0x200c23cc8210d7e 0x2b7441086950172 0x2a1a400c9a90d46)) (q (w 0x1fec3f887e916e6 0x20045ac85d49007 0x175606581c103a6 0x200a400c99b0de1) (w 0x2e40a1880108f2 0x9442ea821d0436 0x32c0e08873125a 0x1fbc61586f484a3))) (q (q (w 0x70412887fd0fea 0x1a64184898884a3 0x2e40a18437103e 0x11640fa821d0436) (w 0x21cc4968581106e 0xd7c0a18c428613 0x10540e986b50436 0x26b42b584a3094a)) (q (w 0x1e9c5cd87eb15ba 0x334c18487f30e8a 0x21cc35f86a3125a 0xc2612d88211352) (w 0x21cc49681f50c99 0x1fc43f48b73082a 0x209a23cc7fb0fee 0x50c21a845d08b6)))) (q (q (q (w 0x1484176817d03f2 0x24542b5856f08fe 0x127c20a86bf1056 0x1e443f78821181e) (w 0x1ebc3ee87f50fce 0x11e418487f90e92 0x944065827704b6 0xe2c1d042518462)) (q (w 0x2ed40f2821d0a2a 0x9dc12d856b0a36 0x1c424f85690382 0x3ec3e942ed88b2) (w 0x18640f286b7043a 0xc262c088370f26 0x1adc10e80fb0f95 0xbb43c5861903ca))) (q (q (w 0x20dc34a86bf0612 0x186403885811042 0x1f22176c2510196 0x79435b821d01f6) (w 0xbb43c48581106e 0x944065861900e2 0x87407d87cc85db 0x1e3430c81e50d6e)) (q (w 0x1c41768581106e 0x27ca07dc2510196 0xc8419142ed83a6 0x3ee11880fa8613) (w 0x2e72191c06d0ded 0x984201856b177a 0x1c441086bf0e66 0x1fd43f7849f0f22))))) (q (q (q (q (w 0x186412880fb0ffa 0x289c37840fb8196 0x160441b825195fa 0x25ac64b81328743) (w 0x7c2c0883700f2 0x3ec0658b0b08b7 0x724035854e88bb 0x1bb223cc51d1642)) (q (w 0x152c22c88e1185a 0x1ac42c0883708f2 0x88c07d85ff1042 0x32c1d0845d0196) (w 0x20dc4b786f688bb 0x11e63c987350b02 0x1b8a22ec0cb08ba 0x128e3c484590d36))) (q (q (w 0x2e41a580ef0bf9 0x1e440f8bdd0266 0x128e2518581106e 0xd2c06c893b13c5) (w 0x7c25180708a2b 0x32c07d845d1616 0x1bd207dc0cb0742 0x1e44399881d12de)) (q (w 0x2f02065c0fb0196 0x3ee00f8af50172 0x1bbc590811d0db9 0x20f40d6411d8de6) (w 0x4cc077811d0392 0x208444c88370d7e 0xe8613880790b02 0x2ec05e80f308c9)))) (q (q (q (w 0x292418f88990d2a 0x1bdc2c08821103e 0x1ecc39a871700f2 0x80c07d801f0742) (w 0x3ee0658a05085a 0xcb428181d30679 0x289c0778a7b0bfa 0x2bd441b86a30172)) (q (w 0x1d7c37885811352 0x1c407d87f31736 0x32c5028423193a 0x1c3a19ec45b01f7) (w 0x30ac417808b01be 0x325c08e8447063e 0x20dc2da86bf0266 0x37e03c85811042))) (q (q (w 0x2bd208ec1c9107d 0x88c502847901be 0x3ec065801f067a 0x1bc206fc0cb1186) (w 0x230c00f8afd0ba6 0x37e06580fb01be 0x28142c284c91711 0x1f2c1f08a3881f7)) (q (w 0x3d45f188eb03a6 0x2f742e6886904c2 0x1cb424f8ce0867b 0x2f742e6891b067a) (w 0xe8613085c8867b 0x111e06580fb08b5 0x184c37885a31859 0x1cbc3f58afd11d6)))))) (q (q (q (q (q (w 0x1ac427445b8f1a 0x3d437b81c908bb 0x1fdc3c987351982 0x2814615878a88cb) (w 0x11e600f86e314ea 0x85428784450731 0xcf41a58cb903f6 0x11e4502858500f2)) (q (w 0x37c07d801f088e 0x281422d80710196 0x119406580fb003e 0x32c07d8a05003e) (w 0x1f4a06fc0cb1186 0x1fc439a86f70e6e 0x856346829481f7 0x1d8c3fa8a050d4d))) (q (q (w 0x37e06f80cb0ffa 0x37a08ec06b0239 0x32da065c0cb1186 0x207c05c821d1546) (w 0x14744d486a300f2 0x2f40e288fa81bf 0x1f6c38987ed0de6 0x50c0d880df0f56)) (q (w 0x4cc05c8093043e 0x168c03c896b103e 0x7c2c088991032 0x8c4065807110b6) (w 0x7760ee850481bf 0x16642fe8601065a 0x24c05e80ef01e6 0x1ac40f81330172)))) (q (q (q (w 0x1c5c37b875d082a 0x1fc43f487350ff6 0x1a8c06f874b0f66 0x7c40c89a90b46) (w 0x1c442d82390406 0x10540e540938196 0x26a4351851d0a02 0x1cc41d0878e81bf)) (q (w 0x9dc0e084dd01be 0x16944f581d303ea 0xc206fc01f0b02 0x20bc1cd8c210172) (w 0xc600f88190b46 0x1cc43c78c8f0fd9 0x37c11180310397 0xc600f85810b4a))) (q (q (w 0x1e4c39a8ccd0ded 0x7c40c85a30062 0x24c065807110b6 0xcb420a81dc8063) (w 0x216c30085fd0fde 0x3d407987d10b32 0x2e405d80bd01de 0x1a8c40f813311aa)) (q (w 0x20644d4806b0b46 0x80c39987150dea 0x1ebc3a480cb00e2 0xc43f387630ff2) (w 0x1e4c64287348063 0x32c51080308127 0x1c7c32486e28063 0x168c64580df8f0a))))) (q (q (q (q (w 0x216c30c86b71032 0x32c040801f00e2 0xc0ab40318062 0x4f42d6841b0bca) (w 0x10942148b4680e3 0x6c40d0816900e2 0x60c4248a13048a 0x32c510803080e3)) (q (w 0x3132018c0cb1432 0x2d8c00f81c104ea 0x2f92040c03104de 0x2d4c58140cb80f2) (w 0x23145e24157836e 0x2c640ab858482d3 0x1bd20abc23104de 0x2c2c0ab41dd80da))) (q (q (w 0x2c0a0abc0810062 0x263c395433d83ee 0x55c50c80808837 0x55e05e8bb88103) (w 0x35400980a116bd 0x10a60d98252884b 0x30e2223c1e10436 0xcd41f5445b82b6)) (q (w 0xe0c14e87e487d7 0x1b9c4e54465956e 0x128e05589f888f3 0x23da26ec4151705) (w 0x12c4335450385d2 0x2cbc238454f851e 0xd3c28c4569969e 0xe6c4e341ef83de)))) (q (q (q (w 0x17261968a608adf 0x174e14282810721 0x175614982fd151d 0x27a22f2cabb0655) (w 0x4341eb45fd819e 0xd3448945ff85be 0x19260e488548c03 0x3aa326c3ad1461)) (q (w 0x23ac3b3466b9692 0x21b2346c7750e3a 0xd1e1d98347068a 0x1a66293897d1181) (w 0x35a34dc2bf0721 0x161c3fb46a7895a 0x2d0c3e946b58b16 0x336c3e546e78fe2))) (q (q (w 0x200639b86f68ec7 0x200e2c385890fe9 0x25a4406c1070789 0x24a241ec80b104f) (w 0x266a31bc31f0c6e 0x984433483f817e 0x2316169885581fa 0x1f34393849f0d81)) (q (w 0x8fc49246c19006 0x198c35f84811686 0x303c40c8821122a 0x214211fc49f0b12) (w 0x183c5e7485180da 0xc0c47183f891cf 0x239a471c933083a 0xff442d48e981fa))))))) (q (q (q (q (q (q (w 0x211c0e98a22924b 0x2f72499c07917c6 0x2f6c03c88eb10d6 0x1ccc2c389a891d7) (w 0x2d0c0c188bd10aa 0x239a42ac10705a6 0x1cb43f782610b0e 0x199242ac10710aa)) (q (w 0x278c19683c5121a 0x21541a3893f0caa 0x7c1ed8b2f020e 0x1c9a42ac3fd1432) (w 0x7c42a87cb11d6 0x7a42ac3fd1432 0x199441b8a190eba 0x1fc43e98cbb1686))) (q (q (w 0x216c1fe83db10aa 0x14ac4f6485587fa 0x243619686d291cf 0x206e196881b1019) (w 0x211a44ac14d1129 0x2842413c32d104e 0x8fa423c2ff0606 0x8fe397872d05a6)) (q (w 0xf6c11f826111d1 0x240a11fc8551006 0xf6c36048e9922a 0x8fe42a823f0f96) (w 0x2cbc471881b13c5 0x8fc42a880307b6 0x305c384423f87fa 0xff4040876f0e4e)))) (q (q (q (w 0x21544018581106e 0x324c462423f847e 0x1b0611c87eb0e5e 0x41c43683731291) (w 0x7a1b9c3db165e 0xff41ed88c31266 0x23a4330481b820e 0x1b043968b43093e)) (q (w 0x238c083881b04c2 0x230c00f885507b6 0x2cbc4f2481b87fa 0x23a605f871c918b) (w 0xcb441e86f90ad2 0x2cbc1b989e304c2 0x8fc40d83fd07b6 0x238c360437390aa))) (q (q (w 0xff41ed88c3003e 0x15a642a83730b12 0x21b4128832d071d 0x8e41ed8b2f0e5e) (w 0xdcc2c4856910aa 0x23ac3e54373847e 0x230c39388e3003e 0x188a1c7c3fd06e6)) (q (w 0x15b437586c517b6 0x146c1ed872704c2 0x1f342c4838f118a 0x8fe11f885506e6) (w 0x1b9c33288370eb9 0x7c1ed88e31976 0x1bda1b9c23f1186 0x77c3328837144e))))) (q (q (q (q (w 0x1cd465d89e3065a 0xe3e3e983db165e 0xe3a2b4c6b50ff9 0x102c1fe8373047e) (w 0xdce1698980847f 0x1fc430c890d132d 0x188e4408130871f 0x1ad625684bf14e1)) (q (w 0x91a103c0d1040d 0x20dc2d28c0b0306 0x8e408383c50cca 0x1b1643582468d83) (w 0x1f2c0c18bdb17ba 0x74c19680790d82 0x288430c85110a1e 0x1b061ed8a19003e))) (q (q (w 0x1b9e3f7858b0fd5 0x1d763e8858b0f99 0x323240dc2150c31 0x2a82360c23f0d82) (w 0x2fc5744855820e 0x8fc29786c0918b 0x206e40d89968d83 0x23ae40681071539)) (q (w 0x2a0c1cb802d1405 0x2436262841d054a 0x24ce3f3858b0fc5 0x10cc0a684d30eed) (w 0x24b443083110872 0x104c09b85cf0ba2 0xe444cb80b9052e 0xcb442a44d38726)))) (q (q (q (w 0x1d74083893309a6 0x21d448680790196 0x216c585801f07b6 0x23da065c23f0d82) (w 0x1672269c5430a82 0x4fc5d9867104ba 0x10dc219814f028e 0x1cbc38886f109a6)) (q (w 0x150e3fa87d90e8a 0x21562c5831f0de9 0x24b443083110a86 0xb3c16a85c70b82) (w 0x31ac2e685cf0ba2 0x41c03c8137153e 0xe4c1c880b9052e 0x1d74499882709ee))) (q (q (w 0x32c0408a0510b6 0x1b0423b8b0b003e 0x2fc31140cb87b6 0x32e1fe80ca826f) (w 0x32c2a1c52713f9 0xec443a40cb847e 0x32e11f80cb0d83 0x8fe2938bd91919)) (q (w 0x174a413c0bf188d 0x32c4a3c3fd0816 0x23a647486f88197 0x1cd43f88c5b190d) (w 0x2596369872c92a7 0xff4423893b1281 0x25ae1b589bc9283 0x293c4b2496d87fa)))))) (q (q (q (q (q (w 0x293a4b2c9a9117a 0x25942c387331882 0x265c196895300f2 0xf6c50c8b250086) (w 0x26061fe8585165e 0x26a61c88445132d 0x200c4d4832d12c9 0x10c1ed840b12a6)) (q (w 0x26b659783fd1186 0xff41b583ad1351 0x15a6401856886d7 0x26a61fe89ad0b09) (w 0x265c1968965071d 0x26042b489a90c32 0xc6c4c4438f87b6 0x1d8c1318c7908c6))) (q (q (w 0x1a5435f8523038e 0x127c4108cd705d2 0xdac3e6804307f2 0x2cbc1ed84c11186) (w 0x1f442c387cb0e4e 0x1c220e3c3fd0fa6 0x2864021807915da 0x1f442c380310ede)) (q (w 0x2cbc1fe838f0fa6 0x262418f86ea86d7 0x1f241b587cd08b2 0x1f4c3e887cb038e) (w 0x71e1fe8585071e 0x160441b861b0e01 0xc438f876701ee 0x23a21b5c3fd0ad2)))) (q (q (q (w 0x20dc03c881f11aa 0x186a1c7c5690b02 0x1ccc3bd852381ee 0xe3c02147638e2a) (w 0xbec18187ff165e 0xff42b4803107f2 0x25044b680cb06d6 0xdae0e388e3165e)) (q (w 0x17c418f81c9199d 0x5343e68caf0dd6 0x1dbc3ff84590086 0x1e143e887c90f9a) (w 0xc418182fb06d6 0x25044b6856907f2 0x2cbc06581c711c6 0x32a41e2403187fa))) (q (q (w 0x1c7c4e080de838f 0x1cb217dc7850f26 0xdae1e182d3149e 0xbea1c7c8e90269) (w 0xcb450c8043117e 0x24fc32a886d0c32 0xff459780cb068e 0xb4c31b42fb8062)) (q (w 0xd1e396872f0dba 0xfe63f58a7b15b1 0xdaa31bc0790cb5 0xa5c45e8391065a) (w 0x3dc09986c90b9a 0xfe431b86ef063e 0x7241a3436b80f2 0x1e41b5872f0dba))))) (q (q (q (q (w 0x46c044434792a6 0x1a7c41b85b50266 0xc7c0e484db0b4e 0x1f34375849f0b12) (w 0xd1c3e987270f96 0xff4461804300f2 0x1b41fc411b8766 0x162439786f1068f)) (q (w 0x20043fb436b92ca 0xdae1b587350fe2 0x1f3424f85891375 0xcb41b587d30f96) (w 0x46c4a4886d0a36 0xecc59783db05f6 0x1e444a411b8062 0xff442d811a85f7))) (q (q (w 0x1bb40a686e086d7 0xdac29589488b4f 0xc41d9811b11c6 0x30a45954031965e) (w 0xdae26188a88237 0x30822dac3fd1185 0x1ddc3888655817e 0x20060c780148fff)) (q (w 0x82a471c3fd1615 0xbec3bb48e997f6 0x88c56842fb8fc6 0x1e342c586d29283) (w 0x7a369c3fd1432 0x1b4c3c840df81be 0x199441b80df047e 0x1e2c19682d30786)))) (q (q (q (w 0xff43c283db1036 0x37e36083f507ee 0x162c22c890b15e1 0x1e4442d878d14ea) (w 0x7c06586e300de 0x1e240a685431616 0x37c585801f121a 0xc41fe88750d82)) (q (w 0x243206fc0cb0ece 0x2204610423f8592 0x46e08d85188593 0xfdc461823f0529) (w 0xc420e8a7707fa 0x1f8c33686f0847f 0x6342f5862a8cdb 0x67c0a582d50546))) (q (q (w 0x6bc1878311035a 0x1bb418f806f09b6 0xc7c03785fa89b7 0x1b4e1358b028bd7) (w 0x95240dc8750061 0x34c285888198d2 0xe5c1a7826b0da6 0xa441528a21042a)) (q (w 0x2a3210ac28f1276 0x222451d490b8c32 0x854485488984d6 0x85601880df1036) (w 0x121451d850915c5 0x23a44bd44858922 0x19b40a684da8923 0x88c36a81c1035e))))))))) (q (q (q (q (q (q (q (q (w 0x168443c88610922 0x4cc2e785d10b3e 0x1ddc57386e08923 0x1f4444e870889b7) (w 0x2a843ae44918922 0xe5c14b84db0922 0x3bc63481d301a6 0xcb41a784891112)) (q (w 0x11dc13583770236 0x1e42c2848510b6 0x1b041588b0b003e 0x8fc06583db10ea) (w 0xff401880df042a 0xc0c1d785428237 0x46c29380df15c6 0x81c17c40df8062))) (q (q (w 0x21d436086c71082 0x46e0f7899503fa 0x7be36380571081 0x286438f8637003d) (w 0xf6c040858b0f1a 0x1e32103c3fd0f22 0x1e4442d80810b16 0x1e14103878b07fa)) (q (w 0xe52065c0df0196 0x1b0430c844512aa 0x7b451d8b090236 0xc413581ef0b0a) (w 0x46e1fe80df0196 0x161442d8a050995 0x7b60f68a3b0322 0xc4065811b07fa)))) (q (q (q (w 0x1b044f840cb81be 0xc406f80cb0a4e 0x25ac5a24031928e 0x52065c03113c6) (w 0x37e11089bf019e 0xa5208dc35b0bcd 0x29943d684b314b6 0x221a0f7c7ad10ea)) (q (w 0x46c0f742078182 0x46e3d6853d10ea 0x13cc21182750205 0xa5c3f284690896) (w 0x1b43d687571146 0x40e38980c10de6 0xe6c14e8aa70fc9 0x2aac156845283df))) (q (q (w 0x8c3f2814308d2 0x4fc00b803502a6 0x133450e8b290fda 0x1fec3a387db0a76) (w 0xe14496837700da 0x28ba10ac8830182 0xfb416d846f08ee 0xfec1e88005128a)) (q (w 0x18bc10a87cf0682 0x229433e86450bba 0xcb418c85d70512 0xc4c1c28311059a) (w 0xe6c1d1839f03de 0x1b43d587db0f5a 0x46c38980c10de6 0x17843e7411b9106))))) (q (q (q (q (w 0x218408d810301ee 0x17342e785d1117a 0x1b438980c1026a 0x251406541038de6) (w 0x249c5558aa70237 0x1eb43e083fd0766 0x14da081c7310206 0x8561db81ef846e)) (q (w 0x40e08187ad127e 0x3d430985a3144d 0x886398878f0396 0x2fc13b82230591) (w 0x5943bc8269029a 0x53460f87610fca 0x1de405f87610fca 0x130c260871302ca))) (q (q (w 0x884379423f8206 0x130c3b084bf047e 0x40e5ec87fb0206 0x2f4a084c2870211) (w 0x12bc30c822188d2 0xc140278496847f 0x1fc019862905c2 0x7940f4816300fa)) (q (w 0x186415581cf007a 0x2c9411f84f11166 0x144c287893f0bce 0x7a608483b90766) (w 0xc4c14e8b330e19 0x6b40ba8497059a 0x194c44c883710c2 0x8fe03c83810cae)))) (q (q (q (w 0x8fc3b68bff1199 0x2464021807917f2 0xecc1cd84cd039e 0x12bc27881c10772) (w 0x24fc59286190eb2 0x42428682210bce 0x1b5a0f4c1e9065a 0x8861d981e90bc2)) (q (w 0x156427281f504ed 0x15c41bf423f83e6 0x20dc14e8956855b 0xb8614e87e08593) (w 0x2fdc10f814311fe 0xb2432b83810172 0x8fc11042ad855a 0x1d9a0f4c1e90a22))) (q (q (w 0x53447942219802 0x53444d8382847f 0x14ac0f442c98186 0x426295810883d3) (w 0xbe6292846f1309 0x12bc27882751155 0x2dac08482f9052a 0x14ac36b42f9897e)) (q (w 0xd0447386188683 0x24fc59f892707f6 0x4260f482f90212 0x304a0f4c0c10a7d) (w 0x42217ccc211192 0x1612084c103042a 0xe1210ac55709c6 0x196c38f435b910a)))))) (q (q (q (q (q (w 0x40a1cac7850f16 0x40e084840b1892 0x1054219880f1665 0x1e943828633053a) (w 0x115c00685d30f2e 0x102c4a18aab128a 0x40c1fd84c1097e 0x25e2084c4c3003e)) (q (w 0x104414984e30a62 0xfec08a84bf167e 0x8842fb8c2488a7 0x7dc4c689eb17f2) (w 0x65c0e082750ab2 0x11be00f807909ea 0x5944f581d30559 0xab600f8bf906fa))) (q (q (w 0x9a4346891718e9 0x24dc077824b13d6 0x21a44418381065a 0xab409a85cd0b9e) (w 0x27aa125c25b003e 0x92c46942ad83ea 0x244a125c2ad17f2 0x92c42e8047119e)) (q (w 0xab40b1807f0066 0x11bc2aa84e504ee 0xf42c8807d00f2 0xb3417e82df064e) (w 0xee454782ab154a 0x114c1cd83b70766 0x1304261801f0212 0x2f6408184f7097e)))) (q (q (q (w 0x59a019c5e107f6 0x1bc16440298052 0x18cc4498669053a 0x3400880130e0a) (w 0x4264a28410807b 0x27aa0b1c29d11a5 0x8d466389f103ee 0x1e244bb872a8497)) (q (w 0x2c3c2f381ee8557 0x2cd463084f30602 0x9a445a42ad88d2 0x2fcc16fc2370593) (w 0x6620b3c2ad02ce 0x59c02981b905be 0xc9c27380d682cf 0xaae155870c855b))) (q (q (w 0x22d40fe85e910b5 0x1ef20b3c23702ce 0x4d2180c2d31846 0x17a450c437d86b6) (w 0x2352229c8b503fa 0x1c943c186af10d6 0x92a237c7c50f6e 0x2a5a125c23508a6)) (q (w 0x92c1cd84071442 0x21a444189170ede 0x98406085cd0b9e 0x1c9c3e987091946) (w 0xcc0818bdb17b2 0x92c2038a20890b 0x4c44058bf48913 0x27b44ce844a8923))))) (q (q (q (q (w 0x2adc1c2839b052e 0x17342e786a31106 0x11a42448bf90922 0x40c19a83770982) (w 0xa74527872a8997 0x220c1c2833516d2 0x12442e685cf117a 0x40c5ec83350996)) (q (w 0xcc24287848997 0x74c5078664890b 0x1be438b821d149e 0x2fe45fb80c1046a) (w 0x121419a84cb0172 0x12165ec810306ee 0x74c237806b083d 0x8d4125821d080e))) (q (q (w 0xcc5ec86e9008e 0x32c59f441f890a 0x15742ad846906da 0xecc55583fd0ba6) (w 0xff41d98393046e 0x27f220fc033083e 0xe2c052835906da 0x107c08184f70066)) (q (w 0x2aac51082ae86b3 0xe2e1fe89df0722 0x12141c5824b008d 0x8d42448c068497) (w 0x92c1d9804708de 0xcc5ec81a500f2 0x8d4229424b890a 0x7c0e784c302ce)))) (q (q (q (w 0x92e1ac824b0717 0x249c59f836d0429 0xcc5c8886d0196 0xecc55583fd0ba6) (w 0x35413480a28197 0x78410e8c1b1786 0x65c4c640a3846a 0x94c0ba884e842b)) (q (w 0x2b4077801f00f2 0x156c0f781ff06a6 0x32c051807f0066 0x40c27b82770382) (w 0x1d6410a407f8496 0x1fc2038b750ab2 0x3c125801304ee 0x15743ac842280ff))) (q (q (w 0x13042348beb11b6 0x7be4578014815b 0x7bc1cd803d0f2d 0x1fc13b81c1003e) (w 0x32c0518161015a 0xf608184f70496 0xf42ad84d51119 0x2204125803300fe)) (q (w 0x2dda019c24b0066 0x9dc01981f70bd2 0x18ec19a89c08067 0x92c1348032807b) (w 0x130c0b34033846e 0x32c0518033039e 0x8dc29440338496 0x28e11b86d480ff))))))) (q (q (q (q (q (q (w 0x1cbc3bb803d0f7d 0xf6201ec5890f9a 0x11fc1668563186a 0x2b648d86a30906) (w 0x1f945cc806d0aa1 0x32e37987c10fe6 0x1f320b3c06d15dd 0x162439786f1068e)) (q (w 0x16144a688be83df 0xf43f941ff8c4a 0x9cc129403d8b12 0x230c238421580fe) (w 0x9d42ad85590772 0x852125c03300fe 0x1fc12581f71746 0x64407d88c6842b))) (q (q (w 0x17a401e898d156a 0x7fc10a83fb080a 0x694019807f04ea 0x1fe41b89e6807b) (w 0x3ee169818310c9 0x7040e4812b003d 0x7fe05c89e68257 0x8561198b530ab5)) (q (w 0x50c41b81ff043d 0x1e457885fb0d3e 0x78e0f18bca8497 0x4d21a3c3ff0bf9) (w 0xd6603580f981f2 0x356004800f01a9 0x11e20d5c16b0355 0x275c107441f8016)))) (q (q (q (w 0x11be4eb81ae88a7 0x2bba23cc1c91009 0x29417344859192 0x132422a44898216) (w 0xeee1dd89d08997 0xe121adc35b025d 0x167c4418211160a 0x1ad452f44d58b06)) (q (w 0x3d44e744db895a 0x14d450044e383ae 0x139e203855c89cb 0x1bc2284c4150fdd) (w 0x143c3f9450d80da 0x11f455b832d0826 0x22f448d88830792 0x1fac2e685cf05a6))) (q (q (w 0x1c4425880c11496 0x1f34272839b0bce 0xff43df87a907f6 0x14962028535093a) (w 0x1faa298ca4b0e21 0xb3416984130926 0x22f435183c909fe 0x124c2e685308927)) (q (w 0x146c29387f3066a 0x1b446589e68927 0x3dc515863a8a63 0x14f61f78aa48a6f) (w 0xc121fbc3f71449 0xc3a027c04f00b6 0x220c43083811652 0x173c2e8829f0532))))) (q (q (q (q (w 0x16e03681350a62 0xed22a1c0c10a61 0x137c2c245518446 0x12b44bc44df8822) (w 0x2d141a945558966 0x21d4206895c86a7 0x3bc0b6455987de 0x158e1e88931059a)) (q (w 0x15c600880130cd1 0x2b422fbc29d0a85 0x314c20845fb83ae 0x32cc2e883db10c2) (w 0x2fa22fec2d30266 0x12443c2461382ea 0xafc225449199aa 0xe9436742bf940e))) (q (q (w 0x18962c18a788897 0x179a314c9d30709 0x10062ad8401159a 0x144a180c301061d) (w 0x1be2317c1fd03ea 0x2ae2319c6dd13f6 0x10bc0ba87bb1176 0x1572217c1af035a)) (q (w 0x32021c4c21f0712 0x16244d74637846e 0x315c3744645893e 0x2b440e98c3e8cb7) (w 0x1f0c3b687070452 0xd52334c04704d6 0x14644af80a9079e 0x2a60f3850704aa)))) (q (q (q (w 0xa60dd80290371 0x79c1aac26904a5 0x19b633b8434879f 0x1d54233858918a1) (w 0x1abe0e886d48d1b 0x11c266868d0f8a 0x1ad603c80f88d1b 0x1a3407c81751601)) (q (w 0x1ba40e48467008e 0x842346cbf90eaa 0x1c1c5fc861b14c6 0x11c11c876d1142) (w 0x21cc40c859f0b46 0x162c01e87c28d9f 0x1b3c36bc0470d1a 0x1ba4529871a8d9f))) (q (q (w 0x2b8a38dc2690dae 0x1b5c524472b893a 0x1a323acc6e901de 0x31c238dc0470e36) (w 0x29fa402c0470eb2 0x1eec264844d10be 0x1f1424f847f082a 0x261c34a8915067a)) (q (w 0x1f0421186d71042 0x95412b8175100a 0x11c34684cd0eb2 0x1c6c3de86cf0286) (w 0x1f142c4865a893f 0x127e023849f04d6 0x15ea32dc5e90b09 0x2fa2346c26d131a)))))) (q (q (q (q (q (w 0x1b342aa46cf8322 0x2b3c085896107de 0xb4c0a187b7037a 0x167c12a8481041e) (w 0x17342e781d31236 0x1ef403689e715a2 0x9dc11187070d9e 0x1e5c261869d02ea)) (q (w 0x127413581cf0dd2 0x11fc03f868a8daf 0x127436b87bb082a 0x8f40ba86e917f2) (w 0x73c13582770d3a 0x130c3e0876d0f2e 0x127c3df86cf0f7a 0x11ac587468b808e))) (q (q (w 0x27b2235c87507ea 0x11a4261879714de 0x2aac31c46cf8f86 0x1f0c26187970aa6) (w 0x7dc21486d88c73 0x11c367863903fa 0x130c226868b0f2e 0x127c3df87c308d2)) (q (w 0x130c0e784f28853 0x1a72226c49f0f7e 0x11c274863984d2 0x127c3df84c30f2e) (w 0x1e5c15f844c8d3b 0x113624f87bf0986 0x1b3e24f81cf0f7d 0x64424a869d0899)))) (q (q (q (w 0x127c3df84c3008e 0x1e5c3678638889b 0x22d411188248c73 0x1b3c53e845704d2) (w 0x10a42c38b81089a 0x127c3df84c3008e 0xa2214c68b0f8a 0x1136261839d0322)) (q (w 0x64453e84571049 0x73c3e285870986 0x73c26180288d3b 0x1b5c62f869c8daf) (w 0x127c3df80470eda 0x1f0a214c4290d16 0x1efc023842905be 0xb7c0234429893e))) (q (q (w 0x14743e1849f0f7e 0x1f0434587c50852 0x1efc261863885bf 0xb7c2118191093e) (w 0x248443a42df808e 0x11c2568a51081a 0x127c3df84230f2e 0x161c56344298842)) (q (w 0xb7c3aa88b30f86 0x1f14210849f0f7e 0x20dc65646398852 0x1f0c5c085010d56) (w 0x263461e80ef03a6 0x122c580825704a6 0x1d543e0849f0f7e 0x108c210841305be))))) (q (q (q (q (w 0x10ba345c0470852 0x115c16684ef0382 0x18fc2a5830f0622 0x160440c86b11132) (w 0x1ba403782291042 0x32b2217c3150e0e 0x161c217469d81de 0x139a217c7c51702)) (q (w 0x1f0c2348a05046e 0x1db43458639085e 0x1efc59282df0eaa 0x10a42108423093e) (w 0x2e1a214c04704d2 0x113c3dd442f8d3a 0x5d444a81b1089f 0xb4c3de849b055a))) (q (q (w 0x1bc206842f0f6e 0xc4414b82cd0dd2 0x18fc374806f061e 0x160440c8899106e) (w 0x1d5424f87bf0eda 0xab618a842905be 0x10be0e084670359 0x1efc5f4807502ea)) (q (w 0xb7c3aa8429093e 0x8dc61987c289cf 0x115c13482770446 0x10bc345c4f30c73) (w 0x160444c88210d62 0x127c3df804702ea 0x1d542c0889909ce 0x225a355c2ad05be)))) (q (q (q (w 0x13a431c46d788ce 0x6bc44b844e8c73 0x7042338313052e 0x1254166863909e6) (w 0x18fc27386ab0936 0x160440c86b11132 0x1efc3b680471042 0x1d541568429093e)) (q (w 0x264656444f85be 0x2fac0ec87c30d0a 0x5140a587bb11f6 0x1ba403781af112e) (w 0x1e543dc81c1085e 0x1f0424f87bf0eda 0x160441b88990852 0xb7c3aa88730d4a))) (q (q (w 0x1efc3e2868b0133 0x1ac43de82ad093e 0xab6023844f1042 0x125636a8b3d1601) (w 0x10bc0ba869d1509 0x226402382ad092a 0x1d542278581106e 0x19dc64142ad85be)) (q (w 0x1752217c7c10f7a 0xb4c3db84bb12fe 0x10542c1849d08fa 0x1f0426087bb0f7a) (w 0x1efc25f8987122a 0x13d2227c2ad093e 0x1ef43e2844f0132 0x13043dd842f08ae)))))))) (q (q (q (q (q (q (w 0x1efc25f876d0eaa 0x26615682df093e 0x13043dd81c10dad 0xfbc43183d6889f) (w 0xb3418582d30f6e 0x113c27a849d08fa 0x20b420a85830132 0x115c3e0814d0f7a)) (q (w 0x1d5426087bb085e 0x24542c088370eda 0x127c3df84bf130e 0x1a5a04cc2ad05be) (w 0xb4c3db869d0652 0x1ba4037830f059a 0x20dc31f8099062a 0x12fc3de85811032))) (q (q (w 0x127c3df82ad0b06 0x1f0a04cc2df0eaa 0x1182156c5870066 0x8f4580885f095a) (w 0x19a430983588617 0x704374846717f2 0xb7c3aa830b0daa 0xab43e28bd90852)) (q (w 0x26424f87bf008e 0x144c1728b068133 0x79c29788ad1246 0xb7e023809904d6) (w 0x31a214c269008d 0x31e3aa8c3f029a 0xb9446183fb0221 0x15c31180c7089a)))) (q (q (q (w 0x2c0442f81fb01de 0x9dc1118bf903ce 0x1efc16f80990eda 0x31e2148047093e) (w 0x14ac1c384130cd9 0xb7c3e282ad0132 0x1db40a687bf08ae 0x44624f80c7119a)) (q (w 0x444172c619117d 0x1efc23480470132 0xb92088c49f018e 0x44400f84c31862) (w 0x1efc3cb80c708d2 0x10a40238099093e 0x288420e80a8818f 0x30fc0ba8a8b0f76))) (q (q (w 0x1db40d281e704a6 0xb7c3e282ad0132 0x10a4023849f0f7e 0x7a054c0c70382) (w 0x31c0548111839e 0x3192054c49f0f7e 0x1b3c023809904d2 0x1eec20e843e818f)) (q (w 0x79c12981751516 0xab404c876d04d2 0x127c3df82df0f8a 0x1d540e080a9008e) (w 0x842063c0c70d9e 0xab42c0860b17f2 0x127c3df82df0f8a 0x79e0e9876d029a))))) (q (q (q (q (w 0x1a7412c81750a59 0xab42c08899106e 0x1bc44b42ad8f8a 0xb7c0f382ac85cb) (w 0x534023849f0f7e 0x107415f40478eda 0x1304279879714fa 0x2a406380470f76)) (q (w 0x127c3df809905be 0x2a4261865c808f 0x1d54063849f0f7e 0x127c3df8a19008e) (w 0x1af2023c0470eaa 0x1de43b78775066a 0x2a607a884e8133 0x1c72063c0f70bf9))) (q (q (w 0x29920f3c6e112de 0x2adc3b742ad8d82 0x10640c28b82857f 0xea16fc5dd0b1e) (w 0x2ca42cc82bb0cde 0xee19b82d305aa 0xfbc3e68a7b078d 0x10743ad42bb87b6)) (q (w 0x11f40bf84aa870f 0x165c0ba83870fd6 0x1a3c20c803f00c2 0xc1c3f185dd0b1e) (w 0x1fcc45283bf053e 0xcdc3ab88a31236 0x17342e88169065e 0xc6406089b5074a)))) (q (q (q (w 0x29ec3df831d144e 0x1e9c1fd83fd0f9a 0x5fe39787d90e8a 0x10441f789590f99) (w 0x1d141cd82b9074e 0x5fc2b483150fb2 0x1bc438887f51006 0xec432643878a1a)) (q (w 0x81c1f787bf0822 0xb5c18387cd0dce 0x15a418a87a905aa 0x21466180ea8853) (w 0x10a2217c0f90382 0x4cc2e6804d070e 0x1400080f300c2 0x1fd4401817f0e5e))) (q (q (w 0x628686f10e22 0x10a60e281c30281 0x3bc53d83ef07ad 0x10a6214884e889b) (w 0xf443f9851b0b91 0x1f341f7883312c2 0x131c3f187eb05a6 0x1a94214875f0992)) (q (w 0x9ac16687d90e8a 0x113e118821c8853 0x10a43c6824703a6 0x30405f87bf0eee) (w 0x21a437887110172 0x113409985cf0b9a 0x9746234429859a 0x111e223875e88c3)))))) (q (q (q (q (q (w 0x1e34135842f0daa 0x8a43bb814108c2 0x10a447b89710446 0x1f643a287a70b32) (w 0x1bc438887f50e5e 0x4cc40385bf05d6 0x86a214c2cd089a 0xf6c13b81b706c2)) (q (w 0x4943bb875f04b6 0x88c114884f0246 0x39c07480850106 0x17342e380af0176) (w 0x10be09988070b7e 0x21c031831d18f5 0x119e09985d10b62 0x9dc3c6825b188d))) (q (q (w 0x119c0e084698daa 0x25c407382230162 0x10a405e803511ee 0x1f643a287a7085e) (w 0x1bc438887f50e5e 0x4cc40385bf05d6 0x10da214c2cd089a 0x1d7c10b8495829e)) (q (w 0x131426387f30fc6 0xb4c18386e70062 0xf6c1f787cd078a 0xae42a084110f7e) (w 0x20ac214839b074a 0x4cc2e685d1117a 0x1f643a282cd089a 0x5fc2c28569062a)))) (q (q (q (w 0x1bc438887f51006 0x119a214c0010a1a 0x11a40e0808700ca 0x3ac07382230162) (w 0x170405e803512e2 0x4cc2e885b10b9e 0x213c223878c81d7 0x5040e0827308c2)) (q (w 0x88c11484690eee 0x25c447b87d90e8a 0x17043ec87450f4e 0x21a223c1330b9e) (w 0x50456b81230342 0x36e11580db01ba 0x3b4058831d1149 0x3763ec87a7010a))) (q (q (w 0x68c05880630245 0xc7424088a50956 0x1f643d384c70fd6 0x1d7c06e884e8343) (w 0xc6422380db0342 0x3ac2cc858f0d1e 0xaec208839b085e 0x22f448d85c10b62)) (q (w 0x17342e785d10b8e 0x1f643a287a70266 0x16142b4872f062a 0x1c443fa880302fe) (w 0x95206dc50d0de2 0xfbc135892303ee 0x3bc53d8afd01bb 0x421480da81d7))))) (q (q (q (w 0xf52000c56901d6 0x1efa06dc3d1166e 0x131425888531276 0x14bc3f941a18f52) (w 0x1d7c26487e3082a 0x6843f58c9308fa 0x15f42bf849d131a 0x174443085cd1236)) (q (w 0x9bc0d0c1750266 0x22f418a82bb0822 0x68e07581330b9a 0x2e40a184d3086d) (w 0x188a1e8c21d0436 0x1ddc11480bf029a 0x13143f1830707a2 0x1f643a287a71926))) (q (w 0x2fc269442985d6 0x11ec1e884330eee 0x131c3f187eb060e 0x74c214875f0992) (w 0x9c4135878d0486 0x1f643a287a704b6 0x3d185d6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,9150665995396523368490),(3,163425616602532670644250820614),(15,1425454),(17,127242025229758921382625287),(18,12617973809),(19,1071953480082710663),(20,8781686107067412504746),(23,14564253847),(24,133605495619799),(25,2040049),(29,32702370417968221407615174650627141470537365340166),(30,9187442421844166434945),(33,133604085973038),(35,14362787926),(38,126033247002113479417102347),(39,8707854109071897878667),(41,1071953480082833547),(45,247615514166491101916758720529),(52,1504258905759424519),(56,4036862325767564787853464871448049601174781966),(58,1139543212648169648),(62,1425551),(63,29058318353),(64,136354341511296),(73,1288168044376326158),(76,856727655831627946571497652250),(78,127242468005662085500534803),(81,139104932552880),(84,2176931999321182937102),(86,69290512517485036156819767135526731818),(89,1243044626055733266),(99,8191327205076532174862),(100,157233853874183),(101,8929305122044191326230),(106,14362534027),(107,8781713157805590659276),(108,129207314825421),(109,8191345281055680053394),(110,139102919286938),(111,64986920965243517535568010),(117,139104327958555),(124,216198623455789070),(125,32342123342433154566053902),(127,14351864159359312551942),(129,16712081522),(132,8191340775806651138242),(136,16174686254),(137,14631256219),(138,122060556427459),(141,69521425977624183921246402),(142,4612194984013112664081),(149,69822624248208378479124497),(150,1089998668676251814),(155,252231818252861465),(159,194621209395299),(160,1819509227992186914),(169,7302553858654636807934968194465862),(170,10847144907794660253702),(171,123615100178951894835863575),(175,8486470648443270652055),(177,463919145969434638),(178,1121522763603304622),(179,1504264404861640721),(180,299616249482075197641676996622),(182,43985431379982),(184,563012083009585200),(191,4868330463615087205916977609711630),(196,163425616307353245215308726278),(197,262473513171289620815049670666),(198,10994736881380184383498),(208,344405637011903926982319209886297113182222),(209,5132043913184238180581119837429774),(211,4612203994514123972650),(213,11142090152090762821673),(227,414381199000289302),(229,94909606117824641413038127),(230,1040432681274704047),(238,16643981327),(239,12765561280206010277917),(241,118209849516179),(243,157242377068598),(244,32342123373969895554490382),(246,9335147005214000111799),(247,1080992568060158077),(252,12685074598),(255,19194372113),(259,396364600662245401),(266,136903694672038),(267,284756435538809090376894529542),(272,8486340043496535490607),(278,8590417944),(285,1121528264047132851),(286,16980476089),(287,31131869222130632009891854),(293,3732416491816081467434044198608913),(296,157246270423152),(324,14794739153262386675778),(337,12027736550504451858438),(341,8486339999518016634922),(342,1139540462661198018),(343,126457260597382),(346,891425031574052344718489354278),(349,12766286441668961763402),(351,846816880043501910492797386774),(355,136903225057464),(356,132503702012079),(357,1058448728716075162),(365,12175328519691929477130),(367,529539512808249161407923290999999386763270),(368,1053968763756142663),(370,4722830383871055749137),(371,8634076146023963771018),(374,1094498968963571763),(376,112443752373287390525800498),(377,34714767393885933500583382057903757640672481845282),(379,136901815623856),(380,463918595341410326),(381,72544035498877165318299690),(384,100953940049993600305070094),(388,122407908650548009959440401),(389,1139543209426755758),(401,16912449551),(402,277328795044833385046067396624),(414,1139542662825083059),(415,70372703838225),(416,9187573047676253159636),(419,8486488680434569994374),(424,8966117539901095764115),(425,599232500440088166436014022856),(426,12550815914),(427,599233709365912283561411625098),(428,216198623455789073),(429,3210102802479558344718),(432,16980345011),(434,120960977617050),(435,130568268577384601418874900),(437,16174997679),(439,995415928736506050),(441,13356005721448725102683),(445,1094477526070411414),(446,391858252255772686),(451,5030631831916461401780073812606982),(452,75264192524140601371189414),(453,16712081454),(454,72544183090806216125177899),(455,157242376814606),(458,8634058113475592798222),(462,76171477306280565729444016),(464,1414199006430904349),(471,1121515618656944322),(474,9187478466036227449016),(477,74962145572714726408429768),(479,14942313105852063088706),(480,1094503917571096746),(487,16308986026),(488,1206586799524999797850333764266794200366369842692150867323535736578058),(501,111829881547431942942285874),(504,1139532216458084546),(507,16980517069),(508,594281949060773415427844055054),(512,76473745668181519318401208),(513,114852675792881974466011165),(523,194620672491619),(524,194621209362531),(525,1288155944110743574),(527,69521425950584441463292051),(528,16242229475),(529,16242262243),(530,7896053243093716230278),(533,68723570860056),(541,4908922549543368172693783256186894),(543,8892375605650314936494),(548,69823841904471627846181014),(549,1540297598853333017),(550,9335133487266949627931),(551,12282380438),(552,1103448436743397464),(553,51509613241051774149857492653679403030),(557,1040434330609311919),(558,216198623455821841),(559,299613227610234533880162254882),(560,17833316235449543199735822),(562,103372086837060417840930838),(565,76473450493252543043879088),(567,50180385245266858240042181398203031566),(570,9150666051479267565734),(572,1360149213027319825),(578,10588940061697862934542),(580,70730351788215666627207306),(582,15906463915),(584,157244794028054),(585,344407132515143166584789104841147487068186),(586,13208337187766832324615),(593,116010826260627),(602,981884781506158646),(613,1040455772025512102),(616,9335174031211019157688),(617,25577717216070220029365154163137664180975942377482),(618,8539466439748039542110470267093014),(621,9335137998012866330800),(622,13355960682153648021546),(623,1085497817224151256),(625,4243142982560129671197),(626,139104932823256),(629,130307833077937),(636,1085496718383546573),(641,3122383375952297372136621685297776514333548554),(643,16309305533),(644,9150638968851158327395),(646,16107044879),(650,601709891971099366499611640002),(651,73753441181594520896553131),(657,1288079524898250777),(658,626472924366178060860416827418),(660,12550865072),(664,43985162911761),(665,1139547609419653304),(667,3357699279667662872605),(670,626470808524565250188259262668),(671,3948013103322346209294),(673,391857152744169489),(679,1139544861915586754),(680,9187478466036227448889),(682,76473450488743995547279570),(684,9335142504913780318402),(689,5131999341600316024675485109321742),(692,138555110064257),(695,122060555362385),(696,13087326224),(704,3539072),(710,1837539574789636208),(711,14351864145614343323654),(712,1135033564296872024),(713,1080990361251618863),(714,14647012050793696149510),(715,128451098641342737766514699),(716,14942159955973048975366),(717,15089733908562725388294),(718,1842027226129039394),(719,3449143),(720,3481969),(721,3514655),(722,3547451),(723,1035927973007777808),(724,126033542186047456325828627),(725,1747451633954258978),(726,1769969632091111458),(727,1117010367815032890),(728,3481873),(729,563012083009314833),(730,15503909039),(731,1787984030600593442),(732,1805998429110075426),(736,3449113),(737,3547417),(739,3416349),(741,76170813101834042499325977),(745,122060287959235),(746,73148756843296081651089613),(747,14499591248083033849922),(748,1801510777770672240),(749,1819525176280154224),(750,3187043),(751,3187015),(752,1949915),(753,3186983),(754,136905305497804),(755,136903761952962),(756,136905574047928),(757,38689795660229544629288977),(759,190770636734478),(760,3383599),(763,463918595743883281),(765,4243016880121228501006),(766,8191327205076532150286),(767,8191345281055344517259),(768,8191345281056015605907),(769,38690090808156164995727385),(771,9335174029561080250551),(772,139104530219191),(773,3547447),(775,806214706070511642),(776,284758551601710761349782781978),(778,1094495120471548102),(780,15705358563),(781,157233853972505),(782,2028466291749516060052333485178886),(783,14647165200672710262850),(784,3318091),(785,252231818252861462),(786,8966176092743834116266),(787,15052993570294320398402),(788,1932092074401251350),(790,15053002578592818323462),(791,16309174461),(793,19193847836),(794,13429788193594314203180),(795,16712098024),(797,1288079527045947421),(798,8191327264452643520529),(799,3514703),(800,8781690634858845487143),(801,282280555275775397087943393298),(802,563013732679901244),(803,1089951383434608754),(804,15680241395252085268494),(805,1080944184179867760),(807,1067475172176052429),(808,4722848424660730306640),(810,157233854144537),(813,136905574170808),(815,3039579),(817,3514715),(821,3122240455364267479428002563906189048812847121),(826,1094495120404332698),(828,139104060350652),(829,503638508511097502809358322311511610294306),(831,626472622171621152804904214728),(832,2434166482744992868098160277864488),(834,13651153631026661179442),(835,2973999),(836,3948044635120968810538),(838,139104060137642),(840,37480832969660159133810722),(841,391843957598208014),(844,1139547611231650008),(845,8191327264458147504329),(848,544999334170386520),(849,3416435),(850,3449203),(851,76473450493254742402875596),(852,35063091961364546388115530),(855,1139542659670933678),(858,26391433527318),(859,133605831172311),(861,576510785921196057),(864,1139532216323989698),(865,1558304301049856059),(866,1292565532004139034),(867,1094478076094898330),(868,43985162944529),(869,999917878962077719),(870,1103514963975757970),(872,28723617905),(873,1139544862251368635),(874,139100771778736),(883,1117024664687747178),(917,139104597008493),(923,508965587872096273),(935,71939720181062681064751242),(937,999920078253801619),(939,396364600662237198),(941,8670987650769452613770),(942,1117024663614005338),(945,1288165845084602459),(946,76171292834334579537576138),(1023,1288161447038025775),(1024,7158178969948368552070),(1025,136355549028477),(1028,138554572283928),(1030,1558296054712647739),(1032,3449209),(1033,1062978719843737770),(1034,8523382168583801094294),(1035,126456320491622),(1036,3506304),(1038,2351232),(1039,8590114830),(1040,3383424),(1041,117660227125275),(1043,18136064257741206342279182),(1044,576527280542253112),(1045,3481959),(1047,563016481593032760),(1048,130857723322563),(1049,8966117539901095993546),(1050,76472601564659003238572083),(1051,3547423),(1052,70374851567630),(1053,11142297321521979711530),(1054,414381199000559638),(1055,70372435370001),(1056,1094478076094898346),(1057,1139547611030438076),(1058,16175161563),(1059,74962293205222907937661128),(1060,11142315338119512449038),(1061,8965991420966902775942),(1062,999917328803635350),(1063,216198623455821838),(1064,157233853964305),(1065,100954161410866409458188302),(1066,136348099813457),(1067,1771099121151069306894),(1068,216198623187353614),(1069,16175161566),(1071,12550873242),(1072,3481935),(1073,19194404878),(1075,27808651491857247890653210),(1076,3416379),(1077,2580767),(1079,1134987379708313724),(1080,2312442310028077872559061452996626),(1081,3440768),(1082,139103053611202),(1083,8781690611216795689003),(1084,3481903),(1085,6369280803736230665563365718851643),(1086,199018786103370),(1087,2810167),(1089,3449175),(1091,396364600662245398),(1092,1139530565042978962),(1093,1292563883072307222),(1095,10588949044705714552854),(1096,70370489188366),(1097,819735405792378934),(1098,4722830383870988599310),(1099,4722830383871055749134),(1100,3547439),(1102,4464359791306752598030),(1103,3416445),(1105,3800425643781877055505),(1106,14315123807345938333762),(1107,1139547611231617208),(1108,1949911),(1109,136905506881720),(1110,139100771729562),(1112,122060220686486),(1114,132503769120943),(1115,14351864157160289263626),(1116,111832575132382713950920786),(1118,3416411),(1120,1139547611231649980),(1121,15503966383),(1122,2029353540382831616014),(1123,1135004421198839854),(1124,2744607),(1128,103366643761299),(1130,157236269916174),(1131,1040432130981970062),(1132,8929260079443331440723),(1133,130857387450534),(1134,76473229078273864857370779),(1135,9150670558927857172656),(1136,126456320278555),(1137,15772344495),(1138,12550856874),(1141,3394610782212584554510),(1142,1288161449186115696),(1143,8486484158686758821927),(1144,103366642786347),(1146,8633918497494601515146),(1147,3122240455364105195389349438561857214248787978),(1148,1288162548965589039),(1149,264949393987743655112111964166),(1150,82209907541635740163252238),(1151,32340979549720044529565710),(1152,9150639005139001606187),(1153,13355929156955450859567),(1154,14020088512500852293692),(1155,1071985919098314891),(1156,14020592919508079771708),(1159,139102985822269),(1160,139104396075228),(1162,3481963),(1163,11585073225236054728730),(1165,3416427),(1166,284758853980834193189330411567),(1167,119859250151451),(1169,139104597278907),(1170,16175161559),(1171,136903963369680),(1172,13577366650333239574576),(1173,8191340775257029165206),(1174,3449191),(1175,129207314784410),(1177,1117024664419311718),(1178,8191327264458147061907),(1180,74962293218737005958660296),(1181,119311441690818),(1182,72846525446946367144100034),(1183,132505379938498),(1184,833196170988953614),(1185,16712007896),(1186,121510733349058),(1189,1914056233065988110),(1190,16040878255),(1191,2028404386284037923462673126735878),(1192,1558304301117038621),(1196,247615514018863101733507317766),(1197,8966117539351138853014),(1198,76473487400253688167137481),(1199,133605831123122),(1200,139104597270716),(1201,100067235512335),(1203,1094498968359362743),(1204,2842911),(1208,84629271881429188815798289),(1209,8006855317920656318642),(1210,1292566082363932698),(1211,3210003717241516040217),(1212,8634076146574324023500),(1213,252231819058135054),(1214,136905573990589),(1217,1139547611231772903),(1219,3473536),(1220,563012083009781840),(1221,1035947767103152199),(1222,16443203754),(1223,157234122432534),(1224,8590319642),(1225,157236001693713),(1228,8590147606),(1229,8590114833),(1231,873796744135131270),(1232,1085464278964977830),(1233,4243161012903637884942),(1234,157236001693743),(1235,8670969634171383144587),(1237,4722848401019082498074),(1240,70374851567638),(1241,481935743770664977),(1242,544983389170769934),(1243,576509136654090262),(1244,576517383058546710),(1249,114852675792886373519163437),(1250,13208386729564038815814),(1253,8486502191235264069766),(1254,11811659833),(1256,130307027828941),(1257,3514711),(1258,1085498367919513776),(1259,247607957310063223079140941863),(1260,9335174029561080512725),(1261,576493191252230170),(1262,576491542320398358),(1263,999917878962176135),(1264,16980541660),(1265,69521425955105635693035714),(1267,19193315345),(1269,1035929081647349934),(1271,576527279736946744),(1272,136905573990583),(1273,1094498968963571890),(1274,16443203738),(1275,13208413754460270772294),(1279,1139547611231781084),(1282,15772475614),(1284,1396163716999209010),(1285,102816082509963),(1289,11585037213481465954351),(1290,40686628061198),(1291,999920078253408331),(1292,16175055023),(1293,16107872465),(1294,1558314197728321565),(1295,70374582853649),(1296,16175128798),(1298,139104395952333),(1299,19193348113),(1300,70374851321870),(1304,1139539912569716930),(1305,70374851321873),(1306,282281160218219458583758716934),(1307,1949913),(1309,139100771729578),(1310,157236001693710),(1311,43985431379985),(1312,1040432681274695830),(1313,4722911482202137485337),(1314,62127373238289),(1315,10134487054),(1316,8590147601),(1317,1288079527045734425),(1318,216198623187353617),(1319,1558314196654506013),(1320,139104060407995),(1322,32644945066119525420056590),(1323,255045873673460613462607675402),(1324,12483518599),(1326,70374582853646),(1327,1139540461520175292),(1330,16980476124),(1331,188030850195478),(1332,139104328540334),(1333,114852675792886373922201692),(1334,73148203422957272563351750),(1337,12619077197077225750535),(1338,1080966169043017775),(1341,131956025983003),(1342,9298244511517399384240),(1344,111829918476942290041921591),(1346,139100771664026),(1348,12550750362),(1350,139104530219195),(1351,73148203431966121018425546),(1352,9335138000211486859441),(1353,101167351947411),(1354,599230082514666463382942072978),(1355,103371644061172647422779414),(1356,8633923006042299809963),(1357,60149879271389650554228605364526710818),(1362,599233709365916789913845137612),(1364,16980050096),(1366,109420847483397314911485994),(1367,136904701575369),(1369,136903694721208),(1370,139104932823227),(1371,12618090910408166268950),(1374,1049460773398061206),(1375,91280688606910400382230542),(1376,1139543210634838210),(1377,139104932790456),(1378,102816619552935),(1380,4243161012903637884945),(1381,1139547609755230402),(1383,8523413698179507732623),(1384,252231819058159630),(1385,139104530170044),(1386,139104530301116),(1387,2028404380540865417948601748922374),(1389,563008783400542225),(1391,1139547611231772898),(1392,8781690634858845749382),(1394,1071985919098724522),(1395,62127104802833),(1396,211692274780913678),(1397,8966189605742276296870),(1398,70372435369998),(1400,13577380161131920097297),(1401,131957033582809),(1402,8590319638),(1403,70372435550233),(1404,8486321977422925709326),(1405,1540279456911474743),(1406,131953878499355),(1407,8966189605742343676070),(1408,12550873258),(1409,1139544862251368636),(1413,15772401839),(1414,9003105614084372316335),(1415,8892402627796895547568),(1416,16616688670533977727561911352237826054),(1417,8818512056613516525702),(1418,166038134448170),(1419,1504261105521393734),(1420,16980041904),(1421,8670987648018593210506),(1422,1067472423128490178),(1425,9335151512113303224497),(1426,16175194339),(1427,8486321992267675230262),(1428,247615514129579596624601300998),(1429,8191327264458147283090),(1430,8781708649256550097071),(1431,138553297944777),(1432,5838921751),(1433,157236001628185),(1436,9150670557826466250928),(1437,139104932954299),(1439,8892330563606056435906),(1440,1139544862318485692),(1441,1558304301117038618),(1443,13355929156955920621615),(1446,1116992769119412278),(1447,136904768684215),(1448,1135035757280059467),(1450,136904768413846),(1451,136903694672022),(1452,122057670385831),(1453,8781704123664945242278),(1454,91277773661069779199713294),(1455,58639839069350577686372486),(1456,134705946517679),(1457,12617965744),(1459,1612345848116207654),(1462,75264635363083714307678375),(1463,75264635363083714307678358),(1464,30225248662408704074989592),(1469,133603012304935),(1470,9298240007917839073450),(1473,1630361895557619754),(1474,15503941807),(1475,120960977551514),(1476,128655411306670),(1477,20106601885204116591857456177857445913),(1478,139104060399803),(1479,1139543212648267963),(1480,16175128791),(1483,122106119917489474559557661),(1486,1117012562744901725),(1487,846777896760860839),(1488,131407546204387),(1490,9150404784419448447030),(1491,981896331814985898),(1492,12618090910408166268953),(1493,1117010367546597430),(1494,1121515067021918378),(1496,8670843516337842946223),(1498,1099011914909573335),(1499,1094495120471548039),(1500,15089733908563463725062),(1501,85837127731351193309552651),(1503,15680295474736128458800),(1504,102816686727318),(1505,842274297670328455),(1506,103367622207080622914215958),(1507,1121515614361501830),(1508,846779546565165203),(1510,1040432681274720431),(1512,11437499272096421175318),(1514,70373710807054),(1515,1094495120404078731),(1516,16980582641),(1517,14630215707),(1518,157244792987662),(1519,3039519),(1520,128649974472731),(1523,481935743770910742),(1526,16175194158),(1527,14361747479),(1528,8633913996085943459883),(1531,117660226895895),(1532,14362787863),(1534,3948013091778749390865),(1535,3800277003555106373646),(1537,128649974374415),(1538,36574249204354883732578321),(1540,9150620988537844391975),(1542,1094495120404390089),(1544,183623408468015),(1545,1504258906229653551),(1546,1396163716999208998),(1547,1288061932712206361),(1548,131948911910927),(1549,136901480038566),(1550,26391433494550),(1552,19193520150),(1555,1990851),(1558,157233317101585),(1559,9335169524304802873450),(1563,10330856755609085313032),(1564,102816686727334),(1565,1914089222441812010),(1566,1121530463808970936),(1567,1053945679448522926),(1570,16174702767),(1571,2213875024314650247182),(1572,16712098008),(1580,1949917),(1581,1292591923102179357),(1582,139102986404016),(1585,13872496542763753201720),(1587,1053959968669909081),(1588,14631002247),(1589,4496506894),(1590,7017998479299053705291418459914246),(1591,13208337187767973240879),(1592,133603280773274),(1593,126449676247068),(1595,111829881506892948957519927),(1596,65889777961274712713953320),(1597,72539681625894416395108392),(1598,950362888019001491),(1599,93698687838172068329078806),(1602,157234122432526),(1604,1053910490579599466),(1606,139104597442794),(1608,94909975115782902760013871),(1609,8855491099955487432747),(1610,12482469904),(1612,752184154120380430),(1613,139100771663923),(1615,139104932790455),(1617,1288077326143430681),(1618,1288077325338091537),(1619,828762948695883823),(1625,481935743770640398),(1626,34759975017706603029930001),(1630,1135026965348057115),(1632,9298212957725321977899),(1634,1414180314800414770),(1636,1090000315997306989),(1637,1121531013497282734),(1644,127008492093464),(1646,9187559540173623976110),(1647,4612231017211802476632),(1649,133048557756431),(1650,1085489568537829550),(1652,1288161442340200495)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576592 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11ec37384c714d1 0x10a63f185690866 0x50c0db81af0ebd 0xc1c214442f8382) (w 0x1e9c10f80b909a6 0x1cbc37887d90e8a 0x10a617587f50e22 0xe1c51d81d50f19)) (q (w 0x188c47b81d302a2 0x1e9c11480bf113a 0x170439787d90e8a 0x5d407581330b9e) (w 0x161400081a305d6 0x1c443fa880302fe 0x54628685690de2 0x68c1c3c2310851))) (q (q (w 0x4cc2e785c1125a 0x200c0bf858501d6 0x1bc438887f50a1a 0x43f181510eee) (w 0xc1c21b44298ad2 0x1e9c26984290286 0x170439787d90e8a 0x3ac09985cf125a)) (q (w 0x161400081a305d6 0x1c443fa880302fe 0x1f8c28685690de2 0x10a405c844e8853) (w 0x10a63f181510eee 0xe1c109842f04ed 0x1f8c0a887770852 0x68c1e885d110f2)))) (q (q (q (w 0x173c2e0892d0002 0x3ac09985cd10d2 0x1434401817f0b0a 0x1cbc38887f50ad2) (w 0x7dc4b041518de2 0x324c1698a3b0f9a 0x131426487eb0ebe 0x1cbc0d183d102a2)) (q (w 0x24b42e085cd10d2 0x161407581330b9e 0x1c443fa880302fe 0x5d428685690de2) (w 0x131c37341518002 0x1e340c081870ebe 0xaec20881a104d6 0x22f400081510096))) (q (q (w 0x161407581330b9a 0x1fd42b4880302fe 0x1c44378850d062a 0x2c41af81248003) (w 0xba415983bf01d7 0x179c06083810eae 0x249c20887bf0736 0x1e9c2b082bb0bb6)) (q (w 0x1c4418a87a90fb2 0x1bc403080010a76 0x220c2e688bd0b8e 0x1cbc07981330b9e) (w 0x5bc04341518a1a 0x2c463d866b006e 0x1e9c094812504c6 0x1d7a0bfc7d90e8a))))) (q (q (q (q (w 0x1fac42981850992 0x5fc1f087cd01b2 0x1d5c174832d0566 0xe6c2f380c10702) (w 0x1ea449384110f7e 0x173402685c7062a 0x173c44185c100c2 0x4cc2e888610b62)) (q (w 0x1dda06cc58301e6 0x21c34981c105ee 0x5fa070c0e101c6 0x1efc06080e10632) (w 0x74c00a83cb13be 0xac412988d104ae 0x96c13089450f1a 0xf1c09481250f9a))) (q (q (w 0x1fdc06c83db0816 0x1c443d4858302a2 0x22f42e3803f0002 0x17442d885cf0b82) (w 0x4cc2e6804d02ea 0x3cc28686f100c2 0x74413b40158e5e 0x38e2f087cc81b3)) (q (w 0xf840714187878e 0x38e39780f3030e 0x1efc3e684930af1 0x54449383fb0a4a) (w 0x5407187f70576 0x3cc09985cd117a 0x4397850d062a 0xae41598756802b)))) (q (q (q (w 0xe0404180ea81c7 0xefc058839f01ce 0x1efc06080e30632 0x1fdc2ed82bb124e) (w 0x1bc418a87d90f4e 0x429d87110e5e 0x17042e688bd0b8e 0x143409985cf1106)) (q (w 0xe6c06080e682a3 0x61e49384110f7e 0x686060839f01cd 0xd9c076832d0aa1) (w 0x3b62e785c1106e 0xed41c98223186d 0xf2c45c87f28347 0xd740d182138696))) (q (q (w 0x25140d087bf01da 0xfec3c681870816 0x20c12d82610aca 0xf1c09281270f9a) (w 0xc543d483e30162 0x171c388872f0de2 0x17042e686a3117a 0x3b628681330b9e)) (q (w 0x11b42cd82a10fc5 0x2514073855d015e 0x23dc3e680830446 0xf6c05c83c702fe) (w 0xff449383b3072e 0x1ea43a287bf0756 0x1c4439786f1062a 0x22f42e380150a76)))))) (q (q (q (q (q (w 0x16c42e785c10b9a 0x196431381330ba2 0x3b450a82970512 0x1f643d3800102a2) (w 0x25140c342578a1a 0x15743e6846d07f6 0xe6c1bc8223149e 0x3043d480e701ca)) (q (w 0x4942b38122830f 0x163c05781870106 0x285412b829f10a6 0x1f643a287a7114a) (w 0x1c4439786f1062a 0x173445e85c7002a 0x174443085cf0b82 0x544076850d0266))) (q (q (w 0xf1c3e640158002 0x1efc49383db128a 0xc543d482b101c6 0x3b609985cd117a) (w 0x143407683190029 0x5600087110de2 0x3e2076c3190de1 0x68401b808511f6)) (q (w 0x189c3f5875f0162 0x214c5dc8a050992 0x17044308313053e 0x38c09a85cf0ba2) (w 0x1f643a287a70182 0x1cbc07887110de2 0xfec286858501da 0x16aa042c01514f6)))) (q (q (q (w 0x2af44a140e384c6 0x2ba4263875e82a3 0x13fc20a84310fd6 0xa845dc86270a42) (w 0x1fcc4a1846d0fc6 0xa5c1c88615065a 0x1f643a287a70626 0x174443082b10fee)) (q (w 0x1a8c0a880b9026a 0x54405c81350b9a 0xfbc4a28a8902ea 0x2143df89270766) (w 0x2bf41fd80ed0b0a 0x1ea400a80ef14f6 0x4397850d062a 0x1d7c0a78594802b))) (q (q (w 0x1fac16d84c70c62 0x1e9c2198437082a 0x64c5c440858e8a 0x2acc32580d316be) (w 0x1efc111834d02a2 0x173c2e081a101ca 0x5c05e8035026a 0x1e9c30f85950162)) (q (w 0xf6438887d90e8a 0xfec1eb89450562 0x2b433940e58f52 0x11b43f18085082a) (w 0x1fdc3f9894308ae 0x1efc060837c810b 0x18c416d80850696 0x2a240ba830701ca))))) (q (q (q (q (w 0xf642058945065a 0xfec2c2844d07ae 0x29ec07880f315fa 0x14343d480ef01ee) (w 0x4388872f0de2 0x21600a82eb059a 0x81c1ad839f10e1 0xee462440ad8182)) (q (w 0x11b44e287e281cb 0xb6c4a1830708ae 0x1fcc1dc82eb077a 0xccc14485d881db) (w 0x1f3459783c50ac2 0x1e9c07287f301da 0x54175853b0fb2 0x173c49685cd117a))) (q (q (w 0xac428680850266 0xee418a841107b6 0x54c3f140e58002 0x19bc2b0813f0eca) (w 0xefc3f985d90cfa 0xe7c19a82890bae 0x304103835b0fd6 0x1f343df830705a6)) (q (w 0xac407283fb07fa 0x1c443ec87a7051e 0xbac16680010a76 0x4cc2e7892d002a) (w 0x422072c50d010a 0x11dc0f780ed87f6 0x19f43378153027e 0xa242eb83bf0bb2)))) (q (q (q (w 0x1e9c103839b073e 0x46a084c7a90fb2 0x46e1fe89270766 0x1ea427b81090f7e) (w 0x54a084c7e30a76 0x175c16d867d082a 0x81c1ad839f066a 0x1fcc08d87bf0182)) (q (w 0x1e9c18e83070212 0x1bc418a87a90fb2 0xbac000853b0e22 0x4cc2e7892d002a) (w 0x1f8c072850d010a 0xd7404180e68213 0x19020a7c0b101d6 0x8c3f984c5083a))) (q (q (w 0xcd41fc8017006a 0x1f643a283bd0c3a 0x5463df80c10e5e 0x17640a880ed0f99) (w 0xd6c1cd839f0512 0x1e9c3df80c1040e 0x4cc2e787a90fb2 0x18c0b58c7a81db)) (q (w 0x19641d5817f11ee 0x2f401a80230512 0xf143f98c6d0666 0x21d43e680310fee) (w 0xddc49383db128a 0x42418e830701da 0x1f643a287a701ca 0x1cbc37883150f52))))))) (q (q (q (q (q (q (w 0xbac000853b0e22 0x173445e85c7002a 0x17442d885cf0b82 0x2f628680850266) (w 0x28140f78aaf1289 0x1efc1fe89270766 0xf8c09280830342 0x1e9c18e861f0162)) (q (w 0x1bc418a87a90fb2 0x5417587110e5e 0x173c2e085cd0b8e 0x18c428680850266) (w 0x429d86210bb6 0x68c196821281cb 0x249c1d9811b165e 0x6843c687bf07fa))) (q (q (w 0x20c12d82610aca 0x2c41f18125024e 0x1f643d3831d0c3e 0x171c39783150f52) (w 0x173c2e085cd0d46 0x3942b0850d0266 0x1bc431886210bb6 0xbac000853b0e22)) (q (w 0x382072c085002a 0x4940a9825b09fa 0x175c1ed867d1776 0xd6c1cd839f0822) (w 0x1e9c06080ad040e 0x17342e3853b0fb2 0x17442d885cf125a 0xfec03080050266)))) (q (q (q (w 0x71463d40058f9a 0x1d7c0588263109e 0x2c2c5dd81250fee 0x1efc49383db07de) (w 0x1f343f583fb000a 0xc7416a82d7060e 0x438883150fc6 0x4cc2e685c705d6)) (q (w 0x54025850d010a 0x1cbc07280bd00c2 0xfec50240058de2 0xb5416b87cd0fd6) (w 0x5407280bd000a 0x565cf8bc8800b 0x86a042c2ef0d21 0x8c461c40ad8462))) (q (q (w 0x56400a864a817b 0x8c40c78269017a 0x75c4ed401591ca 0x1b6c11486f4817b) (w 0x39643583a081c3 0x2f42076c1d7182e 0xe94061838310fe 0x9fc23e87a28213)) (q (w 0x40c3fc411b84f6 0x5462c485870fe6 0xe5a0a9c85b0fe5 0x183c10e415981a6) (w 0x61e2638b2c82ff 0x64e3fb8a450ded 0x30420d0c3b70a65 0x5b20d1cc211192))))) (q (q (q (q (w 0x2e40bf41ef85a6 0x84e49f84ec82ff 0x2d5a072c0e5131d 0x1c9212bc0810766) (w 0x98e36e86f9194a 0xa2600f890108f1 0x392159c3351079 0x306c10f81d30172)) (q (w 0x14d464640e5846a 0x312457986368573 0xe840e980ac8577 0x1ac64285cd10d2) (w 0x161c3c886f50e66 0x98e6428262815b 0xb6e0d785f90b46 0x2fda177c1510ff5))) (q (q (w 0x1172131c13504c6 0x2ff43de433381ea 0x20dc5ee43678dd2 0x41c33283c486f3) (w 0xde61b3833506f2 0x1c043c185af1345 0x26621bcc01f06f2 0x1014488417f82fe)) (q (w 0x784562821a86fb 0x110c2384387846a 0xef60f08c1a8757 0x8d411d844116a9) (w 0x7840e08ca68797 0x1f121e8c26904ee 0x1bdc38b87d3180a 0xdb455243f98ffa)))) (q (q (q (w 0x28921b6ca2512f2 0x24ec59f43f387e6 0x10c608686468853 0x10c2214c3ef0851) (w 0x112430c44318216 0x13e221bc9f30696 0xffc41944418526 0x111e2628afe8887)) (q (w 0xd1a224c3ff0c01 0xc0c2ea43478016 0xe3611c838c8607 0x278a226c00f0911) (w 0xb7446e444f8ba6 0x119e147884688bb 0x11aa0c5c13b0315 0x8a408444698982))) (q (q (w 0x118607a84608213 0x2d6a0b4c0c102d1 0xff4214446b8986 0x11b61fe85148853) (w 0x158a213c42709a5 0xc1c01d448987e2 0x124e11b85688077 0x1a9a146c28d0a9d)) (q (w 0x8cc303449b897e 0x107e067841e8467 0x1c224fc3fb0a79 0x11643014071820e) (w 0x12ee1fd8b3e8957 0x2e1a12fc25f1385 0x134e1f782ad163a 0xdb41b484df0af1)))))) (q (q (q (q (q (w 0xfcc1f78979093e 0xdb61a1842886d3 0xfbc08a897906d2 0x3d44ba436987e6) (w 0x96c214c079190a 0x172c3e244df803e 0xccc0e08b6289cf 0x1e4c66084df0dee)) (q (w 0xfbc2c38735003e 0x1c5a26fc3fb0102 0x137a273c58709ce 0x98421444df9712) (w 0x1ccc5c487911202 0xfbc00f84df0ffa 0x2041f785691432 0xfbc2b4885b07f6))) (q (q (w 0x1d5a214c3fb0102 0x1b414e85f70ade 0x3d4196861089bf 0x240406d82ef03a6) (w 0x2e2435b89eb0f22 0x1f0c1a387330462 0x216c30c87ef1432 0x1c5437a87e709be)) (q (w 0x2042b48a210852 0xd0c227434787f6 0x70442488c689bf 0x204510856889db) (w 0x137c27344f987f6 0x1ed41fd84bb0522 0x105417744bb8b0e 0xbf424e8443168e)))) (q (q (q (w 0x103c49d83b11672 0x12ec3f487b509ce 0x1e4c214856909f2 0xfec04083470b0e) (w 0x133443c891509da 0xd1c2c387930ad2 0x2c3a26fc3fb0102 0x137c276801f0986)) (q (w 0x11cc1d687b5099a 0x174443c84e70762 0x1e4c39a80f50266 0x13e425d86f700da) (w 0xd1c2c384290ad2 0x1fc226fc3fb0102 0xec423984df0882 0x161c3da84e71276))) (q (q (w 0x15a41a384f90976 0x11ce1fd80810852 0x11cc273836b19c9 0x2042b4834709f2) (w 0x14bc366434787f6 0x454259855506da 0x10a4528892307f6 0x11ce1a380dd0216)) (q (w 0x14bc24680df1529 0x784562853911ca 0x2944491811514d2 0x374086810b08e6) (w 0x37e21483fb068e 0x2085ca9307a9 0x10a4085410d90aa 0x42e11884a307f6))))) (q (q (q (q (w 0x162c39980f50f21 0x162c37841e195fa 0x25cc18144738dea 0x12e40fb860913a2) (w 0x9bc46b89610c32 0xfec040858b0512 0x10bc10d4289868e 0x1efc4548b1906c2)) (q (w 0x10a438887f50896 0x2992217c32d068e 0x36c118842f0512 0x21e42e7888300da) (w 0x15c0288a270ba2 0x28fc1668b87021e 0x2040f0810d08e6 0x37c1a3842907f6))) (q (q (w 0x2c2c53440518216 0x14602883fb068e 0xd1c028884506d1 0x211430c860907f6) (w 0xfec1a380511442 0x15e0e78b1880a3 0x37e1fe86330e49 0x1b6c37486bb0db9)) (q (w 0x20dc07b80de8217 0x1baa087c5811492 0x7863db8709143e 0x42a06fc8d501bd) (w 0xff402881e1021e 0x56c235410b8102 0xcd43178150821f 0xa741ad8b63065a)))) (q (q (q (w 0x1f4406080f700da 0x1ccc37a87e70f86 0x14427387fd0e2a 0x42c2b481cf07fa) (w 0x54411881cc82a3 0x5460858569039e 0x1d6c1fc85871201 0x2ba4283819505de)) (q (w 0x50c21e80b901aa 0x9a40fa81f9043a 0x144279823116c6 0x10241fe85830ad2) (w 0x42c0a8801f00f2 0x50c47280ac81ab 0x3041ac8c1d02ea 0x161c38a86f50f86))) (q (q (w 0x42c0a8801f07fa 0xbbc5bd8c1c815b 0x1c5c3e283f90182 0x1440e08275015a) (w 0x42c0a8801f07fa 0xcd424a803a815b 0x173c1ad8a15125a 0x2ccc07b85f7053a)) (q (w 0x1f9c3e187d10182 0x1f7438a87330dea 0x115c27387af0e92 0x14405684f301aa) (w 0x10241fe85830ad2 0x42c0a8801f00f2 0x1f4450e87ee8077 0x1fba056c7fd0e66)))))))) (q (q (q (q (q (q (q (w 0x1bd43e88b9d1366 0x1f1206ac7fd0e66 0x1ff438b873502d2 0x1f442c387d282a3) (w 0xf7c1ee83be82d3 0xdc13ac141032b 0x4840448087063a 0xc7400c8c6c8243)) (q (w 0x17402f8089010e 0x21bc09083c7059a 0x87c0e980d1198a 0x21e40d781430436) (w 0x5dc43488bd0b62 0x213c2e685d102ea 0x1bdc65e87930126 0x1d2c3ef87170e6a))) (q (q (w 0x14408981690f66 0x7c0e0823103c6 0x42c2b481cf00fa 0x21e455f83a08033) (w 0x23542e685d110d2 0x642c387330f22 0x5a40e081cf003e 0x42c2b4823100a2)) (q (w 0x288450c815e8033 0x2d8c0fa81f9043a 0x42c2b482310032 0xf4400f40198076) (w 0x88c15087e908b6 0x21bc01f88f70b1e 0xe6405c80d1019e 0xf24452832d0676)))) (q (q (q (w 0x22f42e0831d052e 0x28541ef83dd0736 0x17f42e685cf147e 0x3dc46a82d31966) (w 0x1c5c39a86f70fe2 0x161c3d9874b0fbe 0x15a400c885b01aa 0x14408581690076)) (q (w 0x259c12e87928033 0x20c0a086190246 0xa8c4b880e7085a 0x18ac00180bb0122) (w 0x175c0ca832d0c86 0x22f42e0831d0792 0xf7c1ee839b0b8e 0x17342e78a3f142a))) (q (q (w 0x23541698cb30bfa 0x1cd437b87f101ee 0x1ecc3a587df0e2e 0xbbc42d80d50b0e) (w 0x5a401d85690032 0x661bb80510216 0xfe37b85870de9 0x15a42c3885b01a9)) (q (w 0x17608580510076 0x1743fe8a2109cd 0xec01f806d0032 0x1e2200cc10b0ad2) (w 0x246c43487e100e2 0xee2e888790b9a 0xb4c3878c67040d 0x1ef202ecc13053a))))) (q (q (q (q (w 0xec02e87831426 0x14644b3801f03a6 0x161459284c30982 0x173443480f70406) (w 0xee46a85d110c2 0xe940608a2108c9 0xcb401d87c10e26 0xee46a85cf1106)) (q (w 0xb4c3de89b50e1d 0x173445e803b0792 0x31ca01dc0f711aa 0xe942c287570982) (w 0x262a02ec7250df2 0xe942c287570982 0x17401d87b70e12 0x11f40cf86348077))) (q (q (w 0x19bc34784190906 0x28fc18c814f077e 0xf9c048812480bb 0x31e4333858f00c6) (w 0x1e6439f861f114a 0xcc456b40718f8e 0xb5c168807101d6 0x1e6439f858b00ba)) (q (w 0xe9406089710f8e 0x1e1413586c680e3 0x170403880ef17b6 0x17342e785c71236) (w 0x4d414c829d053e 0xe9406089b50eae 0x1c9c37587cb0f9e 0x158402887b70e12)))) (q (q (q (w 0x17419240718032 0x254429f83df10fa 0x246c45e85c705a6 0x31ac2e785c10b9a) (w 0x9ac420405d81ee 0x7c088810e80fb 0x5d403e878b0302 0xc6430e80610b2e)) (q (w 0x1fb43f08b2900b6 0x1743a187d70dde 0xcbc14c829d053e 0xe94060844b0eae) (w 0x220c2e8858b0ac2 0x21da02ec0f70b9e 0xb7c2cb801f0222 0x1874452870d00c2))) (q (q (w 0xc7414e829f066e 0x28541e483df07ba 0x1b6c1698951147e 0x17437d870f0e16) (w 0x173448d88bd0ba2 0x7a02ec0f718d6 0x259c3c180571426 0x26c151842d0c32)) (q (w 0x229432185df0006 0xf7c1ee831d065a 0x254451f8a150792 0x1ee43e087bd05a6) (w 0x3dc635805d0dd2 0x173445e88690b06 0x6401d807101be 0xfa4659400380a2)))))) (q (q (q (q (q (w 0x187430f81050cce 0x16c53982990632 0x304169832f0eae 0x1be439689b5074a) (w 0x1c6439487250dba 0x220c43080030e42 0xec06f85cf0ba2 0x1c400c856100a2)) (q (w 0x40f487ea8007 0xc388872f0f7e 0x16a001c58b00e2 0x1f643a283a50182) (w 0xee2c584730e22 0xec02ec37d10b5 0x31642bf403b8032 0x1d425f84ad04e6))) (q (q (w 0x18600c8315021a 0x1743df403b8076 0xec02e87cc80e3 0x64028800300e2) (w 0x2c9430440038b16 0x1443e687cf0b0a 0x2ce2038c3fd0032 0x10442bf83b104e6)) (q (w 0xff400c80510062 0xab406340758006 0x1d43f687310f5a 0xc03883fd0032) (w 0x24ec2fe40758b16 0x1fb439887ad01ee 0x138458c407d87fa 0xc00c80751152)))) (q (q (q (w 0xd14510844e80eb 0xc9c2e98b3f00fa 0x1d4194840f081a 0xc2c5807107fa) (w 0x40f787ea80eb 0x14403a800194f6 0x1d62c5800300e2 0x51c0a0817708c1)) (q (w 0x654337813f086a 0xe44213832d078a 0x22f416a82cf0d96 0xf74047895880fb) (w 0x96c09482430246 0x12c4182857f00be 0x24b403e840f1276 0x1e342e388690b82))) (q (q (w 0xb3414b829b0542 0x7b401885cd0b9e 0x1fcc513816d0d92 0x1cbc3d387d90e8a) (w 0x11cc53d87110f52 0x2c2c42d8933003e 0x1d423b8061140a 0x14400183fd00e2)) (q (w 0x1e32001c58b0032 0x16a40e981db1112 0xf744ac80bb015e 0x107c14d821718da) (w 0x2184585893300d2 0x17441fe8a05117a 0x5b436487bf0b9a 0x1f643a2803b144e))))) (q (q (q (q (w 0x11cc53d87110e5e 0x162c00c80510eba 0x244201dc0610006 0x12fc25688310ab2) (w 0xc27b80190076 0x86c64c801e8077 0xd8445a81c1043a 0x1014118826f1632)) (q (w 0x262c3db405f8032 0x9da030c3010622 0x22a411889eb1522 0x645108a1904de) (w 0xde442487ca80e3 0x98c2e88879072a 0xd9c3db4075803e 0xe6c05c843b152e))) (q (q (w 0xf6c1b084110432 0x1840a1831500ea 0x220c43c8861035e 0x2e2413185cf0ba2) (w 0x2c6445a81c1003e 0x2884038823104de 0xc27b801900a2 0x1d72001c05f0076)) (q (w 0x162c01d80030002 0x72442c400180a2 0x62001c0b9003e 0x29a400c403b84de) (w 0x2c2c2028ad280bf 0x1fd439b86e700be 0x1ccc37a80510fa2 0x17e01d80190002)))) (q (q (q (w 0xdc031827518d9 0x22c044801b0072 0x1fe411882770382 0x434573803b00be) (w 0x1f743a487af0fea 0x22f407b86f50e2a 0x23542e885b10b9a 0x14400087d10e66)) (q (w 0x28fc18e81948073 0xee07b82d31966 0x176c01d805d0fdd 0x1bd43e88039099a) (w 0x43d787dd0e66 0x600c856100a2 0x4040881d01bd 0x2041fe805103c2))) (q (q (w 0x30438440018002 0x2b4a01cc13501be 0x15c239403b84de 0x1e403686df0216) (w 0x1e4a000c0190002 0xf1a00cc7910b0e 0x162c39740518bde 0x162c3c840578e66)) (q (w 0xc7c2fb405d8f1a 0x17e2c487170dee 0x2f045e1842503a1 0x8d41de86d504d6) (w 0x8cc00040618002 0x6dc0e84071885a 0x8d41de86d50b0a 0x1c402f40758002))))))) (q (q (q (q (q (q (w 0x8bc1cf80e880bf 0x504057860d077e 0x18c0328ad70b5a 0xa640458089006e) (w 0x150c2e085b1053e 0xc7c09585cf0ba2 0x1c5c37b80c1026a 0x1d2c3ef87b50fd2)) (q (w 0x8d429d82030f66 0x17e02f85890002 0x115421184011409 0x2f3401788db03ca) (w 0x29a45b78b6d0992 0x8d429a8ac30466 0x17e02f802f8002 0xecc1c38003072d))) (q (q (w 0x41de814307fa 0x18603087c48007 0x157400182c30755 0xef42c480610766) (w 0x1d2001c001046a 0xc03086f707fa 0xecc64f40038b12 0x10b431640618002)) (q (w 0xdc03182330b3a 0x22c044801b056e 0xc7c57385d10b62 0x1c1c3748823190a) (w 0x1843c187b90e7a 0x402f80030382 0x2d6400f401b9632 0x7f413b81c1035e)))) (q (q (q (w 0x21e40fb821b0286 0xff41d985d113e2 0xc00d87c50126 0x17c2c48001046a) (w 0x2f3420583608007 0x1e400f8ac30466 0x16241918001046a 0x18c2dc40038006)) (q (w 0x7040458089006e 0x9bc000823504ee 0x1c4437885d10b62 0x14ec12885d9000a) (w 0x15843a287d90002 0x4ca00dc0030a1a 0x1634388813502ae 0x15843a287a70a76))) (q (q (w 0x7c0d785f90b46 0x14341de8143002a 0x6c36a81c10006 0x161200dc001046a) (w 0x29ec10e83fb0796 0x4d409983bd0172 0x1b4000823504a2 0x9a417b40378de2)) (q (w 0x7c0d781c100bf 0x41de80150286 0x16c1e987cc80c3 0x2f1c3df80a10946) (w 0xe6c1d9840b080e 0x1d143ec8001046a 0x2c4202dc0b90de2 0x1f8c045808900d2))))) (q (q (q (q (w 0x9dc0ad81db0382 0x22ac0fe8ccb05de 0x1c443a287d90f4e 0xb402d89f10b62) (w 0xe840e9821d01ca 0x21a443c80610f1a 0xb3411a87f70b9a 0xdc2e88861061e)) (q (w 0x6c00286f100da 0x1cba001c0010006 0xbc00dc7350b12 0x266c37440038006) (w 0xb44dc8816805b 0x41d9839b0006 0x2e411d821c805b 0xb60008235005a))) (q (q (w 0x20ac05c8b670835 0x261c10e81430b46 0xc0fb82151032 0x8d42ae845713e2) (w 0x95a016c02d0002 0x208c02dc3fd148e 0x5fa030c06d1492 0x1bdc07a806384c2)) (q (w 0x8d403086dd00d3 0xb60008003005a 0x279a02dc00300b5 0x16c5fb8783090a) (w 0xb4371878900da 0x1fdc57e8062805b 0xb402dc72f0f1a 0xb60018001046a)))) (q (q (q (w 0x4001823500b5 0x2bc403f869e80b7 0x157409580b908ae 0xff41d985d304ae) (w 0xb40018001046a 0x192400f406180b6 0x32140a1815b0ba2 0x18e036800101ca)) (q (w 0x7c49481c10399 0x1cb42e8811d0b42 0x8d403187250c66 0x1cd2031c31f0002) (w 0x2902031c063067e 0x411a8071948e 0x111c1c4812c80eb 0x92c16d84570286))) (q (q (w 0x18c03a801f0392 0xc11a806100da 0x16c18f802d0002 0x17445df878a80c3) (w 0xecc2038263140a 0x7c1258457169e 0x4ac3c9831f0006 0x411a805b0f02)) (q (w 0x1b4038806d005a 0xc000823500c2 0x1a4371402d805a 0xc11a802d0dba) (w 0x2974374402d8002 0x1b6c0018a0507fa 0xef40ad86df00f2 0x2e2202dc001005a)))))) (q (q (q (q (q (w 0x16c00083bd02b6 0x56c66e405b805a 0x1860008235077a 0x168c34a8af1006d) (w 0xc0d785f90be2 0x18422b805b0286 0xef40ad801f00f2 0x2001c001005a)) (q (w 0x704001403780be 0x592001c02d006e 0xc0168001070e 0x3d442b4003805e) (w 0xcc000402d80f2 0x160c4ea40018006 0xbe16981a28007 0xde5ed897517b9))) (q (q (w 0x16e5ee891f0265 0x17e1a781f10a31 0x1f4a030c0f70e39 0x168c02d406396a2) (w 0x1c61968a4e80d3 0x1d61d383a91715 0x1f649c83b10821 0x11a03fc0cd0ee5)) (q (w 0x179c2ae40818002 0xdfc14e807e8107 0x22a4023407f8702 0x1e45ae8310810f) (w 0x22e4b48a4a8113 0x1c7437087370ee9 0x10544fb408f8eee 0x2f6c48f4091853a)))) (q (q (q (w 0x224408680508177 0x14604782d3019a 0x3342d18a270dc1 0xea063c9991032) (w 0x273448b40d1880a 0x167c2e6886917a2 0x197c36140d58b9e 0x139206fc33507d6)) (q (w 0x221c3e880e58736 0xa7406f87090212 0x2041fd80bb080a 0x75c1fe800117f2) (w 0x186c4b486c281bf 0x39e38688d90f92 0xe8c03980770c39 0x221c50a853707be))) (q (q (w 0x1d1c39882d317ce 0x37c38987cf0fb6 0x3441fd80bb053a 0xff40008bf90102) (w 0x75c16987ce81bf 0x21a443082471822 0x60c09785cd0ba2 0xa5c3a7801f00f2)) (q (w 0x2b3c57084550012 0x2042c180df01ce 0x45fc83fb0176 0x26068842307fa) (w 0x220c26a82e10709 0x186c0eb83350b9e 0x2438787ed0f96 0x2fe404083fb0176))))) (q (q (q (q (w 0x34421183fd0002 0x1c7404580988013 0x20400486ff0ede 0xfec05d800107fa) (w 0x13945a6400981a2 0x173c44183810736 0x1dbc38e8a4b066a 0x2a02045c6ff0ef2)) (q (w 0x1a8c4348917121e 0x37e2c587f88133 0x12b43f985351032 0x264137857f0afa) (w 0x1f42073c5cd0b46 0x96c114857d0a6a 0x1c243e7891717a2 0x1014004808b01ce))) (q (q (w 0x21a406880bb0102 0x12442e7859f0b9a 0xfec1fe800117f2 0x2adc07287908013) (w 0x1c043c2878f178a 0x12442e788830012 0xfec0688081080a 0x261fe800117f2)) (q (w 0x1e443c585350801 0x14dc111822905a6 0x1c7c3b383350c46 0x1e0438087850f1e) (w 0x20406883fb0176 0x50c1fe800117f2 0x181410840e58012 0x1bca075c1d70132)))) (q (q (q (w 0x1fe45ec87f30e6e 0x188c07382290fda 0x3ac3898731131e 0x3441fd80bb080a) (w 0xff40008bf90102 0x39e07280090286 0x1f3c075c88f131d 0x3441fd80e70e4e)) (q (w 0x50c1fe800117f2 0x2fe404580e50012 0x10141fd800101a2 0x2ad2004c3fd0102) (w 0x22045c009080a 0x94c0fd81910d5e 0x10141b0826d0afa 0x1b429f40d18012))) (q (q (w 0x1b9c02b875d021a 0x2fe4077899908e6 0x3440008361115a 0x22c004840507f6) (w 0x7ec45a408b87fa 0x10141b040d1987e 0x15f4045800901a2 0x2444004826b080a)) (q (w 0x6b2045c4050116 0x16e40aa81790386 0x16ec2de85e30b1e 0x25c41078363016a) (w 0xa7414f809b01d2 0x26d42e0859f10f2 0x173c2e8875715a2 0x1ca4390863300da))))))))) (q (q (q (q (q (q (q (q (w 0xe9405f86dd0e32 0x26e000871d0452 0x24ea05ac0330035 0x438e40d18882) (w 0x39e33a803081cb 0x42617582f508f9 0x42e0b9816b0869 0x2baa086cb270ee9)) (q (w 0x212c165410f898a 0x4861348c70823b 0x1eec3f28cb50e19 0x1c52095c6ed0f92) (w 0x1f0c3fc87d11752 0x51e4e98380825b 0x1b720a7c8b71841 0x162c40c85a310a2))) (q (q (w 0x39607287330df2 0x5562c381030e65 0x55e1358c7d1111 0x113a04dc09b0df1) (w 0x41c09b415b8d36 0x6442638b7c82bf 0x1f9461e81d082cb 0x173c2cf8211029a)) (q (w 0x5b600087790ec2 0x43bc8ce315a1 0x5b4671813482f3 0x5e411487f904ee) (w 0x74c3bc8761017e 0x40f981f703ea 0x28143f2416d8e26 0x173c2cf8211029a)))) (q (q (q (w 0x43bc80bf0c36 0x186c114888a82ff 0x2bb43bc4195817e 0xd620dbc7130002) (w 0x1bcc05f81cd8392 0x16243fd8a3b02ea 0x5b40008779036e 0x1e43b087f30e26)) (q (w 0x2bdc3bc41b78ec2 0x76e3b087130002 0x9ac61f8559171d 0x5b40db81db05de) (w 0xb64026416d8f5a 0x96c26d894f0fda 0x2b5c01b81c10386 0x52c0a289d7035a))) (q (q (w 0x17440ea862310f2 0x5e403580bf0b9a 0x1bcc47c81070e62 0x1eac3a387130452) (w 0x43bc87ad0fb6 0x1fe417787cf0f1e 0x1360b687610206 0xb20bcc0bf1499)) (q (w 0x1de437981c9017e 0x5343c7802d8002 0x5b40048a050fca 0x1cc400087790ec2) (w 0x7245fe40098e26 0x1fcc00487ed0de6 0x1e3c3b082ef009a 0x20e2004c7cf02da))))) (q (q (q (q (w 0x1e3c3b086f300d6 0x2600487cf02da 0x21244eb817f0fd9 0x1eac01681c908f2) (w 0x1bcc00087790fb6 0x32142e8887901ea 0xb6671873107f6 0x174443c846f0665)) (q (w 0x112c3e0404d990a 0x25e43fc832d06da 0x1fec08183ef07e6 0xb43f981530396) (w 0x17342e788691106 0x1c4c6718731190a 0x1e3c3b087ad07f6 0xf22004c00902da))) (q (q (w 0x198c0808999012e 0x151c340402d9032 0x22080c173057a 0x230c00441539616) (w 0xb4c52286f282db 0x1f3c2c284c30fe6 0x54c3f680ef0862 0x279c379417f8012)) (q (w 0x6de05c88190b46 0x5fc0db8a8505dd 0x1c4a0bfc009031e 0x22b4177418f8a46) (w 0x76e07b87308397 0x1f3c40c85a30262 0x72c0a980b9089a 0x5fc4cf86470142)))) (q (q (q (w 0x37c3f9417f8f5a 0x9c0e780df9086 0x130c06f40278012 0x6dc177826b004e) (w 0x9e0a9817f0012 0x161206fc08b1615 0x76c3e741538116 0x289c379417f87f6)) (q (w 0xbbc40c85a302fe 0x6de2c2817f8116 0x5b20e5c0090986 0x9bc52f416d82fe) (w 0x73c3f981710ff6 0x243d681c109d6 0x248a0edc3150fda 0x5620f0c6d503f6))) (q (q (w 0xa5c3a983d714b2 0x14c43e087cf059a 0x17dc036853f061e 0x21840b687e502fe) (w 0x1c4c3c7898f0ba2 0xbbc0f081598e62 0x1c4c37980bf1336 0x1fb4101840d081e)) (q (w 0x63a0edc1db062a 0x1fec3e786d10b46 0x104443a89450e62 0x1fcc0ed817f0f5a) (w 0xecc065418f8396 0x2fc4cd858b0ff2 0x1fcc0b687130de6 0x1bca0c7c18f0396)))))) (q (q (q (q (q (w 0x148a0e5c713107e 0x11943e041db98b6 0x1044441839b0762 0x76c29183db0b9e) (w 0x2fc39887ed02da 0x127a0edc17f0e26 0x1f3c1f784110762 0xa44147817f03b6)) (q (w 0x9c0ac41db85de 0x103405f80cb109a 0xc543f6820302da 0xca438986f3058a) (w 0x72c0bf818f03b6 0x9c26381b6804f 0xa3c33f40098012 0x240008778804f))) (q (q (w 0x32e1fd83d88013 0x3a408b81191209 0x227c04d82290c36 0x1ae435988370b86) (w 0x26e1cd82290a9a 0x163c1ed80e31209 0x3c4010832d06ca 0x4d422580ef01e6)) (q (w 0x20dc4e9822b0262 0x20644db882f0d7e 0x1dbc38e88210b02 0x26c39c87690ee2) (w 0x17aa010c0010736 0x1b6c0a6809b8392 0x458586ff0086 0x11642c583b107fa)))) (q (q (q (w 0x10e38683b30e2a 0x245188cdf0e2d 0xe6c02187150e0a 0xecc38683ad0762) (w 0x119c257807c8087 0x10c38884bf127e 0x1c1449d83b307fa 0x10e1fe8a05075a)) (q (w 0x30fa03ec5b30db5 0x38e369826b03ee 0x1bf4387807d0e2e 0x230c2c284c10e22) (w 0x21ea03ec3fd0086 0x130410940e98696 0x15ac22b8711093a 0x45e38285490c8a))) (q (q (w 0x146c28e80e90011 0xeb41cd83fd022e 0x251438083b30e2a 0x16042d283b10e0a) (w 0x1f441086bf0d62 0x1c0421580430e1e 0xbf422140e980fa 0x2f412d80090afe)) (q (w 0x1bfc37e81831356 0x134c07780011186 0x24ec1fe80e90e2e 0x10c03e87010e1e) (w 0x2f61d88705128a 0xff405e858b19b1 0x3ea05ec3b30e2a 0x2884388831f0392))))) (q (q (q (q (w 0x1c3c46186fd00de 0x1c2403e87010086 0x1f61fe86db017a 0x2f636d8adb0df1) (w 0x1b6a074c51d0c89 0x10c3878989063e 0x1c341d9871508b2 0x7d428840fb80fa)) (q (w 0x1c541cd84510afa 0x1f430c870d0766 0xec438288750086 0x3ee38880fb0e2e) (w 0x147438b88751245 0xec41cd86a10a36 0xecc38a87110e0a 0x1f438680fb0012))) (q (q (w 0x12840be847e822f 0x27dc14d86270b3a 0x24b4085851f122a 0x21cc4f786a1130e) (w 0x2420a81170e02 0x1c442c5845901f6 0xe6c38587030df6 0x1c3c382893b05d2)) (q (w 0x1c5403e870d0086 0x75c5b840fb8766 0x1a9412f810b0a02 0x208443986bf125a) (w 0x1c5c2c3882f0a3a 0x1bec00484151582 0x1c5438687050e16 0x45e1f186f88217)))) (q (q (q (w 0x1c542c3842b0ad9 0x46408b845e8233 0x1c0c37d854904be 0xe6c382893b05d2) (w 0x161c41086bf0d62 0x1c34021870f0e02 0x45e1d9871500fa 0x2f65da80bd0e11)) (q (w 0x186438b81170a36 0x1f407d87010216 0x1c1449d80430e1e 0x45e1cd83b30762) (w 0x53401b82ed11fd 0x60c00086ff00f2 0x130c2bf86fd04b6 0x45c43a80270966))) (q (q (w 0xec41cd87010216 0x10c30c870f1276 0x24fc1d9807d0e1a 0x9e38283ad01f6) (w 0xec443a84b314a1 0x9c38280fb1276 0x73c17286fc804f 0xde00086ff0382)) (q (w 0x9dc27a825b1211 0x152422b86db006e 0x20a435886bf0446 0x1f4386839b1042) (w 0x1c141d680fb127e 0x1c5401387170b0e 0x2f400440378766 0x1c5c01b851b0a3a))))))) (q (q (q (q (q (q (w 0x1c3c03e8619004e 0x9e1d987150086 0x143c1a28031167d 0x146c28e8009176a) (w 0x1c5401383fd0e0a 0x53c2d540378c32 0x225c44a81c3030a 0x1c2c38186fb00de)) (q (w 0x1bf436d80010dfe 0x1c5c2c38581106e 0x1c54113870d0e1e 0x88c16480010dfe) (w 0x130c0e78a7c8087 0x1c241a1815a80fb 0xf6c1f08411167e 0x30fc12d856d0df2))) (q (q (w 0x1bf40a6820b03a6 0x10c2a5845700fa 0x208430586b10d7e 0x1c1400086ff0b02) (w 0x1c542c3802707fa 0x249438b80370e1a 0x1c5c2c3822c806f 0xde01b87010e2a)) (q (w 0x104459f834502b5 0xcc01b404387fa 0xc201bc3fd1442 0x2e4402180bd87de) (w 0x3ee0138705006e 0x1614261802f0df9 0x29b414b87090172 0x24fc43a895d0e1e)))) (q (q (q (w 0xff459f83ef01f6 0xbe01b8705004e 0x4240cf851f08bd 0x2c5c219847d0e2a) (w 0x218441589150aae 0x1aa434486610a36 0xbc1c9832d0786 0x2574387841505a6)) (q (w 0x1bec53682970586 0x24fc38680090e06 0xfbc384887507b6 0x1c1401383fd167e) (w 0x1be2017c0fb006e 0x1c3c2fe810981ee 0x3ec21087090936 0xff436d806d0526))) (q (q (w 0x3ee0138037005e 0x1b407d83430911 0x1b6c18a82910e0a 0xdc01783f50822) (w 0xff4510802707fa 0xde6068944805f 0x1c2207dc41506e5 0x116404d407180e2)) (q (w 0x2c2c38686fd029a 0x437f83fd140a 0x26e01787110b16 0x235407780dd0e11) (w 0x207438b86f9185a 0x1c3c38a858b02e2 0xbc38881c900d6 0x26c0178711063e))))) (q (q (q (q (w 0x274425c40dd8e2a 0x1be439b8709171a 0x116418f89890e2e 0x37400f88c30e1a) (w 0xbc388802707fa 0x1b6c38a809b0e1e 0x29b414b8ae68137 0x2f436d870901ee)) (q (w 0x1be455a83ef07ea 0xbc388802707fa 0x28cc38440bd8136 0xbc38887170b12) (w 0x37605e86db0df2 0x3744a281ff1579 0x1c144a18581106e 0x16241fe80270136))) (q (q (w 0xbc38880bd0e2e 0xdc018409b8db6 0x1c5c2c4863c806f 0xc5405e802f0e22) (w 0x9c04d86db0822 0x1854038409b87fa 0x173414b88bd0722 0x1b6c07a8a270d92)) (q (w 0xdc34c86f90e2e 0x1c0401383fd0e0a 0x34a01bc3150136 0x2945c3807194b2) (w 0xb341cb839114da 0x3d43648a3f052e 0xff437c86db1436 0xdc18a802f004e)))) (q (q (q (w 0xde04d87010002 0xbc01b82ff0bc9 0x1c5c2c48890806f 0xcb4406870907de) (w 0x22f41cb83910172 0x321436485cd052e 0x1b6c18f806d01ea 0xdc20883db0df2)) (q (w 0xbc388802707fa 0x8b2013c09b0e02 0x1c0401387150b16 0x9e01787110136) (w 0x24542bd849d1205 0x2d0c433866104b6 0x1c52017c18305a6 0x73c388858b007a))) (q (q (w 0x1c4201bc0270002 0x28c38a858b1432 0x248a01bc08b006e 0x1c340fd86d308d2) (w 0x261c48a847f082a 0x2c04387849d02ea 0x1c1413b8bb1047a 0x28e01b800904d6)) (q (w 0x1c1c0008037018d 0x7dc12a80ef0136 0x9ac0e780df1606 0x2960fd8b02806f) (w 0xeea01bc0370145 0x1b82051c4b9051e 0x253454640bd80da 0xa0c0c340dd82a6)))))) (q (q (q (q (q (w 0x37c581410b850e 0x14206fc1cf04d6 0xe943f787d103ba 0x2b243ae4051808e) (w 0x144004899908e6 0x2fe45288b8d07b6 0x37404580a3006e 0x2d840e78001008e)) (q (w 0x95407785350a72 0xde13580df03ee 0x294028c08b1431 0xdc13b8b010322) (w 0x734375403784d6 0x7cc35740a38f9a 0x2da052cbd9006e 0x80204fc375013e))) (q (q (w 0x29412a809f046e 0x1ad204fc26b0a6a 0x27c55a40a597f2 0x3e4478897a813f) (w 0x169c25586ec816f 0x1ac36d86f508e6 0x8a438640dd9832 0x216405b8c09029a)) (q (w 0x88c60a40b781ba 0x173c13b814d0b3e 0x2dc09a81c10b26 0x1caa05bc00101ba) (w 0x16842a484d70a36 0x7242e785d11022 0x1dcc09a84590b16 0x258c3bd86e10eee)))) (q (q (q (w 0x7c5fc80b7169a 0x27c01b826b008e 0x258c57c40b78002 0xdc04f8047169a) (w 0x167c63f40dd8002 0x4d457485cf02ea 0x30fa06fc079029a 0x8a456881d310b6)) (q (w 0x1f9c376870d00d6 0x27c13580dd01be 0xdc00f80b70116 0x1dda04fc00117f2) (w 0x30fa05bc7110186 0x22c51040dd867a 0x281401b80e3013e 0x1a3204fc08b013e))) (q (q (w 0x12fc2708c3f049e 0x60c19940df84d6 0x1c7437087750ece 0x288437340e3803e) (w 0x26412d80091182 0x402381070486 0x240204cc08b10d2 0xcb44608afb0a8a)) (q (w 0x105c28080db0012 0x146c2cc8671011a 0x96c4b081410b3a 0x173c44185cd0d46) (w 0x23604587d70276 0x1f2c0468be10485 0x173443480470132 0x60c3eb8177129e))))) (q (q (q (q (w 0x7c0c0800117e2 0x1f843d183ef013e 0x77a046c01f0306 0xcdc2d48267023e) (w 0x5042dc85990c2e 0x2343e581070486 0x253c1088a09029a 0x6040bb813b0ac2)) (q (w 0x7c0c187a30fae 0x173445e886906ee 0x1c3a046c5cf0b3e 0x2340a28c15044a) (w 0x7c0c185cf0b3e 0x8a42298194811b 0x1b04460409981ea 0x2340048047114e))) (q (q (w 0x14ec3d28cc10cf6 0x90c12d86a3029a 0x6a409785cd10d2 0x5dc0a285ab01fe) (w 0x1f5c4eb814b0276 0x8e45f881830f46 0x40a046c001003e 0x16242b28c930a02)) (q (w 0x21a43518243011a 0x3fc20b812f0b9a 0x4ec2ce85ab0ce2 0x52c0a281a902ee) (w 0x1e8c3eb89d7029a 0x7c11c8bf10306 0xcc3f5408d8002 0x1dd4083819481b7)))) (q (q (q (w 0x300c2fd40ff8002 0x3fa081c0010eea 0x3fe000877503ae 0x43ba82290205) (w 0x173c2cf80988207 0x1dd43968c17017e 0x1c3c3d187d70002 0x6943c580db1202)) (q (w 0x3bc0ca870e8133 0x28ec5428c8903a6 0x36e00087750ac2 0x1fc42c380330fdd) (w 0x5d43f5809901b6 0x36e13588428133 0x216456882230119 0xe3460180bf009a))) (q (q (w 0x694387872d0dde 0x1e8c3eb80010eea 0x16243f880db0f16 0x23604c84cd0dce) (w 0x2663da85870f61 0x36e37b85890de1 0x5140a581d911f5 0x1dda08bc20f041a)) (q (w 0x466000877d0b12 0x47e3da85890f51 0x694097c23701b1 0x1f642c487de829f) (w 0x2fe405f809a82a7 0x1fa40e48bfe82b3 0x53a0b6c06b0fee 0x162c3bd414f84d2)))))))) (q (q (q (w 0x1b4a0b8c0010eee 0x5d40a78569131a 0xc2447e83be829f 0x48c093806506be) (w 0x2bc078809d04ca 0x5042dc88fb0c2e 0x16240bd81830276 0x21640a581450b9e)) (q (w 0x17442d885cd0b8e 0x19603580bf026a 0x31241cd85030bcd 0x19410281170012) (w 0x21642e785c10b3e 0x29d405f806b026a 0x174380871f0dc6 0x1e1c3c0877f1926))) (q (w 0x4ec000814f17e2 0x19604681850306 0x83c0a68a210f11 0x22c09a85cf0b3e) (w 0x240400c806b0452 0x69401987010dc6 0x45e032808d0306 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,183),(1,132506990665904),(2,131950053294161),(3,163425616602532670644250820614),(4,1982578),(10,1080966727188471920),(12,1135043458022514746),(13,138554572283932),(15,1425454),(16,36057905843616694573881031557210382358),(17,127242025229758921382625287),(18,12617973809),(19,1761304),(20,8781686107067412504746),(22,70374851690515),(23,626471408301416524449914937370),(24,133605495619799),(25,2040049),(27,139102583742639),(28,1288152103604903950),(29,16980533468),(30,9187442421844166434945),(31,138555109154832),(33,73451135908181125438824642),(35,14362787926),(38,16616688732438838669024236502295650318),(39,8707854109071897878667),(40,16980517039),(41,1071953480082833547),(43,136355549028380),(45,157244794028046),(46,1117024661466521658),(47,1094498968694907027),(48,100061665476635),(49,1135035763588563019),(50,1080992562086797355),(52,235859875414030),(56,837769596652150930),(58,2454419176951112886146214660423705),(62,1135039612953886895),(63,12618608874393092939858),(64,1753174),(65,1121523864255873208),(66,37480832969659609377996834),(67,15973400662),(68,100956448244176647748976687),(69,2072799),(70,1053913238418612267),(71,1080992565643927606),(72,108203325485551235583762519),(73,1288168044376326158),(76,138555109695617),(77,14429937688),(78,127242468005662085500534803),(79,16980295867),(81,8855418989580529254422),(82,963870379037024298),(84,2176931999321182937102),(86,12766281942468254187640),(89,1243044626055733266),(90,138555176263708),(91,1080963973643952151),(93,14631256091),(94,12214255631),(99,100064148774938),(100,157233853874183),(101,120410617757850),(104,8892389116998349152450),(106,86746921329209985479163926),(107,8781713157805590659276),(108,131954013307054),(109,138554572283920),(110,9335133493863080485038),(111,76473450497731950462484635),(112,136343267500048),(113,8633913996093996580912),(114,16643923996),(115,1094496219915960474),(116,4612231017211802509372),(117,4243016879570331869206),(118,4612203964823819755545),(124,216198623455789070),(125,109412398879118454434881627),(127,70726625077493881803071513),(128,277330306792439746886575341625),(129,70726625077493879655489561),(132,6107127832),(133,129205704024239),(134,8634112154473641828406),(135,1094503917571063974),(136,16174686254),(137,14631256219),(138,122060556427459),(139,70729023217245818328539158),(140,138554572283958),(141,199027308986435),(142,601709890642776143012215996550),(143,138554572824705),(144,16308986010),(149,73148498570861344820232239),(150,103372308252102325328347224),(151,136905305325742),(155,252231818252861465),(159,194621209395299),(163,1932092624492707862),(168,76171477184620695640563726),(169,138554572284005),(170,1085438437085823004),(171,1139530566653665458),(172,102816551460887),(173,8486502191785355919569),(175,3357573164583170129945),(177,463919145969434638),(178,9298240006267967332527),(179,1504264404861640721),(180,1135043460169998426),(182,623994323835069286799552725009),(184,136355549028406),(188,2029358046731238055953),(196,163425616307353245215308726278),(197,32040223775792190040899594),(198,10994736881380184383498),(201,1135039055814803482),(208,139104932765880),(209,40686628233238),(211,4612203994514123972650),(213,11142090152090762821673),(227,414381199000289302),(238,16643981327),(243,157242377068598),(272,8486340043496535490607),(286,16980476089),(287,31131869222130632009891854),(326,139104597401805),(341,8486339999518016634922),(343,126457260597382),(345,4243165518152532975638),(346,891425031574052344718489354278),(348,139104932987114),(349,136905507078374),(351,846816880043501910492797386774),(355,136903225057464),(357,1058448728716075162),(371,8634076146023963771018),(376,112443752373287390525800498),(377,34714767393885933500583382057903757640672481845282),(380,463918595341410326),(381,72544035498877165318299690),(385,8929291606847599067341),(389,1139543209426755758),(401,16912449551),(409,2176931999321182937105),(414,1139542662825083059),(416,9187573047676253159636),(424,8966117539901095764115),(425,599232500440088166436014022856),(426,12550815914),(427,599233709365912283561411625098),(428,216198623455789073),(432,16980345011),(434,120960977617050),(437,16174997679),(439,995415928736506050),(445,1094477526070411414),(453,16712081454),(455,157242376814606),(458,8634058113475592798222),(462,76171477306280565729444016),(471,1121515618656944322),(474,9187478466036227449016),(479,14942313105852063088706),(480,1094503917571096746),(487,16308986026),(504,1139532216458084546),(507,16980517069),(513,114852675792881974466011165),(527,8486502191233452327059),(528,16242229475),(529,16242262243),(539,601709589444483044662576472214),(543,8892375605650314936494),(545,1094495670428688586),(548,990912328974688403),(551,8486502191785355919560),(558,9335110971468977643675),(564,9335137995815655063728),(566,73450914547251691101159618),(570,9150666051479267565734),(572,1360149213027319825),(582,15906463915),(584,157244794028054),(585,138554572742785),(591,76473487368719694414119116),(602,981884781506158646),(613,1040455772025512102),(616,9335174031211019157688),(621,9335137998012866330800),(622,13355960682153648021546),(625,4243142982560129671197),(627,1135033564296913017),(629,130307833077937),(643,16309305533),(644,9150638968851158327395),(651,73753441181594520896553131),(657,1288079524898250777),(660,12550865072),(664,43985162911761),(692,138555110064257),(696,13087326224),(704,3539072),(711,14351864145614343323654),(712,1135033564296872024),(718,1842027226129039394),(719,3449143),(720,3481969),(721,3514655),(725,1747451633954258978),(729,563012083009314833),(730,15503909039),(731,1787984030600593442),(739,3416349),(750,3187043),(755,136903761952962),(756,136905574047928),(767,8191345281055344517259),(773,3547447),(778,1094495120471548102),(780,15705358563),(781,157233853972505),(782,2028466291749516060052333485178886),(785,252231818252861462),(786,8966176092743834116266),(788,1932092074401251350),(795,16712098024),(797,1288079527045947421),(799,3514703),(805,1080944184179867760),(807,1067475172176052429),(808,4722848424660730306640),(810,157233854144537),(813,136905574170808),(817,3514715),(826,1094495120404332698),(828,139104060350652),(829,503638508511097502809358322311511610294306),(834,13651153631026661179442),(835,2973999),(841,391843957598208014),(848,544999334170386520),(849,3416435),(850,3449203),(859,133605831172311),(866,1292565532004139034),(874,139100771778736),(883,1117024664687747178),(935,71939720181062681064751242),(942,1117024663614005338),(945,1288165845084602459),(1023,1288161447038025775),(1024,7158178969948368552070),(1028,138554572283928),(1033,1062978719843737770),(1034,8523382168583801094294),(1036,3506304),(1038,2351232),(1039,8590114830),(1040,3383424),(1043,18136064257741206342279182),(1044,576527280542253112),(1045,3481959),(1047,563016481593032760),(1048,130857723322563),(1050,76472601564659003238572083),(1051,3547423),(1053,11142297321521979711530),(1057,1139547611030438076),(1062,999917328803635350),(1063,216198623455821838),(1068,216198623187353614),(1069,16175161566),(1071,12550873242),(1072,3481935),(1073,19194404878),(1076,3416379),(1081,3440768),(1082,139103053611202),(1084,3481903),(1089,3449175),(1092,1139530565042978962),(1097,819735405792378934),(1099,4722830383871055749134),(1100,3547439),(1103,3416445),(1105,3800425643781877055505),(1108,1949911),(1110,139100771729562),(1112,122060220686486),(1114,132503769120943),(1115,14351864157160289263626),(1118,3416411),(1120,1139547611231649980),(1121,15503966383),(1122,2029353540382831616014),(1135,9150670558927857172656),(1136,126456320278555),(1137,15772344495),(1141,3394610782212584554510),(1142,1288161449186115696),(1143,8486484158686758821927),(1146,8633918497494601515146),(1149,264949393987743655112111964166),(1153,13355929156955450859567),(1155,1071985919098314891),(1160,139104396075228),(1162,3481963),(1163,11585073225236054728730),(1165,3416427),(1166,284758853980834193189330411567),(1169,139104597278907),(1171,136903963369680),(1173,8191340775257029165206),(1174,3449191),(1175,129207314784410),(1177,1117024664419311718),(1178,8191327264458147061907),(1181,119311441690818),(1182,72846525446946367144100034),(1183,132505379938498),(1184,833196170988953614),(1186,121510733349058),(1189,1914056233065988110),(1190,16040878255),(1191,2028404386284037923462673126735878),(1197,8966117539351138853014),(1198,76473487400253688167137481),(1199,133605831123122),(1200,139104597270716),(1201,100067235512335),(1211,3210003717241516040217),(1213,252231819058135054),(1214,136905573990589),(1217,1139547611231772903),(1219,3473536),(1222,16443203754),(1223,157234122432534),(1224,8590319642),(1225,157236001693713),(1228,8590147606),(1231,873796744135131270),(1232,1085464278964977830),(1234,157236001693743),(1235,8670969634171383144587),(1240,70374851567638),(1253,8486502191235264069766),(1256,130307027828941),(1257,3514711),(1260,9335174029561080512725),(1262,576491542320398358),(1264,16980541660),(1267,19193315345),(1274,16443203738),(1279,1139547611231781084),(1282,15772475614),(1284,1396163716999209010),(1285,102816082509963),(1290,40686628061198),(1291,999920078253408331),(1292,16175055023),(1294,1558314197728321565),(1296,16175128798),(1300,70374851321870),(1304,1139539912569716930),(1306,282281160218219458583758716934),(1307,1949913),(1309,139100771729578),(1310,157236001693710),(1313,4722911482202137485337),(1314,62127373238289),(1316,8590147601),(1319,1558314196654506013),(1320,139104060407995),(1322,32644945066119525420056590),(1323,255045873673460613462607675402),(1330,16980476124),(1331,188030850195478),(1333,114852675792886373922201692),(1334,73148203422957272563351750),(1338,1080966169043017775),(1346,139100771664026),(1348,12550750362),(1351,73148203431966121018425546),(1356,8633923006042299809963),(1357,60149879271389650554228605364526710818),(1364,16980050096),(1366,109420847483397314911485994),(1371,12618090910408166268950),(1377,139104932790456),(1381,1139547609755230402),(1384,252231819058159630),(1386,139104530301116),(1391,1139547611231772898),(1394,1071985919098724522),(1395,62127104802833),(1396,211692274780913678),(1402,8590319638),(1408,12550873258),(1409,1139544862251368636),(1413,15772401839),(1414,9003105614084372316335),(1417,8818512056613516525702),(1418,166038134448170),(1421,8670987648018593210506),(1425,9335151512113303224497),(1429,8191327264458147283090),(1432,5838921751),(1436,9150670557826466250928),(1437,139104932954299),(1440,1139544862318485692),(1453,8781704123664945242278),(1456,134705946517679),(1464,30225248662408704074989592),(1473,1630361895557619754),(1474,15503941807),(1475,120960977551514),(1483,122106119917489474559557661),(1486,1117012562744901725),(1488,131407546204387),(1490,9150404784419448447030),(1491,981896331814985898),(1493,1117010367546597430),(1494,1121515067021918378),(1499,1094495120471548039),(1506,103367622207080622914215958),(1512,11437499272096421175318),(1514,70373710807054),(1515,1094495120404078731),(1516,16980582641),(1517,14630215707),(1519,3039519),(1526,16175194158),(1527,14361747479),(1532,14362787863),(1540,9150620988537844391975),(1544,183623408468015),(1547,1288061932712206361),(1552,19193520150),(1555,1990851),(1558,157233317101585),(1559,9335169524304802873450),(1565,1914089222441812010),(1567,1053945679448522926),(1570,16174702767),(1571,2213875024314650247182),(1572,16712098008),(1582,139102986404016),(1585,13872496542763753201720),(1588,14631002247),(1591,13208337187767973240879),(1592,133603280773274),(1595,111829881506892948957519927),(1596,65889777961274712713953320),(1602,157234122432526),(1606,139104597442794),(1608,94909975115782902760013871),(1610,12482469904),(1613,139100771663923),(1617,1288077326143430681),(1636,1090000315997306989),(1652,1288161442340200495)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576592 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x2b44093c1d306a9 0x506035811702ea 0x53e08b8175079d 0x30243f384150569) (w 0xce4043417d8002 0x23ec05780f1013a 0x70442c814b040a 0x5f4260826904ee)) (q (w 0x4399814f0012 0x4d42e7892d099a 0x45c111822900d6 0x5ec2ce868300ca) (w 0x4ec0a08225011a 0x3042043c0650066 0x218404ec27904f6 0x326c56840af8ba2))) (q (q (w 0x5062c382290fbe 0x21c0a080330fb9 0x4d4057806502ea 0x192043c11700d6) (w 0x161c38a40af8066 0x26c04f41418e2e 0x45c04380af0282 0x167c070820c810f)) (q (w 0x74c07781310b9e 0x26e51d8a8517b2 0x21c04d8033007d 0x21e0328175022e) (w 0x22a458080df0da9 0x161c3be809f150a 0x1d9c00080330ef6 0x564043409b8002)))) (q (q (q (w 0x2340c180650136 0x1c0400081a502ea 0x19404d8087017e 0x6940ba808d0306) (w 0x22c591858480cb 0x161c3bd408783ee 0xd6405f808d8efa 0x40198141007e)) (q (w 0x70403280870137 0x2be2c48716810f 0x11c06fc0bf004d 0x17d42cf8a09041a) (w 0x386000806b035a 0x21c08bc1a503a1 0x2ec362805a810f 0x72456887108263))) (q (q (w 0x9da070c0e100d6 0x21e043814f83e6 0x5040358ad10119 0x36a0bec001007e) (w 0x5f4019811901c2 0x2fc0138bf881c3 0x1fa42c487e282fb 0x60e03580da82ff)) (q (w 0xaaa046c0010119 0x7d40434187847e 0x5560aa8734810f 0xfc0a6806b1189) (w 0x63e0198141011a 0x6563f485870fcd 0x6a603580f5104d 0x1942c381410e66))))) (q (q (q (q (w 0x6401f808d04b6 0x1cd20dbc2690066 0x6404681410352 0x9a4019803f036e) (w 0x1fc20d4c25b00ca 0x75c2c387df1536 0x23403280191922 0x127461f81b7827a)) (q (w 0x7140e18087034a 0x4d42e6891b10d2 0x72e035808d017e 0x32440db85870109) (w 0x13c418a830f187e 0x21a448d88610396 0x130409a85cd0ba2 0x65403580bf027a))) (q (q (w 0x2340e181c501c2 0x26c111803f031e 0x69413b80330282 0x6a4266808700ca) (w 0x38605f8700810b 0x4f63f885870fdd 0x19404281c10135 0x63e454809e810b)) (q (w 0x10540d8868708fd 0xc405241a9829a 0x704297803b12c2 0x29604280650002) (w 0x2ba41ca88eb11dd 0xcb42348bf900f2 0xc404f8513050a 0x14bc01d896107b6)))) (q (q (q (w 0x21404380650002 0x3174042403b814a 0x1e0407e802e814b 0x1e6c39181971476) (w 0x21c0d280110f4a 0x3fc38740fd810a 0x1334083802f185e 0x2472017c08517b2)) (q (w 0x1f443e487090452 0x4017876f0f96 0xbe24e808517b2 0x1d9c3c480790351) (w 0x11a40178c3f0f16 0xf6c1f7857301fa 0x1940d28001014a 0x24042849d010e))) (q (q (w 0x40c387402f8076 0x2145ec84cd185e 0x1dbc32a8708814b 0x246c2d180a51206) (w 0x1e40d685f30bf2 0x127400480650002 0x29601781c10076 0x104449d8539093d)) (q (w 0x22c1f7811512c2 0xb4c0378a5481fb 0x2943c587850dc6 0x7042758c3f01fa) (w 0x69424e84b3005e 0xec042808700ca 0x6b403485f8805f 0x8f413b81c100f2)))))) (q (q (q (q (q (w 0x30fc032857f07de 0xbc0d28087010a 0x24d2017c08504de 0x27c456888902ae) (w 0x127411e403b8b06 0x3bc456406984ee 0x1b840e4884f01c6 0x1940d280010eee)) (q (w 0x28a042c02f010e 0x12040d882d30412 0x29d448d88790262 0x16c42785cd0ba2) (w 0x28e01780650176 0x29613b81fb12c1 0x28c3f584790ddd 0x21402d85d110f2))) (q (q (w 0x30fc052806500d2 0x16e0d2802f010e 0xe3a034ca991475 0x3843b340858002) (w 0x70405440a38002 0x21409a80a300ca 0x7040d685f90b46 0x21c02d806900ca)) (q (w 0xbc08b405b834a 0x32142c4878c80d3 0x1faa042c01b0126 0x212043c7f10b12) (w 0x2ba42fc81590b46 0x46403280010362 0x124c13b4085805e 0x16e017805b00d2)))) (q (q (q (w 0x1e340eb81d51469 0x5340a5813904d2 0x1a616b87a70232 0x1a412082690f19) (w 0x96c032848108fe 0xbc48d8869010e 0x17740248aac80d3 0x9042d5894f03ae)) (q (w 0x1294134878d048a 0x1943d387f700d2 0x21c0a9805b04b6 0x5340a581450272) (w 0x246c434802f0232 0x168c32a81188093 0x72438b81ad0bf2 0x36c03280490b12))) (q (q (w 0x7243ff4049805e 0x1242f985cd035a 0xbc032800101b6 0x2dc06180ae805f) (w 0x212024c1190002 0x1e402d826f005e 0x16e07a86c4805f 0x309c4608acb1891)) (q (w 0x1a62978c8c80cb 0x2163c685890f25 0xa2c1fe83b3089d 0x19ec0044087850a) (w 0x1a8c02681771306 0x5342e687010e1a 0x28f42c4809f028a 0x1ac0e480f910b2))))) (q (q (q (q (w 0x1c44404804717f2 0x9c37d86db0df2 0x437f87030e16 0xcc29d802f08ee) (w 0x14045ef8c16809b 0x28e502802e8127 0x75c0c6804b061d 0x19c434182b5027e)) (q (w 0x8442db859d0bda 0x70c2cf892d10c2 0x17443a28005038a 0x162442c8ae90b9e) (w 0x2fc0b6814d026a 0x54c06d818302fe 0x4ba002c02f08ee 0x29601981a504d6))) (q (q (w 0x2a60008a750441 0x1e422789410769 0x1405280a903ae 0xcc051853b009a) (w 0x20a057c3b30012 0x29b414782c31282 0x2a40eb807906a6 0xecc4ec80870012)) (q (w 0x140528065015e 0x14ec019804d0146 0x2e1c038884c8107 0x15fc2588487052a) (w 0x20c1f7834d124e 0xecc04389d9015e 0xbc05280650002 0xcc02680a3000a)))) (q (q (q (w 0x88c34940718a76 0x11c03c81a501b2 0x19400481d700e2 0x1405280a90002) (w 0xcc051853b009a 0x102c2bb897c80cb 0x1bb44708a4480e3 0x126416682f90fc6)) (q (w 0x20e01784f70842 0x75c0418175030d 0x14ec00289ff0012 0x2fe402380790152) (w 0x58c09540838002 0x2b7c547897d0736 0x20c5d084870aea 0x294000804717f2))) (q (q (w 0x68412d802f00f2 0x28c002807104e2 0x20e29d8033009a 0xcac210845d125d) (w 0xb1c624815b06a6 0x1c404189270766 0xbc03282710342 0xcc02680a3000a)) (q (w 0x1362002c5850a76 0xc1c04482cd1992 0x3d40178a4515ce 0x1b840e4833302ea) (w 0x13600087730ece 0x149c14685e71891 0x136216804c80cb 0x1940268a050ee5))))))) (q (q (q (q (q (q (w 0x17442d0887910c2 0x258c0528767190a 0x1dac3bb81190e3a 0xbc0d28001000a) (w 0x22c24940058066 0x9da026c033000a 0x1342f481d103fa 0x160d28033000a)) (q (w 0x2e9c5e28c770f21 0x2b9424b80090826 0x9cc04d81750c4a 0xa3c2578b390382) (w 0x5a40468583005e 0x173435184090282 0xfec01c85cf1106 0x1e400083fd008e))) (q (q (w 0x53a026c08b0ad2 0x24f4274895f0a0e 0x420e843f01ae 0x1962c1802f034a) (w 0x5445e28a4f0e65 0x1340324071866a 0x22c1fd80990ad2 0x228c0808622809b)) (q (w 0xf1c19782cf1812 0x1ccc5ce80f7149e 0x23400087fd0fba 0x6542b484cd02d2) (w 0x1340ca8c6f09ce 0x24b453380710012 0x17342e788bd1106 0x11c0a08039007e)))) (q (q (q (w 0x23400083fd17f2 0x22c03c83fb02d2 0x5e401f4039800a 0x11a026c08d0382) (w 0x2414f83c10086 0x12c0c681d7129e 0x1034298830f059a 0x11dc0008315081e)) (q (w 0xfc04680990ad2 0x4d42e8886102ea 0x65414b810e8087 0xd421a81610046) (w 0x253c004813f002e 0x14a400c818103ae 0x19c402184f308ae 0x1f742db859d0bda))) (q (q (w 0x83c11182290f5e 0x4ec2cf892d0422 0x7140e18ae90b9e 0x1ac05f804d026a) (w 0x50425f803f02f2 0x6940008569011a 0x8e002802f08ee 0x25840b8815f0eb9)) (q (w 0x9dc11181fb1682 0x136a01ac26f005e 0x5c2021c05d0f02 0xc2c11180ef026e) (w 0xd402186d510be 0xd6137802f034a 0x136c021c58b0e21 0xbc01a87050e2a))))) (q (q (q (q (w 0x257201ac26f000a 0x19e41f78875127e 0x12b4488883115aa 0x8c137802f097e) (w 0x13619681468097 0xd40d2804b03a1 0xe442d40238046 0x28144994035805e)) (q (w 0xe40118171029a 0x160028035005e 0x352011c0430e29 0x260c268402f81ea) (w 0x14028801e806b 0x7ec28b8ad48073 0xcb402981b90332 0x188c0a183db038e))) (q (q (w 0x75c00481d301ee 0x173c2cf820d00ba 0x31741f7875d0a46 0x2fc13b822300ae) (w 0x5c4002801f0046 0x253428c40438072 0x1740eb80090086 0x3dc1ed81c7065a)) (q (w 0x173c2cf820d03a6 0x31741f7875d0a46 0x2fc13b822300ae 0x5c4002801f0046) (w 0xec45440438072 0x8340e98043006e 0x2fc29185cf0b3e 0x5c401180570eba)))) (q (q (q (w 0x317420583ef0072 0x1400f82770446 0x6d44c68b02806f 0xdc0e7818f098e) (w 0x24a01cc005003e 0x146c00481d7082a 0x2c0c373806900ae 0x5c426484c71266)) (q (w 0x73c01c805d0046 0x1614002801f006e 0x37c5f740238116 0x8c5ec8842806f) (w 0xee11b80228073 0x10e19a80bb038d 0x31e402080b10249 0x13640cd83210316))) (q (q (w 0x21a42d08247122e 0x17342e882250b8e 0x20d45ed8ca309c6 0x1f3437587090e4e) (w 0x11dc02187850f8e 0x9dc01a80090382 0xe40118bd9000a 0xacc3b340418226)) (q (w 0x11c415880410ede 0x27c5fc855f08ae 0x22a42058a05008e 0xd400484c70116) (w 0x8c5ec8005003e 0xf6c2bd849d0002 0x2b0a01ac0390afa 0x14d401a4039875e)))))) (q (q (q (q (q (w 0x258201ac03b0046 0x8e01a80230a6a 0x2c32017c02f182d 0x9bc011403583a6) (w 0xee5c280ac8047 0x90407a81d702a9 0x17344348569188e 0xdc01f806d026a)) (q (w 0xea020c023011a 0x75c11480090782 0x1ec108820f00aa 0x26840dd815d0286) (w 0x6402081750052 0x73c000825b04d2 0x1400f85690986 0x167c2e688bd0282))) (q (q (w 0xfc03681350b9e 0xa6011808d006e 0x2f4424585110011 0x7ec622801916b6) (w 0x88c10781431342 0x173c2cf8029116a 0xdc01f806d026a 0x15a40e784c3011a)) (q (w 0x66002801f0046 0x4f423f84130995 0xac00c8191073a 0x6f4029817500f6) (w 0x88c10781431342 0x73c24e8029116a 0x1400f85690986 0x173c2cf85cd1236)))) (q (q (q (w 0xdc01f806d026a 0x237a00cc023011a 0x73c00c80031442 0x1400f85690986) (w 0x6601980038046 0xf405a80eb0109 0xecc00480370053 0xc000855d0c6e)) (q (w 0x6401184930232 0x7a015c005003e 0x2fe408c80050052 0x6400180010766) (w 0x2e141a040298046 0xecc1db80290012 0xac21e8005003e 0x462014c0030286))) (q (q (w 0xae011801901d6 0x2d4015898d0109 0x31242ad8009006e 0x124c08c81430052) (w 0xa600180190046 0x4019c8a90079 0xc002801f0992 0xbc423d81928077)) (q (w 0x9742ce867b0d5a 0x3d40768917048e 0x10b40a980030a76 0x2401d808503ae) (w 0x8c00c88090232 0x25ec108816b0272 0x173c2cf86a303ae 0x19c64285cd10d2))))) (q (q (q (q (w 0x4642648029037e 0x2401d80850036 0x1400f80230032 0x8c00c8119006e) (w 0x1324249865a8053 0x1400f80030a56 0xa601180190052 0xa400c82bb0005)) (q (w 0x21407685908077 0xe6c1d98809007a 0x6c08c80030002 0x8c00c8005003e) (w 0xfe01d80090052 0x64249855d0005 0x1fc2020c03f0046 0x1ab417884151026))) (q (q (w 0x1a8c48b825d0b3a 0x173409c814910d2 0x263c07a802b01da 0x54c001853b03ae) (w 0x1084004817f0036 0x11c414784bd0076 0x1400f80290082 0x6408c80371012)) (q (w 0x2eb404240298046 0x8c24980030052 0x22014c019007e 0x14a46248085005e) (w 0x8c08c80bf0006 0xc13980b51012 0x263a015c0230926 0xa40ba81d700b6)))) (q (q (q (w 0xbc0198084805f 0x9dc0da8c490012 0xa401b80b50002 0x1400f80030056) (w 0x8c24980230232 0x25dc042402b8032 0x9dc12d803d0036 0xa40ba8005003e)) (q (w 0xc4048001008e 0x28dc01540338046 0x66425b804e8077 0x102c207803d140a) (w 0xee431b8471080e 0x40e7811f0bce 0xc0118005003e 0x832014c02b0052))) (q (q (w 0xcc1118553006a 0x1241c186570c16 0x5fc08f8119053a 0xa401d84c90986) (w 0x1400f8001008e 0xac1cd80030046 0xa601580030766 0x641d984930065)) (q (w 0x6601580030046 0xa4004802f0035 0xecc02380490232 0x73c00080030056) (w 0x8c002801f0032 0x7c00c81cf010a 0xecc01e8023000a 0x1400f80030056)))))))) (q (q (q (q (q (q (q (w 0x1640e80038002 0x207a00cc0030b01 0xb9a00dc00303ba 0xc524402387f6) (w 0xae001881e8053 0xe2017c0031321 0xae459d809f0962 0xd2c0044033846e)) (q (w 0xe62898008806b 0x152201dc4f70845 0x142c004403d8006 0x106001856a807f) (w 0x22021c0030ad9 0x13dc21040498cea 0x13e00189dc8097 0x20a2028c0031041))) (q (q (w 0xc43940538006 0x15e001881880ab 0x266202dc003130d 0x1854004405d8006) (w 0x1a635b800880cb 0x22035cb0d0011 0x2f5c0044071976e 0x20e0018bd480f7)) (q (w 0x225a042c3510011 0xc57a40878006 0x22e23680088113 0x26c2046c0030805) (w 0x13dc18140938006 0xc601880088133 0x2204dc4430011 0xc17d40a398e2)))) (q (q (q (w 0x2a627b8356814b 0x22056c4f7093d 0xc51440af9892 0x2d600186508163) (w 0x2205bc37b0011 0xc06340bb886e 0x31e0738008817f 0x290a06ac00314d5)) (q (w 0x17c00440d78006 0x366090800880bf 0x2206dc4f70259 0x256c00440df823a) (w 0xb6001802c8013 0x30ea001c0030041 0x1dca010c05b082a 0x22d401081b308ea))) (q (q (w 0x5d43ba803b0daa 0x12744c68b6103f6 0x86135892314a2 0xf941f183bf172d) (w 0x5cc06a80e908c6 0xec03e87768077 0x1da439c87710eea 0x10201dc4570efa)) (q (w 0x22d4277825b093a 0x49c2804041839e 0x64402081650826 0xf422b803b098e) (w 0x88c35886bf0d4a 0x2e94417805100aa 0x1c741cd80210efa 0x861d9877b0816))))) (q (q (q (q (w 0x1dbc22485ff1125 0xee1fe89630162 0x3bc23c81751511 0x6401787771132) (w 0x1b8400f88a90982 0xfdc06e40418042 0x1a03eca3104d6 0x30b428080f301e2)) (q (w 0xf422b80d1021a 0x1ac42d186a50eee 0x14402b80550d42 0x5c03e877d174a) (w 0xec41d6803b0dc2 0x1dac3b487391276 0x102c11c871d0736 0xecc3bd8021003e))) (q (q (w 0x79a003c0410ee6 0x1c3b380570b46 0x1d9a00bcbf9000f 0x15c2d1809f131e) (w 0x8600b80070e3a 0xcb41b280ef00b9 0x1dac2f383ed0702 0x15c4e98ab70ede)) (q (w 0x2fe400380470736 0xc37f403b800e 0x2adc01d877b174a 0x1df402b89d3002e) (w 0x1c023839b0042 0x2adc44180548007 0x5e0e98038800f 0x21a010c82b00b5)))) (q (q (q (w 0x3dc017403b80de 0xaa40458618807b 0xff43b58399054e 0x172020c069006a) (w 0xf5407780410172 0x1d32020c3fd006a 0x111403380790e9e 0xb7415780bb142a)) (q (w 0xa5c1608371052a 0x29c1cc80090072 0x10444980850142 0xf5416680ef00b2) (w 0xd41fe876b0136 0x146c00b404180d2 0x1043b5836e802f 0x2341f7877c80b3))) (q (q (w 0x263c24e85cd113e 0x1ec3b3871d092e 0xf340508893134e 0x2e4038804107b6) (w 0xd41fe80590012 0x173444f804280cf 0x37c3b3898f04c2 0x1c743be81a30e9a)) (q (w 0x267c01c851b07de 0x19c02482cd05c6 0x1041ed80350ed6 0x2e4032829700e2) (w 0xe61fe80590012 0x1a430c82a51289 0x1dac020805900ca 0x28459540398072)))))) (q (q (q (q (q (w 0x111430c848f018e 0x16403280090072 0xff401a80690082 0xd631480568013) (w 0xaa01cc1c90075 0x334533403b806e 0x18fc04e40418f2a 0x2cc401a404380ae)) (q (w 0x9e451083fd0f2a 0x1b4372404984fa 0x299c32988610626 0x1e5413d8279019a) (w 0x8421c405986d6 0x9e402c8751029a 0x86024879f04fe 0x102021c0430ea1))) (q (q (w 0xc34267811b11c6 0x24b443089150866 0x9e402a805b1106 0x1e7c021827f04f6) (w 0x102010c0210f4e 0x274c02180210b6a 0x43b4402180ae 0x41409940218042)) (q (w 0x33c40a404180e6 0x2992021c41f069a 0x186c3884049891a 0x1ddc07780570b46) (w 0x5447a40598002 0x15c2d188ec802b 0x19440a89ca80cb 0x3c009899f00b2)))) (q (q (q (w 0x1961fd80ab0016 0x3c009899f1255 0x2ac02c83fb0016 0x15c2d189a480cf) (w 0x1efc0f58777003e 0x2ac00782e71616 0x19c03283fb00b2 0x3c0f5801480cb)) (q (w 0x9640ba80a4802b 0x1641ff88150086 0x33a43df4043834a 0x168c04480b90086) (w 0xb2c011404380ae 0x1640078043003e 0xb2c674801e801f 0x168c007834d0f7e))) (q (q (w 0x1bc2021c05900ae 0x33402b85a313ce 0x1efc02180150eee 0x19402c800f069a) (w 0x1c4460b872e801f 0x43bb80570b46 0x172007c00f0f1a 0x842c74015806e)) (q (w 0x16601081888087 0xbca032c02114ad 0x8445b40678042 0x86010807480df) (w 0x5e0298017009d 0x79a029c00117f1 0x67c02c40718002 0x1d61698b8308fa))))) (q (q (q (q (w 0x51a03dc0ef005d 0x35c027805709f6 0x16aa027c2290186 0x34c458406f80de) (w 0x43b5407d87fa 0x20e14e8082810b 0x6aa045c0e50e5d 0x14c049408d82de)) (q (w 0x168c060849080a7 0x27d42ad409380ae 0x279c375409b90be 0x26e077809a813b) (w 0x6a040c3fd0101 0x6e04083a50182 0x24e1fd80930101 0x30404dc09b00b9))) (q (q (w 0xe6c00d80930102 0x2eac31d86f88037 0x1c1c02b85a30002 0x6c1fd870907fa) (w 0xff402987008127 0x6e00d83fb0e12 0x6c0008bf90135 0x6e1cd83fd0126)) (q (w 0x36c5fc804f057d 0x5a027c05713a6 0x5e1148057009a 0xfec0408001009d) (w 0x1d8a026c3fd0036 0x1f4400080570b46 0x18402e404f87f6 0x1341fd80170ede)))) (q (q (q (w 0x2fe400d8081009e 0x1c2200bc3fd0002 0x42402e404d87f6 0xff40008bf9002e) (w 0x27200bc017009a 0x6c0038019106e 0xff45fc83fb008e 0x101c05740078002)) (q (w 0x1bb2003c017000e 0x288200bc7731326 0x1c585401b800e 0x7c0038a18809b) (w 0x14e003885a809f 0x7a030c0071409 0x1c2c2404d809a 0x7c00388c28103))) (q (q (w 0x26e03b80c88127 0x27618d83170c39 0x285a038c0710ecd 0xa5c1528c1107e2) (w 0xdc03840a1800e 0x1744f38c9480e3 0x168c03880570b46 0xe5a038c00100ae)) (q (w 0x1c1cc40a5800e 0x2ae00389d0814f 0x262057c0070c9d 0x1c0544099800e) (w 0x2a6263801e800f 0x7a058c191003d 0x282c00f40bb836a 0x30e589801e8183))))))) (q (q (q (q (q (q (w 0x7a063cb1b003d 0xdac00f406b80d6 0x33e085801e8193 0x29a00fc801003d) (w 0x279c37740a78172 0x34e11c807081a3 0x1c2019c03300e1 0x9a403840d59512)) (q (w 0x2c6058807081b7 0x1c206ec25300e1 0x9ac03840df84aa 0x38e124807081c3) (w 0x1c2072c24d00e1 0x30403840e790be 0x16606980588183 0x1c2063c0c700e1))) (q (q (w 0x222403840eb9476 0x28e051807081db 0x1c205bc0b700e1 0x364038405f80be) (w 0x3c6456807081b3 0x1c204fc09f00e1 0x7c03840cf819e 0x1c60698074803f)) (q (w 0x25404b810d0a09 0x2e9427f4075818a 0x1f9a04ac10d0efa 0x69c3be40978a12) (w 0x7f403540c58ee6 0x13743b7406b81c6 0x13743e640d38ee6 0x241c06340e38fc6)))) (q (q (q (w 0xcf406e40a98152 0x2a406080c681bb 0xb601680708153 0xb2025c04b0151) (w 0x1fa43f88063082a 0x20dc020805b122a 0xd3401140198032 0x30406a80b1003e)) (q (w 0x2b40558a64805b 0x244377404187de 0x28f400b816703ba 0x20ac02b863f0b46) (w 0x254027800f00b6 0x1a9403f839b0082 0x154196834913a6 0x2c400f802300ae))) (q (q (w 0x35401680470182 0xfbc0248b86801f 0x1bc407486f6802f 0xdc4f380d10dea) (w 0x39c13b401f84b6 0x22a405d801f005b 0x1a9400b80950192 0x15c02a832d0b46)) (q (w 0x3540588023000e 0x1e060800f0016 0x1c040806b0145 0x7d419e400781aa) (w 0x1c025804f01e2 0x1f4c0d387ca8017 0x3ec376400f8f92 0x26c06889e70032))))) (q (q (q (q (w 0x245402b85a3006e 0x2fb41ce401780b6 0x3e00787cc8033 0xdc068801701c5) (w 0x245402b85a3011e 0x12c0ba800f00b6 0x5e0888018801f 0x1c025800b001e)) (q (w 0x1df2003c0d901aa 0x1dbc3ba871d143a 0x1dd406287768017 0x9c06b8096801f) (w 0xcb41cd800309fe 0x12e404c80af0156 0xfbc581857f0a36 0x1bb200cc0550d4a))) (q (q (w 0xc8c37886ef034e 0x6400a800e803f 0x5d4077804f0033 0x8e058800701ca) (w 0x17401b80d30ee9 0x2c402d89150046 0x8e00380ef02ea 0x8c1f7836101d5)) (q (w 0x1df40748776804f 0xdc020c77b0eea 0x186c059404984b6 0x67402081290246) (w 0x10c02c85bb0336 0x12400c813b008a 0x4cc02e8075003a 0x168c02885c501de)))) (q (q (q (w 0x13402a86a500ae 0x5c00380270116 0x37200bc04d004e 0x5c025802301c2) (w 0x3bc00a800a8033 0x12c02b8663000e 0x560278019002e 0x3bc00bc0bf008d)) (q (w 0x54026861900d2 0xfc0614019800e 0x22a407689e118d2 0x17405c805f0062) (w 0xdc005401d81de 0x15c331805d003a 0x186400c800701de 0x3bc00b8015009a))) (q (q (w 0x2f640194007800e 0xac4f3801e8017 0x2c1c5800f006e 0x1c0ba80570b46) (w 0x1e06c80d5009a 0x17409980370179 0x1c07780570b46 0x2aa2003c0930002)) (q (w 0x20ea005c175162a 0x3e02d8879004a 0x3c3f184790dd9 0x5d406d805b10f2) (w 0x3e00380d501ce 0x129c254802116e1 0x1a84046835d00ce 0x2e9422c868518c6)))))) (q (q (q (q (q (w 0x156c3b887390ef6 0x74c0fb800b0efa 0x35407380df02ea 0x1afc358869501b6) (w 0x1a9402d887900a2 0x1dcc3bb800300aa 0x16a005c007001e 0x14c005400f9296)) (q (w 0x5606d802c8017 0x5ec0c2814500dd 0x21e400781af0056 0x1f543a0807900b6) (w 0x560e08014802f 0x1c00587e1002e 0x5403c8086802f 0x19200bc007002e))) (q (q (w 0xac0c2817b00ea 0x16c43c800f035e 0x1dc403c80550d4a 0x5c00a87750ee6) (w 0x1c03d80070016 0x3e03c80068017 0x3e007817d0055 0xa5c05084b51821)) (q (w 0x3bc04f8007014a 0xac017863f0172 0x1dd4001800700ae 0x1c03c800f0016) (w 0x1a001c00b00c2 0x1e401d40158112 0x16cc3704017800e 0x1df43ba8777000e)))) (q (q (q (w 0x5c005801b00c2 0x2da000c0010006 0x308409980b901de 0x1c03c8001000e) (w 0x2fe400a4003800a 0x1c7401e876e800b 0x4003800f0012 0x34000c003000a)) (q (w 0x1614280008007 0x2003c2810001 0x4c00040098022 0x3614180008017) (w 0x2007c73b0001 0xec04240118f3a 0x24c009c00100f2 0x401c8570802b))) (q (q (w 0x1e8432580850006 0xc0048001002a 0xa42b840178016 0xc00080cb01de) (w 0x1e5a00cc00d000a 0x4001800b00fa 0x2d404e80348037 0x1dc00d80cd053a)) (q (w 0x1e94101803b00e6 0x4400c879b019e 0x5c0428001001e 0x400a87a10c96) (w 0x2600180090016 0x143cb80a70055 0x15c2003c001000e 0xe001800100da))))) (q (w 0x1400688630195 0x1e0018006800b 0xb4c04180930f41 0x15c2d180050f36) (w 0x1e940098003000e 0x800900a6 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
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
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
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
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h15 h31 h39 h55 h59 h61 h79 h80 h90 h95 h96 h112 h114 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u78 := (R u112 (R u96 (R u80 Z819 80) 96) 112)
  have u76 := (R u112 (R u96 (R u80 Z822 80) 96) 112)
  have u72 := (R u112 (R u96 (R u80 Z823 80) 96) 112)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u84 := (R u90 (R u82 Z907 82) 90)
  have u86 := (R u90 (R u82 Z910 82) 90)
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have good : Claims4 f s2576592 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u90 Z1337 90),(R u112 Z2462 112),Z3560⟩,⟨Z363,(R u98 (R u65 Z1689 65) 98),(R (R Z2724 u55 55) u61 61),Z3799⟩,⟨(R u15 Z631 15),(R u98 Z1943 98),(R (R Z2934 u59 59) u61 61),(R Z3924 u76 76)⟩,⟨Z1037,(R (R Z2193 u47 47) u59 59),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z4052⟩⟩,⟨⟨(R u1 Z101 1),(R (R Z1393 u95 95) u123 123),(R (R Z2538 u81 81) u114 114),Z3635⟩,⟨(R u65 Z443 65),(R u39 Z1765 39),Z2757,Z3833⟩,⟨Z691,Z2027,Z2971,(R Z3947 u78 78)⟩,⟨(R u18 Z1087 18),Z2231,Z3335,Z4092⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z1469 u31 31) u61 61),Z2627,Z3691⟩,⟨(R u15 Z519 15),(R u98 Z1827 98),(R u127 Z2837 127),Z3874⟩,⟨(R (R u18 (R Z900 u2 2) 18) u26 26),Z2089,Z3088,Z4005⟩,⟨Z1182,Z2294,Z3434,Z4121⟩⟩,⟨⟨Z249,Z1510,Z2656,Z3738⟩,⟨Z580,Z1888,Z2889,(R Z3901 u72 72)⟩,⟨(R (R Z964 u81 81) u84 84),(R u34 Z2125 34),Z3177,Z4031⟩,⟨(R u90 Z1262 90),Z2339,Z3496,Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z1355,(R u112 (R u80 Z2470 80) 112),Z3578⟩,⟨(R Z377 u16 16),(R u34 (R Z1729 u2 2) 34),Z2730,Z3806⟩,⟨Z637,(R u39 Z1965 39),Z2947,(R Z3930 u76 76)⟩,⟨Z1044,Z2198,(R u63 Z3266 63),Z4059⟩⟩,⟨⟨(R u65 Z126 65),Z1404,(R u34 (R u18 Z2560 18) 34),Z3642⟩,⟨(R u65 Z450 65),Z1792,Z2768,Z3840⟩,⟨(R Z695 u16 16),(R u112 Z2054 112),Z2994,(R Z3953 u78 78)⟩,⟨Z1141,Z2243,Z3343,Z4096⟩⟩,⟨⟨(R u1 Z212 1),Z1478,Z2636,Z3706⟩,⟨(R u15 Z529 15),(R u98 Z1839 98),(R u127 Z2850 127),Z3881⟩,⟨Z926,Z2097,(R Z3092 u59 59),Z4013⟩,⟨Z1192,(R (R Z2302 u47 47) u61 61),Z3458,Z4127⟩⟩,⟨⟨(R u39 Z307 39),(R u96 (R u90 Z1527 90) 96),Z2678,Z3756⟩,⟨(R Z588 u16 16),Z1905,Z2898,(R Z3907 u72 72)⟩,⟨(R u18 Z971 18),(R u98 Z2145 98),(R Z3198 u61 61),Z4036⟩,⟨(R u90 Z1271 90),(R Z2355 u48 48),Z3506,Z4157⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z1367 u31 31) u59 59),(R (R u112 Z2482 112) u128 128),Z3593⟩,⟨(R u1 Z415 1),(R u98 Z1736 98),Z2739,Z3817⟩,⟨(R (R Z666 u78 78) u79 79),(R (R (R u39 Z1983 39) u47 47) u55 55),(R (R Z2960 u123 123) u125 125),(R Z3936 u76 76)⟩,⟨Z1064,(R Z2217 u123 123),Z3318,Z4063⟩⟩,⟨⟨(R u65 Z130 65),(R u96 (R u90 Z1421 90) 96),Z2610,Z3665⟩,⟨Z472,Z1799,Z2787,Z3858⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),Z2068,(R u90 Z3001 90),(R Z3958 u78 78)⟩,⟨(R (R Z1155 u31 31) u55 55),(R u112 Z2254 112),Z3395,Z4100⟩⟩,⟨⟨(R u65 Z231 65),(R Z1494 u95 95),(R Z2644 u123 123),Z3719⟩,⟨Z558,(R u39 Z1855 39),Z2872,Z3885⟩,⟨Z937,Z2109,Z3111,Z4020⟩,⟨(R (R (R Z1231 u72 72) u84 84) u86 86),(R Z2323 u125 125),Z3464,Z4131⟩⟩,⟨⟨(R u15 Z314 15),(R u96 (R u80 Z1644 80) 96),(R (R Z2696 u84 84) u114 114),Z3774⟩,⟨(R u15 Z619 15),(R u34 Z1912 34),(R Z2909 u128 128),(R Z3914 u72 72)⟩,⟨(R u18 Z983 18),(R u98 Z2157 98),(R Z3202 u61 61),Z4042⟩,⟨Z1280,Z2361,Z3536,Z4161⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z1388 u95 95),Z2512,Z3613⟩,⟨(R u1 Z424 1),(R u39 Z1751 39),(R Z2751 u125 125),Z3828⟩,⟨Z678,(R u39 Z2015 39),(R (R Z2964 u123 123) u125 125),(R Z3941 u78 78)⟩,⟨(R (R Z1074 u81 81) u86 86),(R Z2222 u123 123),Z3325,Z4083⟩⟩,⟨⟨Z159,Z1447,(R (R Z2620 u55 55) u59 59),Z3682⟩,⟨Z512,(R u34 Z1810 34),(R (R Z2802 u86 86) u114 114),Z3864⟩,⟨(R u18 (R u1 Z833 1) 18),Z2080,(R u90 Z3010 90),Z3983⟩,⟨(R Z1177 u95 95),(R u112 Z2266 112),Z3405,Z4116⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1499 u95 95) u125 125),Z2652,Z3729⟩,⟨(R (R Z563 u76 76) u79 79),Z1872,(R Z2882 u55 55),Z3892⟩,⟨Z960,Z2115,(R (R Z3119 u123 123) u128 128),Z4026⟩,⟨Z1251,(R Z2328 u125 125),Z3489,Z4145⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R u34 (R u1 Z1663 1) 34),Z2710,Z3791⟩,⟨Z625,(R u98 Z1932 98),Z2920,(R (R Z3918 u76 76) u78 78)⟩,⟨Z1026,Z2172,(R (R Z3224 u125 125) u128 128),Z4047⟩,⟨(R u90 (R u82 Z1325 82) 90),(R Z2380 u78 78),Z3542,Z4165⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1341,(R u112 Z2463 112),Z3572⟩,⟨Z366,(R u98 (R u65 Z1692 65) 98),(R (R Z2726 u55 55) u61 61),Z3800⟩,⟨(R u15 Z632 15),(R u98 Z1948 98),(R (R Z2935 u59 59) u61 61),(R Z3926 u76 76)⟩,⟨Z1038,(R (R Z2195 u47 47) u59 59),(R u127 Z3260 127),Z4054⟩⟩,⟨⟨Z113,Z1394,(R (R Z2539 u81 81) u114 114),Z3637⟩,⟨(R u65 Z446 65),Z1770,Z2761,Z3835⟩,⟨(R Z692 u16 16),Z2030,Z2977,(R Z3948 u78 78)⟩,⟨(R u18 Z1094 18),Z2232,Z3337,Z4093⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1470 u31 31) u61 61),Z2630,Z3697⟩,⟨Z522,(R u98 Z1828 98),(R u127 Z2841 127),Z3875⟩,⟨Z917,Z2091,Z3089,Z4007⟩,⟨Z1185,(R (R Z2297 u47 47) u61 61),Z3439,Z4122⟩⟩,⟨⟨Z261,Z1520,Z2664,Z3739⟩,⟨Z581,Z1898,Z2891,(R Z3902 u72 72)⟩,⟨(R (R Z965 u81 81) u84 84),(R u34 Z2126 34),Z3188,Z4032⟩,⟨(R u90 Z1264 90),Z2348,Z3498,Z4154⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1363 u31 31) u59 59),(R u112 (R u80 Z2474 80) 112),Z3579⟩,⟨(R Z378 u16 16),(R u98 Z1730 98),Z2733,Z3809⟩,⟨Z663,(R u39 Z1971 39),Z2948,(R Z3932 u76 76)⟩,⟨Z1046,Z2200,(R u63 Z3269 63),Z4060⟩⟩,⟨⟨(R u65 Z127 65),Z1414,(R u34 (R u18 Z2561 18) 34),Z3644⟩,⟨(R u65 Z452 65),(R Z1793 u103 103),Z2779,Z3841⟩,⟨(R u15 Z735 15),(R (R Z2060 u72 72) u103 103),(R u90 Z2995 90),(R Z3955 u78 78)⟩,⟨(R (R Z1151 u31 31) u55 55),(R Z2244 u48 48),Z3363,Z4097⟩⟩,⟨⟨(R u1 Z213 1),Z1479,(R Z2641 u123 123),Z3715⟩,⟨(R u15 Z530 15),Z1850,(R Z2855 u103 103),Z3882⟩,⟨Z934,Z2102,(R Z3093 u59 59),Z4015⟩,⟨Z1198,Z2309,Z3460,Z4128⟩⟩,⟨⟨(R u15 Z308 15),(R u96 Z1530 96),Z2679,Z3763⟩,⟨(R Z590 u16 16),(R u34 Z1906 34),Z2901,(R Z3908 u72 72)⟩,⟨(R u18 Z972 18),(R u98 Z2148 98),(R Z3199 u61 61),Z4037⟩,⟨Z1273,(R u112 Z2356 112),Z3519,Z4158⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1369,Z2488,Z3595⟩,⟨(R u1 Z417 1),(R u98 Z1739 98),(R Z2747 u125 125),Z3823⟩,⟨(R (R Z667 u78 78) u79 79),(R (R (R u39 Z1984 39) u47 47) u55 55),(R (R Z2961 u123 123) u125 125),(R Z3937 u76 76)⟩,⟨Z1069,(R Z2219 u123 123),Z3319,Z4064⟩⟩,⟨⟨Z139,(R u90 Z1424 90),(R (R Z2615 u55 55) u59 59),Z3668⟩,⟨(R (R Z483 u2 2) u26 26),(R u34 Z1800 34),Z2793,Z3859⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),Z2070,Z3003,(R Z3959 u78 78)⟩,⟨Z1156,(R u112 Z2255 112),Z3397,Z4101⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1495 u95 95) u125 125),(R Z2645 u123 123),Z3721⟩,⟨(R (R Z559 u76 76) u79 79),(R u39 Z1866 39),Z2876,Z3886⟩,⟨Z938,Z2111,Z3113,Z4021⟩,⟨Z1235,Z2324,Z3465,Z4132⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),(R u96 (R u80 Z1646 80) 96),(R (R Z2697 u84 84) u114 114),Z3786⟩,⟨(R u15 Z620 15),(R u34 Z1916 34),(R Z2910 u128 128),(R Z3915 u72 72)⟩,⟨(R u18 Z985 18),(R u98 Z2160 98),Z3220,Z4044⟩,⟨(R u90 (R u82 Z1316 82) 90),Z2363,Z3538,Z4162⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z1389 u95 95) u123 123),Z2513,Z3620⟩,⟨(R u1 Z426 1),(R u39 Z1752 39),(R Z2752 u125 125),Z3829⟩,⟨Z679,(R u39 Z2017 39),Z2965,(R Z3943 u78 78)⟩,⟨(R u18 Z1081 18),Z2223,Z3327,Z4084⟩⟩,⟨⟨(R (R (R (R Z188 u66 66) u72 72) u76 76) u84 84),Z1452,Z2623,Z3683⟩,⟨(R u15 Z513 15),(R u34 Z1811 34),(R (R Z2804 u86 86) u114 114),Z3866⟩,⟨(R u18 (R u1 Z836 1) 18),Z2083,Z3071,Z3990⟩,⟨(R Z1179 u95 95),(R Z2273 u76 76),Z3412,Z4118⟩⟩,⟨⟨(R u65 Z239 65),Z1500,Z2653,Z3733⟩,⟨Z568,Z1877,(R Z2883 u55 55),(R (R Z3895 u72 72) u76 76)⟩,⟨Z961,Z2117,(R (R Z3120 u123 123) u128 128),Z4028⟩,⟨Z1254,Z2329,Z3491,Z4147⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R u34 (R u1 Z1666 1) 34),Z2719,Z3792⟩,⟨Z626,(R u98 Z1936 98),Z2922,(R Z3920 u76 76)⟩,⟨Z1027,Z2174,(R (R Z3225 u125 125) u128 128),Z4048⟩,⟨(R u90 (R u82 Z1329 82) 90),(R u127 (R u112 Z2411 112) 127),Z3543,Z4166⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z1343,(R u112 (R u80 Z2465 80) 112),Z3574⟩,⟨Z372,(R u98 (R u65 Z1694 65) 98),Z2727,Z3801⟩,⟨(R u15 Z633 15),Z1955,(R (R Z2938 u59 59) u61 61),(R Z3927 u76 76)⟩,⟨Z1039,(R (R Z2196 u47 47) u59 59),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4055⟩⟩,⟨⟨(R u65 Z117 65),Z1402,(R u34 (R u18 Z2551 18) 34),Z3639⟩,⟨(R u65 Z447 65),Z1780,Z2762,Z3837⟩,⟨(R Z693 u16 16),(R Z2037 u48 48),(R Z2991 u26 26),(R Z3950 u78 78)⟩,⟨Z1129,Z2233,Z3339,Z4094⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1471 u31 31) u61 61),Z2632,Z3703⟩,⟨(R u15 Z524 15),(R u98 Z1836 98),(R u127 Z2843 127),Z3879⟩,⟨Z922,Z2093,Z3090,Z4009⟩,⟨Z1188,(R (R Z2299 u47 47) u61 61),Z3451,Z4123⟩⟩,⟨⟨Z262,(R (R Z1522 u26 26) u32 32),Z2665,Z3741⟩,⟨(R Z586 u16 16),(R Z1900 u103 103),Z2892,(R Z3904 u72 72)⟩,⟨(R (R Z966 u81 81) u84 84),(R u34 Z2135 34),Z3190,Z4033⟩,⟨(R u90 Z1265 90),Z2349,Z3500,Z4155⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z1364 u31 31) u59 59),(R u112 (R u80 Z2476 80) 112),Z3582⟩,⟨Z406,(R u98 Z1731 98),Z2736,Z3813⟩,⟨Z664,(R (R (R u39 Z1979 39) u47 47) u55 55),Z2958,(R Z3934 u76 76)⟩,⟨Z1048,Z2205,(R (R Z3290 u32 32) u48 48),Z4061⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1415 u26 26) u32 32),Z2594,Z3651⟩,⟨Z455,(R Z1794 u103 103),Z2781,Z3849⟩,⟨(R (R (R u15 Z745 15) u16 16) u31 31),Z2064,Z2997,(R Z3956 u78 78)⟩,⟨(R (R Z1153 u31 31) u55 55),(R u112 Z2250 112),Z3366,Z4098⟩⟩,⟨⟨Z218,Z1481,(R Z2642 u123 123),Z3716⟩,⟨(R u15 Z531 15),Z1852,Z2859,Z3883⟩,⟨Z935,Z2103,(R Z3094 u59 59),Z4017⟩,⟨Z1201,Z2311,Z3462,Z4129⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),(R u90 Z1533 90),Z2681,Z3765⟩,⟨(R Z591 u16 16),(R u34 Z1910 34),(R Z2906 u128 128),(R Z3912 u72 72)⟩,⟨(R u18 Z974 18),(R u98 Z2151 98),(R Z3200 u61 61),Z4039⟩,⟨Z1274,(R u112 Z2357 112),Z3521,Z4159⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z1370,Z2499,Z3596⟩,⟨(R u1 Z420 1),(R (R u98 (R Z1745 u66 66) 98) u114 114),(R Z2748 u125 125),Z3826⟩,⟨(R (R Z668 u78 78) u79 79),Z2011,(R Z2962 u123 123),(R Z3938 u76 76)⟩,⟨(R (R Z1070 u81 81) u86 86),(R Z2220 u123 123),Z3321,Z4081⟩⟩,⟨⟨Z146,(R u96 Z1427 96),(R (R Z2616 u55 55) u59 59),Z3670⟩,⟨(R (R Z484 u2 2) u26 26),(R u34 Z1802 34),(R Z2800 u114 114),Z3860⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),Z2076,(R u90 Z3004 90),(R Z3960 u78 78)⟩,⟨Z1159,Z2257,Z3399,Z4102⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1496 u95 95) u125 125),(R Z2646 u123 123),Z3722⟩,⟨(R (R Z560 u76 76) u79 79),(R u39 Z1867 39),(R Z2880 u55 55),Z3890⟩,⟨Z940,Z2112,Z3117,Z4023⟩,⟨Z1247,(R Z2325 u125 125),Z3467,Z4141⟩⟩,⟨⟨(R u15 Z317 15),(R u96 (R u80 Z1649 80) 96),(R (R Z2699 u84 84) u114 114),Z3787⟩,⟨(R u15 Z621 15),(R u34 Z1917 34),(R Z2911 u128 128),(R Z3916 u72 72)⟩,⟨Z1023,(R u98 Z2161 98),Z3221,Z4045⟩,⟨(R u90 (R u82 Z1319 82) 90),(R u112 Z2367 112),Z3539,Z4163⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1390 u95 95) u123 123),Z2525,Z3632⟩,⟨Z429,(R u39 Z1763 39),Z2753,Z3830⟩,⟨Z681,(R u39 Z2018 39),Z2966,(R Z3944 u78 78)⟩,⟨(R u18 Z1082 18),Z2226,Z3328,Z4089⟩⟩,⟨⟨(R (R (R (R Z193 u66 66) u72 72) u76 76) u84 84),Z1453,Z2624,Z3684⟩,⟨(R u15 Z517 15),(R u34 Z1813 34),(R (R Z2805 u86 86) u114 114),Z3868⟩,⟨(R u18 (R u1 Z838 1) 18),Z2086,Z3082,Z3995⟩,⟨(R Z1180 u95 95),Z2276,Z3417,Z4119⟩⟩,⟨⟨Z244,Z1508,Z2654,Z3735⟩,⟨Z573,Z1886,(R Z2884 u55 55),(R (R Z3896 u72 72) u78 78)⟩,⟨Z962,(R u34 Z2119 34),(R (R Z3122 u123 123) u128 128),Z4029⟩,⟨(R Z1256 u26 26),Z2336,Z3493,Z4149⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),(R u34 (R u1 Z1668 1) 34),(R (R Z2721 u55 55) u61 61),Z3794⟩,⟨Z628,(R u98 Z1937 98),Z2932,(R Z3922 u76 76)⟩,⟨Z1032,Z2185,(R (R Z3226 u125 125) u128 128),Z4049⟩,⟨(R u90 (R u82 Z1332 82) 90),(R u127 (R u112 Z2414 112) 127),Z3553,Z4167⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1344,(R u112 (R u80 Z2468 80) 112),Z3575⟩,⟨(R Z374 u16 16),(R u98 (R u65 Z1695 65) 98),Z2729,Z3803⟩,⟨(R u15 Z634 15),(R u39 Z1959 39),Z2946,(R Z3929 u76 76)⟩,⟨Z1043,Z2197,(R u63 Z3265 63),Z4057⟩⟩,⟨⟨(R u65 Z125 65),Z1403,(R u34 (R u18 Z2557 18) 34),Z3641⟩,⟨(R u65 Z449 65),Z1781,Z2767,Z3839⟩,⟨(R Z694 u16 16),(R u112 Z2051 112),Z2992,(R Z3951 u78 78)⟩,⟨Z1130,Z2239,Z3341,Z4095⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1473 u31 31) u61 61),Z2633,Z3704⟩,⟨(R u15 Z525 15),(R u98 Z1837 98),(R u127 Z2847 127),Z3880⟩,⟨Z924,Z2096,Z3091,Z4011⟩,⟨Z1189,(R (R Z2300 u47 47) u61 61),Z3452,Z4125⟩⟩,⟨⟨Z300,(R (R Z1526 u26 26) u32 32),Z2673,Z3745⟩,⟨(R Z587 u16 16),(R Z1901 u103 103),Z2897,(R Z3905 u72 72)⟩,⟨(R (R Z967 u81 81) u84 84),Z2140,Z3193,Z4034⟩,⟨(R u90 Z1268 90),(R Z2350 u48 48),Z3505,Z4156⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1366 u31 31) u59 59),(R u112 (R u80 Z2479 80) 112),Z3591⟩,⟨(R u1 Z414 1),(R u98 Z1735 98),Z2738,Z3816⟩,⟨(R (R Z665 u78 78) u79 79),(R (R (R u39 Z1982 39) u47 47) u55 55),(R (R Z2959 u123 123) u125 125),(R Z3935 u76 76)⟩,⟨Z1063,Z2207,Z3317,Z4062⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1416 u26 26) u32 32),Z2604,Z3661⟩,⟨Z460,(R Z1795 u103 103),Z2782,Z3854⟩,⟨(R (R (R u15 Z746 15) u16 16) u47 47),Z2065,(R u90 Z2998 90),(R Z3957 u78 78)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2252,Z3392,Z4099⟩⟩,⟨⟨(R u65 Z226 65),Z1490,Z2643,Z3718⟩,⟨Z554,(R u39 Z1854 39),Z2871,Z3884⟩,⟨Z936,Z2106,(R Z3096 u59 59),Z4018⟩,⟨(R u96 Z1217 96),Z2315,Z3463,Z4130⟩⟩,⟨⟨(R u39 Z310 39),(R u96 (R u90 Z1539 90) 96),Z2690,Z3773⟩,⟨Z618,(R u34 Z1911 34),(R Z2907 u128 128),(R Z3913 u72 72)⟩,⟨(R u18 Z981 18),(R u98 Z2154 98),(R Z3201 u61 61),Z4040⟩,⟨Z1277,(R u112 Z2358 112),Z3524,Z4160⟩⟩⟩,⟨⟨⟨Z88,Z1375,Z2511,Z3602⟩,⟨(R u1 Z421 1),Z1746,(R Z2750 u125 125),Z3827⟩,⟨Z677,(R u39 Z2014 39),(R Z2963 u125 125),(R Z3939 u76 76)⟩,⟨(R (R Z1072 u81 81) u86 86),(R Z2221 u123 123),Z3323,Z4082⟩⟩,⟨⟨Z158,(R u96 (R u90 Z1433 90) 96),(R (R Z2619 u55 55) u59 59),Z3680⟩,⟨(R (R (R Z507 u66 66) u76 76) u78 78),(R u34 Z1803 34),(R (R Z2801 u86 86) u114 114),Z3861⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z2077,(R u90 Z3007 90),Z3981⟩,⟨Z1162,(R u112 Z2261 112),Z3403,Z4114⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1497 u95 95) u125 125),Z2647,Z3724⟩,⟨(R (R Z561 u76 76) u79 79),(R u39 Z1868 39),(R Z2881 u55 55),Z3891⟩,⟨Z941,Z2114,(R (R Z3118 u123 123) u128 128),Z4024⟩,⟨Z1248,(R Z2326 u125 125),Z3488,Z4143⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),(R (R u96 (R Z1654 u95 95) 96) u128 128),Z2700,Z3789⟩,⟨(R u15 Z622 15),(R u34 Z1922 34),Z2912,(R Z3917 u72 72)⟩,⟨Z1025,Z2170,Z3222,Z4046⟩,⟨(R u90 (R u82 Z1323 82) 90),(R u112 Z2369 112),Z3540,Z4164⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1392 u95 95) u123 123),(R (R Z2537 u81 81) u114 114),Z3633⟩,⟨(R u65 Z437 65),(R u39 Z1764 39),Z2755,Z3832⟩,⟨Z690,(R u39 Z2021 39),Z2968,(R Z3945 u78 78)⟩,⟨(R u18 Z1083 18),Z2227,Z3333,Z4091⟩⟩,⟨⟨Z194,Z1455,Z2626,Z3686⟩,⟨(R u15 Z518 15),(R u98 Z1826 98),(R u127 Z2834 127),Z3873⟩,⟨(R u18 (R u1 Z840 1) 18),Z2088,Z3085,Z3997⟩,⟨(R Z1181 u95 95),Z2283,Z3432,Z4120⟩⟩,⟨⟨Z247,Z1509,Z2655,Z3737⟩,⟨Z574,Z1887,Z2888,(R Z3900 u72 72)⟩,⟨Z963,(R u34 Z2122 34),(R Z3123 u128 128),Z4030⟩,⟨(R Z1259 u26 26),Z2338,Z3495,Z4151⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),(R u34 (R u1 Z1669 1) 34),(R (R Z2722 u55 55) u61 61),Z3795⟩,⟨(R u15 Z630 15),(R u98 Z1942 98),(R (R Z2933 u59 59) u61 61),(R Z3923 u76 76)⟩,⟨Z1033,(R (R Z2191 u47 47) u59 59),(R (R Z3227 u125 125) u128 128),Z4051⟩,⟨(R u90 (R u82 Z1334 82) 90),(R u127 Z2420 127),Z3559,(R u90 (R u82 Z1334 82) 90)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
