import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s2456586 : Store4 := (node (node (node (node (node (lf 1161964990027087878) (lf 101717107875993) (lf 68727060930667) (lf 131951865233436)) (node (lf 828746454143238280) (lf 118211393167559) (lf 1711436585663037500) (lf 13825065027)) (node (lf 1876137) (lf 12396716465226540220432) (lf 3391803) (lf 1876137)) (node (lf 96218677297294) (lf 778271) (lf 3178869) (lf 96218677297294))) (node (node (lf 1171471) (lf 103366643761306) (lf 9298240007368016167116) (lf 138549069316126)) (node (lf 14698143899) (lf 99740291179273090748661770) (lf 3227907) (lf 138552290541646)) (node (lf 126456052383911) (lf 16309199059) (lf 3293509) (lf 126456052383911)) (node (lf 32439284441139) (lf 133056612303075) (lf 3441023) (lf 32439284441139))) (node (node (lf 7674638256168252850316) (lf 95509714816837451367415836) (lf 64329148555315) (lf 13825851470)) (node (lf 10551960966121102983190) (lf 7315628109) (lf 3522845) (lf 15435874405)) (node (lf 58827831877675) (lf 1794139) (lf 3391835) (lf 58827831877675)) (node (lf 3825639475) (lf 1612345298024710182) (lf 126453501706256) (lf 3825639475))) (node (node (lf 1237015) (lf 175925887369248) (lf 8389566517) (lf 15369420854)) (node (lf 2214830097) (lf 12322848423588720623630) (lf 3162411) (lf 138554169589866)) (node (lf 7315365933) (lf 68725718605853) (lf 3211625) (lf 7315365933)) (node (lf 1396146674501828630) (lf 1925227) (lf 16107372656) (lf 1396146674501828630)))) (node (node (node (lf 4765048839) (lf 101716906541208) (lf 68726792478765) (lf 11678236702)) (node (lf 50031738724379) (lf 117661570236615) (lf 16980549853) (lf 15435874371)) (node (lf 125356406571176) (lf 114912858284177) (lf 3350935) (lf 125356406571176)) (node (lf 3288670225) (lf 761937) (lf 3424633) (lf 3288670225))) (node (node (lf 43432789794827) (lf 4094124077) (lf 1974385) (lf 13825064995)) (node (lf 85837127663781805736280076) (lf 129207314800843) (lf 3350935) (lf 15436791910)) (node (lf 3825606697) (lf 16309248211) (lf 3293511) (lf 3825606697)) (node (lf 11289668611578937106466) (lf 893029) (lf 10201726992) (lf 11289668611578937106466))) (node (node (lf 1269911) (lf 139100906021037) (lf 1666395641519685682) (lf 1876142)) (node (lf 88521357615247) (lf 13758980237) (lf 3490079) (lf 16107044965)) (node (lf 102816082665643) (lf 12765570287955625000986) (lf 3318163) (lf 102816082665643)) (node (lf 7852204085) (lf 127558852821158) (lf 10470227996) (lf 7852204085))) (node (node (lf 12282175639) (lf 680003) (lf 134706483601589) (lf 133053121708086)) (node (lf 88521357631641) (lf 113813078204559) (lf 3211569) (lf 88521357631641)) (node (lf 15906218155) (lf 12839492372788972978204) (lf 3178861) (lf 15906218155)) (node (lf 101167352135846) (lf 1630362445917470762) (lf 10469269532) (lf 101167352135846)))) (node (node (node (lf 2885804043) (lf 1414163272303001642) (lf 110016824868412175078228012) (lf 14362591262)) (node (lf 10404369013426366930954) (lf 15638012103) (lf 16980353213) (lf 14362984526)) (node (lf 10846928731713944436742) (lf 1080978823360118984) (lf 3473729) (lf 10846928731713944436742)) (node (lf 97318524526737) (lf 1859683) (lf 3219847) (lf 97318524526737))) (node (node (lf 113810124972175) (lf 68723570860085) (lf 1657386792527921232) (lf 15435874339)) (node (lf 8117288054694580748428) (lf 128657491869899) (lf 3547567) (lf 16913186940)) (node (lf 11342766217) (lf 1098999269653364884) (lf 3490127) (lf 11342766217)) (node (lf 133602945179827) (lf 1941733) (lf 11678122000) (lf 133602945179827))) (node (node (lf 1728667) (lf 1135011022429913260) (lf 134706483585203) (lf 16241770610)) (node (lf 87971601760398) (lf 15906611405) (lf 3227941) (lf 16912449637)) (node (lf 128654538801323) (lf 120960977617098) (lf 3539297) (lf 128654538801323)) (node (lf 16443154611) (lf 7584161895) (lf 12483493946) (lf 16443154611))) (node (node (lf 118209782161559) (lf 1745097) (lf 958521) (lf 119859250413626)) (node (lf 88521156264080) (lf 113813011087502) (lf 3309875) (lf 88521156264080)) (node (lf 15906349229) (lf 121510733389981) (lf 3285391) (lf 15906349229)) (node (lf 1515577) (lf 130307900334251) (lf 10469531676) (lf 1515577)))) (node (node (node (lf 5033517067) (lf 103916399648939) (lf 132507057873069) (lf 126454441230366)) (node (lf 12550643867) (lf 58829979639883) (lf 2064624) (lf 126457662455886)) (node (lf 127005875314855) (lf 120410953392339) (lf 3178821) (lf 127005875314855)) (node (lf 132503030849681) (lf 106994141370980030466244642) (lf 3539325) (lf 132503030849681))) (node (node (lf 113260302041231) (lf 8389107765) (lf 16175177905) (lf 16912449571)) (node (lf 1302559) (lf 7315497035) (lf 3211543) (lf 128657491050586)) (node (lf 15637815465) (lf 14430126230) (lf 3277139) (lf 15637815465)) (node (lf 133603213631667) (lf 57731273482279) (lf 14362476560) (lf 133603213631667))) (node (node (lf 10537345173) (lf 4094042145) (lf 133605831098546) (lf 113261912113206)) (node (lf 2214846493) (lf 44535523139655) (lf 3162407) (lf 133056342933606)) (node (lf 7315234859) (lf 1810525) (lf 3359079) (lf 7315234859)) (node (lf 16443220149) (lf 132506789404841) (lf 14630977626) (lf 16443220149))) (node (node (lf 118209782210711) (lf 1630279) (lf 68727329366077) (lf 128655343566906)) (node (lf 811043) (lf 5436465169) (lf 3424567) (lf 811043)) (node (lf 96768768688294) (lf 1135028616763703500) (lf 3359091) (lf 96768768688294)) (node (lf 3825655849) (lf 129758144512170) (lf 10469810204) (lf 3825655849))))) (node (node (node (node (lf 1543626759) (lf 101717040857256) (lf 62129722712141) (lf 133051376877596)) (node (lf 1269787) (lf 127007486189767) (lf 1711436585662906428) (lf 1753155)) (node (lf 1482925) (lf 132505178595533) (lf 3473723) (lf 1482925)) (node (lf 1450033) (lf 6376087631) (lf 3342709) (lf 1450033))) (node (node (lf 17043571204107) (lf 102816283967642) (lf 8855504637150434525356) (lf 1425443)) (node (lf 14698373275) (lf 120410416455883) (lf 3285391) (lf 14631485530)) (node (lf 1384489) (lf 133605361377491) (lf 3342661) (lf 1384489)) (node (lf 63225610018867) (lf 1876069) (lf 3473791) (lf 63225610018867))) (node (node (lf 7674638256168252833928) (lf 103916399665309) (lf 63228563054643) (lf 1753262)) (node (lf 10551960966121102983182) (lf 14027432139) (lf 3359007) (lf 15436914790)) (node (lf 58827831861259) (lf 51133398278219) (lf 3440987) (lf 58827831861259)) (node (lf 4094074931) (lf 128108608413863) (lf 131951059927056) (lf 4094074931))) (node (node (lf 30238650327047) (lf 175925618933792) (lf 13724936101522781798452) (lf 126456051843126)) (node (lf 2214830097) (lf 12322848423588720590862) (lf 3244331) (lf 133057014022256)) (node (lf 11879686315) (lf 8389369933) (lf 3391851) (lf 11879686315)) (node (lf 1396146674501730326) (lf 59930565173323) (lf 16241590386) (lf 1396146674501730326)))) (node (node (node (lf 92919001391241) (lf 1531963) (lf 68727060930637) (lf 100066161770526)) (node (lf 32437673615371) (lf 126457663258823) (lf 16980549821) (lf 16107044931)) (node (lf 1368103) (lf 132505178595473) (lf 3375425) (lf 1368103)) (node (lf 7583703081) (lf 761889) (lf 3449251) (lf 7583703081))) (node (node (lf 43432789794823) (lf 4094124061) (lf 62129722695729) (lf 1753123)) (node (lf 121508719763613) (lf 119860593524939) (lf 3449251) (lf 15705227370)) (node (lf 7046832169) (lf 14832804051) (lf 3162443) (lf 7046832169)) (node (lf 11289920813158069854242) (lf 958565) (lf 85771570872336) (lf 11289920813158069854242))) (node (node (lf 1466519) (lf 139100906021021) (lf 1666395090623021106) (lf 15436464230)) (node (lf 88521357582479) (lf 14832771277) (lf 3522847) (lf 16108003440)) (node (lf 129204361732267) (lf 12765570287955624935450) (lf 3375457) (lf 129204361732267)) (node (lf 7852236853) (lf 127558852591782) (lf 10604445726) (lf 7852236853))) (node (node (lf 14429659287) (lf 811075) (lf 1103514964915290292) (lf 138550679928886)) (node (lf 88521357631633) (lf 114363102478534) (lf 3244337) (lf 88521357631633)) (node (lf 12685025453) (lf 139103053766869) (lf 3244397) (lf 12685025453)) (node (lf 101167352135830) (lf 1630362445917274154) (lf 11678220316) (lf 101167352135830)))) (node (node (node (lf 5033287691) (lf 1414163272303001626) (lf 110016824881924623227781164) (lf 119857371365406)) (node (lf 10671595675) (lf 15638077641) (lf 1139544861982818492) (lf 119860592590926)) (node (lf 10847144904496058220550) (lf 1728595) (lf 3506497) (lf 10847144904496058220550)) (node (lf 132503030849709) (lf 63229100089443) (lf 3375485) (lf 132503030849709))) (node (node (lf 113811198713999) (lf 33539064438813) (lf 1657386792527921200) (lf 15704342563)) (node (lf 8117414157133615939732) (lf 1679437) (lf 3383707) (lf 14630559834)) (node (lf 15637749927) (lf 118211661586583) (lf 3211601) (lf 15637749927)) (node (lf 12550840499) (lf 2007269) (lf 100065222246416) (lf 12550840499))) (node (node (lf 1728691) (lf 1135011022027194524) (lf 134156727894226) (lf 16912859260)) (node (lf 87421510402190) (lf 15906480269) (lf 3260709) (lf 16913309820)) (node (lf 128655344107691) (lf 120960977617050) (lf 3162467) (lf 128655344107691)) (node (lf 12685090997) (lf 7047274537) (lf 1245251) (lf 12685090997))) (node (node (lf 12282224791) (lf 1745101) (lf 860217) (lf 12483076154)) (node (lf 319523) (lf 1712209) (lf 3326259) (lf 319523)) (node (lf 97318524510351) (lf 139103053766813) (lf 3375473) (lf 97318524510351)) (node (lf 3825655861) (lf 130307900137643) (lf 113260167282716) (lf 3825655861)))) (node (node (node (lf 95118293082253) (lf 846779546229620890) (lf 139104127639757) (lf 128653464518686)) (node (lf 14698127515) (lf 50033081278475) (lf 3162371) (lf 128656685744206)) (node (lf 127005875364007) (lf 133605092925651) (lf 3195205) (lf 127005875364007)) (node (lf 132503030833297) (lf 133606435250403) (lf 3359103) (lf 132503030833297))) (node (node (lf 1187857) (lf 4094009373) (lf 16175145137) (lf 12215238710)) (node (lf 18144022454287) (lf 6241787981) (lf 3244315) (lf 131956025983066)) (node (lf 15637881001) (lf 118211594469526) (lf 3293523) (lf 15637881001)) (node (lf 16308953267) (lf 1612345848116297798) (lf 119856431841296) (lf 16308953267))) (node (node (lf 14295441557) (lf 3825606689) (lf 2007157) (lf 14362787894)) (node (lf 2214846481) (lf 44535523139599) (lf 3211559) (lf 138553901154406)) (node (lf 4094042157) (lf 6241869901) (lf 3424615) (lf 4094042157)) (node (lf 1499191) (lf 132506789159081) (lf 1876120) (lf 1499191))) (node (node (lf 6789122479188201341064) (lf 56630151012359) (lf 68727329235005) (lf 131953878499386)) (node (lf 10773348927599370633250) (lf 7583965261) (lf 3506487) (lf 10773348927599370633250)) (node (lf 792729753094504590) (lf 1135028616360984732) (lf 3391859) (lf 792729753094504590)) (node (lf 466997) (lf 129758144315562) (lf 15369207836) (lf 466997))))) (node (node (node (node (lf 4764852231) (lf 101717040857240) (lf 62129722712109) (lf 138548935098396)) (node (lf 32437673631771) (lf 127008023060679) (lf 1711436585126035516) (lf 14630469699)) (node (lf 1876141) (lf 114912858316945) (lf 3522875) (lf 1876141)) (node (lf 3288702993) (lf 6376087583) (lf 3252619) (lf 3288702993))) (node (node (lf 17043571204103) (lf 1548349) (lf 9298226494919463764140) (lf 12214255651)) (node (lf 1286173) (lf 129206509478091) (lf 3293443) (lf 1753189)) (node (lf 3288670247) (lf 14698602707) (lf 3162439) (lf 3288670247)) (node (lf 63225878454323) (lf 827491) (lf 3506559) (lf 63225878454323))) (node (node (lf 1466517) (lf 139100906021045) (lf 1666395641519816786) (lf 14631157850)) (node (lf 10551960966121102950414) (lf 14832738507) (lf 3408159) (lf 15704342629)) (node (lf 10994520700901422022666) (lf 51133398212635) (lf 3490139) (lf 10994520700901422022666)) (node (lf 4094107701) (lf 127008828350631) (lf 133050571571216) (lf 4094107701))) (node (node (lf 152835740327942) (lf 581699) (lf 139104664576213) (lf 128655075131446)) (node (lf 270365) (lf 12322848423038629232654) (lf 3309867) (lf 138554572243056)) (node (lf 12684992683) (lf 6241755165) (lf 3457387) (lf 12684992683)) (node (lf 1396146124410372118) (lf 59930565173291) (lf 16912679036) (lf 1396146124410372118)))) (node (node (node (lf 110511187435657) (lf 33539064487979) (lf 68727060930605) (lf 102265185058846)) (node (lf 50029859659787) (lf 126458200129735) (lf 16980484317) (lf 16241279043)) (node (lf 56628540153895) (lf 132505178579089) (lf 3408193) (lf 56628540153895)) (node (lf 7583703057) (lf 663585) (lf 3473785) (lf 7583703057))) (node (node (lf 9961593089371192508422) (lf 8389107771) (lf 62129722499121) (lf 14630469667)) (node (lf 121508719730829) (lf 128656686547147) (lf 3482023) (lf 16107880560)) (node (lf 11879653543) (lf 16443416787) (lf 3359055) (lf 11879653543)) (node (lf 11289920815357093109794) (lf 1876195) (lf 86871082516496) (lf 11289920815357093109794))) (node (node (lf 1728663) (lf 139100905971869) (lf 134706483716307) (lf 15704899690)) (node (lf 87971601793174) (lf 15906513101) (lf 3178789) (lf 16241279077)) (node (lf 129205167055019) (lf 12765570287405265141786) (lf 3490145) (lf 129205167055019)) (node (lf 12416622771) (lf 127008761233574) (lf 1425560) (lf 12416622771))) (node (node (lf 100615985504407) (lf 178127595208770) (lf 1135041811574325428) (lf 113262180548666)) (node (lf 88521357598865) (lf 114363102478478) (lf 3162419) (lf 88521357598865)) (node (lf 15906250925) (lf 121510733455517) (lf 3309933) (lf 15906250925)) (node (lf 101167352037526) (lf 1630361895557480490) (lf 100066027552796) (lf 101167352037526)))) (node (node (node (lf 2885902347) (lf 1414163272302936090) (lf 139104396091627) (lf 10604027934)) (node (lf 102815008792731) (lf 1663051) (lf 3129438) (lf 13825253454)) (node (lf 100617059377319) (lf 185823505571906) (lf 3522881) (lf 100617059377319)) (node (lf 97318524493969) (lf 106993846205060452603936802) (lf 3391869) (lf 97318524493969))) (node (node (lf 113811198828687) (lf 68723570860077) (lf 1657386792527724592) (lf 16107044899)) (node (lf 8117414157133615939724) (lf 5436448843) (lf 3244303) (lf 15369715802)) (node (lf 12416589993) (lf 14430126278) (lf 3260753) (lf 12416589993)) (node (lf 16308936883) (lf 1892455) (lf 102264245534736) (lf 16308936883))) (node (node (lf 945853788618670228) (lf 4094107697) (lf 134156727894194) (lf 102266795671606)) (node (lf 1318945) (lf 8707854109071898132620) (lf 3309861) (lf 128658296356966)) (node (lf 3288703019) (lf 120960977551514) (lf 3309923) (lf 3288703019)) (node (lf 16443187381) (lf 13282160193960349040680) (lf 13825671246) (lf 16443187381))) (node (node (lf 14429708439) (lf 1876181) (lf 206715971502136) (lf 15369453626)) (node (lf 352291) (lf 5436465229) (lf 3359031) (lf 352291)) (node (lf 96218744414351) (lf 139103053717661) (lf 3457393) (lf 96218744414351)) (node (lf 3825655849) (lf 129207851638955) (lf 14362574876) (lf 3825655849)))) (node (node (node (lf 112710479126669) (lf 103366643826858) (lf 139104127639725) (lf 131951999451166)) (node (lf 120409073885339) (lf 58829174300683) (lf 3187075) (lf 131955220676686)) (node (lf 100067236446375) (lf 14430150867) (lf 3227973) (lf 100067236446375)) (node (lf 132503030800529) (lf 128658297356515) (lf 3383707) (lf 132503030800529))) (node (node (lf 114908697059465) (lf 8389107757) (lf 1085497268139327664) (lf 12483674170)) (node (lf 52229017165851) (lf 7315529805) (lf 3375389) (lf 133055537627226)) (node (lf 8560118009301034123400) (lf 14430027926) (lf 3342675) (lf 8560118009301034123400)) (node (lf 16308986035) (lf 1612345848116297766) (lf 9664503824) (lf 16308986035))) (node (node (lf 99516339658901) (lf 175925887434800) (lf 8389566579) (lf 119858981978166)) (node (lf 2214846481) (lf 43435743043599) (lf 3309863) (lf 131957099724906)) (node (lf 3288702989) (lf 8389369947) (lf 3457383) (lf 3288702989)) (node (lf 31339772796951) (lf 1049465172316979368) (lf 15436284006) (lf 31339772796951))) (node (node (lf 720660063086346376) (lf 1468216364241534982) (lf 68726792364093) (lf 133053390143546)) (node (lf 1417385) (lf 5436448785) (lf 3522871) (lf 1417385)) (node (lf 96768768688270) (lf 778331) (lf 3424627) (lf 96768768688270)) (node (lf 466985) (lf 129207784521898) (lf 126454307012636) (lf 466985))))) (node (node (node (node (lf 2617434119) (lf 101717040758936) (lf 68726792478797) (lf 10603487262)) (node (lf 50029859676187) (lf 127008023109831) (lf 16980549869) (lf 1876035)) (node (lf 1876149) (lf 132505178595529) (lf 3277117) (lf 1876149)) (node (lf 7583703085) (lf 6375989279) (lf 3375481) (lf 7583703085))) (node (node (lf 43432789811215) (lf 4094124085) (lf 9298240007367613317292) (lf 12482723875)) (node (lf 85837127663781805736280084) (lf 129207314784459) (lf 3326211) (lf 1876182)) (node (lf 3825541159) (lf 16309215443) (lf 3211591) (lf 3825541159)) (node (lf 63225878470707) (lf 860261) (lf 3539327) (lf 63225878470707))) (node (node (lf 1728661) (lf 103916399599773) (lf 1666395641519816754) (lf 1425509)) (node (lf 10551960965571011592206) (lf 15906480331) (lf 3440927) (lf 15705350250)) (node (lf 10994736873683535806474) (lf 12765570287955625001034) (lf 3244381) (lf 10994736873683535806474)) (node (lf 3825639445) (lf 127558852821190) (lf 138548129792016) (lf 3825639445))) (node (node (lf 10671562903) (lf 614467) (lf 139104664576181) (lf 131953610063926)) (node (lf 270353) (lf 114912858300559) (lf 3326251) (lf 138554706460786)) (node (lf 11611234445) (lf 8389369885) (lf 3539307) (lf 11611234445)) (node (lf 828762948696850582) (lf 1630362445917470794) (lf 86871887822876) (lf 828762948696850582)))) (node (node (node (lf 1812062219) (lf 33539064487963) (lf 110016382146554406048989228) (lf 113260301500446)) (node (lf 50031738740763) (lf 14027399367) (lf 16980484285) (lf 16912449603)) (node (lf 56628540137479) (lf 132505178546321) (lf 3440961) (lf 56628540137479)) (node (lf 11216124826914660876304) (lf 1585318752055590944) (lf 3187075) (lf 11216124826914660876304))) (node (node (lf 96217938927759) (lf 33539064504349) (lf 62129454063665) (lf 1876003)) (node (lf 6936696433977169445004) (lf 128657491853515) (lf 3514795) (lf 16242098290)) (node (lf 12416524455) (lf 16443482325) (lf 3457359) (lf 12416524455)) (node (lf 102816619602099) (lf 1908965) (lf 9663963152) (lf 102816619602099))) (node (node (lf 1466523) (lf 139100905906333) (lf 134706483716275) (lf 16107552880)) (node (lf 87971601793166) (lf 14027432077) (lf 3195173) (lf 16242221170)) (node (lf 102266259734699) (lf 121510733439179) (lf 3514795) (lf 102266259734699)) (node (lf 12685058227) (lf 1908841) (lf 12215058486) (lf 12685058227))) (node (node (lf 118208171548823) (lf 1679561) (lf 958569) (lf 14362820666)) (node (lf 88521223381137) (lf 114363102445710) (lf 3277107) (lf 88521223381137)) (node (lf 12684992653) (lf 139103053766861) (lf 3342701) (lf 12684992653)) (node (lf 100617260679318) (lf 130307900334283) (lf 102265050841116) (lf 100617260679318)))) (node (node (node (lf 5033385995) (lf 1414162721943142426) (lf 132507057873101) (lf 15369224222)) (node (lf 120407194837147) (lf 50033081294923) (lf 2072817) (lf 15369617486)) (node (lf 127005338443943) (lf 185825116184642) (lf 3547567) (lf 127005338443943)) (node (lf 132503030849705) (lf 106994141352965631956762658) (lf 3416479) (lf 132503030849705))) (node (node (lf 95668115996815) (lf 4094074909) (lf 1657386792259289136) (lf 16241279011)) (node (lf 8117414157133615890572) (lf 6241755211) (lf 3277077) (lf 126458467762266)) (node (lf 11879653513) (lf 118211594469526) (lf 3162451) (lf 11879653513)) (node (lf 12550856883) (lf 57731273482311) (lf 113259361976336) (lf 12550856883))) (node (node (lf 18522472469) (lf 4094107681) (lf 134156727763122) (lf 12214362166)) (node (lf 2214846493) (lf 1695823) (lf 3326245) (lf 131956831289446)) (node (lf 4094009387) (lf 120410617757850) (lf 3342691) (lf 4094009387)) (node (lf 12685058197) (lf 132506789404873) (lf 1753240) (lf 12685058197))) (node (node (lf 14429905047) (lf 125358554317000) (lf 2072701) (lf 126456320278586)) (node (lf 417827) (lf 7583965263) (lf 3408183) (lf 417827)) (node (lf 792729753094504590) (lf 139103053652125) (lf 3482023) (lf 792729753094504590)) (node (lf 466999) (lf 129758144512202) (lf 119857237147676) (lf 466999)))) (node (node (node (lf 112711552868493) (lf 103366643826842) (lf 130307900154029) (lf 133051511095326)) (node (lf 12550660251) (lf 99739700883462732043010058) (lf 3195139) (lf 133054732320846)) (node (lf 126455515512999) (lf 133605361361107) (lf 3260741) (lf 126455515512999)) (node (lf 1466419) (lf 133056343867619) (lf 3408255) (lf 1466419))) (node (node (lf 7674638247921714299016) (lf 8389107741) (lf 1990771) (lf 1425475)) (node (lf 17044242358287) (lf 5436448781) (lf 3490077) (lf 138553095848026)) (node (lf 1400875) (lf 118211594469526) (lf 3359067) (lf 1400875)) (node (lf 1482805) (lf 1612345848116068390) (lf 15369109520) (lf 1482805))) (node (node (lf 117108525703317) (lf 175925887434784) (lf 7852679221) (lf 12214640694)) (node (lf 270367) (lf 12322848423588720623686) (lf 3326247) (lf 133056611369066)) (node (lf 7315267629) (lf 6241869853) (lf 3539303) (lf 7315267629)) (node (lf 1396146674501828646) (lf 1080992018976014504) (lf 15704719466) (lf 1396146674501828646))) (node (node (lf 828750302635278484) (lf 1468229558381068294) (lf 1711436585663037532) (lf 138550948364346)) (node (lf 1482921) (lf 7583965201) (lf 3359035) (lf 1482921)) (node (lf 96768768655502) (lf 778319) (lf 3539315) (lf 96768768655502)) (node (lf 101717107974297) (lf 1941613) (lf 128653330300956) (lf 101717107974297))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1042374c3230669 0x6342d846eb8752 0x1bbe1bf82de8ddb 0x3e41de46f185ee) (w 0xa3c17646f381e6 0xc9c19a46f585e2 0x15641dd864a8def 0x1bb421b85730966)) (q (w 0x130e2ce84c28df3 0x23c13180c10a16 0x186433b837d01be 0x1bb423983d10d6e) (w 0x1ac19c46fb8c9e 0xa941fb844d0dfb 0xecc232828104ee 0xc1437d46ff890e))) (q (q (w 0x87c0a7816705aa 0x59e03080750092 0xfea37dc59d0a15 0x3020b3c2a502ce) (w 0xbcc37c4701811e 0x125c2f0803705da 0x1be6024821e806f 0xc1416a801f029e)) (q (w 0xe4424b8167006e 0xa941fd807507ee 0xcc18282ec803f 0x11d4256858c806f) (w 0x12c428a41678aba 0x157c2c6c2630a2b 0xeec06f81f7031a 0x17742e585cf0b52)))) (q (q (q (w 0x98c25785128abf 0xf442af47038992 0x7c03b80370bba 0xd4437f85e100ea) (w 0xe44226844f0672 0xa0413b82a507ee 0x125c1d98279050e 0x11942458489090e)) (q (w 0xde2c58588803f 0x7c37b455f8a1e 0x16261cd83c6803f 0x125237bc327067d) (w 0x132425785a58b4a 0x1c161c080c50dff 0x1c1e259859b0929 0x16742cd47098b0e))) (q (q (w 0x1c3624a870b8a96 0x135227fc59d09fd 0x1c3e07d85210a92 0x12b42ae471184da) (w 0x7aa38ac3c10e27 0x52c08f4717825e 0x7bc0f5812f0212 0x52c0dd811c8e33)) (q (w 0xf341e381330212 0x52c321471b8506 0xf341e381330212 0x161c23a42838506) (w 0x196c2cd81f70966 0xf4438c84b3892a 0x1c6622d83b3076a 0x13438c82830d51))))) (q (q (q (q (w 0x125c356846708a2 0x1194152827707f2 0xaa4351837d0766 0xa0e243801f07ee) (w 0x1aa41e881bb0965 0xdf414184590e36 0xaa415286a304ee 0x116c1d983f707f2)) (q (w 0x7c356846708ca 0xd42141c497090e 0x1c2423a44878552 0x175a38cc1f70967) (w 0x59c1de471b80d2 0x7bc0f5810b03e2 0xdf438c865b0e36 0x1aa41e884870d46))) (q (q (w 0xe441cd844d089e 0x116c00f86ad0506 0xf7a00fc489092e 0x1c433241678266) (w 0x11d40fb83390bbe 0x13c1a9428387a2 0x1c66025833e889f 0xa1c36a87090505)) (q (w 0x113c35c837d0e32 0x1b74244845b08b2 0xa0e00f86ab092e 0x113e2cd859d0ae5) (w 0x7c35583270505 0x113414383348507 0x7c3558283073a 0xc2413b401f8766)))) (q (q (q (w 0x6ec0f54283860a 0x13c22c430580d2 0x113625884ca8613 0x1344265c5850ad5) (w 0x1472384c0fb0822 0x104613684110996 0x1802265c1b903d5 0x180238cc6bb06be)) (q (w 0x124067471b8456 0x8ac2fb471d81a2 0x534306471f84be 0x4b409047218c12) (w 0xd4391c17d0302 0x1c9e04780c28e4b 0xe04309472981be 0x11cc21b472b86fa))) (q (q (w 0x142c2b982630e5b 0x13b62c784ec8e5f 0x6ae07d81ab099a 0xf72398c1f703bd) (w 0x972399c2910786 0x7542364735845a 0x118411884808e6f 0xa2c18182768e73)) (q (w 0x13fc2854303851e 0x8b412f82110e77 0x46c1e4473d81be 0x1d06125821e8e7f) (w 0x1824321806f0199 0x1d1601a80ce8e87 0x1d1e31d80350cb1 0x14ba2a6c54f0a99)))))) (q (q (q (q (q (w 0x153c298452f8aee 0x12ae25584f88a63 0x13e62ca85970a19 0x140229fc59d0a7d) (w 0x26c33847498b2e 0x15c4269474b8132 0x15e02b80fb096e 0xd5225bc5a10929)) (q (w 0x18422d0c36f0546 0x13d23a6c691070e 0x1d3e28584f58b3a 0x168a263c4ab098d) (w 0x7dc32d47518aee 0x1d5608d81ee8ea7 0x16521b7c36f04ed 0x12bc26447578b2e))) (q (q (w 0x6b425184ee895f 0x1a9c08444a389a6 0x1d6628c826c8993 0x135a3adc6d30211) (w 0x1c3a254c0fb0952 0x87226bc26d038e 0x524387c221009e 0x1d7e03380cc8ebb)) (q (w 0xc9419c4761813e 0x1d9601a80d28ec7 0x3323b3c0750199 0x167429647698142) (w 0xe3c171854b0a5b 0x15062cb85408ed7 0xbba3b6c39b08b1 0xf641e5476f8502)))) (q (q (q (w 0xe143514771822e 0x46c0c047738c22 0x8b411586048eeb 0x98437d859a8eef) (w 0x8ac33e46fb892a 0x8fc37047798c06 0xf441df477b8bfe 0x1dfe1c086108efb)) (q (w 0x187c3c0c3930c35 0x1e161c086168f07 0x1e1e1d683b308a5 0x7aa3c4c31d0671) (w 0x15d23c5c069036e 0x3fc10244ad895a 0x162c2be4205840e 0x15d616182ae840f))) (q (q (w 0x3322bcc59d0af1 0x1e36037857d81d2 0xd4c1ab82c50559 0x1e460db821e8f1f) (w 0x13e624184f904bd 0x1e4e2bd859709ed 0x10923cac0930199 0x163c24d44258762)) (q (w 0x3ec00084cd0f2f 0x1e6e1e784748f33 0x18822bdc5970af5 0x126c000479d88ba) (w 0x1174224449b893a 0x1e7e0b18152893b 0x1a4a3d0c1f70c75 0x14123d1c37d06fe))))) (q (q (q (q (w 0x13406644b18962 0xe7e1d6839e8f4b 0xfe23d3c1f704c5 0xe0430747a9882a) (w 0x5340be47ab86fe 0x1ebe1c085ca8f5b 0xd441b5c36b06dd 0x1ec61bf869086df)) (q (w 0x13323d9c06b066d 0x1ed607d85370b1e 0x15923dbc0a306a5 0x140e28185658aee) (w 0x1ee60b2816b02f9 0x84a096c12d02f9 0xdf432247bb834e 0x158e2cb85628f7b))) (q (q (w 0x140e10a850307d1 0x14da3dfc4b10421 0x14aa29bc5190b1e 0xa7c28c852b8b1e) (w 0x1174350429f84da 0x1f0e20084848f83 0xd443e2c05106a9 0x1f26140833c8f8f)) (q (w 0xd5a3e5c1d50411 0x100421a47cd8646 0x156e2c5855a8f9f 0xce22c5c717023d) (w 0x28406947178092 0xb141a947d180ea 0x1f5602883388fa7 0x8223ebc19f03dd)))) (q (q (q (w 0xc4376420981fa 0x1f6e08e83c88fb3 0x334027858b03dd 0x1e5c28c458b80e6) (w 0x1e6228cc26d0002 0xeb41ce47978342 0x1f761918338873b 0xc7c1a9832f08a5)) (q (w 0x128e25180fa8fbf 0x11623e9c7d306ad 0xf141cf47e18372 0x1f962a0859e8fc7) (w 0xd743f3c495068e 0xa6c28c47e986fa 0xa3c1e54297852e 0xab41a842938526))) (q (q (w 0x78426380c48537 0x1fb611f825e8fd7 0x11460e8845108d5 0xd2a235c40107cd) (w 0x3023f7c299010e 0x3ac38e47f1810a 0x9dc18c82aa8fe7 0x1fde143833e8feb)) (q (w 0xfda096c12d0301 0x3423fcc2a50836 0x6e422a47fb81da 0x1ffe10f863c8ffb) (w 0xf22400c2f70861 0x1c02401c11907b2 0x167c24a46ff8dfe 0x201e12585ea900b))))))) (q (q (q (q (q (q (w 0x12542ca85970b3d 0xd742cfc47f0b2b 0x202622d84650ca6 0x1202291c52304d9) (w 0x1dc19c480b8b26 0x12543a8855c901b 0x1d4632783d10776 0xce2407c0710b99)) (q (w 0x204e22b88118096 0x20261ff837d1011 0x125240ac7a108e9 0x1d4432548178b46) (w 0x191440488128ea3 0x35406648098c86 0x85c25885a69027 0x13c22b4819892a))) (q (q (w 0x20241ab8351065e 0x11644088642865f 0x13f2197c32f07de 0x7842d383ef8a2e) (w 0x165c40244fd892a 0x12ce3d084b28b2f 0xcd2404c81108b1 0xc4304481b8516)) (q (w 0xa3417540318b62 0x207e03b81ea903b 0x1822410c1bd029d 0x10cc24a83850fb2) (w 0x16742bb85730b46 0xf441dd85590aba 0x193c41083fd0722 0x7a440a455d8c96)))) (q (q (q (w 0x47c2ac859d0b0e 0x11b41e880ff0776 0x116422d83910e6e 0xbb413c855d08ae) (w 0x192c327864905d6 0x15760e8846c8ab3 0x13f403083390c85 0x2d22bbc63b0f42)) (q (w 0x23c2f5860901d6 0x84c37683610106 0x164c2828433090a 0x169c2ce85170ae6) (w 0x94411684950b36 0x15dc0d881b90c7a 0x193c169819f07a2 0x19041c186530c96))) (q (q (w 0xb44166841f0ab2 0x9dc163841b082e 0x6c61ff832f0c92 0xb4e1e8845b0965) (w 0x3fc169811f03d1 0x6c422b873708da 0xffc2ac86410706 0x193c20f82cd058e)) (q (w 0x9dc20d84170c96 0x191207fc649065e 0xb4416380ff06a2 0x3fe324832f04ee) (w 0xe6c22c882107f9 0x9dc163841f01fe 0x182207fc649065e 0x1340f5411f81be))))) (q (q (q (q (w 0xb4e20d84988363 0xcbe13b831b0c85 0xb4e07f864905a6 0x19241698417065d) (w 0x113c24a40ff81fe 0xcbe1e883ba85a7 0x9b21a8c05308a9 0x59c1e6441f8a3a)) (q (w 0x165c2804167878e 0x87a259c215089f 0x1ac2e6450183b2 0x147607385b08a0b) (w 0x1252290c52104d9 0x157422c4559870a 0x57c208455d88a6 0x37c07380308aef))) (q (q (w 0x165e28283388063 0x1d0c30480930bd5 0x166e06a80df01ca 0x18f22cec4970ca5) (w 0x168e0478087100e 0x151229bc53704d9 0x17c19845458a9e 0x16c603980cc8663)) (q (w 0x84a31ec2ab07ed 0x203c3d0444f889e 0x1d0e2cb86428ddb 0xe3a2afc55f04bd) (w 0x15661ae85590e16 0x1c2e24a87e50691 0xb8a3d0c0270185 0xebc39947d984f2)))) (q (q (q (w 0x1cde1d987368e67 0x108a236c3b308d9 0xebc1ef44238762 0x109e1d8842687bf) (w 0xf72210c3b10841 0xecc22843dd875e 0x51e07a814688a3 0x118a1eac3a707a9)) (q (w 0x99413f44638756 0xa8613382a084ff 0x6a20d6c0f70359 0x3cc08841a981ee) (w 0x104e1d484128223 0xc52207c3a9081d 0x9a418b431584d2 0x51607a8144862f))) (q (q (w 0x9f2089c0f30225 0x3e41cb427d84ca 0xe5607c8394872f 0x1e221ccc0f90731) (w 0xe1438047e580d6 0x1ca61c087288e03 0xa5a0d5c0f70355 0xe042ac429784ce)) (q (w 0x129625280008ab3 0x2253c4a70001 0x1284000449f893e 0x128626680fa8003) (w 0x3ea266c4cf01f5 0x134c07d44cf89a2 0x3ee26a80fa89a3 0x9b2269c51b04d9)))))) (q (q (q (q (q (w 0x169c24a426d8a3e 0x12fe2a784be892b 0x154a260c5170981 0x163c29244d58b1e) (w 0x13662c784d88a2f 0x127a270c58f09c1 0x1644266449f8b22 0x134e2c884d2899b)) (q (w 0x133a000c5850001 0x161420f44cf8b0a 0x146e2b88534883f 0x9b2268c57109a1) (w 0x1524294426d8ae2 0x14962a4853a8a3f 0x1482252c5490949 0x142426f45218a92))) (q (q (w 0x139e28484e689bf 0x129a279c50909e5 0x9ac1cb44a78a12 0xe561358394872f) (w 0xe5a1ccc26b0731 0xe941ca4397874a 0xe661d28398872b 0x1cca1d0c3ad0741)) (q (w 0xcb422845098266 0x14a6115825e88a3 0x54229ac3d30e21 0x546111821f02ca) (w 0x13c229dc7070a15 0xcb422c4549894a 0x159440b432d88aa 0x153e326864f08d6)))) (q (q (q (w 0x98a2a9c23d0951 0xc4c22b45718a76 0x20c18983528b0b 0x169425780c08b1f) (w 0x169e13c82de8b23 0x97a399c51504bd 0x169c19a48078a76 0x109a1a1c3130686)) (q (w 0x203e1fe85a782d2 0x15b240ac0610679 0x20860b0840f0a42 0xf56266856107a9) (w 0x1c422b0c0750671 0x1202205c40d0816 0xb4c218440d8eae 0x208e189833885a7))) (q (q (w 0x2096041819f043d 0x5661f381590825 0x1f9a413c537062d 0x1413f47e78532) (w 0xbdc17086f11053 0x20b603783389057 0xdd61ba837704ed 0xe3c41680bb0c11)) (q (w 0x1534189834b05c2 0x16943f385410a62 0xd1a05dc299100a 0xe6c18983f7052a) (w 0xedc21843778e86 0x15cc1f3882b0de2 0x169438385630a62 0x3fc3268299100a))))) (q (q (q (q (w 0x12a42b7482b87fe 0xb7c29388288adf 0x20be1c484d305c2 0xe3c418c59b0b99) (w 0x70c12f483385ee 0x3ec22f81fb0892 0x148439781870316 0xd6c321838b0686)) (q (w 0x14c438382f71066 0x125428a85a50a9a 0x18fc31184b7040e 0x13419a43438c8e) (w 0x103a41ac33d1067 0xbd4410440f8ad6 0x11741c7847f0906 0x191c24b86530b36))) (q (q (w 0x20143ab864f0c7e 0xf5c1e348378b9a 0xac2534839850a 0x9e404682e51077) (w 0x18fc41683350c12 0x2ec17a85230c46 0xa643f3834b0626 0x191c32185cd106e)) (q (w 0x151429883430c7e 0x47241bc5a50a9a 0xd742ce411d80e2 0xd0e1a1864f106e) (w 0xbdc386859b071d 0x209a2cdc5cd0c9e 0x191c3f380bb05ea 0xe6c41c40bb8c7e)))) (q (q (q (w 0x155207fc0ff0b3b 0x20de1cb83170a4a 0xb7a18bc317068d 0xeea414c2e11052) (w 0x155418b839905b2 0xbd413685210a72 0x153423f838f08de 0x16942ad85410eae)) (q (w 0x3fc32584b7100a 0x194431f864707fe 0x3fe2e680bb0c9a 0x11cc21e818304c5) (w 0x20f616c83bb079e 0xddc1c7864b05e6 0x14542ad85410a9a 0x12dc40285a50fd2))) (q (q (w 0xe643a18313092a 0x9dc15985210aaa 0x191c32487430636 0x2ec32686510c7e) (w 0xc5a1bbc0ff0b9a 0xbd41368539107a 0x15042a6838f05e6 0x20142d285150ab6)) (q (w 0x192c1c88495096e 0xddc137859d0c7a 0x191c05d864d01fe 0x19441a082d70c7e) (w 0x125c32988310b9a 0x2ee1a186430b36 0x193207fc39b0ab9 0x20bc14282990b12)))))))) (q (q (q (q (q (q (q (w 0x10c41e783d10c96 0x169440b8531095a 0x134c29383891056 0xffc1ad863f0c8e) (w 0x9ec00884a6862f 0xfac41782df05c2 0x20142d285630a62 0x193c20a864d0532)) (q (w 0x194c31183ff062e 0x191c291838906ba 0xfda18bc35b0c7e 0xa6432683778736) (w 0x191c325882f052a 0x209a2cdc35b0c7e 0x129a2cec63f0c8e 0x9ec2ce834d001e))) (q (q (w 0x1bac14c86f105c2 0xf44218843702be 0x150429884ad0b36 0x188c40285a5102e) (w 0x15ac291838906ba 0xd6c31f8647083e 0x193a18bc651062e 0xd743298317092e)) (q (w 0x2ee05d83430c86 0xc5e232831b08a5 0xf2a1a1c0710679 0x119c22a43cb850a) (w 0xaec15b82de88cb 0x166e16382ac8ad7 0xd4a2cec7a506a5 0x20ae18986eb8136)))) (q (q (q (w 0xda620f854706d1 0x15da20fc3150889 0xf4421884370582 0xb0415b83e68a8f) (w 0x165e19285968aef 0x191229bc537083d 0x2ee05d86430b2e 0xf222cbc00b0279)) (q (w 0x87a417c3cd0522 0x27410f44918922 0x20f60ec846c9063 0x15241fc1bd0445) (w 0x13c0f5484180b2 0x21162ca84829087 0x1bea423c22d0901 0x11c42414849845a))) (q (q (w 0x7f40c5825c9097 0x121424184610816 0x213e1428834909b 0x208a428c3270671) (w 0xab41aa485380c2 0xa6e14d8051055b 0x9da42ac1b903d1 0x169a1b8c37106da)) (q (w 0x169e1fb83fd05a2 0x138e26784e3028d 0x1672386c70d071d 0x1f622cec09701d6) (w 0x1f66069833d0042 0x9da42bc41707ed 0x8b412f441b8836 0x216e19286ea90b3))))) (q (q (q (q (w 0x51242ec22d04c1 0x1112270c4a109c2 0xf1a42fc4b7040e 0x6dc0f74861879e) (w 0x2196194845890c7 0x114a433c2cb04ed 0x1354250435186a2 0x169c3e343998732)) (q (w 0x21a614383c68b4f 0x53a00cc019053d 0x1f9413b429f82d2 0x21b6092871090d7) (w 0x13a60c784cd09d1 0xa863ac852b0541 0x14ae077801b015d 0x9e4282c5050679))) (q (q (w 0x21c632183bb10df 0x87a439c2871069 0xbcc38648758096 0x169e15485a690ef) (w 0x20d243cc37106a9 0x21cc320487b8502 0x1144249487d8176 0x102c09383be90ff)) (q (w 0x11fc28281c504f2 0x191c22e848308ea 0x192c1e886230c7e 0x1c1c2c985870c9e) (w 0x1732093c4b70ab6 0x194c3fc887b10d6 0x2ec3208649024e 0x49e43e8651073e)))) (q (q (q (w 0x173443582a510ad 0x49c43e839f10f6 0x49e05d86410c92 0x121a282c325090d) (w 0x190a324c2a90f8a 0x4742e64127824e 0x16c02a411d867a 0x1fe622e84828f8b)) (q (w 0xf3443481330239 0x19043218857850e 0x21ae09383a10176 0x21c243dc4d30a4d) (w 0x156c325864f07a2 0xc4c37e4871896e 0x125c329845d088a 0x12dc10385cd10e2))) (q (q (w 0x21ac32583930c86 0x49e32881270c9a 0x11160c3818b0951 0x21ae1e9810d0779) (w 0x1822438c29505d9 0x37c01885eb0fe6 0x1fce193880c8063 0xd5a3a1c3270e85)) (q (w 0x1542406c3290146 0xffc21e458d8b1a 0x1d0c3214881890a 0x23c3ff4127824e) (w 0xfa22d1c0830b46 0x20142a785630032 0x2ec31f86470726 0x66326864f0802)))))) (q (q (q (q (q (w 0x21a41e683d90239 0x21cc325411d850e 0xd8c1ac85050032 0x49c329835d0c8a) (w 0x190c32880bb0c82 0x14161ac86488033 0x1904093835d0c8a 0x117429b454f8176)) (q (w 0x192c1c988050af6 0x18fc3238643023a 0x1904093835d06c6 0xe8432686530176) (w 0x194c32880190a9e 0x4760a183ec8033 0x6429bc3290dd5 0xd7432283670bd6))) (q (q (w 0x6609383590ca6 0x1fda2a7c22504c1 0x151a329c0510092 0x193c38385730712) (w 0xf84439864b092e 0x49c23b863f0c8e 0x1d42375c0bb0c82 0xef23a1c64b0726)) (q (w 0x145c13e800907a2 0x191c32787430eb2 0x2ec093835b0c7e 0x192c25b855b0726) (w 0x19341d08857092e 0x2ec32086430dd6 0x1bae32286510032 0x19023a1c87d0c85)))) (q (q (q (w 0x1d42282c0bb0a0a 0x1414326839310de 0x1bac32884970c86 0x49c3a1864b0032) (w 0x13f40cf85a28a0b 0x1c4304863b0b22 0x1734030806f0dda 0x2ec3208287067a)) (q (w 0x168e32180190c8a 0x97c326c1cb08e9 0x61c0c584a903f6 0x1c1c01b850b0e5e) (w 0xd6c1c48523096e 0x193c2d1864b07a2 0x18fc3238645092e 0x6600c81270c46))) (q (q (w 0x121c329839d0611 0x49c1ac832306a6 0x2ec32080190a0a 0xd7c01840198c86) (w 0x2ec3208019024e 0xc632280190a3a 0x3942f5859d023d 0x49c1ac80190062)) (q (w 0x2ca00cc0190a3a 0x87a018c21f008a 0x47e04c80bb837a 0x1ba2093c5931099) (w 0x13cc29143098502 0x4fc1f444878352 0x147604483488a0b 0x173a2cec39b02cd))))) (q (q (q (q (w 0x37c30585a380ce 0x17b41b3866a8c47 0x19ac12585ec8c7f 0x15a320c35d06be) (w 0x29c094815d038e 0x130412f82610152 0x15e11585510a2a 0xd24189882d0cb5)) (q (w 0xafc26b41c78a7e 0x2a4053812902ba 0x12f412f8261014f 0x195c04481c70a16) (w 0x1e52054c65f0c4a 0x37c2f6860b0c46 0x1d7a0aec0d501ca 0xafe07481c78126))) (q (q (w 0x38c06680930bd9 0xba41ab44bd81aa 0x1daa260c325067e 0x197419f835f04f2) (w 0x24c05080510bda 0x1d1c17c837f0042 0x16cc32d8075097a 0x88a26bc63b005e)) (q (w 0x199432a8551829a 0xb841a482990112 0xe3c2a5852d0a7e 0x173a296c37f06be) (w 0x197429685ed057e 0xce41898053064a 0x8417c84bd09ae 0x1d401785b30e8e)))) (q (q (q (w 0xff215fc65b0c76 0x3b42e744bd8736 0x16cc15f804901a2 0xdf4050865c81db) (w 0x2a402b838e89af 0x197432a835f0456 0x28404f85ed01e2 0x20c32f86250126)) (q (w 0x1c7426b80ed0076 0x3842f64057857e 0x15e07680570126 0xafc02b85a301a5) (w 0x2a604584a680af 0x3b60fd823904bd 0x88a078c2bd0825 0x42215fc221039e))) (q (q (w 0x27411044d78cc2 0x168e0cc817c8a5b 0x602311c14d0441 0xf2231dc17f0f3e) (w 0x15c3054647822e 0xfe416382aa8c97 0x482375c3fd0c9f 0xe6c40746ed8266)) (q (w 0x45c0bc474386ee 0x21c1c280c28e8f 0x38e07185e68ea3 0xce4395804906ad) (w 0xdac1a9475f8efe 0x9dc3f287ae8ed7 0x1dfa151c2810546 0x1e14151479f866a))))))) (q (q (q (q (q (q (w 0x1dfc3cf872b0ebe 0x1cac3bf83250f56 0x1cae0e782528547 0x219a3afc0750545) (w 0xa3c1ab83550656 0x1e1607e81528eff 0x12022bac57505dd 0x1f44151479f8812)) (q (w 0x1da603a87688f57 0x1ebe3d887a30546 0x1a423d8c32308b1 0x1eae3d1837f0f56) (w 0xa8c3d580cb0ec5 0x1ebc3d1837f0d22 0x1eae08d81ec8f47 0xd406980670bad))) (q (q (w 0xd43e882a30f46 0xa8c05082a30f46 0xd43ea80d28f5f 0x1ebc35182a30f46) (w 0x1ebc351807506fa 0x19143d7c2a306fa 0xa7c1fb47d186fa 0x1ebc321429f87fa)) (q (w 0xbc43bf82ec8fff 0x1f443b487fe8eff 0x2843de480f8546 0x9f23d7c2a30f5e) (w 0x11223dec26510f6 0x69c0ef482d8af6 0xa8c3af80d2909b 0x21a4361475f8f5e)))) (q (q (q (w 0xcf23d7c3ad075e 0xa4419e4857850e 0x142c27a81de90cf 0x21ee0b8842690df) (w 0x32c06484c10fa1 0xa8c3af87a3101e 0x70c38840c98ffe 0xa8e02581e88197)) (q (w 0x13422b44c183da 0x1e8e08587d68ebf 0xff23e8c09f01a5 0x17ca3ebc3f9058e) (w 0x1ffe336860f010a 0x19ec30e80850c01 0x21f620c83f8901f 0x882441c2f705c1))) (q (q (w 0x21ee3eb83f910f6 0x1efe11687bf0929 0x22160a284a509c9 0x221e30b875d0211) (w 0x1cda444c6170211 0x5e239bc455065a 0x19c3e8488b8242 0x223641782888fa3)) (q (w 0x5e2447c1d30439 0x1c3a448c135025e 0x10741fc48938492 0x1ee411048958296) (w 0x73444747b98292 0xbe417f869c911f 0xd741af8604912f 0x226e33a81089133))))) (q (q (q (q (w 0xb7a1cbc557072d 0x24c3b342df8532 0x1d9e04f8766913b 0x6dc0f781750445) (w 0x17dc1b386be913f 0xe4c33148999132 0x1bae0a686ea9143 0x1612451c14d07f9)) (q (w 0x1e943c7458588b6 0xd5c029821e8f4b 0x21bc12e48a58146 0x229e0a5887c90df) (w 0x4a40e282bb0e21 0x120423f843102b6 0xbdc1c748a98866 0x3f40a988909157))) (q (q (w 0x22be006807c915b 0x1282296c24b0a59 0x14c417048b18a2e 0x22ce1c182990b4a) (w 0x184a436c2b510d9 0xa641a548b58532 0xc3e1878276916f 0x182245cc09d06a5)) (q (w 0xa2c41a48bb8296 0xb4e20082d2917b 0xa7a45fc35d0c25 0x45c30448c1822e) (w 0x23041e446099112 0x5a40de888907b2 0xe6c1bb83fd0e86 0x230e14386109183)))) (q (q (q (w 0x20bc462c3390511 0xe6c444814f022e 0xa44462414f9186 0x53c07e814b0fb6) (w 0x14c0da81bb0096 0x22220a7c8c30736 0x82c39042919176 0xca431e414f829e)) (q (w 0x1164193828904de 0x230c1cd83f3029e 0x1c8619482aa829f 0x15740e8841d0c11) (w 0x20bc390845308b2 0xfe4461861704e2 0x18261cd814f0fae 0x230c18f804b1189))) (q (q (w 0x1f5c3048277065a 0xaac1cd8617029e 0x230c1cd814f0fae 0x114c23488c0829f) (w 0x9cc196831b062e 0x106c2ae42ab8736 0xe6c30b83270556 0x230c144814f06ee)) (q (w 0x53c1428610829f 0x105c1eb8276829f 0xf7c13787428557 0xd4423484670556) (w 0x185c0b483f31112 0x16241cd83cd0266 0x13b42504317829e 0xf5e1ae8346863f)))))) (q (q (q (q (q (w 0x150c01b81f708e9 0xc9c309877307ae 0x1340f5860b0652 0x119c2ae86210626) (w 0x116c23481d103aa 0xf3c1cd861706a2 0xddc14a814f0b12 0xf340998291062e)) (q (w 0x7460a785890736 0xaac44481b50659 0xf34099861710fa 0x7441fc814f0b12) (w 0x9c42ce42918736 0x6d4444841d0aba 0xf34099861700a6 0x7441fc814f0b12))) (q (q (w 0x11b20dac2910736 0x109a155c889083a 0xcb4155810308ce 0x1f5c14881b508aa) (w 0xf3409981d107f2 0x53e1cd814f0b12 0x205a0dac2a905d9 0x5da0e8c3930e2a)) (q (w 0x187a0bbc13f0042 0x4cc0bf414f829e 0xabc37a41338272 0x39c2d6413984de) (w 0xe0c3f7429181be 0xabe1c387a08557 0x169218bc3850e4d 0x1e1c2ae43778702)))) (q (q (q (w 0xe1e1348826870b 0x2212150c2670541 0x2843d243d781ea 0x102e1d4840a8837) (w 0x220a20ec3a70a69 0xdfc455453586fe 0x150e1c187e686ff 0xb20b4c1690845)) (q (w 0x1152016c001096a 0x1c42236c32d08da 0xe4c1de44b582c2 0x1626154877e8abb) (w 0x4421e1c3c30dd9 0x24c2d8459d8012 0x1cc0dd81ee8c13 0xa3609c828c8deb))) (q (q (w 0xf7e1e4882f07bd 0x16c238ac3d10db5 0xbba390c0731086 0x1b406647278066) (w 0x1dce03980d08e87 0x109e1fc87d7084d 0xf323c3c3d10db1 0x46c26047a1911a)) (q (w 0x1f5e22e86b08f4b 0xa641f647db8d5e 0x16e02d80808fcf 0x5e2040c14d0e1d) (w 0xb1c21247ef8296 0x209e08a81e6858f 0x424367845d0da5 0x210e1d681088da7))))) (q (q (q (q (w 0x141a43ec1af0211 0xf4423a44d189a2 0x220e19184528a0f 0x148a442c09d06a9) (w 0x5b41fc488d888a 0xa541ab48ab884e 0x230608d81e89177 0x7ac0f6811910f9)) (q (w 0x231e2ca87f89187 0x164c1a485850905 0x16162d287070a8a 0x210a464c1a703c1) (w 0x230a421c88f1122 0x4641e4813b0546 0x230e122821e911f 0x17da280c5010ff9))) (q (q (w 0x5e2465c08f010a 0x179a466c10b027e 0x422044c089011e 0xa541f548cf8d86) (w 0xfe421c88aa91a3 0x84c00a81468873 0x12c3af48ab8422 0x2bc00e83788ebf)) (q (w 0x7dc2b848d38166 0x204602988108ae3 0x201a081c1030411 0x1842104c47908e2) (w 0x162e06a80df0b16 0x116c3ed87fd0cdd 0xdc12f8475045a 0x32424a84b70a2a)))) (q (q (q (w 0x37c3fec4970d62 0x23560ff87210c22 0x67c22d84550fb5 0xfbc01b873108ea) (w 0x32424b8495096e 0x235406a87fc91af 0x7f408488d70cb6 0x1a9c09183d3024a)) (q (w 0xd406848d5914e 0x11841cc406d80da 0x204337439988ba 0x1ac4230c225045a) (w 0x57c1cc48d9892e 0x12021ccc483090a 0x97c07d847102be 0xd8c1c5852101da))) (q (q (w 0x201428a87570732 0x1a9434188d5092a 0x236435880c90c56 0xe4435584970c86) (w 0x18421ccc6ad0bae 0x1d4c06a80df0e42 0x145412e826103e2 0x1aac06488d9092a)) (q (w 0x21ba1ccc3990d5a 0x6fc2364721835a 0x6fe4378721033e 0x1d4a2a9c2390aa5) (w 0x162e12e82610b16 0x12621ccc3990c85 0x21be214872188ee 0x1b430848d58732))))))))) (q (q (q (q (q (q (q (q (w 0x35406f85d70d22 0x97413082f70ea6 0x12542568515086e 0xe641e8806d902e) (w 0x58420848db8192 0x12b421b843305f6 0x3243528683102e 0x16e4017871c82c3)) (q (w 0x35406f80e70c22 0x10cc17d84b48e3b 0x58446d44b5886e 0x5861cc83d111aa) (w 0x236e04a88750199 0x1cca0b0c1610c85 0x237606484950e3a 0x148c17d8547071d))) (q (q (w 0x1694256854d11bf 0x111446a80c9102e 0x1a0c46e81fb04b6 0x584321862b0d4a) (w 0x72c254425b8732 0x153401b847511be 0x205c2d284b7095a 0x96412a84610192)) (q (w 0x18ac352868304b6 0x62c0c383d10d56 0x5861cc81610c86 0x5341fc848f0e1d) (w 0x109c0b8870e84b7 0x190c1ccc14d07f2 0x132c02687e0884f 0x126246ac66f0fc3)))) (q (q (q (w 0x4fc46848dd8852 0x2346019817d05da 0x98c0e281fd0969 0x1a94341871d00da) (w 0xf4424a85150c56 0x3243218817095a 0x237e222858280db 0x97c23a81cb08c6)) (q (w 0x10c4201852091c3 0x1a42471c817095a 0xbcc21682f711a2 0x23840fd80fb11c6) (w 0x62c32185b90e3a 0x1b40c1818d030e 0x12dc2b28515006e 0x1a943418817092a))) (q (q (w 0xf440b083930c56 0x1b646e80c908ee 0x39430888db0be9 0x98c11280d501be) (w 0x97639a866f04ba 0x8b442e871d0b15 0x19ba2c5c4970d62 0x1d4c2eb858b0f16)) (q (w 0x125c358825d03e2 0x236e38e86428b17 0x235a472c22d04be 0x196c1f5870d10da) (w 0x11d43fe820908f6 0x159431586a50d06 0x3b425b8037102e 0x125428a825f02b6))))) (q (q (q (q (w 0x82606484970d62 0xffc23e88770879 0xd8c20e447b8192 0x9bc40e47fd8e1a) (w 0xbe421e8691084a 0xfac14a87fd05e6 0x133c275818f08f6 0x52410483cf07a6)) (q (w 0x8940ad870f027e 0x1a0c38e80ed04be 0xf841da862b0d4a 0x19bc0c188170aca) (w 0x32424a851511ca 0x63e35684970d62 0x35406f87610c21 0x13ae12f82098bae))) (q (q (w 0x14542c5818f0c85 0x1b435680c9092a 0x63e1c883b502c2 0xf940af81ab0f7d) (w 0x1d8423884808ec3 0x7f40fb88050eae 0x1d4c46a81fb04aa 0x14542c5818f03e2)) (q (w 0x125c06486b1092a 0xe44352806d0d5a 0x5841c986af076a 0x58646d885c80db) (w 0x23420c7c3630a45 0x1eaa2c5c69105e6 0x1e943a942a38546 0x1cdc0f4476183e2)))) (q (q (q (w 0x20761b185208ffb 0x584436c0c90a75 0x6fa43bc66f02c3 0x196c3a987db08ba) (w 0xffc085811b0902 0x5341fc843902f2 0x1aac23b86a90722 0x1b41ca855709e6)) (q (w 0x1d5c32188770416 0x118432141bf8a1a 0x175a0dfc6ab037e 0x12a40fa865b0f16) (w 0x7c41308239047a 0x82431586a504ba 0xe542ab8877037e 0x236432141bf80da))) (q (q (w 0x1c743b0825e8873 0x21b411686a90c86 0x46c3a9446180da 0x53446c817904be) (w 0x19bc21382090c86 0x1aa41c8886d08c2 0x60c03686ab08ee 0x6ec3fe41bf837e)) (q (w 0x1b435483910236 0x11860648706884f 0x1e161ef878502f1 0x1c74213875304bd) (w 0x109e23b87db0c86 0x97c0f888c10ea5 0x67c32187fd8e3a 0x1aa424083e50f7e)))))) (q (q (q (q (q (w 0x109c06481bf00da 0x1654436866f045a 0x3f444741bf8192 0x1d4a1f2c11b07be) (w 0x97c2eb81f10f16 0x109e0df886d0412 0x162e1bf858b071d 0x87a2cac3d90c8d)) (q (w 0x1324323c0990366 0xe4438781490b2a 0x1c84321806d0d52 0x109c112823f0bea) (w 0x4ec15141bf837e 0xa8e39f811b07be 0x125c03686a90722 0x1c864368262884f))) (q (q (w 0x1ac438e84270ea6 0x1c089478b837e 0x21de39881e10f7f 0x68412f850b09ea) (w 0x1e2c0c58445044e 0x1a941ca855709be 0x125c356806d0c56 0x109c3a9865b0e3a)) (q (w 0xe5a0d0c1bf0d62 0x89c0858445109a 0x142c0c1825f0f0a 0x12dc38385710956) (w 0x196c3a981a107c2 0x18ac352871d084e 0x32403686a90722 0x6fc35884970d5a)))) (q (q (q (w 0x96a0d0c6430cde 0x190c0df86b10722 0x190a12dc6ab0342 0x13643df43978f16) (w 0x109e250873103c2 0x238423a81cb0882 0x1cc2220c18b030e 0xfac08582b70196)) (q (w 0xf3c21583c90b16 0x205c1f785650882 0x18ac3528683092a 0x61c12d82090192) (w 0x161c2a5865b0316 0x13ac112870f027e 0xf943a984610a16 0x1a9c1c8806d0d52))) (q (q (w 0x6840c1818d0b72 0x125c35683970c86 0xf7a036c1bf0d62 0x87a065c3c90266) (w 0x3242b841338132 0x6fe02485508343 0xcc3ba83f505d9 0x96e17982ff0b72)) (q (w 0x6a21cbc0330369 0x96c348431f863e 0x1be4265425b85ee 0x984131822503e2) (w 0xcc31d43df8372 0x8443843e58236 0x5860b086b08883 0xf7e13183df0ea5))))) (q (q (q (q (w 0x7140fe84730969 0x1a0c46d826104c6 0x15cc285862b0d4a 0xbc06741c588c2) (w 0x20c05e8611096b 0x16741de40bd81aa 0x1d32265c3d1065e 0x136408944df805e)) (q (w 0x89c003859d8942 0x14541f7825f109a 0x1be60d3849509fa 0x15ac22a801f0d21) (w 0x42c3988523033e 0xf1c1e4870d04f2 0x89c1e7842f088a 0x14bc01b825f11c2))) (q (q (w 0x205c25b851507de 0x1abc23b8683092a 0xa8c32d87530df2 0x190c38e83b50852) (w 0x61c0c588dd0192 0x7e352862b038a 0xdfc1e3c2c10821 0x5fc01986911002)) (q (w 0x15cc38983bd0216 0x1a0c38388170a96 0x61c0c1806d0d4a 0x32423b818d0b72) (w 0x71432188dd0e3a 0xf1c1c7441187a2 0x144c256854d0862 0xf4435286830a22)))) (q (q (q (w 0x104620886a88a23 0xadc29a401f803e 0x8401986910a46 0x96c222817f0e1a) (w 0x97c32d82270236 0x18ac35286830df2 0x16e40c581870306 0x714321871d031a)) (q (w 0x14bc24a8515076a 0x1d841cd86af102e 0xbdc13e425b8c86 0x7c12d84108e9b) (w 0x13aa00fc6ab0192 0xbdc35487530a22 0x13243488117022a 0x89412482450066))) (q (q (w 0x534387817902fa 0x32438e801f0cde 0x61c0c188dd08ee 0x7140c685b90c86) (w 0xcc144401f8d56 0x96e0bf882f079a 0xd9c35185370be9 0x238a208c35906ba)) (q (w 0x2426e851f0e9a 0x1c4c19784cb077a 0x1a9434180c9102e 0x76c00f818b00da) (w 0x190c15186a907a2 0x1c42265c429038a 0x11ac2428739056e 0x205c40285650eae))))))) (q (q (q (q (q (q (w 0x137a235c22d0802 0x2f439944858066 0x4fc1f485030ace 0x8b4235848502fa) (w 0x18ac35286830802 0x62c0c3818300da 0x7140c685b90c86 0x2f600f84cb0ea6)) (q (w 0x2384106842b07d1 0xdc37c825f0e62 0x1c7428a83ef0aca 0x32424a8817096e) (w 0x1aa412d810b017a 0x60c036862b0d4a 0x16e4321818b030e 0x1d4c32d81c5031a))) (q (q (w 0x238a05ec01f0996 0x111407d852305f6 0x145412f822708d7 0xf4406484950e3a) (w 0x18ac3528683017a 0x714321818b030e 0x2f62658753003e 0x1a8c216835f0e19)) (q (w 0x26405183e90bea 0x67c387821f027e 0x15942758731044a 0x125440b851507de) (w 0x1d4c32d801f00da 0x42c05e866f0996 0x60c0c685b904b6 0x714321871d0192)))) (q (q (q (w 0x11d422f846a817b 0x12dc28a803711c2 0x18ac3528683092a 0x1d4c00f818b030e) (w 0x2f435483d10996 0x190c437871d0192 0x15dc29040bd838a 0x89c21580fb0b16)) (q (w 0x1a94341825f11c2 0x61c0c1806d0c56 0x10fc0c685b90316 0x1c741f080bd0742) (w 0x125428a81c50c86 0x12dc01b88170aca 0x21bc06485a50a9a 0x6ec3fe425b803e))) (q (q (w 0x145412d82550ea6 0x71432180c9092a 0xf8405e839d0742 0x1414387425b803e) (w 0x2384112842b08d7 0x1b431586a509d6 0xf8405e83a1087e 0x190c38e825b0cde)) (q (w 0x159424a8515038a 0x7c25b8037102e 0x21520e2c86f0192 0x12160f887530236) (w 0xe7412d866f038a 0xf8432180bd0742 0x15941f4401f803e 0x7160648848817b))))) (q (q (q (q (w 0x1ab438e84970d62 0x32424a425b803e 0x1c7443683de892b 0x143212dc25b0cde) (w 0x8f418f43df881a 0x984076844703fa 0x15c4285857b04ba 0x125c0b0425d900a)) (q (w 0x586337801f0d5a 0x97212dc25b0c85 0x1b431586a50e0e 0x82410586b10192) (w 0x96c3ed86af02c2 0x58600f86ad092e 0x7c43a983050bad 0x324383850b04be))) (q (q (w 0x125c358866f045a 0x96e00f86ad0e3a 0x107c094815f0f69 0xd74076825f0902) (w 0x231c28585930af6 0x1abc3ed8707100a 0x18ac352871d04b6 0x8b40b080c900da)) (q (w 0x1ab424b86b10cde 0x1a8a12dc643003e 0x104404180a30b0a 0x1ac406481bd0aa2) (w 0x96c00f86ad092e 0x1d4c1ce87e084bb 0x142c12f81f1090a 0x824064825d0e0e)))) (q (q (q (w 0x1aaa12ec64304b6 0x7c356825d0872 0x11e43cd847a863f 0x103606487070b0e) (w 0xc7c40b856508d6 0x1b412e822504aa 0x60c24b86b10192 0x1ab412d820902c2)) (q (w 0x22e42fa425d803e 0xd741b383130d46 0x1b442f88c706b2 0x1abc3ed825b0192) (w 0x1ab424b86b104ba 0x4ac07d406d803e 0x161c2cf881d08ea 0x8f412a8707081a))) (q (q (w 0x9743ed806d0472 0x5840c1825b0412 0x32431586a50d06 0x7c35684970d62) (w 0x1b60db8222803f 0x103a0b0c08b0935 0x37c4034209899e 0x60c39a425b8702)) (q (w 0x105c15283fa84bb 0x103e010817e863f 0x5ea208c0630935 0xac24d417b827e) (w 0xbec44644178116 0x11ae1af851c8873 0xc5223dc1610941 0x37c30844858a4a)))))) (q (q (q (q (q (w 0xe5422f84468997 0xfea267c55501f6 0xc3a0b6c16302da 0x6c020430d861a) (w 0xc3e23184748083 0x7a2209c56f0825 0x21920f4c1cf03a6 0x11041f544638376)) (q (w 0x180c22e86048883 0x13ae0fb85ec89bf 0x94a281c5490359 0x141610f822302ca) (w 0x600084bb0121 0x84085817f0031 0x3dc28140918306 0x140e0c482628977))) (q (q (w 0x70c120c4d10481 0x14460f984a089a3 0x1476014802b0001 0x225c2db82f70b85) (w 0x14de1ae88448a3f 0x173a2b3c19102f9 0x4540bf456f83ee 0x1b3c0844571832a)) (q (w 0x162e0fb85b28b0b 0x18821f9c3f30b35 0x1acc1b4459b917e 0xd961b285228b73) (w 0x201a315c23704bd 0x1d42321c60b03ee 0xaf441046f9895e 0x10238ec47f0906)))) (q (q (q (w 0xad41a540418336 0xd6c402870d0a82 0x2d600d80b48337 0x195239ac553031d) (w 0x740584739811e 0x2d612780b48e9b 0x4ca032c4b900c9 0x69c2274133836e)) (q (w 0x39407385aa849f 0x1d4600884a48973 0x1d4e12382431111 0x135a3b0c1f70cb1) (w 0x1a1438844d783ee 0x1c423bac6b30c5a 0x1e1631a86c90d16 0x5be128816f0161))) (q (q (w 0x1e2e13c88611001 0x422155c35f0555 0xaac2f7416382c6 0x125c36e42ab8cf2) (w 0x19dc283867a8f37 0x36406e85aa8f6b 0x19fc18b86208f7f 0x1efc07185ac8fc3)) (q (w 0x36606c87f081c7 0x4223dfc0df0b95 0x16fc08447fd8d96 0x175417b85e09043) (w 0x1f6c2414845871e 0xaa414f48558d62 0x1f863f086be853f 0x218633f808f0d7d))))) (q (q (q (q (w 0xa1c3d7884f02cd 0xbfc3004167876a 0x2842d847af8b56 0x21b6121864690cb) (w 0x11aa16fc38305bd 0xe0406c446b86fa 0xe060d7850081b3 0x822270c0f509c1)) (q (w 0xea41e342098752 0x140634285b8878f 0x1e5a209c3a90825 0xe6c22945b981ee) (w 0xe0e1c188b68f2f 0x16aa1bec37d0a6d 0x1ef229bc5bb06be 0x20521dec3bd0012))) (q (q (w 0x102c454481584f2 0x21c6042821290df 0x223e13c810b0ef9 0x9e422587a30781) (w 0x1e8e19c833d0626 0x21d244bc1b7103d 0x1dc3b148a98092 0xe061c0846c916f)) (q (w 0x7ba3fdc02f0ff5 0x168413b48b980a6 0x93408448bf8502 0x341ba80b50166) (w 0x7a05ac0590016 0x237c187424d8672 0x4240f8882691a3 0x230c112824904be)))) (q (q (q (w 0x1a9c0db879100d2 0x7c444b48278bae 0x209c3c8822504be 0x22e2413c7070a16) (w 0x1dc126833d111e 0x223e25b855b003e 0x634112852b0b81 0x98c12f88cf0bfa)) (q (w 0x15140f881ff08d6 0x45440f86b70a16 0x14c19287070b4a 0x93445c8313008e) (w 0x19dc2ee801f00e2 0x6424c8827111e 0x1b60a6806c808f 0x11ae02480510499))) (q (q (w 0x37c2f34047808e 0x37c307452b81ca 0x209e1b983528bbb 0x42c1df82790679) (w 0x1862447c7bf00e2 0x92c3c848d581be 0x236645c824c91af 0x12dc2ad801f111e)) (q (w 0x16c43df806907a2 0x3542d888d501aa 0x1ab2447c46b008e 0x147c2d285310fb2) (w 0x34c3b2802f0d3a 0x11ac447801900e6 0x178403481e68fb3 0x96c3fe81f1022a)))))))) (q (q (q (q (q (q (q (w 0x6dc11282450492 0x187400c84990f22 0x4c15041e7911e 0x66c1a68003052e) (w 0x1aec37f808f0e52 0x1e8c18983250726 0x1fcc03486e3049a 0x15ec2ad85e10d5a)) (q (w 0x201425b84af0a8a 0x19ec36486350b4a 0x1f6430e86d703ce 0xce435641e7911e) (w 0x3ec0018750848b 0x12402882448543 0x18720f3c1e7111e 0x39406f86010c12))) (q (q (w 0x79e44781e701aa 0x182607b80f90895 0x167c22382bd090d 0x215435887db0472) (w 0x1c1c2c984b7040e 0x1c3435786a50d06 0x1abc355835d0726 0x82c24b86b10d52)) (q (w 0x640f3806d03b6 0x97c1128790890f 0x121c44b81f10a76 0xe7424b8380890f) (w 0x6e60dc8223029a 0xe060f384870032 0x1e8a243c4970d7d 0x81c2ec86a300d2)))) (q (q (q (w 0x1ae41c984b70ab6 0x1adc35e801900da 0x6e4322453b8702 0xe060f383810a76) (w 0x10f2281c1fd0a05 0x19e444d81930832 0x174418181d103fe 0x9e433a86770cfa)) (q (w 0x83c0cd841c83a3 0x694131825f02b6 0x11bc07c826b0892 0x1c1c28583bf0782) (w 0xf0625b82070ab6 0x142c1e088590db5 0x1dc19e82790e0e 0x1d5c44043c183e2))) (q (q (w 0x97c2c2850d0326 0xc0c1ae822d03fe 0xf0436786e70bc6 0x7c403b833d03ce) (w 0x45428481d1092e 0x14c45c881f0216 0x93419e8313063a 0x641c0801f00ee)) (q (w 0x1fcc00f41d183ce 0x5e20e8c1d10607 0x1dd21e0c197022a 0x12040af836303fa) (w 0x212407688c704be 0x164c285845d045a 0x1af40f384870e0e 0x10661c081d10ce2))))) (q (q (q (q (w 0x97c0f883050bb1 0x1afc11687070a16 0x74420c8671092e 0x7a0e8c1e70702) (w 0x14c0d84305916e 0x11ac18281d08363 0xc160fe84e883a3 0xe06027805108b1)) (q (w 0x132a20cc0e70b51 0x116606a85d70e86 0x16c2243c79d10bd 0x8b41be44cb81aa) (w 0x187c310860d0f3a 0x35443245098c26 0x16161c987e68a77 0x37c30f8783090d))) (q (q (w 0x6dc46b80550626 0x16403488d500da 0x1422243c52b0f7e 0x132c24380df092e) (w 0x121e0f381d10032 0x9bc16583dd0879 0x6c0b880b106f2 0x4540ff88d304a2)) (q (w 0x1540f781eb0642 0x121c24b81b90376 0x14ac0cc806900b2 0x35426587bf0522) (w 0x4560f3801903a2 0x4520dcc0330b45 0x37c30b411588d6 0x45445b845884a3)))) (q (q (q (w 0x14ec295809b03a2 0x1bda08ac1d1022a 0xc943db41d180ee 0xde603787fa8643) (w 0x190a1eec07510a1 0x9c2e344598192 0x132e1168458890f 0x186a284c0df0c25)) (q (w 0x35c2fb453b81be 0x1d5c42545a38c26 0x16c6064880504b6 0x171e0fc810d03c5) (w 0x175e34982f70d75 0x185e02c806b00f9 0x190e30782f70c39 0x62006c00d0c2d))) (q (q (w 0x15bc40340198192 0x7c43d246458192 0x1aa617e87108d4b 0x1e3237bc07703dd) (w 0x32408a4707812a 0x97c112870e822b 0xcae195881a8e1f 0x47a388c0db055d)) (q (w 0x324385411f8496 0x186e45a861a8e17 0x312060c0c90181 0x32406140c58192) (w 0x31e06480c68187 0xd221a5c0c90695 0x3241a343498192 0xe3e064838e868f)))))) (q (q (q (q (q (w 0xb821a6c0c90699 0x32417142e18192 0xb9606482e485c7 0x1fc2394c0c90fd5) (w 0x32427e47438192 0x12de06484b689fb 0x16923a8c0c91009 0x32440b45a58192)) (q (w 0x1e0e06488288eeb 0x16423c6c0c91031 0x3242b545918192 0xb4e06482d28ad7) (w 0x1c323c8c0c910bd 0x3242cf470d8192 0x1e8e06488c68b3f 0x1bea227c0c9089d))) (q (q (w 0x32404846fb8192 0x66e064819a8123 0x2112259c0c90965 0x32412747d98192) (w 0x79e06481e6849f 0x1bfa023c0c9008d 0x1be42d240c98192 0x1bfe2a285a48df3)) (q (w 0x5e23edc17f0031 0xa6435546ed8dda 0x1fc601380c48fd7 0x62171c81505c5) (w 0x1e9400c47f38ff6 0x97c3fec1f10ff7 0x1e840a583a0900b 0x1e220c8c19102f2)))) (q (q (q (w 0xd6c1c7478980ee 0x214061480785ea 0xf641008596902b 0x3ac06641198232) (w 0x1e543014095812a 0x35406f861f01ca 0x37c30f85e300ce 0xbae175869e8403)) (q (w 0x31c2cbc4af0b49 0x1e5616683fa818f 0x12542308515024d 0x1240684127845a) (w 0x20660fb8668902f 0x4b240dc22d0965 0x15d4178481f829a 0x28c026878e85e3))) (q (q (w 0x20a60a687228aeb 0x62422c11b0799 0x53400c484982f2 0x215601a80189097) (w 0x6242fc1a70cf5 0x1d9400c48658236 0x223e0cc80189103 0x225e1fb82c30c79)) (q (w 0x1dd244dc14d0e1d 0x12b439648b5895a 0x159a256c7750e42 0x1fac17045678296) (w 0x1fae41687508e5b 0x62399c7330929 0xaa41ab482d9136 0x1c0e38180c2918f))))) (q (q (q (q (w 0x1dd2469c0590161 0x118440548d78aca 0xe3a200c4011017 0x70c25148db85fe) (w 0xfbc12f81df0947 0x12540c581870a2a 0x5343d448dd8e42 0xf5609583d48f53)) (q (w 0x1c3246fc5310b49 0x5043cc48e186ba 0x30c10a80110006 0x1d242d284af0b22) (w 0xd9c38647998ea2 0x38411586fa91c7 0x167e22e859e91cb 0x79a473c0d70a51))) (q (q (w 0x1782474c8630236 0xfb2474c8e900d2 0x168c38f43ed91ae 0x23c33d45a38ce2) (w 0x154400c471f8d76 0x23ae160820891af 0x1d1a476c1a70f19 0x1d3c42c48ef832e)) (q (w 0x215c357474f9192 0x8a423d80c290af 0x113403181f303ea 0x125438287210df6) (w 0x215e030885688f7 0x104410982270941 0x58428848f1817e 0x16e4478859109fa)))) (q (q (q (w 0xac288c4950962 0x11ec11481f50052 0x1184285826104c6 0x77c106825e88f7) (w 0x51a2dcc1250252 0x125c371414789ca 0x22be07788ae91e3 0x1f6a479c099015d)) (q (w 0xec424948f58306 0x64c08448f78766 0x6bc1e0817911f3 0xb0e1618794835f) (w 0xc5a3cac14d07f1 0x46c3d048fb8b2e 0x1c1420b859091fb 0xd440b8744882f))) (q (q (w 0x74614381d08e8b 0x108a3aec75d0031 0x1daa0b4c1691126 0x14aa211c2710632) (w 0x92c4184817904e 0x4660ce81189063 0xcaa0cec2750845 0x3d4271427184e2)) (q (w 0xcae1d383d484eb 0x14620b4c1690841 0x5c421243d584d2 0x10860fb860a82e3) (w 0x1e7a207c183081d 0x1cb43514235846a 0x121e24386208847 0x19b20b7c16f0165))))))) (q (q (q (q (q (q (w 0x138e3078693011e 0x37606e82f90e19 0x195228cc18d0959 0x7dc333472d83ee) (w 0x23fe2a685a48f3f 0x7dc42c47d98fb2 0x18740c685ac9203 0x1efc00586168b5b)) (q (w 0x1ac02a490381aa 0x17bc11f867e920b 0x65c47c47778eee 0x241e03487aa91f3) (w 0x85c11681a70dcd 0x65c09e4215842a 0xbdc33d413d822e 0x24260aa8274842f))) (q (q (w 0x561098211002a 0x184629589030c21 0x191a481c3ef0929 0x221c29586110ea6) (w 0x184629586110ea6 0x62323c05911e5 0x6f42a847538f2a 0x1e9e3d38664910f)) (q (w 0xb821c1c6ff0705 0x2242f746ff8532 0x232c3388089810e 0x23ce11585f29197) (w 0x180239cc7390cb9 0xeea06bc61d01ae 0xaf41f343bd877a 0xe6c1c042b5856a)))) (q (q (q (w 0x243618d83389217 0x172218dc31b1011 0xe4c33b480981ca 0x2284332490f8cf2) (w 0x42c48181e49143 0x1b6c11f85fc9223 0x7bc09d887c8bfb 0x239209dc3af03da)) (q (w 0x12446341ed831a 0xcc00c487d809a 0x244e05c852a91cb 0x1cae2a8872b0c45) (w 0xf223afc75f10a1 0x12241c2443b8876 0xca43ef845306a6 0x6c427543858702))) (q (q (w 0x33429541b183e2 0x1ac2e4445381aa 0x1462244c5f510a2 0x10a42d584b90f5e) (w 0x89410f87768b57 0x137c44c81b109f2 0xc9402884970c0a 0xde42d544898912)) (q (w 0x89c0cd888c89bf 0x89410f85ef0112 0x137c2f387330e42 0x17a42fc81b10bd6) (w 0xc942fb80510be2 0x93440884890c02 0x2262e4801f00d6 0x1ac19c805108a5))))) (q (q (q (q (w 0x2262e485f50112 0x7ec0fe847310dd 0x114e3d581148363 0x77432f86570f31) (w 0x16440c481c101ea 0x71439984b3089e 0x1f9c3194489845a 0x110207cc0f501f2)) (q (w 0x11063ba87050aca 0x1cca26fc3731109 0x1fc05981f1044a 0x17a617f85188b57) (w 0x1aba2f5c5c50402 0x1f542d545f190e6 0x1de4077805900d6 0x1c342e283590102))) (q (q (w 0x17c434f82f70bd2 0x194410082250d5e 0x6822d5c5e30dc6 0x18dc1e881f711a2) (w 0x17a623085870d9a 0x1b3431b825511a1 0x7f415e87088be3 0x17c41318433086e)) (q (w 0x1b3431b8229044e 0xaf4040867c857b 0x8941f0865107a2 0x118428585730b0e) (w 0x1b6437184770402 0x19c2f142bd8b56 0x12c2a7821a8867 0x20c010817d0306)))) (q (q (q (w 0x11842c887050a16 0x1fa210dc0610ca2 0x110414a8407070e 0x8436f86cd05da) (w 0x1af42ac82f30e0a 0xe1c2a144418402 0x110434f8807070f 0x1b7c36686bd06ba)) (q (w 0x110610084610a96 0x129c29980250601 0x1f0c203852309a6 0xa54112870d07d6) (w 0xb5c3bf887506b2 0x18dc22085750f6e 0x1b7c36786cd0d1a 0x134024821b027e))) (q (q (w 0x1dd42b284610b26 0x1644382800f0042 0x804219861f00c2 0x1c3421683ea801f) (w 0x125c1ac82950dc6 0x21c35e87b706ae 0x89412586fb0c06 0x159400786e710ea)) (q (w 0x12402687750b22 0x86c09f86df00c2 0x3e10084330c3e 0x6fa012c47d0df5) (w 0x3e328800f0096 0x7c40fb87a50cd1 0x1b9c11686510e66 0x31430f41bf8cfa)))))) (q (q (q (q (q (w 0xc3a10dc06100ce 0x8b411384a10256 0x684399803702b6 0x16043668637096e) (w 0x6b401485488867 0x215c0ef869f0386 0x164406180630122 0xfbc226868d0c6e)) (q (w 0x125c37341ad892a 0x1e1c21b41df9036 0x6ac0fe87208883 0xdc3c385e90be2) (w 0x12dc3c68229044e 0x1b6440d86cd0966 0x1d520d5c1df0dc6 0x227435741cd839a))) (q (q (w 0xa441d41df81d6 0x148c3ba852f0dfe 0xa1c3be86d889a7 0x1a7c25b855b0d5e) (w 0x804386835b09a6 0x9e431b868d0d9a 0xd040bf810b05e2 0x187c36f84d30d3e)) (q (w 0xd6c1af860303be 0x1a3436682010e1a 0x1a7c01986510c6e 0x1a3431b86df09a6) (w 0x187c1ad86510d9a 0x1c341af860303be 0x16ac0d542878402 0x4fc33e808f0966)))) (q (q (q (w 0x804019817d0f5a 0xaf425941ab8ca2 0x4fc0a6867d011e 0xd1429a42bd8ca2) (w 0xaf40be80210186 0x187c14381ab0d3e 0x1dd4297865103be 0x1b9c21485a5095e)) (q (w 0x1c341af860306ba 0x20020d5c5eb0402 0x100c2b58577076e 0xb7410d833c83bf) (w 0x8041f183bb04f2 0x19f420b861e850f 0xcf4030800f00de 0x1d6414386f104f2))) (q (q (w 0x1b643c381df1002 0x156c366868d0c6e 0x14bc2308573096e 0x169425787750aca) (w 0x8042f186af0e1a 0x24421988dc83bf 0x18dc3c185350a2e 0x1cbc3ba852f0d9a)) (q (w 0x2460fb84610402 0x244143c2950f8d 0x77c1da82a30cd2 0x10a438683590ca2) (w 0x6ac35e86df0742 0x7ec31540918402 0x100c290836901f6 0x1e1c21881870316))))) (q (q (w 0x24434f81670882 0x1b3434686370d5e 0x1c3423085730a16 0xe840d584290402) (w 0x1cca048c4770dbe 0x11142a984010392 0x4ac346870d031e 0x11842b987cf05a6)) (w 0x80436f80910dce 0x48c6370d9a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,222849156487367541195838406662),(6,7933005263191676231825),(7,133053457555570),(10,6368939089060312379133258705018920),(12,174),(15,214),(18,563009883046543392),(22,23576488605834182997917702),(24,8117414171977224265882),(27,3449209),(32,72845455256526777952116878),(35,1080990366687961120),(43,12215115830),(45,959367885968556168),(50,215507903111174),(54,1058448729051619482),(64,129205234262191),(68,1277980),(72,8929278070752902258768),(74,842260552030011537),(83,3166841946425881851614106844371096164492353562),(84,123615100291544634567647238),(90,626466574553785706363132977289),(93,133603280773274),(94,1914089222441812010),(96,1288047087694594070),(97,1288047087694594062),(98,1288047087694561294),(99,17044175241230),(100,409860003831472150),(101,8855477611151066710158),(107,1080950782457413665),(108,1288061931101593622),(110,50582836731921),(113,86871888756769),(118,175930249486368),(120,13429788193594314203180),(124,1630431714076123171),(125,14905419600110310195234),(127,76171292811814382176207058),(129,12416557208),(136,1324087979945549830),(137,1324114368224616454),(138,1884343),(140,8892371075658583056529),(142,13355924648406880313355),(143,139104529899677),(147,37783101277528364769828898),(150,96218677321870),(153,103366643867805),(156,1053962173465305230),(157,8597025012095827361942),(158,72846340961464289745772680),(162,1342104577746755594),(163,1819512526527094794),(167,1058472916629209118),(168,1053945129088696474),(172,7383693401798483610300883088785451),(174,12214255649),(176,117570471193471488694116358),(177,1026919682966642856),(179,1080990919330291919),(180,1080994218401956027),(182,129206173704365),(183,623988277582909994478114914452),(184,1135037413930401981),(187,792729752825061391),(189,792729752825872427),(199,1837537374155546690),(200,599232802376341099175820443793),(205,50032946708506),(206,1139531116678127770),(208,3691380768),(212,1378133375436881971),(213,8929016827889587019856),(214,329431714950192463110950629619639754416154),(215,596756014607177867081553363110),(216,7708226811039760817526281473564706),(218,1058466322915647630),(220,1085481321395208337),(223,9298249011265513865248),(226,68723436552224),(227,87971601817753),(230,8523229028602338467990),(232,1094501717474140343),(243,16108011703),(244,103916131229862),(246,62126366629905),(256,16241279009),(258,12416630936),(259,3449203),(260,277331515939561726010775109666),(266,94909975088665088936460314),(267,1080966170586767418),(269,86447125015711425180729358),(282,14020088509751536082989),(288,2515266397298923014271456770277404),(290,131955489423472),(294,1720470),(295,517946946456313882),(296,15369224225),(301,4026990623),(302,1441249195926708280),(310,220458792878146),(312,1035949424760234190),(314,32040223802813787805122570),(318,179225630400518),(319,179227241013254),(321,1026937277300465809),(323,14765744203),(326,70730646931632093518160014),(328,10604380193),(329,127007620407462),(331,3689758685743743778822),(333,1053963273782280396),(335,8670987648569691291822),(336,2028404384168011874736454016098319),(337,1080990919330029743),(341,856725236208822013031818412063),(342,8634067138824441004186),(343,10551893412126692425745),(346,1630361895557537869),(351,102816485294234),(353,129206643695786),(355,1135037413930393772),(367,12322906976431257542726),(368,1504246261309063182),(369,12323393359143632035854),(370,1504245711217672206),(373,8929160991461878939726),(376,1053962173465280654),(385,1990839),(386,277328794048578585831271579664),(388,1094495120404373705),(390,1085492868750647441),(391,113652751979875015265288244),(394,22683533395),(395,10551947470165694996494),(397,133605831139541),(399,1085496716705767594),(400,120960977658043),(405,33853797224860848480419874),(406,133605831123122),(407,1612350795918622790),(408,9003002017000365203609),(417,118210789040281),(419,1558296054712647754),(420,1558296054712647706),(421,1558296054712582170),(422,1558295504352788506),(424,16376553698),(434,1837523629790216221),(436,37480390175752494795735068),(437,1139536064883155144),(439,9335079442422691348680),(440,1026942225773822109),(442,1139536064882999453),(443,3506207),(444,968370137823649937),(446,68727262109756),(447,1585329197416046624),(448,16309305499),(449,481935743771074586),(450,16309305563),(451,34458333912659251702653004),(455,193520221159456),(458,194620672491619),(459,8670956117324985655441),(460,9298240006267967332527),(462,15705358563),(463,16242229475),(464,16242262243),(478,108202698242202386500796492),(480,1085468127255675049),(481,128106460790951),(483,4575283480919710122028),(485,1044962121573015718),(490,3689722655294705713158),(491,2435231450700189876230),(494,16309215391),(495,1445724207648178236),(498,70730683775565250262589585),(502,58830449360938),(503,3547447),(505,130305953980587),(512,563013732679901244),(517,37783101318046466825322530),(518,72844274448705234437341216),(519,96218407903247),(520,117570471175457090184601610),(521,307042983687456028022492430370),(524,10201727009),(525,1053962723153674399),(526,31738103136473059057565730),(527,13652112894998512156762),(528,100066161795102),(529,100953939995950404038418446),(530,1135037413930401964),(531,51509653890049997393332488773183012898),(540,34155844117755873286561826),(541,1085494518957351078),(546,15089945614031377539106),(550,3547423),(551,32989308665882),(552,16443400371),(553,101167352111254),(556,819741997626818590),(560,413),(561,133605831172279),(562,1139544311555596466),(565,155),(566,1135040711928217778),(573,2028436574840827119644608366379039),(578,27179827283),(579,9297870661063897899023),(580,450647957179610338971116322833),(584,1139532214310420634),(586,432),(589,1751936541212622854),(590,1666400589322010674),(591,1769950939722104838),(592,14315123789751604543522),(593,282280554353321082217820389410),(594,1823994135250550790),(595,1842008533760032774),(596,15089887040847405711394),(597,3449143),(598,62127776071712),(599,3514655),(600,3547451),(601,32989308600346),(602,788217906391629969),(603,420),(604,10470162465),(605,34456821090472030252384262),(606,1094503917571096746),(607,3514653),(608,12349530278),(609,3383583),(611,2547999),(612,117659825176744),(613,6715326480294837747742),(614,14499591230488700059682),(615,67133518563449852033142546417290903586),(616,2515266397298923009767857142906908),(618,3187043),(619,819754099772031033),(620,3186983),(623,1139531115805499549),(624,30225285546889652440727562),(625,8043708259925788049435),(627,3350827),(628,277328793864097631546246447120),(629,100066027577372),(630,3186995),(633,3350835),(634,3383607),(636,4612208486565724749856),(638,30790016974870),(639,3383611),(640,8043338913624489558044),(641,175924612169745),(642,9298001285247925452954),(643,1693417239149862968),(644,119857371365409),(648,1115127104275570395223909618900013957127421958),(650,3547457),(651,3187015),(652,62127775940625),(653,3285329),(654,1825612478804273427332050008104975),(655,131955220938833),(656,222657816133698),(657,224307083575362),(658,3318099),(660,1441184320109936669),(661,10604478497),(662,1139531114798727325),(663,3481935),(664,3514703),(666,1504264403250921486),(667,981870490338172944),(669,128653464518689),(671,3383643),(672,3416411),(673,481935743771099215),(674,3514715),(675,7464233777429623068103407508783170),(678,3514721),(680,1058448728716075162),(681,15089999657227509891106),(685,3449191),(686,13208386729564038815782),(687,207261968826400),(688,14430126239),(689,3416427),(690,3481963),(691,1058442131310518414),(693,1504253408134668358),(695,12215058489),(696,824254950418817166),(699,1630361895557636173),(700,3383667),(701,3416435),(702,716158662750707862),(706,109412029908202684592807978),(708,8670996655768945770638),(709,100065222270992),(710,194067560792096),(711,120960976576539),(712,17594266632214),(714,1085494518957334697),(715,287),(717,1135026963468754974),(718,252569993078367505851036745734),(719,68727195140188),(720,1139531116141191322),(721,96722109187342873920225336),(722,428),(723,9298240006267967594703),(725,8929305124794111246397),(726,1080950781651591198),(728,68725651243039),(732,792375319070627035314632597536),(739,1396172513025007638),(747,1080983771161509969),(750,113260301500449),(760,7626785211432948978123464444903473),(766,1135033560404377661),(772,203417369329699),(776,6899870500373311791134),(779,968361891352223880),(781,8634058098081557733406),(785,1058449279075868826),(797,1053944579131490446),(798,8707921672962785788108),(799,1135007172125237302),(800,6973711533054328791094),(801,1080977170870444062),(802,100065759166496),(803,6936818032816577257612),(804,129207382008015),(805,12214255646),(806,1693410638590050357),(807,8670987648019868508330),(809,127008023109787),(850,127005875363897),(852,247612491040127680322837168145),(873,9298248983227028275317),(884,133605361377478),(885,8670987648019868377263),(886,8597218666330316988586),(887,1504246261309063238),(888,1504264403250921542),(889,196819561537571),(890,133602945056927),(891,118209782366374),(892,409845160357371918),(893,4026925088),(894,14430126233),(896,10551947470165694996502),(897,2066251526631850197006),(898,17594266599438),(899,968376734893449369),(901,50583642456090),(902,6174670880),(903,1441254696504721440),(904,1288072926217846801),(905,3481959),(906,1135033558256984169),(907,14430126235),(908,1080983767806247005),(909,1080949679992578107),(910,7707625169460437423101979533123650),(911,8855419042361449373723),(912,3758489632),(913,1035927981598785678),(914,8486434619096563007647),(915,936862535235526801),(916,16926990841650492131688462),(917,76170997447705630625464474),(918,102266795671609),(919,1855545174252716064),(920,170427993702438),(921,4026990624),(922,37782621630642956943032354),(923,1135040711928258738),(924,8043618185727237677083),(925,2629947),(926,4611951761595084128287),(927,1044962122311065775),(928,1139513522008596634),(929,10551803340134145040406),(930,113811198836895),(931,1040428282691272873),(932,3416379),(933,86322065391674),(934,66498483964537087903039633),(935,37783174879837282938126358),(936,416),(937,129758144512187),(938,1040432131183337622),(939,3416445),(940,213311967297602),(941,1135006073687965820),(942,12617998509),(943,16376553687),(944,113261912113209),(945,14698602646),(946,932341340804694166),(947,118210050654367),(948,120410952958111),(949,9335079442422691332250),(950,1094503917571162290),(951,968388282987126926),(952,1085494517078286505),(953,100616052662414),(954,424),(955,138550948626493),(957,1135035759427665981),(960,8633787858466026315806),(961,12323893270796965634122),(962,8854941600323782148136),(964,14430150839),(965,111229698818183583326920775),(966,32438948806682),(967,1053962723422486682),(968,63779392733266),(969,3039543),(970,1062978719843836079),(971,1099011915513651410),(973,139103925305450),(974,1134993975368638494),(975,131953610063929),(976,1040455773099507878),(977,68727195009084),(978,127005942538415),(979,11806970149549589790752),(980,9335137998015013806255),(981,1040432681274695830),(983,1080949682140225564),(984,1094498968963571890),(985,118211594469529),(986,113647882516860699668856888),(987,120960977617083),(988,842269349196808334),(989,11585073225236054728730),(990,450402848791388166),(991,10604445729),(992,1135020363647705166),(994,7859258829188887683222),(995,14765744330),(996,118211393167510),(997,134702590918808),(998,1094495120404332698),(1000,102815008759950),(1001,120410617782426),(1002,14429675670),(1003,138552827355251),(1004,1080977170467880992),(1005,11812520078),(1006,133605361377430),(1008,708177872841491411418101317646),(1009,133056142303399),(1010,14430150809),(1011,13355924648408021327914),(1012,68725584314442),(1013,63779392602162),(1014,1441220603993653277),(1015,1058442681200779430),(1016,10551893412126692392977),(1017,87421443293329),(1018,68916704768358342830153928),(1019,1040449725517127830),(1020,1711436585595797564),(1021,15503655095),(1022,15503646777),(1023,7600896314770914394139),(1024,1657386792527921231),(1025,1085494518957400233),(1026,1441278886632980512),(1027,1585317101915709472),(1028,10470228001),(1029,68727262249020),(1030,133605361270971),(1031,8855274911783164182555),(1032,1761459),(1033,87421510402081),(1034,10551803340134145040398),(1035,9335038905074752634913),(1036,133053121708089),(1038,1824026575273435202),(1039,1058448728514699406),(1040,810742502202146832),(1041,14429634643),(1042,103366642786331),(1043,1139531116342124698),(1044,8671005645374336917646),(1045,120960977182803),(1046,1441281085924638752),(1047,127008761258150),(1048,1139531114798792861),(1049,14430027927),(1050,1761478),(1051,62679008698451),(1052,1085494518957662409),(1054,138554908508349),(1055,133603213525146),(1056,7748434238013682426006),(1057,8375664084311025746090),(1058,1040455772025577647),(1059,1711436585663037499),(1060,11812552870),(1061,15772115115),(1062,11437499272096421175334),(1063,15503909065),(1064,16309215382),(1065,14429085719),(1066,13892837519),(1068,1441220604195176480),(1069,120960977658013),(1070,1441220604195110944),(1071,8855274888140710928435),(1072,9298140900131283918875),(1073,102816619479190),(1074,15503646887),(1075,128107534688406),(1076,1044962122311327951),(1077,1612345298024587305),(1078,12550840477),(1080,11584825526706189361181),(1081,15503909071),(1082,103366643630231),(1083,93702598165047054264844328),(1084,8412701696994047139994),(1085,76171182131347188388020378),(1086,129207314800791),(1087,9335115471769533120691),(1088,113810125045910),(1089,1099011914909573335),(1091,1094503914618085530),(1092,810742502202261534),(1093,8486322025807343861928),(1095,16174686353),(1096,101716571013289),(1097,139100771688618),(1098,1139539913509036205),(1099,8707921672962785812686),(1100,138553096110173),(1101,11806974655902626807840),(1102,118208238706845),(1103,6899906538516784529551),(1104,8634112154473641828406),(1105,1058470170803527855),(1106,120410080772283),(1107,1085496717980590253),(1108,12617998487),(1109,94911671576630870917136428),(1110,1053944579802652841),(1111,7416298266895443984529),(1112,12064621012759039246370),(1113,481935193277063182),(1114,369),(1115,14698602679),(1116,116010759012502),(1117,120410617364555),(1118,126458267287752),(1119,626466576730762747728709083290),(1120,1040432681274720431),(1121,1139513522210095258),(1122,945869184868868246),(1123,1058466323049865370),(1124,11437499272096421175318),(1125,8043618172539943247899),(1126,96768767647783),(1127,1035926881885814886),(1129,8117288054694580789388),(1130,126454441230369),(1131,129205167079578),(1132,12282282134),(1133,1585329197415661585),(1135,335),(1136,68725584298016),(1137,68724845707293),(1138,13892722831),(1139,1441184320109928477),(1140,1080966727188471920),(1141,277331515939638287204440408098),(1142,517946396431958042),(1143,1085494515534741673),(1144,139104462192752),(1145,927827290380279867),(1146,11141234737),(1147,139103590645948),(1148,1085492866602901679),(1149,409860003831472142),(1150,8523413693231168676015),(1151,353),(1152,1441220604195168288),(1153,311),(1154,7933045805483725889684),(1155,1040432681274695833),(1156,32040223802816536584192010),(1157,133606435250331),(1158,133605092925590),(1159,8634112156672665083962),(1160,91812912316438),(1161,10469253151)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2456586,get4 s2456586 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2456586 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20407d82310cf9 0x10ac240822502b6 0x194436686370256 0x80401284348103) (w 0x9637384610ae6 0x164c012846f0101 0x1a3440e809108c2 0x1b9c36682010e1a)) (q (w 0x534051887a804b 0x22ac3d2867d073e 0x7c40f981c10cd2 0x1d443a482010e66) (w 0x57c222865107c2 0x94218843708fa 0x18dc40e818f09ca 0x11842b986cd0d1a))) (q (q (w 0x1af421482010e1a 0x9637380910356 0x16ac39988051031 0x1b3434685470db2) (w 0x11842b9850b0402 0x9423b83e10852 0x96100870d0122 0x194444d88590cf9)) (q (w 0x23c2040c1f70402 0x216c3574025804a 0x6ae0fb87328123 0x24435e41c18aa6) (w 0x1b9c471835d0c06 0x8043868359004a 0x7c40388452804b 0x19440d087210cd2)))) (q (q (q (w 0x178c35780250306 0x1c435740258402 0x194422980918bc6 0x726100872103e2) (w 0x8040e481a10cd1 0x77e08d88d88393 0x2463288091022a 0x10bc326842f0be1)) (q (w 0x7dc12f84970dc6 0xdc10080910cd2 0x94230850b096e 0xbaa048c4770392) (w 0xa54179827905b2 0x1a7c39385c48463 0xbcc32882f705fe 0x216414c8000857b))) (q (q (w 0x7dc03186df0fda 0x80434686370102 0x46c4314001802e 0x43348115037e) (w 0xb9406187050436 0xbc34f861f0bc6 0x142c10086510066 0x12bc3ba852f08c2)) (q (w 0x8404886e70b4a 0x140c0c286a88003 0x86e230850b01da 0x1b62169c11b0229) (w 0x4ac1df8825035a 0x18404a84e90c3e 0x180c33e822502b6 0x1fb442c825f03c6))))) (q (q (q (q (w 0xb4c33481f70e62 0x12ac000817f0216 0x10a40c184b70ab6 0x118428580ed0ca2) (w 0x244373821b0b8a 0x1b3410080250392 0xf5a000c6370d1a 0x20941f580c30022)) (q (w 0x1cc40f1806308f2 0x4ac092861f08ea 0x56c00784e9012a 0x97c301867d044a) (w 0x7dc36f87ed10b2 0x1b3434686370102 0x159425b84ab006e 0x3b42d284af0eea))) (q (q (w 0x1714230850b0402 0x1a443181be801f 0x19a416981150bc6 0x86c0008231001e) (w 0x1b3434686370852 0x72401282010ca2 0x6fa000c0910dce 0xfac36c86df0732)) (q (w 0x42c3f1813f077e 0xbb40bf817d052a 0x1a7c2e282790066 0xbfc216842f057a) (w 0x24400086e305ee 0x80432881c90306 0x1dd42b284b70ab6 0xbba000c02505e6)))) (q (q (q (w 0x210a007c17f0786 0x83c27e402582d6 0x1e82040c5910e66 0x9410e4091806a) (w 0x9608d81791182 0x2560a980690205 0x1002081c7cb08ad 0x237c16f416b88ba)) (q (w 0x9c17187f0835b 0x21344668210837f 0x7260d383ef0962 0x12d2100c35b0eb1) (w 0x10643df88090126 0x210ec5cd01aa 0x163c3f542318f62 0x196215ec1a711da))) (q (q (w 0x216cc5b3004e 0x214400042dd907e 0x2ec245883c85bf 0x6f41c08455065a) (w 0xb962d6872085c7 0x19ec38d80d70df5 0xbbe45a843685d7 0x172a196c15f0411)) (q (w 0x1e4206dc5a901b6 0x8b4109438188ba 0xcbc33b4213811e 0x11a43cb43b78cf6) (w 0x7cc00a43bf81fe 0x1fba00ac129034e 0xc8c00041f38326 0xf0e23380008647)))))) (q (q (q (q (q (w 0x21ebc4570001 0x6f4000439b8736 0xe8621f83a0837b 0x2194c3290001) (w 0x6ec0004327864e 0xf8e3e680008377 0x21cfc43f073d 0x1ba400040ff81fe)) (q (w 0xd461a8800087d7 0x2200c80d0001 0x2ec00043098612 0x105e39b80008177) (w 0x2215c46d0001 0x10fc369442d9106 0x10d623280008867 0x221bc7dd0001))) (q (q (w 0x1e5c0004441897a 0x1156231800088a7 0x6421eec3dd0001 0x1db40004191887e) (w 0xc0e181800088af 0x20e8c1d10001 0x10fc10a411f823e 0x10fe4858000842b)) (q (w 0x2231c75f0001 0xc6c0004465910e 0x119e48680008637 0x21c2c3850001) (w 0x40c00044698dea 0xb8e17180008207 0x19ea000c3bf0001 0x24c25c43bf8e36)))) (q (q (q (w 0xd861b0838288db 0x14c10f82250355 0x27c3b380d50ac2 0x34c44f80568707) (w 0xe0e04f838300ea 0x227223cc3250f1d 0x15bc390447d81aa 0x12f60d384fc896b)) (q (w 0x2f63ba83930179 0xce2269c3d10ab9 0x74c10144e59172 0x3c163843c8407) (w 0x3e019830b05da 0x222a163c0e50bdd 0x11d2297c0fd0292 0x15260fb85338abe))) (q (q (w 0x195432e88fb0c15 0x8c402584368a9f 0x156602484368463 0x157621b806b0b9d) (w 0x1254285825d0391 0x32a0e4c22d08c2 0x7dc12f40918122 0x157e1c1801884bb)) (q (w 0x4522b0c3d308e9 0xeb41d785758e7e 0xecc1d683508b03 0x41421684c886a3) (w 0xeb41d98101020e 0xce403485da885b 0xe4c3c883130992 0x1cfc3ca88cf0d8e))))) (q (q (q (q (w 0xebc1d684330032 0x414080842d0762 0x103405e458f820e 0x4fc11e81830656) (w 0x1c3c12f80ed0e42 0x132423a838304a2 0x12dc23080370a16 0x41408381010c5e)) (q (w 0x1e54363842d0852 0x10b421983b1075a 0x40408384d70eb6 0x103600c81050b1e) (w 0x6642df80e70e41 0x39c386442d8306 0x9422c7c2f30b7e 0x2384010821d0fa2))) (q (q (w 0x163c18586971166 0xebc216843d05e6 0x1d6c20686b506ba 0x1b1c08381050202) (w 0x135c1d883ad0f2a 0x414083810103b6 0x10342ba8660881b 0x103600c83af075a)) (q (w 0xaf4216c1150cc1 0x1ad43d18359076a 0x10b22bac22d06fa 0x1b1c1c98447034e) (w 0x81c2ba813f07f2 0xeb41a88433096e 0x1d6c20686750762 0xed408381050202)))) (q (q (q (w 0x135c0e48350885b 0x1b0c00c873f0cc2 0x19d41d783ad085a 0x414080875b081a) (w 0x13020e4c497020e 0x10e4386435183e2 0x124c1ac81a1081b 0xecc3998225044e)) (q (w 0x1a1c31783b10746 0x41c26b81c90d96 0xe8e08281db0202 0x94410e83791041) (w 0x414083810101ce 0xe8c2c086608763 0x6433a86a70762 0x17ea1d1c1c90932))) (q (q (w 0x39412885db0e0e 0x23d40d042518746 0xcc02381210cc2 0x236c34b882110d2) (w 0xddc2a683af06fe 0x41c08083831112 0x1b2c1d183ad020a 0x11a1d1c2510392)) (q (w 0x89439984d70e7e 0xebc1d1835911ee 0x414083810104a2 0x12640e486cb075a) (w 0x41426480190392 0x11d2080c101020e 0x40413b41058fae 0x726080836a820f))))))) (q (q (q (q (q (q (w 0x3fa128c1010fe9 0x40408440ff8202 0x9de08083708213 0xdba1b5c10106e9) (w 0x4043b5436f8202 0xdd6080887886e3 0xc321d1c101117d 0x4040b1430d8202)) (q (w 0xa0e080828282c7 0x23e20d7c101035d 0x4042c443ad8202 0x60808000875f) (w 0x1e3a05ac1010169 0x9ac1c041018652 0x1ac21b438184d2 0x174c3f486850763))) (q (q (w 0x125c347826904ce 0x125c34783810d06 0xaa4184836e84d3 0x156c197436f8646) (w 0x1a2c1358265096e 0x1a02135c68904d2 0x99c13286f110e6 0x1a0c13582690d16)) (q (w 0x115a132c5a50a62 0x99e3b2804d0096 0x21c2134c19702fd 0x9441a9426b8456) (w 0x103c0624251854e 0xa9e28a844d04c6 0x41a036c0a300d9 0x2340614381854a)))) (q (q (q (w 0x45c13443b38052 0x103e0ff810884d3 0x9e4216c3130675 0xe3a219c3bb0896) (w 0x9c41a9445785ea 0xd3c19c42718632 0x1ee415f81088633 0xf8a0a6c14d103e)) (q (w 0xc743e2434f8552 0x39c2c688da863b 0x99412c840c87c7 0x62c120835f04b3) (w 0xc6c07f435f830e 0x19ea07fc39b064e 0xc6e37286671202 0x600083c308a5))) (q (q (w 0x1092100c2650401 0x3f40cb843d092e 0x78426380c08787 0xf2e43383ca881b) (w 0x1a72212c3bf0e65 0x5b42e182a90e22 0x2054010817d0ace 0x239c0a5850b0986)) (q (w 0x7c40ea812f0212 0xf5c00c81eb03de 0x1240418455073a 0x19ec30e8051009e) (w 0x28406b86010146 0xa8440a412f8136 0x12bc0d281550252 0x113c259842505d6))))) (q (q (q (q (w 0x1b2431a85a50b22 0xefc300867b0c3a 0x4bc0a5c26501ae 0x26c05180a10106) (w 0x4340fc884c825f 0x18c008849b0942 0x8bc06b8591102a 0x23b425784ab0466)) (q (w 0x69c2d284b7089e 0x187404186c90c6a 0x1804051867b0142 0x4bc33386d70136) (w 0x1564356412f84ca 0x774227412f825e 0xefc33d8591084a 0x20c00c87550cce))) (q (q (w 0x1874051804f0092 0x28404d80d7025e 0x35e47481508143 0x4be21b806b0bc1) (w 0x54644087f30a3d 0x170a097c12f0d59 0x37c30e416d8fe6 0x6961fa817882fb)) (q (w 0x756029804b0489 0x52a06bc1b701ad 0xba431d414b901e 0x79c00c88450236) (w 0x231c1d0835701ae 0x1ab20f7c12f0142 0x244431d422f864a 0x231c3b2803500c2)))) (q (q (q (w 0x69c00c80a1045e 0x1e7a01ac12f0cf6 0x18433d84bd03b6 0x1642f04233825e) (w 0x8bc0ea823300aa 0x4bc01a814b0142 0xd40f78666806b 0x1d140be4035845e)) (q (w 0x8943cf873301aa 0x8bc46380d7043e 0x640ea80350142 0x642a8878e806b) (w 0x75411780a1006a 0x35e1c986dc80ab 0x52a0f7c8b70d59 0x2842f0890500b2))) (q (q (w 0xc940ea812f00aa 0xdcc059412f8d5a 0x89402c80e90dca 0x142c399842510b2) (w 0x4bc02a867b08c2 0x76c409879f0142 0x156050812f00ce 0x178402a81ef0ccd)) (q (w 0x3940a8838e80ab 0x19c02a86010e32 0x28647f80670afa 0x7c404f80930849) (w 0x5b2097c04f03d6 0x24c300812f01c2 0x62070c0670142 0x93c1ee412f8e8a)))))) (q (q (q (q (q (w 0x27c33d8083077e 0x199c35680a10126 0x46c234409f81c2 0x24e04988808143) (w 0x103204fc09f0bc1 0x38633d871f034e 0x52e14c81590fcd 0x129a0a8c2650949)) (q (w 0x9942a3415984ca 0x756132836882db 0x14820f5c26504d9 0x9943ac41ef84ca) (w 0x8ce1328522845f 0x127a122c2650935 0x994054426d84ca 0xa86132841c8153))) (q (q (w 0x63a175c2651039 0x994208418f84ca 0x586132816086d3 0xd921dfc265078d) (w 0x99438e436584ca 0xfd613284ba878f 0x49a208c2650a39 0x994288412784ca)) (q (w 0x114e132847a883b 0x10e2016c2650059 0x994053443984ca 0x6c613281b0814f) (w 0x86a205c2650815 0x99439a421b84ca 0x115605c88ca84cb 0x7a023c429008d)))) (q (q (q (w 0x21425943838706 0x3f607e812088d3 0x1bec12f818d0b15 0x11ee1b384f88243) (w 0x1b8433289010cf1 0x127e0ad832a8937 0x8ba252c32306a5 0x37c31044a7848a)) (q (w 0x130631d80188977 0x8ec33f81330c09 0x62099c2250452 0x7f425044c78302) (w 0x3b437d8721047a 0x472264c4610a16 0x9b426d411d853a 0x91425041118222))) (q (q (w 0x1b2433d829d844e 0x7742c844d78c6a 0x16e420e41dd889e 0x23ec28583ef0286) (w 0x684230849511da 0x144636e86350d92 0x1aec28882290e65 0x19ec38f80e100c6)) (q (w 0x144606f860c81c3 0x3f60a980fd0c75 0x199a03ac0750ec5 0x4f400c415390be) (w 0x14761dc8446827b 0x9720e6c1cd0f55 0x802290c7bb0e76 0x12bc1d9852386d2))))) (q (q (q (q (w 0x151e1ae86390da2 0x29a195c32b08e9 0x1c3412d86fb097e 0xadc38640a786ee) (w 0x169429882f505c2 0x141228200856f 0xecc1a286ef05c2 0x1961368064800b)) (q (w 0xecc18b87010056 0xb861ae859e848b 0x12bc1d98369045d 0x49427443178b4a) (w 0x68439882270452 0xbc00c434584ba 0xdde03787f2805f 0x5fc0c0813502c5))) (q (q (w 0x58e0ca8018826b 0xc9404d88170975 0x3413b417f8a56 0x2cc0e7816e8303) (w 0x16419289050302 0xa4429587bf01aa 0x14ac0bf809b08ee 0xbb2059c0d50ed2)) (q (w 0xddc25c416f8506 0x80a0bfc47d043a 0x60603f807d0016 0x65612782570979) (w 0x73e16582cf11a5 0x3540e78789020d 0xa3c02887bf0a56 0x14405a420382fe)))) (q (q (q (w 0x80c19c40b58c2e 0x80e0bf87bf00e2 0x164c109859b0ff1 0x11242bf85790962) (w 0xb7c18981a708ba 0x1efc035822d0672 0x57405985090a22 0x84e101817f0976)) (q (w 0x4fc4768083039d 0xe6c24b83110586 0x14ec28880d5112e 0xbcc13c815d035a) (w 0xa3c14585090bba 0x2cc0bf87bf0a56 0xb3420a8310839f 0x80c0d6853b039e))) (q (q (w 0x14242ee82f304f2 0xa3c109817f0166 0x73c035833c839f 0xa0a0e7c17f0f7e) (w 0x5fc14887bf0fca 0x1340c041cf839e 0x12ec1b584930662 0x141c09383ff08b6)) (q (w 0x15cc2c3838b0862 0x79c21083d108c2 0x1efc02f829101aa 0x37c30386150a56) (w 0x6202fc8d502fa 0x116c23141278372 0x166c11687a306fa 0x3f20c0c5090976)))))))) (q (q (q (q (q (q (q (w 0x1c8c02f82ed0702 0x125c00c838d0066 0xa4406f81150302 0x5fc0598511039e) (w 0xa4406a852b001a 0x360bf87bf02fe 0x211a02fc17f0f7d 0x9bc45e418188ba)) (q (w 0x6041ff839f0c7a 0x3423085930976 0x6e60bf85110166 0x1614223820d06f9) (w 0x15ec2b1853b0726 0x12ec0dc845d0ea2 0x142400685dd11aa 0x6e60bf85110166))) (q (q (w 0x117c101c4a90465 0x5740d3886b088e 0x101419782790686 0xf4437983930806) (w 0x8361d484b70ab6 0x1ac14580b5066d 0x14ac06a863d04de 0x8341f340b58522)) (q (w 0x2002106c3930532 0x83429d80b507fe 0x15cc284839f07a2 0x1d442bd856308c2) (w 0x14440dc85dd11aa 0x2cc0bf800d00be 0x6e424b817f02fa 0x3403582de801b)))) (q (q (q (w 0x1443a6400d80be 0x1643f28339020e 0xfec29d405f80d6 0x74c08481650a86) (w 0x2c1898051015e 0x35430b833900fe 0x2cc284805900d6 0xb14439817f0bba)) (q (w 0x1f94083801d05a2 0xf9a028c359001a 0x15142b1834d106e 0xb541ff85a50ea2) (w 0x10fc29d82b10532 0x17742848083076a 0x1d54127815c80ff 0x894288807f0032))) (q (q (w 0x2dc041804f0ca6 0x41c028801d0162 0x5fc05980d5115e 0x343f2806b039e) (w 0x14ac0bf829100b2 0x360bf87bf02fe 0x14602e8243015d 0x35400d82470c8d)) (q (w 0xa4429587bf001a 0x424005807c80bb 0x264035805900a2 0x14ac3df800d01aa) (w 0xc72028c05d0522 0x2c08381090366 0x2640358059115e 0x174028801d0c2e))))) (q (q (q (q (w 0x3543df852b0522 0x184400c401d801a 0x342af801c80a3 0x76075889c801b) (w 0x177c07281c70bfd 0x1c2a02cc0d50a76 0x51a02ec59110a6 0x201c18b407d82a2)) (q (w 0x1fe230854b0192 0x2a2058c2f70e19 0x18421b40a98056 0x2d624b86e08167) (w 0x1e6a05bc1970031 0x117437083bf0862 0xe24230857308de 0x21341dc839481cb))) (q (q (w 0xd941ad8241083e 0x12a429281ef0aae 0x214c22440eb81f6 0x99407581a303c2) (w 0x18cc07284750256 0x15ec23085870d8a 0x1aac24a83ef0ea2 0xf1c05a40e582b6)) (q (w 0x1b1423a842f0dba 0x1b7422e80b4828f 0x1c340a3845f04b2 0x18cc3d3873301ca) (w 0x161c28581db0d8a 0x6205ac4610b26 0x64c00c40e58f72 0x5260a48018828f)))) (q (q (q (w 0x620bec6230031 0x53400c417f8f52 0x65e44d860c829b 0x620dcc8c10031) (w 0x73400c4117822e 0x74e47e8018839f 0x52106c8a30031 0x84e464801584aa)) (q (w 0x9b4014808b018d 0x7940fc811309b6 0x12541f781a71192 0x44e0c9852e818f) (w 0x142c0e2801510b1 0x563a8874908c2 0x65a0c9c8450031 0x4d43d541979202))) (q (q (w 0x2540dd8754826b 0x7e62658620812b 0x4d608d81cd0269 0x90638682db0695) (w 0x30c03080210269 0x9562d284af0b22 0x174412bc07109c9 0x95408d808f0cde)) (q (w 0x1afc352885884db 0x14541368671092e 0xc5c32a426d892a 0x16942a688070ce6) (w 0xe940a586c48517 0x69c1a2414b8ad2 0xac611e832a851f 0x97422e80ed0e42)))))) (q (q (q (q (q (w 0x1ce443086270e5a 0x161c24a8515011e 0x151c33542c388c2 0x30c2c8824106ba) (w 0xb0c120c5a5095e 0x150421483b5092e 0x6fa161c26d0ea2 0x69c1a286a305f2)) (q (w 0x18b435986710cba 0x12bc214826d0586 0xfbc28a85a50a62 0x3400f426d892a) (w 0x9b600c826d0587 0xe6c16f804b082d 0x1e94422882f0512 0x129a162c39b0236))) (q (q (w 0x169425783b30cbe 0x1fc1b4814a8597 0x3e42a688070596 0x30c01585910766) (w 0x19ba07cc5a5095e 0x9b424b808f01fe 0x9b416b82c50482 0x3fe24b87510a82)) (q (w 0xd7433983870cf1 0x52e0478861100e 0x3fc0a582550481 0x15343a8854104da) (w 0x3fe00c84970b4a 0x3fa0a5c64f0881 0x1fec32e40ff8586 0x145412d825d03e2)))) (q (q (q (w 0x125c35f8495045a 0x3fc284826d8ce2 0x197c48440ff8172 0xb3601c81348597) (w 0x1482167c125084d 0x64420742d1845a 0x64608d81190f4a 0xb5603082df003d)) (q (w 0x125c0bc82c50129 0x2560cc811b0f4a 0x620bcc0b90a11 0x2e427182c584aa) (w 0x50c20e42db81fe 0x21340318229024a 0x23ec29081a111da 0x1a6c32c87610192))) (q (q (w 0x1a54314866d09c6 0xc4624a83ef0172 0x95404788730cdd 0x7a16dc2db0032) (w 0x2404350431790e6 0xc5c18ec66d0cb2 0x125c16d84950a2a 0x95c2ea40ff81fe)) (q (w 0x4d609a801884af 0x9b216dc22d0e65 0x2e42ee40ff81fe 0x3fe06f80fe84db) (w 0xcc0cc8041001d 0x1412a40418616 0x1c3425785310032 0x19b433d82f70b4a))))) (q (q (q (q (w 0x1633886730c4e 0xc2e00c808f04a9 0x1de08d807709c9 0x6400f807103bd) (w 0x3fc002830b0bb2 0x23840d1835e800b 0x684145873309fa 0x1954396867b05ee)) (q (w 0x68e33986270cda 0x17a0efc3690941 0x1fa02fc0ef109e 0x3fc33386350d92) (w 0x20041d382968617 0x6b43788609077e 0xcf419c82790626 0xac030801f030e))) (q (q (w 0x12b429885730af6 0x1d4447d80c90e1a 0xc2c17b85a508c2 0x151412041ad88ee) (w 0x6b604781ad0b4a 0x1c0c1f180230a45 0xdac02f85b7031a 0x23cc00f86a1109e)) (q (w 0x1484168840d0baa 0x18a432c8761034e 0x23c0d6869d0d2a 0x8e07f80050346) (w 0x16ec02fc35900bd 0x1c342ec85a3003e 0xbdc0fb8515031a 0x1aec32e84950342)))) (q (q (q (w 0x2e400280230d26 0xbfc397400581fe 0xc5c0024023831a 0x1fc333400581be) (w 0x18d433d869d058a 0x3fc38f86bb0d92 0x13f40e1835e8347 0x19cc14581a10e66)) (q (w 0xbdc47086550c4e 0xb5406441ad8e5a 0x68c18181ad0483 0x90433641a3800a) (w 0x15aa0d1c0050346 0x8ac19e850104f2 0x14c400f8061045a 0x169438680810e66))) (q (q (w 0x19742eb81f70ce2 0x3fc18181a30d26 0x59c00f4005800a 0x1618b800481ff) (w 0x1d520d1c2a30031 0x37c002406980d2 0xa441f28018800b 0x90601082f0835b)) (q (w 0xb340308351054d 0x6424a80b90236 0xbd41b1838e852f 0x97c24f847485ab) (w 0x7c422e80ed04c6 0xed424b87a50cfe 0x1e8a17ac6270852 0x19fc2f7877706ce))))))) (q (q (q (q (q (q (w 0x145417a801885ff 0xbd62308587092a 0x13a40e681230eb5 0x18e4368822700c2) (w 0x98c12f82a70266 0x1e940f981f110b2 0xec214811b092e 0x125417a80190a2a)) (q (w 0xe5420f4133852e 0x120c07688ea839b 0x130c3ab850b0902 0x6241324297898a) (w 0x19cc0d0825b01ba 0x19fc39686550c4e 0x4cc2da84970cda 0x7140d0866a854f))) (q (q (w 0x113429881be85eb 0x21da0dfc4950b4a 0xc2e26e84cf0f26 0xcae00f80610ec5) (w 0x19ac0d381f70e52 0xa5c19587f08663 0x18942d981850312 0x4cc21483e1000a)) (q (w 0xa5e22e82a7045a 0x3d40aa82eb0615 0x1cf427c83a70256 0xa5c0d381f70a92) (w 0xed4198822d08ba 0xa9c24b82f5000a 0x1d3a095c3e10266 0x121c0fb82d1017e)))) (q (q (q (w 0x125c05c812b05b2 0x1a8205fc133054e 0x2fc34a8659002a 0x125c153813307c2) (w 0x161c11c82b0802b 0x1cb431384610e66 0x2fe0d0867f08ba 0x10a41da8655092e)) (q (w 0x14e40e6412b8266 0xb5417581eb0aaa 0x15e43ab854d0ff2 0x197c285850d0a26) (w 0x57c40541cd88ba 0x217442c812909d2 0x8b422e81cd01da 0xed432f86250cd6))) (q (q (w 0xdd20e6c3e10682 0x5dc10a41eb84a2 0x9dc0f580830e06 0x18400f86050796) (w 0x1cc4464826b0216 0x98c28584f509fe 0x2132128c1f7034e 0x89c27481251206)) (q (w 0x7dc01d84290452 0xc2a14bc6d10c72 0x1c092815502a2 0x13fc39888c90422) (w 0xa5c12e850b09ea 0x69c1f083b50116 0x546368863903ee 0x30c10a802900f9))))) (q (q (q (q (w 0x13ec27b84af0e92 0x18c2748125109a 0x14842068229044e 0x18e4368825102a2) (w 0x66401d842907c2 0x1f60fb81a70032 0x18c1d38159031d 0x152427c808b01ea)) (q (w 0x1174168873d0e9e 0x69c0fb807d045a 0xec0958497039a 0x142148133002a) (w 0x12741b183d4802b 0x15e427c808b00c6 0x69c11682d10e9e 0x1d843e086a10a16))) (q (q (w 0x1a54314831d0cb2 0x4cc0958497002a 0xee03b8018802b 0x121418540778cde) (w 0x11bc07581c30892 0x61c0c583bf1002 0x1ccc2b983ef0af6 0x12543a8870d0342)) (q (w 0xbdc313867308c2 0x11dc03b872d0caa 0xf840028341076a 0x1de00a867b0cda) (w 0x142c0c780ed0889 0x19fc230870d095a 0x19b433d82f700ee 0x1de00a86730c4e)))) (q (q (q (w 0x5402ac0550009 0x46c0d2835480fb 0xd6404181830546 0x1c3416284ad0032) (w 0x54002807d05ee 0xaf431284cc80fb 0xac13f82750a4e 0x75415b856b0052)) (q (w 0x11bc39988e7044e 0xefc40083a708e6 0x15cc29881870316 0x169425683590a16) (w 0x15417b870d08c2 0xf841a083b500fa 0x11dc03b8015000a 0x46c12b801e80ab))) (q (q (w 0xdcc04d81ea80fb 0x42c03085f30796 0x13fc42688c904d6 0x112a04dc1a709ea) (w 0x21dc27b857b1056 0xdcc26a84d9072a 0x62c11388f30942 0x142c131825d030e)) (q (w 0x1d840d3801f0136 0x18a400c807d0cb2 0xed402a869d0d2a 0x1dc00a800507c2) (w 0x18940d8866a80ab 0x1de0fb84710cbe 0x5602a80150931 0x8a4113818b084d)))))) (q (q (q (q (q (w 0xa4015841c80ab 0x114c38281870316 0xe6c1c2800480fb 0x13c4634015802a) (w 0x21f408d87551172 0xc5c00a409b8032 0x3ae0358762802b 0x46e38280a50821)) (q (w 0x62015c02b018d 0x37c00a40c78322 0x72441c866e802b 0x1cca095c3a105fe) (w 0x125c3bb81338ffa 0x19b4058867a82a3 0x56614281928163 0x2e4162837f101d))) (q (q (w 0x1ffc47980a6831f 0x63c34a86290be6 0x2c405c84610a96 0x19aa0a8c35902a2) (w 0x2143dd818f8f46 0x125439984b109d6 0x64e0e487770323 0xe84095801f1072)) (q (w 0x5440028359002a 0x17cc01585ec8257 0xc4c06c87050c12 0x12bc19e833500c2) (w 0xae25b82070b4a 0x7c01582850325 0xed40a8812b0162 0x6206cc359000a)))) (q (q (q (w 0x20e400f412b8e7e 0x7a0a8c0150742 0xc6a0acc3a102b2 0x142c2a5831d06fe) (w 0x9dc0a8815908c2 0x5400280d906e6 0x22e206cc0df06b2 0x20c1a981518666)) (q (w 0xe8412a884505a6 0x5400280d90032 0x64144884482b3 0x56600a83a102b2) (w 0x140ac826f0535 0x18fa0acc0d9002a 0x1ddc17f819104ba 0x19520c8c4610a16))) (q (q (w 0xbe40df40bf817e 0x18e4368828e8327 0x189418241998cd6 0x216407682350cbe) (w 0x64c0cc845d1202 0x12ac23085930a16 0x126c05f82f5096e 0x10a41da8497063a)) (q (w 0x540ac84610a16 0x8dc22240bf803e 0xacc156419386ca 0x64c2f781d50e96) (w 0x68412e818b04ca 0x189c33d86550162 0x118428583410ce6 0x8a411382ce834b))))) (q (q (q (q (w 0x54c0d0825d109a 0x18d436486670f3e 0x12dc25584610a16 0x9e414386f0837f) (w 0x169429883b50056 0xb043c5856a8057 0xe9c1d488008387 0xac05281d48393)) (q (w 0x152c1bf834108ee 0xae23085730392 0x1dc052885903a9 0x70c0e4802b0322) (w 0x141a0837f003e 0x15cc2a5850b0742 0x169429884610b26 0xae1da8015037e))) (q (q (w 0x96c13181a700a9 0x1a5431487610cb2 0x12ac230850b0056 0xae1da81bf096e) (w 0x69202ac05504b9 0x1405f81590056 0xae06f80d9002a 0xda203bc2d50465)) (q (w 0x8bc40a87430052 0xc5c01540bf83aa 0x10602080188057 0x40a04ac0950031) (w 0x22b419481bb00d2 0x5400280190f4a 0x77447340698056 0x118428580850456)))) (q (q (q (w 0x7dc059808081b3 0x1742081c01f0aba 0xac002866f0762 0x1a401580050206) (w 0x2a42c8400581be 0xb3400c402b8e0a 0x19c4155866c80d3 0x40e11584688153)) (q (w 0x3d42fb85f900fd 0x1eec47680d911e6 0x16942a284550152 0x134203fc4950962) (w 0x161443584fd02aa 0x243c14581a104ba 0x19b433c872d0cee 0x76c33886730c4e))) (q (q (w 0x12dc2ad84610a16 0x29400287510ac6 0x23c07c407f80fe 0x37415b80be814b) (w 0x18b43598345004e 0x118428581db014a 0x12dc25585a5095e 0xc443494027834e)) (q (w 0x76c03f8027014b 0x115a013c7510ac6 0x3ec25481ef06ca 0x5ec00c40a9846e) (w 0x23ec05fc8ed0042 0x117c1af40d9811e 0x1cb40d0825d0f6a 0x161c02380dd8caa))))))))) (q (q (q (q (q (q (q (q (w 0x19ec33884610a16 0x11dc00286730c4e 0xbdc0b64047892e 0x197c33380f586fe) (w 0x11dc08a86630cb2 0x11842b9854b092e 0x72425040f9800a 0x2e4271871f02c2)) (q (w 0x30c0bb88ec82b3 0x3cc003812502b2 0x20411382290216 0x7dc12e87310306) (w 0x3e40d380190342 0x11842b9850b092e 0x12dc25585a5095e 0x1e3422183bc81f3))) (q (q (w 0x15140098011069a 0xb425b855b0b4a 0x3240cd80230006 0x1ce433383d111f6) (w 0x198c32f86250cba 0x1282009c00508c2 0x56604781610d66 0x4940ac80bf0185)) (q (w 0x8a408580f3000e 0x1cc40c18081044e 0x69c0d081f704ba 0x118428581150026) (w 0x12dc25585a5095e 0x125c07c82d7000a 0x5b2003c04707c2 0x118405880138ae6)))) (q (q (q (w 0x19ec33682f70ce6 0x19dc24b83e108ee 0xbcc1cb4047800a 0x15cc01184310b6a) (w 0xaa41fb83ff08c2 0x19dc1e88047053e 0x125c003839f0cf6 0x22c26b4047800a)) (q (w 0x8a4031810d055e 0x974040884d068a 0x454333879f02a6 0x1a7431a86c90dae) (w 0x169425784610a16 0x22e00284b70956 0x62c03182270b39 0x1f412e8731030e))) (q (q (w 0x18c433181a70342 0x118428586990d82 0x3d203ec4b70956 0x10e40b640bf8392) (w 0x68412e822704b2 0x1bcc05f86950cb2 0x22c08a807d07a2 0x142c24b83e108ee)) (q (w 0x156c23085730a96 0x22e0028047096e 0x23b40198083075d 0x1eba07ac6630b82) (w 0x6d4324803306e6 0x3d41e8843105e6 0x40c01a8023022a 0xfdc1fe83ff027e))))) (q (q (q (q (w 0x15cc045829f0552 0x1c1cf804708c2 0x79a003c005092e 0x11e24b8033800a) (w 0x1c23b807f0ca9 0x11dc013866680ff 0xaa013c007092e 0x8bc119811106d2)) (q (w 0x4741dd857704f6 0xf441c980f30316 0xdfc03e84d3095a 0x3e401381c905ee) (w 0x152c02380a500fe 0x12dc2ad84610ae6 0x1400387510ac6 0x19ec06e8670804f))) (q (q (w 0x161c28586730c4e 0x384333402b88c2 0x9e4120407f8f3e 0x198c450854f065e) (w 0x1fc25b855b0172 0x140038027008e 0x50c016408b892e 0x2d40ac88ed0186)) (q (w 0x62c11380f300c6 0x97439881e1030e 0x22c0d381a103ee 0x11c015807f0046) (w 0x142c23b802705ae 0x12ac2d284af08c2 0x1424b8007096e 0x61c05481d4804f)))) (q (q (q (w 0x15dc0d0825d10d6 0x243c33680b10caa 0x189c33c867b0cee 0x11842a5850b0ce6) (w 0x135a03fc4b70ab6 0x21ac08e80630452 0x199c1c980810e66 0x1a7436b86dd0f3e)) (q (w 0x1d442b184b70ab6 0x24088408b800a 0xbbc197811d0316 0x196445084d305ee) (w 0xf4437985630cca 0x10ca052c4b70ab6 0x7c03080b50726 0x69c0fb81e10153))) (q (q (w 0x22c03e83d1014a 0x12ac23b804700fe 0x158c25b82070ab6 0x1424b80070ea2) (w 0x9f2023c0270682 0x240c381cb1162 0x21ac0d0825d0f6a 0x195439683b709a6)) (q (w 0x19e433d8677121e 0x161c28586730c4e 0x1f625b855b08c2 0x69c0d081f700a9) (w 0x1b5c36086310cc6 0x12dc25584610a16 0x1c342bb87bc80ab 0x6203fc2d705e6)))))) (q (q (q (q (q (w 0x9e4004807f0e4e 0x16cc45084d3065e 0x1d442b186650cbe 0x156c02a84610046) (w 0x202004c005096e 0x240d381f70152 0x1f402a803507a2 0x156c02382d70066)) (q (w 0x125c00384b7040e 0x702003c027000a 0x45432a872d0ac2 0x19dc336845d00ee) (w 0x152c33986270cfe 0x1400384610b0e 0x9e19684808013 0x13a42508161055d))) (q (q (w 0x89c114810f024a 0x18e40d3825d0e62 0xce36d866b0da2 0x120431281fd0659) (w 0xb54116885901da 0xbd4019845d1202 0x10a40048115063a 0x11842c9854b0a16)) (q (w 0x12dc25585a5095e 0x2600283e1000e 0x164c1ae83c711c1 0xf4c132403388c2) (w 0xffc12e84750b3e 0x4541fb86550e5a 0x117401986710552 0x19cc313867f0cee)))) (q (q (q (w 0x161c28583e1073e 0x16e40ef403588c2 0x85411382290022 0x45417a866b04ba) (w 0x1b4431c87e10192 0x142c05c86bf10c2 0x12ac2d284af08c2 0x11e24a84b1096e)) (q (w 0xd8c0af862d0411 0x16c4240837d03fa 0x8b40e2885901da 0x164c285804708ba) (w 0x584250407d88c2 0x140c0c2822700c6 0x66412e8213042a 0x60436886390cd6))) (q (q (w 0xff417a83ff027e 0x1f4154811507ee 0x142c1f0839f006a 0x12dc25584610b26) (w 0x1c00284950962 0x11d2004c0090852 0x15cc2c385930362 0x19dc1e8845d08c2)) (q (w 0x19cc313867b0cfe 0x1a842d38046806b 0x11842a58573017e 0xf841cf86db0dca) (w 0x1408a4047806a 0x197c31281b080fb 0x15cc2c9879f03ee 0x117411684610e66))))) (q (q (q (q (w 0x1401a804700fa 0xc02004c009000e 0x167c38684070436 0x146c17580770992) (w 0x13bc27884f309da 0xa8415a870c808f 0x21ac23a823d04ca 0x11c0d481f704ba)) (q (w 0x81c2b180ed088e 0x14542a685870ab6 0x118425b87510852 0xd424a845d0b4a) (w 0x19e433f8677121e 0xc5201ac6730c4e 0x42c25480d90a7a 0x60c22582270452))) (q (q (w 0x7dc12e884d10d6 0x45433582f5034e 0x14541f7855b040e 0x1b8424a8393096e) (w 0xd436d86d10c72 0x11e00280070012 0xd8c0fd81fd004d 0x7142d887330b26)) (q (w 0x9e319822d08c2 0x8d432f86250405 0xd8c0fb81fb03fa 0x16c439980270b26) (w 0x45422e822d08c2 0x2401a8429008e 0x10b2013c005000e 0x13f4225810500c2)))) (q (q (q (w 0x45433581a703ee 0xe4c38a832f04f2 0x161c36d86e10dca 0x12dc103855b08c2) (w 0x1b74319840a808f 0x1fc0b5878480ff 0x16c4240836302be 0x2164094845d01da)) (q (w 0x164c023822d038a 0xd401384610a16 0x1e0048007000a 0x260a0815f07d1) (w 0x15b2013c3df04bd 0x1c3415a80f103de 0x1ed40e5835e806b 0x195439681a104ba))) (q (q (w 0x218424b871f022a 0x142c33886270ce6 0x1fe00284610b0e 0x564045c10d0e61) (w 0x56c113820f00c6 0x6840fb825d0102 0x1184285808f0c5a 0x1ce2040c4b70956)) (q (w 0x23c35b8081022a 0x19b203fc00500fe 0x6741ac83a306fe 0x19fc33784a507d6) (w 0x11842a584970cf6 0x1792040c0070cfe 0x23e00f83230dfa 0x296003807f092e))))))) (q (q (q (q (q (q (w 0x18041bf83090be5 0x1294413837106b2 0x7c230854b0646 0x1fc0418081010a) (w 0x1fc04780a5000e 0x1dbc083407f800e 0x160c18740818506 0x18416f40858952)) (q (w 0x1c00f85970182 0x15c4084407f80fe 0x2102047c0190ace 0x1744193806b1022) (w 0x1ce448084550106 0x19c2052c4610a16 0xb2a054c6270516 0x216448084b303fa))) (q (q (w 0xa4054822d05ea 0x118428580ed07c2 0x1c05280c30b22 0x11dc03e85a5095e) (w 0xbcc47040a980fe 0x119c08382a505da 0x18419e82810ce2 0x189400880648163)) (q (w 0x2c411689010966 0x8400180a9063a 0x12bc05285910186 0x1f423085a50a16) (w 0x7c003807f08ee 0x171c25181e080cb 0xfd404584a0814b 0x234052806306d2)))) (q (q (q (w 0x18c1ae805c80c7 0x1cb4076825d047a 0x189c33b86710caa 0x142c25b84ab0ce6) (w 0x1f403f800508c2 0x240439c405d800e 0xb4122865c80c7 0x77407b80110006)) (q (w 0x164422784b30186 0x8b442c80630912 0x126c2d284af00ba 0x1fc23b84610a16) (w 0xe00f807d00ca 0x189c23b811b06f5 0xd3c138866d00c2 0x10dc25287d3073a))) (q (q (w 0x1fc00283230462 0x20c00380030682 0x1c0598591003e 0x7a008c01f0006) (w 0x8b4399856f0762 0x1fc001807d0022 0x208c1a44003800e 0x1e1ae84c50a82)) (q (w 0x30a008c7c9020d 0x4c386402d8042 0xaec0b6401388c2 0xe06f800280bb) (w 0x19b2031c18b04c5 0x7d40314065842e 0xbec02e870c80c7 0x14d202ec4610ae6))))) (q (q (q (q (w 0x5e01480c3002e 0x41c14088330021 0x1c341bc851e8023 0xd6c1de40298fb2) (w 0x1a4c34e839307a2 0x12dc2ad86990d2a 0x80428b878280fb 0x169429886130c36)) (q (w 0x3ac00f407f8c2a 0x22ec1f6408b8b96 0x12dc103844b0626 0x213428e8474811b) (w 0x10ca052c1a708ba 0x1e040d388c900c2 0x81c2ad849507de 0x5d400c40a9896e))) (q (q (w 0x2ce0b980188163 0x6205ac12d0031 0x1d1c00c40b98ee2 0x32644880188187) (w 0x6206cc6eb0031 0x210c00c40dd914e 0x3862ca801881bf 0x62078c3c10031)) (q (w 0x225400c40f58dda 0x3e6477801881ef 0x62081c1af0031 0xeb400c4105920e) (w 0x4363928018820f 0x62088c4650031 0x1cac00c411b8732 0x9601280188253)))) (q (q (q (w 0x62096c1f30031 0x24400c414185a6 0x32e06580188123 0x62089c1130031) (w 0xe0c00c400f801e 0x54e13380188287 0x62036c06d0031 0x20a400c415984d2)) (q (w 0x5861e1801882bf 0x62050c0a10031 0x3f400c416d832e 0x66014801881fb) (w 0x7bc0c381cb01f5 0x18c23a825d00ba 0x142c2c382c304c6 0xf4430a860708c2))) (q (q (w 0x76c21084770c3a 0xa61f080030c32 0xa202ec2c30025 0xb0c3994029892e) (w 0x13e207dc621045a 0x1884116859b0586 0x108401480fa82e7 0xa600181db0c1a)) (q (w 0xaa41fb848d0f8d 0x21543ed40fb873e 0xfbc0c187310216 0xac0d384950342) (w 0x11dc161802903b6 0x42c47a402b81f6 0x12541f7884d0e42 0x19ec032805c81f7)))))) (q (q (q (q (q (w 0x4a02ec6730cee 0x147c04f85070756 0x76c02a80fb005e 0x161c0fb847707c2) (w 0xf8402e82c308c2 0x125c01584770052 0xae1bb85b48027 0x17600f80230ba2)) (q (w 0x5d633d84610586 0x7a0bbc0d5025d 0x4e014801307ba 0x62c0c382270109) (w 0x11840d087330b0e 0x8ac044408583ee 0x3343f9846c82f7 0x119c008406780ce))) (q (q (w 0x78c03080928023 0xfbc3bb87db0216 0x68424a87330306 0xa442a81f70026) (w 0x16d400e866e8127 0x1dc0e08189019b 0x1184399854b0eee 0x19cc33f866d0342)) (q (w 0x17920c0c1f70c4e 0x1ddc358889d01d2 0x4c0c2c1f70e66 0x6040fb82db0052) (w 0x4e01480130126 0x19a049c1c70971 0x4c033c21d01aa 0x42c26340138052)))) (q (q (q (w 0xeac1d284468053 0xb1c07380cc8303 0x39e18b8012819b 0x174433785190055) (w 0x1834015c0650cf6 0x17c2f34065802a 0xb94115870d0b96 0x76c21084590c86)) (q (w 0x227202fc013002a 0x6342d440e981d2 0x76c07484b50bc2 0x7b40444189803a) (w 0x147c38687190a6e 0xddc2b780fa8317 0x1d40c4818b005e 0x39c0ed806500be))) (q (q (w 0x109a02fc01f0026 0x8a4113812501e6 0xfbc3998721109a 0x12dc1038181092a) (w 0x5ca032c1f7034e 0xb0c02f40758f3a 0x1d407585ca80bf 0x7c0ed8421092e)) (q (w 0x17c00980150c1a 0x7c07485d080eb 0x1ddc23d85ee81cf 0x125c33f845d01ce) (w 0x19402f81db0e5a 0x19c03a8013076a 0x14c21a405f80ea 0x24408b81090002))))) (q (q (q (q (w 0xf741cd849701ee 0x17c0098015029e 0x34c058814a80cf 0x54c00087a1009a) (w 0xf7421f83850212 0x12641cd80dd01c2 0x4c00a814f00ce 0x334288400180be)) (q (w 0x7c1e880a88027 0x186430684210c3a 0x5600081db0006 0x5ec127404d82ea) (w 0x220402fc083012e 0x130408581e500c2 0x69c000849507de 0x1bc2b7406790aa))) (q (q (w 0x220403088c9051a 0x4fc17888ed0106 0x76c42a8067021a 0x19e000849507de) (w 0x1b7434d80bf0da9 0x1be23085730a96 0x7a02fc05f06a5 0xc4c02f40758032)) (q (w 0x69c25b82070896 0x17c1ac807480bf 0x76c03780550726 0x54026806708ee) (w 0x61c14e405f8002 0x1c8439980f3021e 0x60424a83ef109a 0x18c25b8207034e)))) (q (q (q (w 0x47423884610a16 0x12dc103844700fa 0xe4c3a88563034e 0x1e12031c1db00aa) (w 0x684435845f0012 0x156c03a857700c6 0xe4c22387510ac6 0x12dc10381db00aa)) (q (w 0x19c02f806f034e 0x13400a800108ee 0x11c05280548013 0x11842c381db03ee) (w 0x12dc103849507de 0x2602680090002 0x76c42a80fd0219 0x35420d40478002))) (q (q (w 0x1840418194809b 0x15606a80d1019e 0x84017851f0845 0x1694298869100aa) (w 0x4c097804d001a 0x400a800901aa 0x5606b86d68013 0xaa026c0030f39)) (q (w 0x14306801f02ce 0x1600480010742 0x2400283b500c9 0x24c20c40058586) (w 0x1832004c02f01aa 0x19ec230800300ba 0xf4404240138026 0x186430386150057)))))))) (q (q (q (q (q (q (w 0x16f42d7802a805f 0xae0d0818d0b82 0xac1bb801d0b91 0x118428581f70a52) (w 0x11dc001802f003e 0x1e12015c0050026 0x1aec1ad85c30a06 0x8c40238019003a)) (q (w 0x109430e839d000a 0x6840ad81db0f3e 0x1184285825d044e 0xac00980030002) (w 0x1872002c2c3003e 0x22c03f4019813e 0x1c84307864304b2 0x181c30a8317044e))) (q (q (w 0x4c00084590842 0x76c00283b50006 0x3a400e85a88003 0x14a40c68089003e) (w 0x118428581f70342 0x62000c0010026 0x126416180010006 0x39c3bb4001892e)) (q (w 0x4230850b04ba 0x7e2002c0030c1a 0x1400081db0006 0x4c00081848027) (w 0x14230850b1202 0x79c30540018586 0x15a002c0030002 0x16000800503ce)))) (q (q (q (w 0x4e00081150c15 0x172a00cc00100ad 0x1200ec1f1020a 0x1cc09a4005862e) (w 0x2600487728057 0x412017c28d05e1 0x1efc472808f03fe 0x6b406a80090522)) (q (w 0x192a004c00102ba 0xaa023c0010006 0x454023402b90aa 0x4e001801280ab) (w 0x15e023809b00a9 0x1884116859b09f1 0x18340268057003a 0x15400284970006))) (q (q (w 0x154023802b008e 0x8b40f88532803b 0x125c310804d0ff6 0xe8409583cf000a) (w 0x183402a8047003a 0x7426088550006 0x16023805510ca 0x11c00281d1003d)) (q (w 0x5dc009400580aa 0x4bc004401d800a 0x1600280d5003a 0x182c00f803b03cd) (w 0x173a004c0010006 0x118401185b306ee 0x2400086670cb6 0x1e443284e4803b))))) (q (q (q (q (w 0x2400e801f03ce 0x11405740098586 0x59437b801b009e 0x212406381ff0212) (w 0x140a0888f0ff6 0x4001860b0232 0x1404a80130012 0x4001860b0026)) (q (w 0xc2e5401b8012 0x3bc2e5401b8036 0x1a200dc0030036 0x4305800500e2) (w 0x4c001801b003e 0x182a00dc0030b96 0x183411580010266 0xc00d85e70026))) (q (q (w 0x1406380948037 0x1efc00982910012 0x3400080030c16 0xa4c46240018036) (w 0xf6440183f1087a 0x42408380f10172 0x4b403981cf1172 0x21940008009000a)) (q (w 0x1e40a883388007 0xc1d083cd03a6 0x4002801910ca 0x284000400380aa) (w 0x6023800300aa 0x11cc40040038416 0x15cc416879f0ec2 0x14ac00084610a16)))) (q (q (q (w 0xff41ff852d0552 0x212c1cf87530236 0xdbc00f40058002 0x2405f87608013) (w 0x14b4295882d0f3e 0x142c42583e108ee 0x423085730a96 0x198c0fb882c8013)) (q (w 0x212c29680090a56 0x4230850b000a 0xaa420040058932 0x1b400240098002) (w 0xe7c00440058002 0x2600082a9041a 0x104a009c1110001 0x8ec1f682b9046e))) (q (q (w 0x5443580bd04ba 0x18d436b86010dba 0x1c4c230850b0cce 0x5a424940158eea) (w 0xdcc41385a108a2 0x404e824b1062 0x6741d188348033 0x6e00080a3003e)) (q (w 0x68412e819306fd 0xfcc43f401d8d32 0x137c4188373104e 0xae000809d0496) (w 0xa540cf849106a9 0xee00083ed011a 0xe9445083930039 0x1e3c18986090076)))))) (q (q (q (q (w 0x81c230854b0a16 0x22409f80a3096e 0xac00a80010056 0x1423b801b00de) (w 0x64015401b827e 0x66002801b0a56 0x16cc26988e50051 0x7dc01186630cca)) (q (w 0x1184285870f0f3e 0x429587750e26 0xd9431284448037 0x11840fb81fb0e5e) (w 0x1d841bf81c905ee 0x224387879f003b 0x64296852b0036 0x11842b9854b0a16))) (q (q (w 0x6624c8001000a 0x411180530f1d 0xa60d980008047 0x2015c2430001) (w 0x6f4000403b9096 0x1360518000808f 0x2027c0990001 0x87c00040558442)) (q (w 0x176125800080af 0x51202fc2230001 0x52400040638006 0x19e0db800080cb) (w 0x2034c2190001 0x91c000406d8492 0x1c6320800080df 0x2039c7b70001)))) (q (q (q (w 0x364000407585ba 0x1f6072800080f3 0x138203fc8750001 0x229400040038006) (w 0x22e4618000810b 0x2046c75d0001 0x21b4000408f81be 0x24e38780008123)) (q (w 0x204ac5050001 0x235c000409782fa 0x26e3a980008133 0x204ec17f0001) (w 0x20b4000409f9152 0x28e19080008143 0x2052c1030001 0x14400040a99126))) (w 0x2be09d800080a3 0x2058c1290001 0x9400040bf85c6 0x31e15f8000804b))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,186),(1,3689583026114675408906),(2,1080993118622015646),(3,10589399454700928720922),(4,129208053096655),(6,1761313),(7,623994626214472011643241201809),(8,968387733029568626),(9,15771844722),(10,39881586526902160630003468126866718752),(11,100955857984381888701390859),(12,8855473103703618338931),(13,4868357730335658859352287673024627),(14,911230261987044245319878705181),(15,214),(17,1053962723153756314),(18,1040456320774717610),(19,4612208495361817772064),(20,1482931),(21,12685058205),(22,1288108110657085466),(23,8634112174271495790734),(24,8117414171977224265882),(25,37783212012043701418942496),(26,60150082105389812032593164778084859936),(27,3449209),(29,1925291),(32,623994626214472011642167337105),(35,1466482),(38,1794203),(39,1286299),(40,86871149649950),(42,12617859226),(43,12617924762),(44,15704342561),(45,959367885968556168),(46,16980091037),(47,11946770586),(49,163830185680906),(50,1417387),(51,1499315),(52,12685041835),(54,16980091053),(55,12684992669),(56,851280391373021238),(57,14765744338),(58,11409768562),(59,15054128499942016802848),(60,129207784653006),(62,11611095182),(63,12617728151),(64,7933054828629254611086),(66,14698496188),(68,1277980),(69,139100369076378),(70,1540269),(71,124806986301610),(72,1482909),(73,175933269409824),(74,1135006074090520730),(75,15772123290),(76,15772041370),(77,15839617250),(78,139104396075234),(79,1540247),(80,175937631485984),(81,14765744343),(82,1085468127524110502),(83,247615815364689620277586534426),(84,16979959978),(87,1049439330035351702),(88,1135036310257631386),(89,11879669903),(90,11409891470),(91,16174686377),(92,132506654916777),(93,103366643630194),(94,517973337956999210),(95,1851506),(96,1288047087694594070),(97,127005405561001),(98,1288047087694561294),(99,12148097178),(100,12416532649),(101,1080990919329890446),(109,86871620321313),(110,132506923581613),(112,132506655146153),(113,86871888756769),(118,175930249486368),(122,1049465169229775018),(124,132506654687401),(127,131956899332303),(128,1053962723153625202),(131,16174710961),(132,12081004712),(137,1085493966584332461),(138,1884343),(139,15503532199),(143,139100771557490),(144,11806735941478715457568),(147,132505044074641),(150,132506923147430),(156,1053962173465305230),(158,8892375605647496257672),(161,1532063),(163,16174686381),(166,129205166882958),(172,132506654679182),(175,1058472368820109454),(176,8892384613398117712041),(177,11879653521),(181,563013182924087356),(182,792352655364279843435109941278),(183,954876934013198478),(184,1135037413930401981),(188,119852807495711),(192,203417369485362),(199,9297978731509888548918),(208,3691380768),(209,131956899332279),(213,4026982432),(220,127005942538418),(224,123617277192004462493057056),(243,16108011703),(244,103916131229862),(258,12416630936),(259,3449203),(281,27381235788),(294,1720470),(302,175925887426592),(310,113254932422687),(315,121510733349021),(321,116562259992721),(328,10604380193),(329,127007620407462),(336,3874280168025556877346),(353,33),(368,68727195140187),(385,1499250),(390,132505379938449),(395,1892559),(396,995415928602189974),(399,1085496716705767594),(403,14430134386),(419,1558296054712647754),(420,1558296054712647706),(421,1558296054712582170),(432,4612167953620597448730),(437,139103053611165),(446,68727262109756),(450,15168397426),(462,15705358563),(463,15436898419),(464,15705333875),(473,10551947481160811274251),(491,134154512908402),(502,58830449360938),(528,100066161795102),(533,1135031362992357490),(541,1085494518957351078),(550,3547423),(556,819741997626818590),(560,413),(565,155),(572,1053962723758031002),(586,432),(596,15089887040847405711394),(603,420),(609,3383583),(611,11409866894),(627,3350827),(629,100066027577372),(641,175924612169745),(644,119857371365409),(650,3547457),(661,10604478497),(664,3514703),(671,3383643),(681,15089999657227509891106),(690,3481963),(695,12215058489),(706,109412029908202684592807978),(717,1135026963468754974),(722,428),(750,113260301500449),(766,1135033560404377661),(802,100065759166496),(892,409845160357371918),(893,4026925088),(905,3481959),(907,14430126235),(928,1139513522008596634),(939,3416445),(944,113261912113209),(954,424),(957,1135035759427665981),(960,8633787858466026315806),(967,1053962723422486682),(974,1134993975368638494),(975,131953610063929),(976,1040455773099507878),(985,118211594469529),(1001,120410617782426),(1002,14429675670),(1010,14430150809),(1019,1040449725517127830),(1025,1085494518957400233),(1032,1761459),(1054,138554908508349),(1060,11812552870),(1074,15503646887),(1077,1612345298024587305),(1095,16174686353),(1100,138553096110173),(1130,126454441230369),(1136,68725584298016),(1138,13892722831),(1154,7933045805483725889684),(1161,10469253151)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2456586 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x2066c11f0001 0x44c00040318062 0x2ee05d8000819f 0x2068c1430001) (w 0x53400040d382be 0x63a0800081af 0x1f405ac0b50211 0xe741c2407d818e)) (q (w 0x160f38019000a 0x58200cc04d00bd 0x1f4c13b830707b6 0x42400f83250146) (w 0x28e01d80cf0056 0x7c19289050c89 0x894051809503ae 0x2560028057092e))) (q (q (w 0x28e3c78325003d 0x256026803b012a 0x2140398319003d 0x254034804b00a6) (w 0x2b4055804280d3 0xdb4058404384a6 0x21240988043061a 0x14c083810900e6)) (q (w 0x35c04b80c70072 0xe7c04e8019009a 0x240348005019e 0x2402380188013) (w 0xb9c0b0400980d2 0x2d41ab87d301ea 0x17c02981070212 0x1340678023018e)))) (q (q (q (w 0x160048069000a 0x264478497001d 0x1608a82c30009 0xe7c04b848f0135) (w 0xa0c164803e801f 0x2c02d816f0102 0x7c42b788e500d6 0x54084825f0242)) (q (w 0x15c000808b044a 0x4fc24a851508ee 0x7c007881100ca 0xa44472802e8017) (w 0x14007800b001a 0x2cc408802e8017 0x60c37d822500ae 0x36002800f0016))) (q (q (w 0x14ac02e836b0061 0x2cc09c800d01aa 0x2e002800f0016 0x2c02a805d0035) (w 0x74275400b801e 0x89402e825f002a 0x15cc2a584950a2a 0x932006c47708c2)) (q (w 0x15c03f800f80a6 0xe7c03c813f001a 0x142200ac0050016 0x1642ee88d50b0a) (w 0x1dd42b2813f002a 0x141cf800b00f2 0x7ec00b8002802b 0x97c0aa879f0ec2))))) (q (q (q (q (w 0x604006845904c2 0x1740cf81230a56 0x17c0548109044a 0x81c00a80c700aa) (w 0x12dc28a844d0a62 0x2c03c84950b4a 0xe24c839f000a 0x17b40388087014d)) (q (w 0x1164312865f0cba 0x1454112805d04ba 0x14aa005c0bb092a 0x14005400d819a) (w 0x11ac24c8003001a 0x2e1ce80be8007 0x198c32e85850cb1 0x1c01680d2801b))) (q (q (w 0x20c01080d6800f 0xa8200ac0c1018a 0xdc23f847506c6 0x143c11e82390eae) (w 0x7dc05080270a1a 0x18b435b86bf08ba 0xba406b40178cba 0xd2c18980830676)) (q (w 0x1eca00cc295068e 0x35c04c82e900a6 0x179400c8899009e 0x130c29f801500c2) (w 0x7dc050850b003e 0x5403080188037 0x164c00f844d0a7e 0x11741ae847f0b32)))) (q (q (q (w 0x6400d866a8033 0xfe41fe83ff002e 0x5e01d8497073e 0x130c00a80610021) (w 0x7dc050850b003e 0xec18f865d0023 0x1e0248006802b 0xec00b831f0021)) (q (w 0x1a008c0050006 0x7c01d80750106 0x5c00a80110cd6 0x1e0028003092e) (w 0x1664210851502d9 0xfe43ce83ff08fe 0x1884305803b073e 0x1c5c00f4011892e))) (q (q (w 0x142c29f83490626 0x1d4041842102da 0x184c2cd86210022 0x125c01d80070c16) (w 0xa42003c0050006 0xec0018007024e 0x461cf8078800f 0x12540fb85150141)) (q (w 0x24a00bc66b002b 0x1254019851508e2 0x5c00a865f0cba 0x125c01d83e10852) (w 0x4a00ac0050006 0x4400a852b009e 0xa003c005000e 0x3c02b4011892e)))))) (q (q (q (q (q (w 0x974112809f009e 0xd2007c4950a2a 0xe4c05e823f0752 0x22643bd85fd0112) (w 0x56c00787750aca 0x10a409f81a104ba 0x24a007c4950a2a 0x125428a800f03ee)) (q (w 0x1c0088003001f 0x140c2544013800a 0x1024119851501da 0xb8447082fd092a) (w 0x199432e866b0b66 0x2400986250cbe 0x1c0088003019e 0x1c0054013800a))) (q (q (w 0x33c00482910026 0x154a004c0070006 0x9741c9807710d6 0x1acc35b86b90d7e) (w 0x145432e86930c5a 0x1c4c230854b092a 0x139c03140138eea 0xecc03b837d02ae)) (q (w 0x1964335845d001a 0x4c007865f0cca 0x11842a58495089a 0x702006c7750aca) (w 0x183c3c0807710d6 0x181c30a86190c42 0x152c001800d0c16 0x443ba871308c2)))) (q (q (q (w 0x2c0038009000a 0xe08a82c3000e 0x16084806d0119 0x11e2001c0d10005) (w 0x97432e40078076 0x19ac0b586668013 0x4c4424400b8cca 0x974005400d826e)) (q (w 0xe8407f80028017 0x3fa008c099001f 0xc9c00f40138742 0x15c24c848b07ae) (w 0x22008c011002b 0x22406580210df2 0x42408b801f000e 0x194001808b0002))) (q (q (w 0x116424a85150742 0x2c04c8011044a 0x26424a8515044a 0x424c400780ae) (w 0x17c00a80070a56 0xc01d80128003 0x45c40887a0800f 0x19400180290212)) (q (w 0x4003803b0742 0x2603d80da800f 0x1e0008007008d 0x58c01c87f7003d) (w 0x35c00180050186 0x1c02580c700a6 0x3c002c4990002 0x2a40638108801f))))) (q (q (q (q (w 0x154112800a8023 0x125428a80070022 0x58c01c4005800a 0x1408b80c3098e) (w 0x160038003001e 0x424472806f01c5 0x1402a80c700fa 0x244c028400b800e)) (q (w 0x1f4084803900de 0x1c0058055018e 0x12c004400b800a 0x3240068163008a) (w 0x1406a800b0186 0x1d400380010006 0xc5c0014001800e 0x1e01d80a3000b))) (q (q (w 0x2644c81ab031d 0x15c11280070056 0xe8424b80e10212 0x19400180010076) (w 0x17b40438360800f 0x199433586590cba 0xa4084400b8c16 0xc00083a101c2)) (q (w 0x1e01d800700ca 0x14ac07080910211 0xec03283a1000e 0x7a003c0010006) (w 0x4b406e83c5067e 0x31c029804b0212 0xc00080f90132 0xc5c011400d800e)))) (q (q (q (w 0x4240378008801f 0x4402a80c7044a 0xc000800f01f2 0x1e161800d000e) (w 0x1c01d80050201 0x76419383d68013 0x10f401e813c801b 0x9cc3f28171040a)) (q (w 0xe419383d7107a 0x4240ac83d9016e 0x40018497001a 0xec003805700ca) (w 0x2e0d5800a801b 0x9bc14981710879 0xf6405b80b90512 0x2c0158109022e))) (q (q (w 0x15c1128009001a 0xec0008003092e 0xfb2002c00500ca 0x4041c881790532) (w 0x144020842b04da 0x14ac02c82910056 0x11c02b800501aa 0x1c24b813f0076)) (q (w 0x600380750002 0x7c00080490fa9 0xec03380248003 0xc00081a30742) (w 0x27a002c0010606 0xf2408480af03d2 0xec03283a11006 0xc000800510ca))))))) (q (w 0x6e4047843a800f 0x1c42480a5028e 0xc000800510ca 0x6880010606) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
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
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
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
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  intro h23 h31 h32 h44 h48 h55 h59 h60 h61 h67 h73 h95 h96 h97 h112 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u108 := (R u44 Z2223 44)
  have u43 := (R u60 (R u48 (R u44 Z2229 44) 48) 60)
  have u42 := (R u60 (R u48 (R u44 Z2235 44) 48) 60)
  have u36 := (R u60 (R u48 (R u44 Z2240 44) 48) 60)
  have u12 := (R u60 (R u48 (R u44 Z2242 44) 48) 60)
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2456586 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),Z1428,Z2755,Z3957⟩,⟨(R Z615 u108 108),Z1777,(R (R Z3199 u61 61) u64 64),Z4079⟩,⟨(R u82 Z909 82),(R Z2034 u36 36),Z3591,(R u82 Z909 82)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u63 (R u48 Z2392 48) 63),Z3842,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z300,(R (R Z1497 u95 95) u125 125),Z2800,Z3980⟩,⟨(R u73 Z657 73),Z1875,Z3321,Z4113⟩,⟨(R (R Z967 u67 67) u81 81),(R u73 Z2100 73),Z3639,(R (R Z967 u67 67) u81 81)⟩,⟨Z1236,(R (R Z2539 u81 81) u97 97),Z3883,Z1236⟩⟩,⟨⟨Z403,Z1525,Z2921,(R Z4022 u23 23)⟩,⟨(R Z747 u31 31),(R u34 Z1922 34),Z3458,Z4141⟩,⟨Z1032,Z2276,Z3735,Z1032⟩,⟨(R u18 Z1290 18),(R (R Z2620 u55 55) u59 59),Z3912,(R u18 Z1290 18)⟩⟩,⟨⟨Z512,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R u60 Z2978 60),Z4043⟩,⟨(R u32 Z791 32),(R Z1982 u55 55),Z3517,Z4161⟩,⟨(R u18 Z1094 18),Z2339,Z3794,(R u18 Z1094 18)⟩,⟨(R (R Z1364 u31 31) u59 59),Z2700,(R Z3936 u12 12),(R (R Z1364 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z1446 u96 96) u124 124),Z2762,(R Z3963 u23 23)⟩,⟨Z628,(R (R Z1794 u67 67) u97 97),(R u128 Z3215 128),Z4091⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z2044,Z3613,(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨(R u32 Z1199 32),(R u48 (R u44 Z2446 44) 48),Z3860,(R u32 Z1199 32)⟩⟩,⟨⟨Z315,(R u32 Z1502 32),Z2859,Z3993⟩,⟨Z695,Z1892,Z3328,(R Z4118 u43 43)⟩,⟨(R u18 Z981 18),(R u73 Z2109 73),Z3649,(R u18 Z981 18)⟩,⟨(R Z1256 u9 9),(R u34 (R u18 Z2560 18) 34),(R Z3895 u12 12),(R Z1256 u9 9)⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),Z1535,(R (R Z2935 u59 59) u61 61),(R Z4027 u23 23)⟩,⟨Z752,(R u98 Z1938 98),Z3465,Z4145⟩,⟨Z1051,(R Z2299 u61 61),Z3756,Z1051⟩,⟨(R u18 Z1303 18),(R (R Z2642 u119 119) u123 123),(R Z3918 u12 12),(R u18 Z1303 18)⟩⟩,⟨⟨(R u73 Z541 73),(R u34 (R u1 Z1668 1) 34),Z3001,Z4047⟩,⟨Z804,Z1997,Z3546,Z804⟩,⟨(R u82 Z1109 82),(R Z2354 u42 42),Z3810,(R u82 Z1109 82)⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z2722 u55 55) u61 61),Z3941,(R (R Z1389 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z1469 u31 31) u61 61),Z2778,(R Z3970 u43 43)⟩,⟨(R Z643 u9 9),(R u98 Z1828 98),(R u128 Z3219 128),(R Z4103 u43 43)⟩,⟨(R Z938 u23 23),(R Z2058 u112 112),Z3617,(R Z938 u23 23)⟩,⟨Z1211,Z2488,Z3868,Z1211⟩⟩,⟨⟨Z335,Z1507,(R (R Z2880 u55 55) u64 64),Z4005⟩,⟨Z719,(R (R Z1904 u69 69) u97 97),Z3339,(R Z4123 u43 43)⟩,⟨(R u82 Z999 82),(R Z2166 u108 108),Z3686,(R u82 Z999 82)⟩,⟨Z1265,(R u98 (R u82 Z2586 82) 98),(R Z3900 u23 23),Z1265⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),(R Z1548 u96 96),Z2948,(R Z4031 u23 23)⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1948 98),Z3491,Z4151⟩,⟨(R (R Z1072 u69 69) u81 81),(R (R Z2323 u111 111) u125 125),Z3764,(R (R Z1072 u69 69) u81 81)⟩,⟨(R u82 Z1323 82),(R u60 Z2652 60),(R Z3924 u12 12),(R u82 Z1323 82)⟩⟩,⟨⟨Z548,(R u98 Z1736 98),(R u60 (R u44 Z3087 44) 60),Z4055⟩,⟨(R (R Z829 u96 96) u112 112),(R (R Z2010 u111 111) u119 119),Z3560,(R (R Z829 u96 96) u112 112)⟩,⟨(R u82 Z1120 82),Z2364,Z3823,(R u82 Z1120 82)⟩,⟨Z1394,Z2733,Z3947,Z1394⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z1478,Z2783,Z3975⟩,⟨(R u73 Z650 73),Z1866,(R u128 (R (R (R Z3316 u96 96) u112 112) u124 124) 128),Z4108⟩,⟨Z952,Z2091,Z3632,Z952⟩,⟨Z1218,Z2513,Z3879,Z1218⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R u32 Z1513 32),(R u128 Z2900 128),Z4015⟩,⟨Z724,(R u34 Z1911 34),Z3424,Z4128⟩,⟨(R u82 Z1009 82),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3703,(R u82 Z1009 82)⟩,⟨Z1274,Z2598,(R Z3907 u43 43),Z1274⟩⟩,⟨⟨(R u73 Z486 73),(R u32 Z1620 32),(R (R Z2964 u123 123) u125 125),Z4038⟩,⟨(R u48 Z781 48),Z1959,Z3498,Z4155⟩,⟨(R u18 Z1083 18),Z2329,Z3784,(R u18 Z1083 18)⟩,⟨(R u82 Z1332 82),Z2680,(R Z3930 u12 12),(R u82 Z1332 82)⟩⟩,⟨⟨Z557,Z1746,Z3195,Z4060⟩,⟨(R u18 (R u1 Z840 1) 18),(R u48 Z2020 48),Z3575,(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2376 u112 112),Z3833,(R (R Z1177 u95 95) u119 119)⟩,⟨(R u60 Z1403 60),(R (R Z2748 u119 119) u125 125),Z3953,(R u60 Z1403 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R (R Z1442 u96 96) u124 124),Z2756,Z3958⟩,⟨Z618,Z1778,(R (R Z3200 u61 61) u64 64),(R Z4081 u43 43)⟩,⟨(R u82 Z910 82),Z2040,Z3594,(R u82 Z910 82)⟩,⟨Z1182,(R u63 Z2396 63),Z3849,Z1182⟩⟩,⟨⟨Z302,(R (R Z1499 u95 95) u125 125),Z2802,(R Z3981 u23 23)⟩,⟨(R u73 Z663 73),Z1880,Z3324,(R Z4114 u43 43)⟩,⟨Z970,Z2102,Z3641,Z970⟩,⟨Z1239,Z2541,Z3884,Z1239⟩⟩,⟨⟨Z405,Z1532,Z2932,(R (R Z4023 u23 23) u43 43)⟩,⟨(R Z748 u31 31),(R u98 Z1932 98),Z3460,Z4142⟩,⟨Z1043,Z2281,Z3737,Z1043⟩,⟨(R u18 Z1293 18),Z2630,Z3914,(R u18 Z1293 18)⟩⟩,⟨⟨Z529,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R Z2990 u42 42),Z4044⟩,⟨(R u48 Z792 48),(R Z1983 u55 55),Z3521,Z4162⟩,⟨(R u82 Z1103 82),(R u48 Z2343 48),Z3803,(R u82 Z1103 82)⟩,⟨(R (R Z1366 u31 31) u59 59),Z2706,(R Z3937 u12 12),(R (R Z1366 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨Z184,Z1447,Z2767,Z3964⟩,⟨Z632,(R (R Z1795 u67 67) u97 97),(R u128 Z3216 128),Z4095⟩,⟨Z917,Z2047,Z3614,Z917⟩,⟨(R u32 Z1200 32),(R u48 (R u44 Z2448 44) 48),Z3861,(R u32 Z1200 32)⟩⟩,⟨⟨Z318,(R u32 Z1503 32),Z2872,(R Z3995 u43 43)⟩,⟨Z713,(R (R Z1900 u69 69) u97 97),Z3333,(R Z4119 u43 43)⟩,⟨(R u18 Z983 18),(R u98 Z2148 98),Z3661,(R u18 Z983 18)⟩,⟨(R Z1259 u9 9),(R u34 (R u18 Z2561 18) 34),Z3896,(R Z1259 u9 9)⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),Z1536,(R (R Z2938 u59 59) u61 61),(R Z4028 u23 23)⟩,⟨Z755,(R u98 Z1942 98),Z3467,Z4146⟩,⟨Z1053,(R Z2300 u61 61),Z3758,Z1053⟩,⟨(R u18 Z1306 18),(R (R Z2645 u119 119) u123 123),(R Z3919 u12 12),(R u18 Z1306 18)⟩⟩,⟨⟨(R u73 Z542 73),(R u34 (R u1 Z1669 1) 34),(R Z3015 u124 124),Z4049⟩,⟨Z805,(R (R Z2005 u111 111) u119 119),Z3547,Z805⟩,⟨(R u82 Z1113 82),Z2361,Z3813,(R u82 Z1113 82)⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z2724 u55 55) u61 61),(R Z3943 u23 23),(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z1470 u31 31) u61 61),Z2779,Z3971⟩,⟨(R u73 Z645 73),(R u98 Z1837 98),(R Z3228 u125 125),Z4104⟩,⟨(R Z940 u23 23),Z2064,Z3618,(R Z940 u23 23)⟩,⟨Z1212,Z2499,Z3873,Z1212⟩⟩,⟨⟨Z336,Z1508,(R (R Z2881 u55 55) u64 64),Z4007⟩,⟨Z720,Z1905,Z3341,Z4125⟩,⟨(R u82 Z1000 82),Z2211,Z3690,(R u82 Z1000 82)⟩,⟨(R u73 Z1267 73),(R u98 (R u82 Z2587 82) 98),Z3901,(R u73 Z1267 73)⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),(R Z1552 u96 96),(R (R Z2959 u123 123) u125 125),(R Z4033 u23 23)⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1950 98),Z3493,Z4152⟩,⟨(R (R Z1074 u69 69) u81 81),(R (R Z2325 u111 111) u125 125),Z3765,(R (R Z1074 u69 69) u81 81)⟩,⟨(R u82 Z1325 82),(R u60 Z2656 60),(R Z3926 u12 12),(R u82 Z1325 82)⟩⟩,⟨⟨(R u73 Z550 73),(R u98 Z1739 98),(R u60 (R u44 Z3091 44) 60),Z4057⟩,⟨(R u18 (R u1 Z833 1) 18),Z2011,Z3561,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1158,Z2365,Z3826,Z1158⟩,⟨(R u32 Z1395 32),Z2736,Z3949,(R u32 Z1395 32)⟩⟩⟩,⟨⟨⟨Z287,(R Z1494 u95 95),Z2787,Z3976⟩,⟨(R u73 Z651 73),Z1867,Z3317,Z4109⟩,⟨Z961,Z2093,Z3633,Z961⟩,⟨Z1224,Z2525,Z3880,Z1224⟩⟩,⟨⟨Z353,(R u32 Z1514 32),(R u128 Z2903 128),(R Z4017 u23 23)⟩,⟨Z726,(R u34 Z1916 34),Z3445,Z4129⟩,⟨(R u82 Z1011 82),(R (R Z2220 u108 108) u123 123),Z3704,(R u82 Z1011 82)⟩,⟨(R u73 Z1277 73),(R (R Z2615 u55 55) u59 59),Z3908,(R u73 Z1277 73)⟩⟩,⟨⟨(R u73 Z489 73),(R u32 Z1623 32),Z2965,(R Z4039 u43 43)⟩,⟨(R u32 Z785 32),Z1962,Z3500,Z4157⟩,⟨(R u18 Z1087 18),(R u48 Z2331 48),Z3787,(R u18 Z1087 18)⟩,⟨Z1341,Z2692,(R Z3933 u12 12),Z1341⟩⟩,⟨⟨Z612,Z1765,Z3196,Z4061⟩,⟨(R u18 (R Z900 u2 2) 18),(R u48 Z2025 48),Z3578,(R u18 (R Z900 u2 2) 18)⟩,⟨(R Z1178 u119 119),(R Z2381 u112 112),Z3835,(R Z1178 u119 119)⟩,⟨(R u60 (R u32 Z1407 32) 60),(R (R Z2750 u119 119) u125 125),Z3954,(R u60 (R u32 Z1407 32) 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R (R Z1443 u96 96) u124 124),Z2757,Z3960⟩,⟨Z621,Z1780,(R (R Z3201 u61 61) u64 64),Z4083⟩,⟨(R u82 Z912 82),Z2041,Z3596,(R u82 Z912 82)⟩,⟨(R u32 Z1196 32),(R u63 Z2398 63),Z3854,(R u32 Z1196 32)⟩⟩,⟨⟨Z305,Z1500,Z2804,Z3983⟩,⟨Z671,Z1881,Z3325,(R Z4116 u43 43)⟩,⟨(R u18 Z971 18),(R u73 Z2103 73),Z3642,(R u18 Z971 18)⟩,⟨Z1242,(R u34 (R u18 Z2551 18) 34),Z3885,Z1242⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),Z1533,(R (R Z2933 u59 59) u61 61),(R Z4024 u23 23)⟩,⟨(R Z749 u31 31),(R u98 Z1936 98),Z3462,Z4143⟩,⟨(R Z1044 u23 23),Z2285,Z3739,(R Z1044 u23 23)⟩,⟨(R u18 Z1299 18),Z2636,Z3915,(R u18 Z1299 18)⟩⟩,⟨⟨(R (R (R Z536 u9 9) u12 12) u43 43),(R u34 (R u1 Z1663 1) 34),Z2997,Z4045⟩,⟨(R u48 (R u32 Z793 32) 48),(R Z1984 u55 55),Z3524,Z4164⟩,⟨(R u82 Z1107 82),(R u48 Z2344 48),Z3806,(R u82 Z1107 82)⟩,⟨(R (R Z1367 u31 31) u59 59),Z2707,(R Z3939 u12 12),(R (R Z1367 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨Z185,Z1452,Z2768,Z3965⟩,⟨Z633,(R (R Z1796 u67 67) u97 97),(R u128 Z3217 128),Z4097⟩,⟨Z926,Z2053,Z3615,Z926⟩,⟨(R u32 Z1202 32),(R u48 (R u44 Z2453 44) 48),Z3862,(R u32 Z1202 32)⟩⟩,⟨⟨(R Z323 u23 23),(R u32 Z1504 32),Z2875,Z3997⟩,⟨Z717,(R (R Z1901 u69 69) u97 97),Z3335,(R Z4120 u43 43)⟩,⟨(R u82 Z997 82),(R u98 Z2151 98),Z3680,(R u82 Z997 82)⟩,⟨(R Z1260 u9 9),(R u98 (R u82 Z2577 82) 98),Z3897,(R Z1260 u9 9)⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),Z1545,Z2946,(R Z4029 u23 23)⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1943 98),Z3488,Z4147⟩,⟨Z1064,(R Z2302 u61 61),Z3762,Z1064⟩,⟨(R u82 Z1316 82),(R (R Z2646 u119 119) u123 123),(R (R Z3922 u12 12) u23 23),(R u82 Z1316 82)⟩⟩,⟨⟨Z544,(R (R (R u34 (R Z1729 u2 2) 34) u36 36) u42 42),(R Z3017 u124 124),Z4053⟩,⟨Z808,(R (R Z2008 u111 111) u119 119),Z3553,Z808⟩,⟨(R u82 Z1115 82),Z2362,Z3816,(R u82 Z1115 82)⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z2726 u55 55) u61 61),Z3944,(R (R Z1392 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z1471 u31 31) u61 61),Z2781,Z3973⟩,⟨Z647,Z1852,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4106⟩,⟨Z948,(R (R (R Z2086 u9 9) u42 42) u43 43),Z3619,Z948⟩,⟨Z1214,Z2511,Z3874,Z1214⟩⟩,⟨⟨Z346,Z1509,(R (R Z2883 u55 55) u64 64),Z4009⟩,⟨Z721,(R u34 Z1906 34),Z3385,Z4126⟩,⟨(R u82 Z1007 82),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3692,(R u82 Z1007 82)⟩,⟨(R u73 Z1271 73),Z2594,Z3902,(R u73 Z1271 73)⟩⟩,⟨⟨(R u73 Z455 73),(R u32 Z1617 32),(R (R Z2960 u123 123) u125 125),Z4034⟩,⟨Z777,Z1955,Z3495,Z4153⟩,⟨(R u18 Z1077 18),(R (R Z2326 u111 111) u125 125),Z3773,(R u18 Z1077 18)⟩,⟨(R u82 Z1329 82),(R Z2670 u36 36),(R Z3928 u12 12),(R u82 Z1329 82)⟩⟩,⟨⟨(R u73 Z551 73),(R u98 Z1742 98),(R (R u60 (R Z3093 u59 59) 60) u64 64),Z4058⟩,⟨(R u18 (R u1 Z836 1) 18),(R u48 Z2013 48),Z3572,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1167,Z2374,Z3829,Z1167⟩,⟨(R u32 Z1399 32),Z2745,(R Z3950 u43 43),(R u32 Z1399 32)⟩⟩⟩,⟨⟨⟨Z288,(R (R Z1495 u95 95) u125 125),Z2788,Z3977⟩,⟨Z654,Z1868,Z3318,Z4110⟩,⟨(R (R Z964 u67 67) u81 81),(R u73 Z2094 73),Z3635,(R (R Z964 u67 67) u81 81)⟩,⟨Z1227,(R (R Z2537 u81 81) u97 97),Z3881,Z1227⟩⟩,⟨⟨Z386,(R u32 Z1515 32),(R Z2908 u119 119),(R Z4018 u23 23)⟩,⟨Z728,(R u34 Z1917 34),Z3451,Z4130⟩,⟨Z1021,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3706,Z1021⟩,⟨(R u73 Z1280 73),(R (R Z2616 u55 55) u59 59),Z3910,(R u73 Z1280 73)⟩⟩,⟨⟨Z497,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R u60 Z2966 60),Z4040⟩,⟨(R u48 Z786 48),Z1971,Z3505,Z4158⟩,⟨(R u18 Z1088 18),(R u48 Z2332 48),Z3789,(R u18 Z1088 18)⟩,⟨Z1344,(R Z2697 u124 124),(R Z3934 u12 12),Z1344⟩⟩,⟨⟨(R Z613 u108 108),(R (R Z1768 u36 36) u43 43),Z3197,Z4062⟩,⟨(R u82 Z906 82),(R u48 Z2026 48),Z3579,(R u82 Z906 82)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u63 (R u48 Z2385 48) 63),Z3837,(R (R Z1179 u95 95) u119 119)⟩,⟨(R u60 (R u32 Z1412 32) 60),(R (R Z2752 u119 119) u125 125),Z3955,(R u60 (R u32 Z1412 32) 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R (R Z1445 u96 96) u124 124),Z2761,Z3961⟩,⟨Z622,Z1789,(R u128 Z3214 128),Z4088⟩,⟨(R u82 Z914 82),Z2043,Z3602,(R u82 Z914 82)⟩,⟨(R u32 Z1197 32),(R u63 Z2402 63),Z3858,(R u32 Z1197 32)⟩⟩,⟨⟨Z309,(R u32 Z1501 32),Z2805,Z3985⟩,⟨Z694,Z1886,Z3327,(R Z4117 u43 43)⟩,⟨(R u18 Z972 18),(R u73 Z2106 73),Z3644,(R u18 Z972 18)⟩,⟨Z1248,(R u34 (R u18 Z2557 18) 34),Z3886,Z1248⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),Z1534,(R (R Z2934 u59 59) u61 61),(R Z4026 u23 23)⟩,⟨(R Z750 u31 31),(R u98 Z1937 98),Z3463,Z4144⟩,⟨(R Z1046 u23 23),(R Z2297 u61 61),Z3745,(R Z1046 u23 23)⟩,⟨(R u18 Z1302 18),(R (R Z2641 u119 119) u123 123),Z3917,(R u18 Z1302 18)⟩⟩,⟨⟨(R u73 Z539 73),(R u34 (R u1 Z1666 1) 34),Z2998,Z4046⟩,⟨(R u48 (R u32 Z797 32) 48),Z1988,Z3525,Z4166⟩,⟨(R u82 Z1108 82),(R u48 Z2345 48),Z3809,(R u82 Z1108 82)⟩,⟨(R Z1388 u95 95),(R (R Z2721 u55 55) u61 61),Z3940,(R Z1388 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z1453,Z2776,Z3969⟩,⟨Z634,(R u98 Z1826 98),(R u128 Z3218 128),Z4101⟩,⟨Z937,Z2056,Z3616,Z937⟩,⟨(R Z1205 u23 23),(R (R u48 Z2459 48) u64 64),Z3866,(R Z1205 u23 23)⟩⟩,⟨⟨Z334,Z1506,Z2878,Z4002⟩,⟨Z718,(R (R Z1903 u69 69) u97 97),Z3337,(R Z4121 u43 43)⟩,⟨(R u82 Z998 82),(R u98 Z2160 98),Z3684,(R u82 Z998 82)⟩,⟨Z1262,(R u98 (R u82 Z2583 82) 98),Z3898,Z1262⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),Z1546,Z2947,(R Z4030 u23 23)⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1944 98),Z3489,Z4148⟩,⟨(R (R Z1070 u69 69) u81 81),Z2307,Z3763,(R (R Z1070 u69 69) u81 81)⟩,⟨(R u82 Z1319 82),Z2647,(R Z3923 u12 12),(R u82 Z1319 82)⟩⟩,⟨⟨Z545,(R u98 Z1735 98),(R u60 (R u44 Z3085 44) 60),(R Z4054 u43 43)⟩,⟨Z814,(R (R Z2009 u111 111) u119 119),Z3559,Z814⟩,⟨(R u82 Z1119 82),Z2363,Z3817,(R u82 Z1119 82)⟩,⟨(R (R Z1393 u95 95) u123 123),Z2732,Z3945,(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z1473 u31 31) u61 61),Z2782,Z3974⟩,⟨Z648,Z1854,(R u128 (R u127 Z3292 127) 128),Z4107⟩,⟨Z950,(R (R (R Z2088 u9 9) u42 42) u43 43),Z3620,Z950⟩,⟨Z1215,Z2512,Z3875,Z1215⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),(R u32 Z1512 32),(R (R Z2884 u55 55) u64 64),Z4011⟩,⟨Z723,(R u34 Z1910 34),Z3417,Z4127⟩,⟨(R u82 Z1008 82),(R (R Z2218 u108 108) u111 111),Z3697,(R u82 Z1008 82)⟩,⟨(R u73 Z1273 73),Z2597,Z3906,(R u73 Z1273 73)⟩⟩,⟨⟨(R (R (R (R Z483 u2 2) u9 9) u12 12) u42 42),(R u32 Z1618 32),(R (R Z2961 u123 123) u125 125),Z4036⟩,⟨(R u32 Z780 32),Z1958,Z3496,Z4154⟩,⟨(R u18 Z1081 18),(R (R Z2328 u111 111) u125 125),Z3774,(R u18 Z1081 18)⟩,⟨(R u82 Z1331 82),Z2679,(R (R Z3929 u12 12) u43 43),(R u82 Z1331 82)⟩⟩,⟨⟨(R u73 Z554 73),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3177,Z4059⟩,⟨(R u18 (R u1 Z838 1) 18),(R u48 Z2019 48),Z3574,(R u18 (R u1 Z838 1) 18)⟩,⟨(R Z1176 u95 95),Z2375,Z3830,(R Z1176 u95 95)⟩,⟨(R u60 (R u32 Z1401 32) 60),(R (R Z2747 u119 119) u125 125),Z3951,(R u60 (R u32 Z1401 32) 60)⟩⟩⟩,⟨⟨⟨Z289,(R (R Z1496 u95 95) u125 125),Z2789,Z3978⟩,⟨(R u73 Z656 73),Z1874,Z3319,Z4111⟩,⟨(R (R Z966 u67 67) u81 81),Z2096,Z3637,(R (R Z966 u67 67) u81 81)⟩,⟨Z1235,(R (R Z2538 u81 81) u97 97),Z3882,Z1235⟩⟩,⟨⟨Z402,(R u32 Z1516 32),Z2912,(R Z4020 u23 23)⟩,⟨Z735,(R u34 Z1918 34),Z3456,Z4132⟩,⟨Z1023,(R (R Z2222 u111 111) u123 123),Z3733,Z1023⟩,⟨Z1288,(R (R Z2619 u55 55) u59 59),Z3911,Z1288⟩⟩,⟨⟨Z498,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R u60 Z2969 60),Z4042⟩,⟨(R u48 (R u32 Z787 32) 48),(R Z1979 u55 55),Z3506,Z4159⟩,⟨(R u18 Z1089 18),(R u48 Z2333 48),Z3792,(R u18 Z1089 18)⟩,⟨(R (R Z1363 u31 31) u59 59),(R Z2699 u124 124),(R Z3935 u12 12),(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z1770 u36 36) u43 43),(R (R Z3198 u61 61) u64 64),Z4064⟩,⟨(R u82 Z907 82),(R u48 Z2031 48),Z3589,(R u82 Z907 82)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u63 (R u48 Z2390 48) 63),Z3841,(R (R Z1180 u95 95) u119 119)⟩,⟨Z1423,Z2753,Z3956,Z1423⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
