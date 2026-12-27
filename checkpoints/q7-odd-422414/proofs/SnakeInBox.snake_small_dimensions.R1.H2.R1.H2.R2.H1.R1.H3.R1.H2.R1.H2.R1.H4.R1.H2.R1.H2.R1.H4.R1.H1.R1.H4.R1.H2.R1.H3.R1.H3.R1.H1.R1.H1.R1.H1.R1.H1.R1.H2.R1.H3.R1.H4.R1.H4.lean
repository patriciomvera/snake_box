import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s2563694 : Store4 := (node (node (node (node (node (lf 155659) (lf 3288719405) (lf 6241853525) (lf 3440943)) (node (lf 5570453523) (lf 828762948696850582) (lf 120960977617050) (lf 3162467)) (node (lf 18144022454295) (lf 1679561) (lf 127558852591782) (lf 85772107743256)) (node (lf 12416524455) (lf 7315628109) (lf 958517) (lf 102266795671606))) (node (node (lf 11342585993) (lf 1466419) (lf 48934106587159) (lf 3522875)) (node (lf 12282175639) (lf 3825541145) (lf 14832738461) (lf 3375473)) (node (lf 2214846489) (lf 127007486189767) (lf 1630362445917470762) (lf 10469269532)) (node (lf 58827831861259) (lf 44535523106831) (lf 208914994790460) (lf 126456320278586))) (node (node (lf 17043571204107) (lf 133053122248883) (lf 972895731106496662) (lf 3211591)) (node (lf 1269787) (lf 103366643761306) (lf 120960776274080) (lf 3539321)) (node (lf 1417385) (lf 14564270279) (lf 130307833233612) (lf 12482723870)) (node (lf 4094042157) (lf 5436465225) (lf 3514795) (lf 128656685744206))) (node (node (lf 82209907429036952849072136) (lf 12685058197) (lf 52233044189267) (lf 3359063)) (node (lf 51129505521691) (lf 103916332548268) (lf 1908965) (lf 83572547584016)) (node (lf 11745435815) (lf 99740291233316286277107722) (lf 1666395641519685682) (lf 14630469667)) (node (lf 26941189349391) (lf 63227757748243) (lf 3293473) (lf 15705350250)))) (node (node (node (lf 1237129) (lf 401455) (lf 14564368595) (lf 3162419)) (node (lf 117110136316053) (lf 3825655861) (lf 6241869909) (lf 3359079)) (node (lf 52229017165847) (lf 1876173) (lf 7047274569) (lf 100065759117336)) (node (lf 15637815465) (lf 13758980237) (lf 7852597305) (lf 119858981978166))) (node (node (lf 110511187435657) (lf 32439284424723) (lf 52232641470535) (lf 3440961)) (node (lf 117659959230615) (lf 101716906541208) (lf 6376087583) (lf 3482023)) (node (lf 2214830097) (lf 15503794375) (lf 130307900137643) (lf 10469531676)) (node (lf 102816082665643) (lf 12322785372643846045710) (lf 3162371) (lf 14362001475))) (node (node (lf 25840603750411) (lf 4094074931) (lf 5973401685) (lf 3244363)) (node (lf 50031738724379) (lf 4094124061) (lf 106994141352965631956762658) (lf 3391869)) (node (lf 1876141) (lf 15638077641) (lf 7315726385) (lf 14630469662)) (node (lf 12684992683) (lf 114912858316945) (lf 3457297) (lf 15369683030))) (node (node (lf 114910844559501) (lf 31339772796967) (lf 51133398212635) (lf 3539287)) (node (lf 103914386186389) (lf 4094042145) (lf 57731273482311) (lf 95667175669776)) (node (lf 15503532199) (lf 129207314800843) (lf 134156727894226) (lf 16241279011)) (node (lf 1360113478899417102) (lf 102158438020455122562727954) (lf 3260709) (lf 133056342933606)))) (node (node (node (lf 1368207) (lf 401449) (lf 14832836821) (lf 3408183)) (node (lf 30238650343447) (lf 466999) (lf 6241755165) (lf 3506535)) (node (lf 10551960966121102983182) (lf 47834058006599) (lf 860201) (lf 117657945423896)) (node (lf 8560118009301034123400) (lf 15906611405) (lf 206715971502136) (lf 128655075131446))) (node (node (lf 2885902347) (lf 92484965266054652776169490) (lf 12617996333166656897046) (lf 3547567)) (node (lf 119307280490633) (lf 1414163272303001642) (lf 14832836817) (lf 3424627)) (node (lf 10805813401) (lf 15503909063) (lf 129758144315562) (lf 10469810204)) (node (lf 102266259734699) (lf 114912858300615) (lf 3260675) (lf 15435874371))) (node (node (lf 11745239183) (lf 7852236853) (lf 14564384981) (lf 3457359)) (node (lf 50029859659787) (lf 4094124061) (lf 133056343867619) (lf 3539325)) (node (lf 30239724216359) (lf 1663051) (lf 202317388120112) (lf 15704342558)) (node (lf 11879686285) (lf 14027399313) (lf 3244315) (lf 14630559834))) (node (node (lf 7674638256168252850316) (lf 1396146674501828630) (lf 12765570287955625000986) (lf 3391835)) (node (lf 121506572181645) (lf 175925887369248) (lf 1612345848116297766) (lf 113259361976336)) (node (lf 15503646887) (lf 128657491869899) (lf 1099011914909499570) (lf 113261375242286)) (node (lf 97318524510351) (lf 133605361377491) (lf 3211559) (lf 97318524510351)))) (node (node (node (lf 1630375) (lf 97318457409704) (lf 16443416725) (lf 3359035)) (node (lf 47830836371475) (lf 466997) (lf 14832853149) (lf 3441003)) (node (lf 18144022470681) (lf 12027664488512367419458) (lf 1925227) (lf 126454038577176)) (node (lf 58827831877675) (lf 1695823) (lf 7852630077) (lf 117660227125306))) (node (node (lf 112710479126669) (lf 133602945179827) (lf 119311441748119) (lf 3260741)) (node (lf 7969822190145161576596) (lf 103916399648939) (lf 1810593) (lf 3408249)) (node (lf 352291) (lf 7047028807) (lf 893035) (lf 133051376877596)) (node (lf 3288703019) (lf 114363102445710) (lf 3350935) (lf 119860592590926))) (node (node (lf 113261375783055) (lf 16443154611) (lf 119311441666201) (lf 3293521)) (node (lf 12483526811) (lf 499757) (lf 860261) (lf 3441023)) (node (lf 10846928735012546469922) (lf 50033081278475) (lf 64329148424243) (lf 12482723875)) (node (lf 15906218125) (lf 63227757764691) (lf 3440927) (lf 133055537627226))) (node (node (lf 3422740499) (lf 100617327796375) (lf 121510733439131) (lf 3293533)) (node (lf 8117414157133615939732) (lf 680003) (lf 127558852821190) (lf 15369109520)) (node (lf 3825606697) (lf 7315497035) (lf 7852679253) (lf 15369355310)) (node (lf 96768768655502) (lf 133055538446547) (lf 3309867) (lf 96768768655502))))) (node (node (node (node (lf 548875) (lf 3288719401) (lf 7852466261) (lf 3457327)) (node (lf 10182981059645284720658) (lf 101167352037526) (lf 120960977551514) (lf 3260771)) (node (lf 18144022454287) (lf 1745097) (lf 127008761233574) (lf 10200793112)) (node (lf 15637749927) (lf 14027432139) (lf 134706483601589) (lf 12214362166))) (node (node (lf 13490069641) (lf 32439284441139) (lf 52232775721031) (lf 3350935)) (node (lf 14429659287) (lf 101717107974297) (lf 995415378645057692) (lf 3408241)) (node (lf 2214846481) (lf 13893181639) (lf 1630362445917274154) (lf 95667980976156)) (node (lf 90067113590792198824411146) (lf 43435743043599) (lf 208914994659388) (lf 128655343566906))) (node (node (lf 25840603766799) (lf 133053390684339) (lf 118761685827734) (lf 3293511)) (node (lf 32437673631771) (lf 102816283967642) (lf 1859683) (lf 3187075)) (node (lf 1482921) (lf 15638012103) (lf 130307833233580) (lf 548894)) (node (lf 7315267629) (lf 5436465169) (lf 3547567) (lf 133054732320846))) (node (node (lf 82209907429036952849055752) (lf 16443220149) (lf 52233044189259) (lf 3408215)) (node (lf 85835946946058649289785356) (lf 103915929829532) (lf 1941733) (lf 85771570872336)) (node (lf 127005338443943) (lf 120410416455883) (lf 1666395090623021106) (lf 1876003)) (node (lf 26941189316623) (lf 63228026183699) (lf 3178789) (lf 16241279077)))) (node (node (node (lf 1368201) (lf 3288719377) (lf 14832804051) (lf 3277107)) (node (lf 116560313385109) (lf 3825655861) (lf 6241869901) (lf 3408231)) (node (lf 52229017165839) (lf 1876181) (lf 7047274537) (lf 102264782405656)) (node (lf 12416524425) (lf 14832771277) (lf 7852466233) (lf 12214640694))) (node (node (lf 1812062219) (lf 63225878470707) (lf 52232641470487) (lf 3473729)) (node (lf 1253401) (lf 1531963) (lf 6376054863) (lf 3539313)) (node (lf 2214797329) (lf 127008023109831) (lf 129207851638955) (lf 113260167282716)) (node (lf 129204361732267) (lf 12322848423588720623630) (lf 3187075) (lf 14630469699))) (node (node (lf 43432789794827) (lf 7852171315) (lf 5973401673) (lf 3293515)) (node (lf 32437673615379) (lf 499771) (lf 106994141370980030466244642) (lf 3416479)) (node (lf 1876149) (lf 15638143177) (lf 7315529777) (lf 827422)) (node (lf 11611234445) (lf 14027448521) (lf 3490065) (lf 126458199326806))) (node (node (lf 6493974569610265067656) (lf 31339772796951) (lf 52232909905995) (lf 3178841)) (node (lf 103914386186381) (lf 3825606689) (lf 57731273252903) (lf 100065222246416)) (node (lf 12282355879) (lf 119860593524939) (lf 134156727894194) (lf 100067235512366)) (node (lf 1360113478899384334) (lf 120410953392339) (lf 3309861) (lf 133056611369066)))) (node (node (node (lf 1630351) (lf 401425) (lf 16443449557) (lf 3424567)) (node (lf 47830836387863) (lf 3825655849) (lf 12839352759550854397980) (lf 3539303)) (node (lf 10551960966121102950414) (lf 56630151028807) (lf 128108541542600) (lf 119856968712216)) (node (lf 1400875) (lf 14832738445) (lf 206715971371064) (lf 133053121708086))) (node (node (lf 5033385995) (lf 92487031301390908245950482) (lf 12617996333166656798742) (lf 3178821)) (node (lf 119309428007061) (lf 1414163272303001626) (lf 1810649) (lf 3539315)) (node (lf 10805813393) (lf 1646665) (lf 1062978719843958954) (lf 15369207836)) (node (lf 128654538801323) (lf 114363102478534) (lf 3285391) (lf 15704342595))) (node (node (lf 13892722831) (lf 12416622771) (lf 119311441764505) (lf 3490127)) (node (lf 50031738740763) (lf 4094074909) (lf 133056612303075) (lf 3359103)) (node (lf 56628003282983) (lf 50033081294923) (lf 202317387923504) (lf 16241279006)) (node (lf 15906250925) (lf 941365585509941392) (lf 3375389) (lf 15369715802))) (node (node (lf 7674638256168252850312) (lf 1396146674501730326) (lf 12765570287955624935450) (lf 3473755)) (node (lf 121508719730837) (lf 175925618933792) (lf 1612345848116068390) (lf 117657408552976)) (node (lf 1384489) (lf 1679437) (lf 133605831098546) (lf 117659421818926)) (node (lf 792729753094504590) (lf 119861130461395) (lf 3326247) (lf 792729753094504590)))) (node (node (node (lf 891803995751956616) (lf 97318457409680) (lf 1761367) (lf 3391803)) (node (lf 47832446984211) (lf 3825541145) (lf 121510733455517) (lf 3457387)) (node (lf 18144022470673) (lf 12027736546106405347394) (lf 59930565173323) (lf 128653061865496)) (node (lf 32438747488267) (lf 44535523139655) (lf 7852499005) (lf 119859250413626))) (node (node (lf 112161729937549) (lf 133603213615283) (lf 118211661586583) (lf 3293509)) (node (lf 7969822186296669536392) (lf 102816351084699) (lf 1777873) (lf 3424633)) (node (lf 417827) (lf 5973352521) (lf 893005) (lf 286750)) (node (lf 4094009387) (lf 113813011087502) (lf 3416479) (lf 13825253454))) (node (node (lf 1187857) (lf 12685090997) (lf 14564368537) (lf 3162451)) (node (lf 14631010459) (lf 499741) (lf 893029) (lf 3473791)) (node (lf 10847144907794660253730) (lf 58829979607051) (lf 63228563054643) (lf 548899)) (node (lf 8707709976289488486540) (lf 63228026200147) (lf 3473695) (lf 15435874405))) (node (node (lf 5570224147) (lf 828762948696850582) (lf 121510733373595) (lf 3342685)) (node (lf 8117414157133615939724) (lf 811075) (lf 127558852821158) (lf 126453501706256)) (node (lf 3825541129) (lf 5167996941) (lf 7852679221) (lf 126455514972206)) (node (lf 96218677297294) (lf 1744981) (lf 3326251) (lf 96218677297294))))) (node (node (node (node (lf 1161964990027153418) (lf 3288719401) (lf 7852499029) (lf 3506479)) (node (lf 99516339658901) (lf 100617260679318) (lf 120410617757850) (lf 3309923)) (node (lf 52229017165851) (lf 1876169) (lf 1908841) (lf 10200834072)) (node (lf 12416589993) (lf 14832738507) (lf 134705476960436) (lf 113261912113206))) (node (node (lf 11342651529) (lf 63225610018867) (lf 52232775720983) (lf 3375425)) (node (lf 118209782161559) (lf 101717107875993) (lf 6376087639) (lf 3441009)) (node (lf 18143888220177) (lf 127008023060679) (lf 1630361895557480490) (lf 100066027552796)) (node (lf 90068884478223274941366282) (lf 52232104534031) (lf 208914457788476) (lf 133053390143546))) (node (node (lf 43432789811215) (lf 1482805) (lf 118211594469526) (lf 3342663)) (node (lf 50029859676187) (lf 1548349) (lf 63229100089443) (lf 3219847)) (node (lf 1876137) (lf 13490512009) (lf 130307430383788) (lf 13825064990)) (node (lf 7315365933) (lf 12396576851988690042896) (lf 3383707) (lf 119861129461846))) (node (node (lf 114908697059469) (lf 16443154581) (lf 51133398278219) (lf 3424599)) (node (lf 85837127663781805736280076) (lf 4094107697) (lf 2007269) (lf 9663922192)) (node (lf 12282306727) (lf 129206509478091) (lf 134706483585203) (lf 15435874339)) (node (lf 25841409253391) (lf 102157552558725185994768402) (lf 3195173) (lf 16242221170)))) (node (node (node (lf 1630345) (lf 401453) (lf 16443416787) (lf 3309875)) (node (lf 116560313417877) (lf 3825655849) (lf 6241869853) (lf 3424615)) (node (lf 17044242358287) (lf 125358554317000) (lf 7047274537) (lf 10201096216)) (node (lf 15637881001) (lf 15906513101) (lf 7047159865) (lf 15369420854))) (node (node (lf 2885804043) (lf 63225610002451) (lf 47834326425623) (lf 3506497)) (node (lf 48930482233367) (lf 33539064487963) (lf 6376054815) (lf 3359091)) (node (lf 10625473221738958618640) (lf 14430101703) (lf 129758144512202) (lf 117658213859356)) (node (lf 129205167038635) (lf 12322848423588720590862) (lf 3195139) (lf 827459))) (node (node (lf 43433863667727) (lf 4094107701) (lf 5973401625) (lf 3342667)) (node (lf 50029859659795) (lf 4094124085) (lf 133606435250403) (lf 3441021)) (node (lf 125356406571176) (lf 15638012041) (lf 7047094321) (lf 1875998)) (node (lf 15906218155) (lf 14027448465) (lf 3178773) (lf 128657222615126))) (node (node (lf 7674566190327676371080) (lf 31339772698647) (lf 50033349713947) (lf 3342681)) (node (lf 121506572230797) (lf 175925887434800) (lf 56631493189671) (lf 102264245534736)) (node (lf 127005875364007) (lf 128656686547147) (lf 134156727763122) (lf 102266258800686)) (node (lf 1360112928808026126) (lf 133605092925651) (lf 3326245) (lf 1360112928808026126)))) (node (node (node (lf 1368215) (lf 97318524526737) (lf 16443482325) (lf 3473719)) (node (lf 47832447000599) (lf 3825655833) (lf 14832853205) (lf 3359083)) (node (lf 10551960965571011592206) (lf 56630687899719) (lf 128108541542568) (lf 10201374744)) (node (lf 32438747504683) (lf 15906480269) (lf 206715166064696) (lf 12482797626))) (node (node (lf 5033517067) (lf 92487031319405306755432466) (lf 12617996332616565440534) (lf 3195205)) (node (lf 6789122479188201341064) (lf 1414163272302936090) (lf 14832836769) (lf 3252619)) (node (lf 10805780625) (lf 5436416071) (lf 129207784521898) (lf 126454307012636)) (node (lf 128655344107691) (lf 936862535504150670) (lf 3293443) (lf 16241279043))) (node (node (lf 113811198713999) (lf 12685058227) (lf 14564384969) (lf 3539279)) (node (lf 85232590957988797898440714) (lf 499765) (lf 1876069) (lf 3383707)) (node (lf 56628540153895) (lf 58829979623499) (lf 202317119488048) (lf 11677319203)) (node (lf 12684992653) (lf 1728595) (lf 3359007) (lf 126458467762266))) (node (node (lf 7674638256168252833928) (lf 1396146124410372118) (lf 12765570287405265141786) (lf 3490139)) (node (lf 6936696433977169445004) (lf 581699) (lf 1612345298024710182) (lf 119856431841296)) (node (lf 3288670247) (lf 5436448843) (lf 2007157) (lf 119858445107246)) (node (lf 96768768688294) (lf 133055269994707) (lf 3162411) (lf 96768768688294)))) (node (node (node (lf 1122313) (lf 97318457376912) (lf 52232775721043) (lf 3440955)) (node (lf 47832447049751) (lf 466985) (lf 121510733389981) (lf 3539307)) (node (lf 2214846493) (lf 12027736550504451858498) (lf 58830516477995) (lf 133051108442136)) (node (lf 58827831894059) (lf 52232238784587) (lf 7315628093) (lf 12483076154))) (node (node (lf 112161730035853) (lf 133603213631667) (lf 118761685926086) (lf 3342661)) (node (lf 7969822190145161576584) (lf 103366643826858) (lf 1777825) (lf 3449251)) (node (lf 811043) (lf 7047094345) (lf 892973) (lf 11677319198)) (node (lf 3020251149) (lf 1712209) (lf 3449251) (lf 15369617486))) (node (node (lf 44532435656719) (lf 12416622741) (lf 14564270233) (lf 3277139)) (node (lf 14631256219) (lf 103916399665309) (lf 958565) (lf 3506559)) (node (lf 10847144912192706764834) (lf 99739700883462732043010058) (lf 1666395641519816786) (lf 13825064995)) (node (lf 1433647) (lf 63228026216531) (lf 3490079) (lf 15436914790))) (node (node (lf 3422773267) (lf 101167352135846) (lf 120410684874907) (lf 3318163)) (node (lf 8117414155484147122316) (lf 630857) (lf 1044962122311188646) (lf 128652524994576)) (node (lf 7046897705) (lf 6241787981) (lf 7852679253) (lf 128654538260526)) (node (lf 1450033) (lf 5973385299) (lf 3359023) (lf 1450033))))) (node (node (node (node (lf 1171593) (lf 3288719377) (lf 6241820693) (lf 3522863)) (node (lf 117108525703317) (lf 1515577) (lf 1810525) (lf 3342691)) (node (lf 18144022421519) (lf 1745101) (lf 860263) (lf 95667712540696)) (node (lf 11879653513) (lf 15906480331) (lf 7852597337) (lf 117659958689846))) (node (node (lf 13490135177) (lf 63225878454323) (lf 48934106488855) (lf 3408193)) (node (lf 14429905047) (lf 101717040857256) (lf 6376087631) (lf 3457393)) (node (lf 2214830105) (lf 14430052551) (lf 130307900334283) (lf 102265050841116)) (node (lf 90068884532266470469812234) (lf 12322848423588720623686) (lf 3129438) (lf 13825065027))) (node (node (lf 43433863553039) (lf 3825639475) (lf 1777753) (lf 3162443)) (node (lf 50029725442067) (lf 4094124077) (lf 106993846205060452603936802) (lf 3375485)) (node (lf 1482925) (lf 14564335817) (lf 7315726417) (lf 14362001438)) (node (lf 11879686315) (lf 14027448525) (lf 3244303) (lf 14362124374))) (node (node (lf 114908697043081) (lf 1499191) (lf 51133398278171) (lf 3490135)) (node (lf 103914654638235) (lf 4094107681) (lf 1892455) (lf 9663963152)) (node (lf 127005875314855) (lf 129207314784459) (lf 133605898215603) (lf 15704342563)) (node (lf 1360113478899417126) (lf 102158438002440724053245970) (lf 3227941) (lf 128658296356966)))) (node (node (node (lf 1237135) (lf 3288670225) (lf 14295916693) (lf 3359031)) (node (lf 1237015) (lf 3825655833) (lf 6241820701) (lf 3457383)) (node (lf 10551960966121102983190) (lf 1630279) (lf 860233) (lf 113259898847256)) (node (lf 15637749897) (lf 14027432077) (lf 206715971502168) (lf 126456051843126))) (node (node (lf 5033287691) (lf 63225878437907) (lf 12617996333166656897094) (lf 3522881)) (node (lf 101715094462613) (lf 33539064422427) (lf 6375989279) (lf 3391859)) (node (lf 88521223381137) (lf 15503843527) (lf 129758144512170) (lf 119857237147676)) (node (lf 129205167055019) (lf 12322848423038629232654) (lf 3227907) (lf 1876035))) (node (node (lf 9961593105863934074890) (lf 7852204085) (lf 12691760790363645214744) (lf 3359055)) (node (lf 32437673615371) (lf 4094124077) (lf 128658297356515) (lf 3473789)) (node (lf 1368103) (lf 8560262142083443769480) (lf 202317388120144) (lf 15435874334)) (node (lf 12685025453) (lf 14027432081) (lf 3211543) (lf 133055269191766))) (node (node (lf 7674638247921714299016) (lf 1396146674501828646) (lf 12765570287955625001034) (lf 3359067)) (node (lf 121508719730843) (lf 175925887434784) (lf 1612345848116297798) (lf 9664225296)) (node (lf 15503581351) (lf 128657491853515) (lf 1099011914909499570) (lf 11677491246)) (node (lf 97318524510375) (lf 133605361361107) (lf 3162407) (lf 97318524510375)))) (node (node (node (lf 1630359) (lf 97318524493969) (lf 14832803989) (lf 3522871)) (node (lf 30238650327059) (lf 3825639449) (lf 14832853197) (lf 3391851)) (node (lf 1318945) (lf 56630687948871) (lf 128108407095464) (lf 15369175064)) (node (lf 58827026571307) (lf 8707854109071898132620) (lf 7852630109) (lf 113262180548666))) (node (node (lf 95118293082253) (lf 102816619602099) (lf 119311441748167) (lf 3227973)) (node (lf 7969714099905612644488) (lf 1414162721943142426) (lf 1810641) (lf 3375481)) (node (lf 319523) (lf 5973286983) (lf 1941613) (lf 128653330300956)) (node (lf 1417261) (lf 114363102478478) (lf 3326211) (lf 117661569302606))) (node (node (lf 13892968591) (lf 12148170901) (lf 14564384921) (lf 3244369)) (node (lf 120409073885339) (lf 4094009373) (lf 827491) (lf 3408255)) (node (lf 56628540203047) (lf 58829979639883) (lf 1990771) (lf 12214255651)) (node (lf 15906349229) (lf 50033618231379) (lf 3408159) (lf 128657491050586))) (node (node (lf 1812127763) (lf 101717107957927) (lf 121510733439179) (lf 3244381)) (node (lf 8117288054694580748428) (lf 614467) (lf 127008828350631) (lf 9664503824)) (node (lf 3825541159) (lf 6241755211) (lf 958579) (lf 11677769774)) (node (lf 96768768688270) (lf 133055538430163) (lf 3244331) (lf 96768768688270)))) (node (node (node (lf 10268844169) (lf 97318323159184) (lf 48934106587207) (lf 3473723)) (node (lf 10256777044238889312274) (lf 466969) (lf 14832803997) (lf 3285391)) (node (lf 18144022437905) (lf 118211393167559) (lf 1630362445917470794) (lf 10469228572)) (node (lf 58827026554891) (lf 52232238784583) (lf 208914994790492) (lf 15369453626))) (node (node (lf 1171471) (lf 102266796671155) (lf 118761685926038) (lf 3162439)) (node (lf 7969822190145161560200) (lf 103366643826842) (lf 1712289) (lf 3473785)) (node (lf 10773348927599370633250) (lf 14027399367) (lf 130307900154029) (lf 12214255646)) (node (lf 7315234859) (lf 5436465229) (lf 3482023) (lf 126457662455886))) (node (node (lf 44533509398543) (lf 16443187381) (lf 1794139) (lf 3342675)) (node (lf 1286173) (lf 103916399599773) (lf 1876195) (lf 3539327)) (node (lf 100617059377319) (lf 99740291179273090748661770) (lf 1666395641519816754) (lf 14362001443)) (node (lf 26941189349415) (lf 50033618214931) (lf 3522847) (lf 15704342629))) (node (node (lf 5570256915) (lf 101167352135830) (lf 120960977617098) (lf 3514795)) (node (lf 8117414157133615890572) (lf 11953940565911115726914) (lf 1044962122311188646) (lf 133050571571216)) (node (lf 11879653543) (lf 7315529805) (lf 958549) (lf 133052584837166)) (node (lf 3288719405) (lf 6241820755) (lf 3408175) (lf 3288719405))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ba23f6c3f10879 0x13ba3f7c2130412 0x10fa3f8c2f505f6 0x13c22b2c27f0aca) (w 0xc323f9c137027a 0xcfc1db4347868e 0x1fbc2aa47f58776 0x1fe602181e88fef)) (q (w 0x18943fdc6d50d11 0x175636a85d48ffb 0x1af430047ff8c4a 0x1892401c68d1003) (w 0x34c08748058daa 0xf261e483b6900f 0x170c317480980aa 0xbcc2e0862c8c5f))) (q (q (w 0x30415f462d8bba 0x203635e86ba9017 0x1af4352480f8c52 0x84c17946bb8d76) (w 0x204e26684f89023 0x17f240ac4590619 0x206635b88178daa 0x1e8240dc5070b1d)) (q (w 0x169a40ec7d501a6 0x20862e0881f8dba 0x209608988238bba 0x209e2e286d30b4d) (w 0x1b5435b48298d6e 0x20b614f85929057 0x1ada417c6d50da5 0x206c27788318ff6)))) (q (q (q (w 0x1b5430c48338a0e 0x18ec33e85ea8c33 0x164a41ac2ff027e 0x203c17948379052) (w 0x16fc34748398b26 0x206a41ec4f51077 0x20bc35b483f9052 0x210635b8590905f)) (q (w 0x183a2fec8050bf9 0xda423f482b9056 0x211641485909087 0x11fa423c1830a2d) (w 0x3c1dc484987e2 0xd1e1c183469097 0x1b54350484d8772 0x169c2aa86d3109f))) (q (q (w 0x170c2ef48518a0e 0x214e0c9852e8bbf 0x7ea2e5c67f0b95 0x55c0f34855835e) (w 0x216611e827e90af 0xaf242dc8170d41 0x824179485d847a 0x169c2e186de90bf)) (q (w 0x218e187842e90c3 0x219639e81af0e81 0x169a433c08f04fd 0x1a342de88698db2) (w 0x21b6051844290d7 0xeea437c0d30221 0x63413e484d909a 0x21ce0b3850110e3))))) (q (q (q (q (w 0x7a23fbc5070fed 0x16342aa4875833a 0x21e60b7850090ef 0x182243dc3cd0771) (w 0x8cc2f186098d86 0xa44137487d827e 0x220616582ec90ff 0x1682441c25f0b09)) (q (w 0x1542442c581059a 0x1a22443c2050a22 0x1542444c54f109e 0x14e428385950d76) (w 0x202e162880a9117 0xd1a446c6190c49 0x1ad431b43478812 0x124c17f8677111f))) (q (q (w 0x22460b684fa8cef 0x2d2449c5c50d8d 0x1aa43284895854a 0x194e33f8652912f) (w 0x16f430946058c0a 0x1b2436586268b7b 0x1d2244dc2f11133 0x1b54337489d894a)) (q (w 0x2286365861a913f 0x18f2451c89f0d8d 0xf2c18648a58b72 0x22a619583b2914f) (w 0x185a453c497114d 0x114c40a486190c2 0x129c25587c4902b 0x22b62df86029157)))) (q (q (q (w 0x1eda457c3c70619 0x1d1a458c745095a 0x22c4459c4af0956 0x183e36a860e9163) (w 0x189245ac80f0b25 0x88415948b78c1e 0x135c26d851e9173 0x199635e86649177)) (q (w 0x176245ec6d50cc1 0x1aa436d45d98b7a 0x7ac301c5a70c06 0x181e2e18606917f) (w 0xa12460c2910f0d 0x1b2c36448c382da 0x17062e085dc918b 0x182a2eec8050cc1))) (q (q (w 0x16ce2f482350b66 0xbfa463c7c90299 0x16e42f648c98c66 0x13942b545b9827e) (w 0x14c2465c4df0bdb 0x133429748cd835e 0x234636a864e919f 0x198c469c6cb0ce1)) (q (w 0x184e40086128cc7 0x98420b80f30119 0x1cf4256877281e7 0x1d3425687c89003) (w 0x1dc4257873c91ab 0x227644e874691af 0x227425684a90f89 0x23660b681fa913b)))))) (q (q (q (q (q (w 0x1b4a46dc3dd0fa9 0x20162d382f1100a 0xb6c39148dd85b6 0x238628384f291bf) (w 0x1d42471c62d0225 0x239e3a988e5898a 0x3da474c2570119 0x13942b448eb893a)) (q (w 0x30c39a48ed89be 0x1b72477c7a10e9e 0x16fc35346dd8cfe 0x23ce36a869491e3) (w 0xcbc1dc48f58d6e 0x216e42d855091ef 0xdba358c6bd0d61 0x23e61dc83bb0706))) (q (q (w 0x154447dc84f0d29 0x23fe47a859091fb 0x1894480c6d50d59 0x5040a382a69207) (w 0x12141c2836c920b 0xcb400d49078902 0x242e44c82ee9213 0x24363c481570fa9)) (q (w 0x147c487c8f30d8d 0x244e48086a09223 0x245635786cb0c21 0x1ab248bc2210579) (w 0x1adc2ca48939126 0x94c12d82be9233 0x247646286b89237 0xaca48fc5910b3e)))) (q (q (q (w 0x7b2490c2ef111a 0x1b0c2d446138c26 0x4fc00285e31247 0x249e0cb819f124b) (w 0x1aba494c2c5057d 0x240435b492b8d96 0x157c48a8270925b 0x164c2128270925f)) (q (w 0x17142dd86b70c22 0x164a212c6ad0d5e 0x10ac20e82711056 0x1a2a212c4250ac2) (w 0x2d2215c6af0d96 0x88413d45bb81d2 0x16a400246af829e 0x1a5429045a98b56))) (q (q (w 0x231435145ab8b8a 0x24c600b83b88d2b 0x1652499c5770ac1 0x6d2415c2731056) (w 0x1b2c2ff4935838e 0xa443b545ff8c36 0x24e629c851e926f 0x168a2e1c5c30c41)) (q (w 0x55c27a493b8aee 0x134626f84d0927b 0xeea49fc5bf0c29 0x15dc212494186d2) (w 0xbca4a2c22b1287 0x141c48c49478522 0x252628385949233 0x1554327c84f0c9d))))) (q (q (q (q (w 0x16fe2df862a909f 0x7e24a5c19303f5 0x16fc353494d8032 0x154c4a7c2f30b7f) (w 0x254e115856292a3 0x9c242dc85b03d1 0x1a6a4aac2ef116e 0x255e30f869b8d52)) (q (w 0x25660e481cf03ed 0x1a3a4adc17f03ed 0x8ac159493f927e 0x148c4ab82b492bb) (w 0x1b2c34b495f833a 0x1482308c6110d2f 0xac24abc2b512ae 0x53c27e49618b86))) (q (q (w 0x18cc361865a89fb 0x191a32dc2ff07ca 0xbfc1ae86330d86 0x229e24a88a68c8f) (w 0x16924b1c5050b29 0x1fbc2a849658a72 0x25a625f83b892cf 0x10fc18f84510619)) (q (w 0xc7c221496b888a 0x14e42a9496d88aa 0x25c635e868c92df 0x120a4b9c32b0775) (w 0x125c1864975892e 0x25e624b847e92ef 0x25ee00a80190889 0xed24bec4110619)))) (q (q (q (w 0x110a4bfc0110032 0xe1424049818032 0x26160a3821e9307 0x110a4c3c4510885) (w 0x11541864347868e 0xcb4222498988a2 0x164c49685609317 0x1ab42ae498d8aee)) (q (w 0x263e26286ad8b8a 0x25da4c8c40b0619 0x11342c94993892a 0x86a4cbc577132b) (w 0x10f210dc21d0282 0x24fc139421d8762 0x24442d2493f89e6 0x266634d85229223))) (q (q (w 0x7a2457c3cb115d 0x1b1c2d2499b915a 0x248c31945c58b8a 0x15aa491c2ff000a) (w 0x8f4142499d8986 0x1ee425287b6933f 0x8f416148ab9156 0x16042bf88349343)) (q (w 0x269630c86a09347 0x269e3b884ab0ee5 0x26a63b984a50ee9 0x10fa267c4df099d) (w 0x205443649ab87e2 0x26b620a856890db 0xeca4d7c3ef0902 0x1dc445789b186d2))))))) (q (q (q (q (q (q (w 0x1de4266877b062e 0x16cc09f49b3861e 0x260e4c184848b67 0x26d62568093021d) (w 0x13424dbc23d0ae5 0x15dc41b49b989ee 0x26f646986d69377 0x248a4dfc5a708de)) (q (w 0x14024e0c35306b2 0x15a24e1c349067e 0xdb423f49c5899a 0x272616d82ee938f) (w 0x19ba45ac8b505dd 0x19be23785c58b8a 0xf1417f888f0cad 0x272e19d83fd111f))) (q (q (w 0x27361ef83d71245 0x1aa44e7c6db0b4d 0x117422d830c93a3 0xd5c062847293a7) (w 0x2086410867493ab 0xdaa4ebc0c3021d 0x1c024ecc30d07d6 0x1c24edc6e10236)) (q (w 0x11124eec075000e 0x256c0fd49df8656 0x278600883b892b7 0xbc24f1c6d70b4d) (w 0xf343f785530b3a 0x11c41a883b7077a 0x1894350867108ea 0x1b4c36b86d50d96)))) (q (q (q (w 0xf74088803f0b4e 0xbca2cec8230182 0x130431283cd0fde 0x26ec36984470daa) (w 0x188c32649e58b4e 0x279e002835f0b6e 0x27a6383829f0b29 0xa7c414c8290b29)) (q (w 0xf261b183c893d7 0x142c4f6c2110aa1 0x18ec33e85eb027e 0x100c12882d905fe) (w 0x1a84363859f0b4a 0x27be11e856a8a17 0x168416a824f05dd 0x14444f649f185aa))) (q (q (w 0x27ce110856c93db 0x884430c86104e1 0x27de4e8865093eb 0x15d44f949f9875e) (w 0x27f6411810e93f7 0x9c24ffc2c50581 0x11441245d98bb2 0x280e36589e29403)) (q (w 0x281e2d08a058d92 0x1b762d386dd0ccd 0x208c4034a098866 0x2836502859e9417) (w 0x283e0b282a50505 0x1b2636486cb0dad 0xbfa044c0890175 0x2e4383463d8c7a))))) (q (q (q (q (w 0x284e00c84fa9423 0x50428b8a1589f2 0x133450cc545142f 0x21ac2774a1b860e) (w 0x1c1a50fc507143b 0x20c42ca4a21814a 0x20c63bd850709de 0x13ba44cc8990b49)) (q (w 0x274435348899112 0x199a4e8c54f0d4f 0x2745044a238cfe 0x169c36485a49413) (w 0x289624687228d93 0x130c50fca1f0ef5 0x2872514c569144f 0x141c0e685350986))) (q (q (w 0x129c18387790a8a 0x121c2854a2b8ee2 0xefc37481350982 0x1a842a783bd0786) (w 0x141c27786890daa 0x111c3bb87550ede 0x28ae18b8a2a8d13 0x169c15b85c30dbd)) (q (w 0x28b641f877a856f 0x28be40d86bb0a9d 0x2182518c6310c2d 0x1cf2519c095052a) (w 0x5c21f4a35818a 0x28e64c48a37887a 0xeca51dc3070ef2 0x1fda51ec3b70026)))) (q (q (q (w 0x28f41de83cd0d4e 0x28fc5158770947f 0x28ae3bd8a3b0ee6 0x28aa51fc1350981) (w 0x28ae3ba8a3b1352 0x281a422c9371089 0x211411e876d0596 0x28dc4d48a3b8a0e)) (q (w 0x15a42b985750826 0x1dec29b8a2b0a4e 0x28ac24a847e9457 0x28dc4d38a3a9483) (w 0x15a42b985750826 0x28ac520852706d2 0x6c2515c77b0a6e 0xaf43b64a3b8576))) (q (q (w 0x290e51882749483 0x286e51587791435 0x1cf2515c4470879 0x24c39e4a458952) (w 0x292612c8584948f 0x10fc3b94a4b8ef2 0x16542778447062e 0x1b5435e86b70d1a)) (q (w 0x218436986d9011e 0x141c3b589370b4e 0xacc069873c949b 0x1b7c3188621149f) (w 0x8f43b682cb0b4e 0x292c2b484c3149a 0x1dc4253877b0442 0xc341c3838d147a)))))) (q (q (q (q (q (w 0x2112525ca1b0ef2 0x9fa422c5070aea 0x2114526c27d002a 0x129c525856d1106) (w 0xe341c38a3d0ee2 0x1de450d830d0ef6 0x292e23f8774908b 0xc341c88387108a)) (q (w 0x15ca422c7791436 0x1334524c5691492 0x1de450d884514a3 0xb141658a40908b) (w 0x290604e810e9437 0x10ba529ca3d0ee1 0xa544144a558dba 0x27ac3834a578ed6))) (q (q (w 0x1c1a4f5c44708ae 0x1fbc14f8a59826a 0x1adc2a8859514b7 0x4cc5124a5d8d42) (w 0x154419d87ef0a16 0x1b543508a5d0a9e 0x27ac26085a70da6 0x1dd451e8771094e)) (q (w 0x1ddc3aa876f07e2 0x27ae1b9877b0a0e 0xbfc34086c30c65 0xf042bf84cb144b) (w 0x1a442a7881b09de 0x1b5433f86a10d6e 0x141c21786610cce 0x132c4444661862e)))) (q (q (q (w 0x1ba433e83c30d0a 0xbfc38381350c76 0x112c224844d0982 0x269c18b8661088e) (w 0x27ac3b98a3d0ee2 0xdcc1c38391071a 0x155c3bb87550ede 0x21141ea85370a32)) (q (w 0x295a330c77b0a0e 0x1c1c06e844d047a 0x1234391813101fa 0xd4429389bf0ad6) (w 0x10342078507147a 0x1dec1f689a90ee6 0xfbc3ba84c107aa 0x102c2a281d903ae))) (q (q (w 0x1984422830d0812 0x22f452e46678ef2 0xd443374889885e 0x1c8c46f8535091a) (w 0x1c1c34481310986 0xc5c444844b089a 0x15140e686670ee2 0x26a43b985070982)) (q (w 0x102c1f7877507da 0x19843bc830d0812 0x14dc42283d50ef6 0x1a263f782f08ccf) (w 0x14dc28383bd13a1 0xfbc1f689a90cce 0x21143bc8661061a 0x141c27746618ef6))))) (q (q (q (q (w 0x222609a86e88ccf 0x14d24f5c1850505 0x5c1424a5786a2 0x29860b384fa94bf) (w 0x14fc29a8a3b0905 0xfbc18683870722 0x18dc17f4a3b899a 0x298e2828a148c6f)) (q (w 0x140a532c32f0a05 0x186a423c4f9108e 0x280e15a861b9406 0xcc422f83f31089) (w 0x19843bc84cd108e 0x299c1838a1894cf 0x28663308779099a 0x16140a185171425))) (q (q (w 0x1dd41f78a3b0ad6 0x21143bc88471432 0x1b2330c661099a 0xd9451e4845803e) (w 0xc3450cc8af1427 0x299e1b389789477 0x18ec17f4a698eea 0x29ae14f87068c77)) (q (w 0x1dd2536c4a90b4d 0x1b6c39e8a6d12f2 0xc3c277868f0d52 0xf1c29683b30986) (w 0x1a3e3bd850706ca 0xa54536882f0b29 0x20be26185688db7 0x2924261829f1061)))) (q (q (q (w 0x22942f948318ef2 0x15fc150815905fe 0x1a3440d859509e2 0x1b6436a86bd0d6e) (w 0x1cf436d8a6d0da6 0x141c3bb87550ede 0xc4c3bc8a490986 0x1c1c534877b1062)) (q (w 0x1dc451b844708ae 0xc341b986610d1e 0xc5c50e42a18ef2 0x141c2528a3b0ee2) (w 0x1de452484c30ef6 0xc3453482a10ee6 0x49c17742a18ef2 0x24dc17745f3853e))) (q (q (w 0x1aa42ed81108d1f 0x19fc33a45db8ca2 0x19d604e82708ca3 0x113414f88df1169) (w 0x186e30d82b28cff 0x269c36dc451146d 0x9c421385949063 0x293a452c76b126e)) (q (w 0x229411e876d0596 0x18c435b86170c42 0x169c36986df0daa 0x8843bd8a1f0a0e) (w 0x130c2b687730c2f 0xdac29646218ad2 0x14ec245859e8c63 0x1b1c31982ff114b)))))))) (q (q (q (q (q (q (q (w 0x1b4c34086d50d86 0x28b42d384cb0896 0x1ddc3aa876f0c2e 0x9f230bc5190aae) (w 0x13c41438937029e 0x1af435b868d0b22 0x169c36986d90daa 0x141c30b85730986)) (q (w 0xa842ba877b07f6 0xa82310c7730c42 0x2882310c6210db6 0x28a2319c937053e) (w 0x12544218771062e 0x1dd415089798ef6 0x130250ec7730c42 0x22261de83c31112))) (q (q (w 0x19fa4fbc9f7074d 0x1ba438381170266 0xef41e188890982 0x1dc43bd831713ee) (w 0x105423f884306a2 0x1dd41508a1d0aea 0x25e233fc7730c42 0xa843b9867f0826)) (q (w 0xa8436d86210eea 0x26a424a88428c43 0x25e652287748cff 0x188441886db0cfd) (w 0xc5c50f42a18542 0x19fe06084708c43 0x20c62d389bd08e1 0xe9a4dec3cd0fed)))) (q (q (q (w 0x285c0d849f7862e 0xcbc1b584810576 0x15a41838415108e 0x7240d84a178ae6) (w 0x1de450b4a1d8572 0x133429687791492 0xa8633082a1119e 0x11c250bc32b0879)) (q (w 0x53c2784a21946a 0x28d602281109453 0x259a527c28f05e5 0x1c8c2cb80f90266) (w 0x11d424680c10c2e 0x1b2c350867108de 0x169c36986d70daa 0x14b41a88a1d0a0e))) (q (q (w 0xf5433085670a5e 0x103c1fd87750ef6 0xa843bc830d0816 0x1886310877a8c2f) (w 0x1a3a338c3bd1379 0x45c0078a1b050a 0x28f426083b90a56 0x1a34278814f0ce2)) (q (w 0x1af418786250d42 0x1b642838a1f0daa 0x18843b885a70da6 0x10244d4877b0ee6) (w 0x130c3bc830d0816 0xc3420686170ad6 0x26a43b982a10ef2 0x19c627288828c2f))))) (q (q (q (q (w 0x14522c2c4e50b09 0x1384289451589c2 0x145e27085168a27 0x15022a2c4e30a89) (w 0x138c2a1454189c6 0x69609c81a48a87 0xd8218ec2f50639 0xbdc1af436185ee)) (q (w 0xd7617b835c86bf 0x8d20d3c139034d 0x4ec11942358276 0x8c609d82308467) (w 0xfa20acc13702b1 0xbe41f243e985f2 0xf9e17c83e687cb 0x5720d1c1390345))) (q (q (w 0x4dc0ad415d826e 0xc6e17a831a82b7 0x132218cc2f50631 0x4f426344c9827a) (w 0x132e09e84ca898f 0x283a346c4a9100d 0x4ec43e468f8142 0x1b2e17c89ca8d7b)) (q (w 0x249a369c2f713cd 0xbdc4e046d58272 0x1b6617c89cc8daf 0x122dac5b50009) (w 0x16b400245b78b6e 0x16be2d780048b5b 0x4fa002c5b10009 0x179409f45b18bc6)))) (q (q (q (w 0x17962f3813e8bc7 0x4fa2f3c5e9027d 0x18d417f413f8bd6 0xbfe31c82fe8bd3) (w 0x17222d3c6df0b4d 0x1b0c34045c98d52 0x18d6361863e8bd7 0x17d22f7c6c30bdd)) (q (w 0x1b142d645f58d86 0x178e36285e28b5b 0x16ba2f4c6c50bd1 0x1ad42f245af8d6a) (w 0x18de35a86368bcb 0x1231cc69f0d05 0x1a7c2f340058d3e 0xbfe34f82fe8bcf))) (q (q (w 0x190a2f0c67d0bc1 0x19f4325463f8cfa 0x192e33e86588c87 0x16d232cc67d0cf1) (w 0x19f431d45b58cfa 0x17ee31185fa8c77 0x13222dbc6230b6d 0xbec26344c985f6)) (q (w 0x132e17d84ca898f 0x131a264c4d70991 0x135c26544c789ae 0x134e26f84d28997) (w 0x2822311c4ad1481 0xfbc30b4679895a 0x1de4150830d07da 0x112c224863a8c2f)))))) (q (q (q (q (q (w 0x1a14340c42f0cfb 0x287c43484cb0cca 0x14642ab876f0eee 0xa8430b837307aa) (w 0x1dcc51d8771062e 0xc1c3bd87791352 0xf3c3fb46838c2e 0x95c045469f877a)) (q (w 0x304391813101fa 0x11d450e84c1091a 0xd441c4838508de 0xf542b3852d0a5e) (w 0x1b5a354ca45060e 0x11bc2388723018e 0x1d543bb84870942 0x16642cd850a818f))) (q (q (w 0x31c260811705de 0x18cc2ca85910806 0x287c18783130886 0x1ddc354856b0986) (w 0xdcc1ea87550ede 0x278c46988270a0e 0x21a440685a70c5e 0x29144e788f10d3e)) (q (w 0x115c4f440c78ef6 0xc3c1d946b5888e 0x130c1b28a1f0d87 0x1aa4063856b0ee2) (w 0x141c434880d0d6a 0x234c4e788f10d3e 0x31e522877b13c6 0x16443198565126d)))) (q (q (q (w 0x1ad406385750ce2 0x1dec2838869101a 0xa845228661060e 0x31e3ba86830c2e) (w 0x11d421a810d075d 0x273c4698665112e 0x14b22b2c9e310d2 0x26cc4d38367144e)) (q (w 0xd9c3b98a3b0a5a 0x19843bc80c707e2 0x31e30b83070542 0xdac30bc32f108d) (w 0x8fa341c30d07de 0xcc41f946a982e2 0xc1c1b388470d6b 0x14b415087790d06))) (q (q (w 0x31e0638661099a 0x153a341c35713ed 0x1df428386c58a72 0xb942c846df818e) (w 0x1adc2a885a1100f 0x278c41388f1118a 0x14e4522887d939e 0x133c2b485750a0e)) (q (w 0x31c3be87750ef6 0x273c47886de9107 0x1fba36fc3bd0ef6 0x29742a8844d14b2) (w 0x273c41384c111e2 0x26a429c85070dbe 0x102c1f684090ee6 0x31c3be877b1106))))) (q (q (q (q (w 0x21f236fc779061a 0x14e451b85071002 0xfbc2b485750826 0x133c3bc830d0dbe) (w 0x1b7e063877d0ef6 0x2722441c2c905dd 0xcec41a4927853e 0x26f614f82f292cf)) (q (w 0xb0c15f81c90365 0x272e41386249383 0x234c2d1880b08e1 0x273641389e30d8e) (w 0x148a4f3c6a70aa5 0x16fc2a949e9855e 0x282621c827e93ef 0xa0a507c5b50c19))) (q (q (w 0xa1c49b8633029e 0xcec19a859509e6 0x8442dc83f30c7a 0x15fc2a78551041a) (w 0x1a8435b883b0b02 0x1ddc41389cf10fa 0x291428387550ede 0x1de43ba8a490a72)) (q (w 0x31c3be877b099e 0x13ce36f8373060e 0x287616480c30565 0x290636e8a470861) (w 0xf1c34f89a70d4d 0x29a6108813e948f 0x16042a8867d041a 0x209c43e86a114ba)))) (q (q (q (w 0x29763aa876f0eee 0x10ba536c3631479 0x297451184c1088e 0x1dc44d38317103e) (w 0x141c3b98a4714da 0x292429c83d507e2 0xc1c1b984f3092e 0x1dec26787790dbe)) (q (w 0x9c2279c0c70efa 0x102c4d646df9462 0x15ac2068572935b 0x291e1b783b2881b) (w 0x1df449c869b139d 0xfb44e3877494df 0x269e3b889a7094e 0x26a61f783ed1351))) (q (q (w 0x237c26183571221 0x125424f89ad0eea 0x21f2538c539090e 0x15a450a85750a0a) (w 0x1df429c8a6f0986 0x29c44e3877506ae 0x13cc3bc830d0ee2 0x29ba539c0c70efa)) (q (w 0x159439e4a758986 0xd5c53a8847061e 0xfbc1f687750ee6 0x13cc3b8877907aa) (w 0xc3453980c70efa 0x237c3644a738ef2 0x29e6243849f14ef 0xf3453dc7ef0aa5))))))) (q (q (q (q (q (q (w 0x2642db4a7d877a 0x143c31e873d0226 0xd6c1db8a5d007e 0x1dbc3bb835106aa) (w 0x207c2e083fb0eaa 0x14e441386a114fa 0xb642dc4a7f822e 0x21f42d085111503)) (q (w 0x15a44f886870aea 0x1d543bb84c30992 0x209c36386250aae 0xd4453f8a4a93e3) (w 0x130408b89f114de 0x1dcc41386a114fa 0x14e453c84e7142e 0x1b642174a4b8efa))) (q (q (w 0xc3c287803506aa 0xecc2ca85210eea 0x1adc332869b08fe 0x209c43489cf06a2) (w 0x15a414f84c314de 0x116c20987730e0e 0x292c22384510976 0x14e43aa877714f2)) (q (w 0x16241774a4b8efa 0x64c52e8a1b0b42 0x159c53a852106aa 0x1b1c31285390986) (w 0x1df44e7869b104e 0x237c1784a5d822e 0x4d40988a798fde 0xc3c217844d0e0e)))) (q (q (q (w 0x130408b8a5d108e 0x1894350866514fa 0x1dd43b9882710d2 0xfbc20583ed0812) (w 0x13cc5398a4b07aa 0x1df429c8779061a 0x29c44d34a4b818e 0x285a4d3c77d0ee2)) (q (w 0x26a44d3880108a2 0xc3427980c71496 0xc3c42349a78ef2 0x29bc32984c3074e) (w 0x248a4d4c779103e 0x16fc1784a4b8622 0x143c41a4a5d8596 0x12344ea4a718a22))) (q (q (w 0x20be1ea882e94e7 0x147c18784c3108d 0x1a8446888f3074e 0xef41e787ef0aa6) (w 0x23cc261851e94ff 0x16941ea86c71492 0x121c25088df0cde 0x2752541c3070ef2)) (q (w 0x1c8c46f848d0b8a 0xa7c1e189508b8b 0x4cc38386e90fde 0x1cf24a8c1170262) (w 0x2a0c26089510b8a 0x1de41ab853914fe 0x31c3be89a709e6 0x121c2508a768b8b))))) (q (q (q (q (w 0x237c24686c892a3 0x272c17949d58e46 0x1c1c3f7829f14ef 0x275453fc1310266) (w 0x254426089d5822e 0x17143b883c70a72 0x1716063877d134e 0xbc24a8c4c314c5)) (q (w 0x1a542d049f793ee 0xd441ab8a528d2b 0x211c1ea886294a7 0x24e4541c4c31492) (w 0x207c34b8a2314a6 0x294e3bc877313c6 0xd441ab88a90ee1 0x27c421b8846950b))) (q (q (w 0x139c3bc8a6f0986 0x2a14090877d0a72 0x115c383873d0efa 0xc1c27984bb14a6) (w 0x1df42e28447134e 0x203c2ca45c5818e 0x16dc32f49f185e6 0x2a161ea856c94a7)) (q (w 0xc3c282814f0a01 0xb5c14e8924950f 0xbcc020809905a6 0x1894088810f05e2) (w 0x1fbc40f88270b82 0xf0c2ed83aa9513 0x8844ce45db808a 0x1b2629c86c8933b)))) (q (q (q (w 0x14e44f34a8b8efa 0xef41e787ef13cf 0x2a364d380c70efa 0x147c290803506b9) (w 0x193431e84c90782 0x8342a785b90d0e 0xa7414c848f0b12 0x27242d285a105e2)) (q (w 0x1dbc3bb872311be 0x1682547c5390eaa 0x286c108820d1346 0x14841cd81930aa6) (w 0x130c2b383110a3e 0xc3c1d988470ee2 0x1de423f83d5085e 0x14e43aa876f0eee))) (q (q (w 0xd445418a6e9347 0x1a5c3b987791346 0x209c35089e3118a 0x268e3be881f1446) (w 0x1c1c08b8131151d 0x268c223844d0982 0x1a5c46286250d42 0x155c3b989e3104e)) (q (w 0xdcc18384f309ce 0x269c2e28775092e 0x13ce063877d151a 0x1c8c16580d70ed9) (w 0x1cf24d1c9c905de 0x268e14f89a30242 0x11fc524835114e9 0x31c3bc84f307e2)))))) (q (q (q (q (q (w 0x17143ba8497060e 0x101441a40c7934e 0x1716198844489e7 0xfc423f836311ad) (w 0x31c4bc84971002 0xf8c36b40c7934e 0x129c238847307c7 0x2a0e18783a6934f)) (q (w 0x237c546ca050b45 0x15dc24f8487151f 0x1de418680c70efe 0xc3424a8775148a) (w 0x18bc1774a458ef2 0x228e45184709523 0x24c23886630861 0x2882549c3dd089a))) (q (q (w 0x14dc3184a2187ba 0x14e41ab866e952b 0x2a5e4e582ee8cdf 0xb4406488a30b45) (w 0x1b1c44f8a209147 0x2a6614a85909443 0x193e2a7864f074d 0x273449582210ac1)) (q (w 0x177417949cd93c6 0x113414f80930862 0x4c43f787070e7a 0x193a2eec1170266) (w 0x14dc2a281cd14ae 0x134428383170c62 0x1a02327c7710ef6 0x131c4238685061e)))) (q (q (q (w 0x24ac511855d0986 0x1a0627389e3103e 0x1cf438380c51525 0x28842d14a57826a) (w 0x28862bb848d05b6 0x209c34086c71149 0x1dbc3bb87790c9e 0x15dc1ee851908be)) (q (w 0x193e1de80c70efe 0x22f41dd830f0869 0xbcc4718625007e 0x22963b58937013a) (w 0xb14383808701f1 0x2a4e17982f1053e 0x130c54dc5370a59 0x11bc2ae859f06a2))) (q (q (w 0x189c44f8901118a 0x16745494a9d8c4a 0xf34374873d0246 0x288439189cb0982) (w 0x130432783cd0fde 0x1dfc5228779061a 0x2a74344459d818e 0x1c8c46f848d14ae)) (q (w 0x15dc2ce81170bba 0x1676063877f07ba 0x123416d889b0b45 0x2a0c21e464f8aee) (w 0x1682344c3d508ca 0x14dc2a281cd1436 0x157411084c30c62 0x164244dc45f0ac2))))) (q (q (q (q (w 0xb5416c853b14e2 0x10fc2d1859f0c66 0x194c44d83d50d12 0x207c35b86c71256) (w 0x1ddc3b8882713c6 0xc341fd87550ede 0x31c3bf85770ef2 0x1a2652284c1077a)) (q (w 0x14d450dc1cd0a89 0x134452bc52d1443 0x2a0e21e8a170762 0xa1c319829f1421) (w 0xbcc091873c9423 0x2a0c2078a111396 0x1a241e686e90fde 0x29143bc830d0982))) (q (q (w 0x1676063859d0ee6 0x4d431789270e0d 0x193c2d187ef0da2 0x45c2bb848d05b6) (w 0x193c53f87228c9f 0x31c3bf859d022e 0x193e423877a8b3b 0x1dea344c08f0885)) (q (w 0xd5c4d44927942a 0x29f43bd87711353 0x209c43e86a10a0e 0x15dc52284c1077a) (w 0x1df429c80c70efe 0x1df429c89d50b3a 0x884433459d8b3a 0x275614f89ba90cf)))) (q (q (q (w 0x116c38384471481 0xc34228877307ba 0x1674063877f0ef2 0x284618886d68b3b) (w 0x25462ae89510b1d 0x24e2520c3690905 0x15dc262881b11ea 0x29f64e589a291eb)) (q (w 0x1c8a53fc3eb146d 0x1ddc098873d1512 0x1ba408b87550ede 0x24dc050827e9507) (w 0x107c11089bb050e 0x211c261855d0abe 0x1c1c18783170ef6 0x12041a88a7d074e))) (q (q (w 0x1ac42bb877908fe 0x2a2640f865310d2 0x7c3b580a1016d 0x2a4e06b876d0456) (w 0x14dc29c852d0ef9 0x11f454988df0b42 0xc3c18b864e9527 0x2a4c383464f8ef2)) (q (w 0x10bc1a8844d0906 0x1574261864f074e 0x2a241ea840f0ac2 0x1b1c33286b10ca6) (w 0xf4c4138869103e 0x15dc3bc830d0ee2 0x13143bd43d3877a 0x1df42698a6f108e))))))))) (q (q (q (q (q (q (q (q (w 0x210c1a883b18762 0x193e3bf877908fe 0x209c4f286a110ed 0x2a7605080b89527) (w 0x1dfc39e81231525 0x1fbc37483bd018e 0x2a4e52284c1079a 0x1de41a883690761)) (q (w 0xa1c4f243b18efe 0x48c4528707153a 0xec4549873d13aa 0x1fbc32783d5081e) (w 0xc341e983cd0dd2 0x1304063877f0ef2 0xec62ce8775148a 0x2a2453e88890e0d))) (q (q (w 0xf4e063877f0902 0x1c8c4e48a5b11b9 0x18941e983d50bba 0x2a0a1e9c117104e) (w 0x30453e8707026a 0x11f451e464f8902 0x1df429c8a06914b 0x2294241836913cb)) (q (w 0x193c1ea85dd11be 0xec425f83d30ee2 0xc342bb8a7f0ee6 0x31c3bf8a450ef2) (w 0x28d21d8c59d0eea 0x29f424043d39046 0xec4204845b0e0e 0x1de4186859d0eea)))) (q (q (q (w 0x29fc40043b1948a 0x1144400445b92f2 0x1de418683b108b6 0x116e24688a28763) (w 0x167629e853b1069 0x193e14f812b14ed 0x208e14f82cb1169 0x120a451c3dd0ee5)) (q (w 0x11fa503c3510182 0x295a522c3d506a2 0xf5421f4a5786d2 0x2a0e165880494b7) (w 0x16fe17985bf0aa9 0x2a26062848d08e1 0x4c43f789bd0e0d 0xafa4dec133022e))) (q (q (w 0x2a7e0608a938442 0x1112550c08b01fd 0x20344a84aa38026 0x254651688690d62) (w 0x11ba4dfc357137d 0x18bc32a4aa587aa 0x2aa60c988ce954f 0x1642555c8c50b3d)) (q (w 0x2ab6288855502f2 0x10f2557c5390b3d 0x130c2af4ab187ee 0x2ad616c813e9567) (w 0x14b218ec31d074d 0x2942214ab7899a 0xdf41bb83a69573 0x2af614e813e9577))))) (q (q (q (q (w 0x2aca55fc30f09f1 0x7042d04ab38442 0x91c09f853d0aa6 0x18ec34284c70abe) (w 0x26ec556858f0a1e 0x21a440686b10aee 0x273c47889e3118a 0x157404083e49583)) (q (w 0xbc1b04ac38abe 0x17121b0c3ad074e 0xb2c2d04ac5814e 0xe041bb851e958f) (w 0x2b2e1f88a369593 0xa82566c3250879 0xa863bc8a510606 0x1512567c577155d))) (q (q (w 0x14d433081cd0602 0x13ea330c4cd156e 0x1612568c5030686 0xe143184ad384c6) (w 0x110a56ac4cd156e 0x9541204ad78662 0x2b6e16182c115b3 0x9c256ec3270619)) (q (w 0x18941794adf8442 0xc1c1fa8a6695c3 0x14040b8893695c7 0x28b441b858f0a0a) (w 0x2b96434880d0aee 0x16e429d82cf0b41 0x89c34286870cfa 0x107c2ae8561098e)))) (q (q (q (w 0x22241d38aad062e 0x1ddc223844d0e0e 0x2b9e2bb87550ede 0x2b9c516832915c9) (w 0x2034462865311e2 0x278c40f89cf0d62 0x1dcc23f835110d2 0x2b961d885190aee)) (q (w 0x126439182d11519 0x2b92573c577090e 0xec41818ae707ea 0x1302572c77f15c6) (w 0x1a04223877b0d3e 0x17744e788f112a2 0x1ddc3bc83b106e6 0xf7428c85770ede))) (q (q (w 0x226a2eec7730eea 0x21a44f186b1118a 0x15dc1cc85dd0602 0x1c8c3b9877507ba) (w 0xf742bb845b0bbb 0x168a22dc7730eea 0x23142b08471055a 0x21a44f186b111a6)) (q (w 0xf7422d84870d03 0x15dc3b98ae50eea 0x14e4563445b8efe 0x278c462877f0aee) (w 0x116e3b6845b0efa 0x10bc2668505157d 0x11241ff8a2d0b1e 0x16842d1853b0cee)))))) (q (q (q (q (q (w 0x31c199876f0eee 0x15b406088b892a3 0x13e43bd48b98902 0x26cc55fc3170a0a) (w 0xefc55d854f061e 0x1dbc3bb85970cee 0x117c06383330606 0x84414e8880958f)) (q (w 0x2b9e2a4859095cb 0x18f42dc829905da 0x254429e853b091e 0x1dbc3bb85a10b46) (w 0x254606383330eaa 0x83444085890aa1 0x2b1c248863d0b72 0x16042bf859d0b4a))) (q (q (w 0x23c41658ae512a2 0x199440688c50ca6 0x278c40f89cf0c5e 0x1dbc3bb85a710d2) (w 0x31c19987730eaa 0xc3c55f495188be 0x2b2455d854f0986 0x3841784abf877e)) (q (w 0x16e40cc820d056a 0x101455f86770c7a 0xb2c5728a8b0b42 0x194c4788539110a) (w 0x18bc2e18697118a 0x169c4f1881f139e 0x1dbc3bb89510efa 0x31c19987730eaa)))) (q (q (q (w 0x3863b6845b08be 0x2a924a8c3d51491 0x19841508aa586a2 0x11bc1a9867c8543) (w 0x1a1452483d5085e 0x188418b84c30996 0x1de428c82a10ef6 0x155c3b9876f0eee)) (q (w 0x1dd422d80c70606 0x234c434866501c2 0x27a42394abf93c6 0x1df454583570a72) (w 0x3843ba876d157e 0x27a64f1869711a6 0x132c310836b0cc1 0x155c3b983990a32))) (q (q (w 0x122431d86850602 0x27a4245876f0eee 0x31c19980e10eea 0x66409f4abf88b6) (w 0xd5c29c88850a46 0x1d545728abf0efa 0x1a5c2d3862f0eda 0x122431d89e3118a)) (q (w 0x27a4245876f0eee 0x31c19980e10eea 0x130c4a840e188b6 0x254618b842e88b7) (w 0x21f42828507124d 0x15dc3be84d30a72 0x12342ee49278efe 0x1dd41ee89cd090e))))) (q (q (q (q (w 0x1dcc1d8892715c6 0x17763bf857701c2 0x1174493ca6b1375 0x107c1d349e9888e) (w 0xf6423f8ac106a2 0x14ec261855d07aa 0x1dec2a984f90a72 0xd2419f87f70fde)) (q (w 0x1dbc3bb83bd07a2 0x21a435887730eaa 0x273c478881f0ca6 0x1fbc46e441f8aee) (w 0x45c09881350e46 0x275622689d494d7 0x29ac4f4841f0981 0x107e3b989d50e0e))) (q (q (w 0x121c24c88df0b45 0x15dc4f188c5083e 0x29ea20fc5dd0efe 0x2224260853907a2) (w 0x273444d84870efa 0x29ac20f877507ba 0xc044f489d50e0e 0xe643bf85770bba)) (q (w 0x21a435880e10ee6 0x273c47889e3118a 0x1c8c46f85f2883f 0x1c8c0948a788bbb) (w 0x177452c45f38dd2 0x17ac26445f38be6 0xb641ab85b114de 0x167415085a50efa)))) (q (q (q (w 0x14442c0857f0ef6 0xa7c2ca88370a0e 0x1ddc223845d0e0e 0x21a440687550ede) (w 0x155c4f188c511a6 0x1df2444c0c70666 0x29d427c489b8a72 0x141c1a8877b1026)) (q (w 0xa7c4d185950906 0x11741a0834b0e0e 0x226a4d1c0c7088e 0x1fbc3bd85531026) (w 0xf441a4833f0fee 0x4fa44dc0c7077a 0x160431d82ed041a 0x122c244859b0a22))) (q (q (w 0xa7c4448595106e 0x11744d187070eea 0x1dbc3bb84c1088e 0x20342d3862f0eaa) (w 0x166e063833310d2 0xa74444c21105d9 0x168c2c0857f0b3a 0x116c49c49a38b4a)) (q (w 0x278c34b8357137e 0x27560d6854488b7 0xdac26185350c62 0x116c3be82a10c42) (w 0x268c46f84990eea 0x1dbc3bb8779090e 0x18bc3b983990eaa 0x278c46288d30b4e))))))) (q (q (q (q (q (q (w 0xccc181830101c2 0x17ca070c41f018e 0x3842cd85f3937a 0x169c317841f1136) (w 0x2732070c9cf11e2 0x294220fc57707ba 0x166e3bc866108ee 0x18861a583490981)) (q (w 0x198629a89d50a59 0x27361df853b0a9d 0x115c296838d0981 0x29f42ae87070986) (w 0xd9c533848307aa 0x275643486b10aee 0xf5427c84c30ab9 0xcfc3fb843d0ef6))) (q (q (w 0x188426083bd07a2 0x17cc4ea83b11312 0x273c31786b111e2 0x3843bc85a710d2) (w 0x249a310c77f0aee 0xc723fbc44708ae 0x35c31f848306a2 0x143c1de876d027e)) (q (w 0xb6416a85070a22 0x21f426082cb11be 0x1fdc29c85f30b42 0x207c31788c50ca6) (w 0x18843be85a713c6 0x38420d87550eee 0x2a3a310c77f0aee 0x15dc31084870932)))) (q (q (q (w 0x11944d346218efe 0x143c2ae83db08da 0xc3c2aa84c3074e 0xe0c55887ef0a5a) (w 0x1ddc18383cf071a 0xef43ba877f0eaa 0xc0c19f8ab08c7f 0x1dec4d4877c924f)) (q (w 0x249c1d8869f0c7e 0x23c42f984c1077a 0x18bc35888d30ca6 0x278c40f89cf0fee) (w 0x15dc07085a710d2 0x18fe31087750efe 0x1a7e18183251561 0xec434f84d10c61))) (q (q (w 0x1df446f85370942 0x231456785a30b3e 0x18fc24389e30fee 0xe643bf85770c42) (w 0x1a9c44d462181c2 0x13044e585f28c7f 0x31c22a863f0d4f 0x289a31fc0e10c42)) (q (w 0x1fb4524830f064a 0x1154181877907e2 0xc9c221489b818e 0x16442cc850a924f) (w 0x273449386330b2a 0x268c150877b0a0e 0x234c46288f10efa 0x209c22d862f101a))))) (q (q (q (q (w 0x169c43489e3139e 0x1d543b787770ef2 0x1dd418184870666 0x18fc06384551136) (w 0x120a070c0e10c42 0x131c2ae42a186a2 0x142e1b6848288b7 0x9f2310c3f5138d)) (q (w 0x24dc1794633847a 0x127424d830c8c7f 0x14d41c88a1a8937 0x17dc0d2489b8a5a) (w 0x94c12149378bca 0x6c24d3c2850506 0x26a629685350a7e 0x11fa4eac0a715ad))) (q (q (w 0xb2c17749e987ea 0x289e16582f09437 0x68a52cc2410579 0x1572535c5b10bea) (w 0x238a537c8690d62 0xd4454d4a75808a 0x29ee0d282b494f3 0x29f618183070761)) (q (w 0xf8a52eca5d0aa9 0xf744a843e387b6 0x133450a46dd8dba 0x8f40d682bc92a3) (w 0x2a6e048810e951f 0xc3255fca250991 0x8f415f4ac18716 0x2ba641d84ee958f)))) (q (q (q (w 0x15a2512ca250995 0x8f45264aeb87e6 0x132c2f585b095db 0x2bc61a886c295df) (w 0x22f444f842f08de 0x226c18389e895e7 0x10244f44af594ae 0xcac27c4af79086)) (q (w 0x2bee1b189e895f3 0x110a57ec1cd0361 0x2bd2425c32d1096 0xc7c5584af586d2) (w 0xc841d94ab18606 0x210c452848295ff 0x17a432048a586d2 0x83410885b88bd3))) (q (q (w 0x14340aa84f08c83 0x9a613485908a1b 0x2bca580c09d0225 0x91c35e4af387ba) (w 0x29561878a549607 0x1a32582c3650765 0xe144c84b07813a 0x107c340876c9613)) (q (w 0x182c118441f8aee 0x2c2e11085628d03 0x2c3622180150a05 0x2552587c32f0775) (w 0xcbc28049558456 0x10241fb4b1182e2 0x13e41a588469627 0x2c5e19183b8962b)))))) (q (q (q (q (q (w 0x11d258cc3dd0861 0xee41a8832b1146 0xf7452a48a3876e 0x119c217877294ab) (w 0xee4451830f0656 0x10ba233c6511446 0x2b3c3be48a387ba 0xec457983650d8e)) (q (w 0xedc19583410ee6 0x1de453e88af10f6 0x15dc5168053088e 0x29f445784c1088e) (w 0x3843b881330ef2 0xd04029887a95e7 0x1304579877f018e 0x4cc3bc8a7d115e))) (q (q (w 0x2bce3ba80e10ee2 0x15dc5168467103d 0x21ec1a080c70efe 0x3843b88a7d115e) (w 0x2bcc02984470ef2 0x29f445784c10eea 0x3843b881330ef2 0xf241a083b088cf)) (q (w 0x1304233805310f6 0x4cc3bc8a7d115e 0x268a1e4c0e10ee2 0x209c31284678d8e) (w 0x16643658a2c95e7 0x15444d1846f0a76 0x1a8436386510aaa 0x209c40f81fd0c4a)))) (q (q (q (w 0xd443bd80730a0e 0x21ec1db8321068a 0x22bc3aa876f0eee 0x1de4070877114fa) (w 0x1dd4029833300b6 0x121c25084990762 0x3843b881330792 0x1b2e41389188793)) (q (w 0x211c1d9836509a5 0x24662ab8a550602 0x1c1c095829f1071 0x1fdc3b9891913a6) (w 0x29f44578447145a 0x15dc3bc80e10ee2 0x1dcc1ee841e9073 0x121c25083b11562))) (q (q (w 0x22bc2ab88390982 0x1de4070877114fa 0x107e3ba87ef0dd2 0x193e22e864f0e0d) (w 0x267c31f4839818e 0x1cf44f0800f0246 0x1b1c4d182cb0eda 0x1ddc1dc88270c4a)) (q (w 0x121c19987550ede 0x1ba43f788390982 0xf2420f877f018e 0x1dc43bc8a7d115e) (w 0x1dfc063832301c2 0xf240708771083e 0x18fe4e589bc883f 0x218c3b9441f883e))))) (q (q (q (q (w 0x1fdc27c844707fe 0x1dec260837d0cee 0x143c4de8553159e 0x1b1c51185050a0e) (w 0x207c43e86250d42 0x155c2bb84d3104e 0x29f4457876f0eee 0x37c3bc80e10ee2)) (q (w 0x13023aac77d0a72 0x1dfc063864f0c7e 0x117c24c88a50eaa 0xf2437487ef083e) (w 0x3843b88a7d115e 0x123454643c98ef2 0xf2446f87230eea 0xc84268441f8aee))) (q (q (w 0x125c1d9889b0762 0x107c4f288a506d2 0x22bc2ab88df0aee 0x1de4070877114fa) (w 0x272c2ee441f8792 0x31c1e4845d0e0e 0x287a2eec41f0efe 0x166c52b84c31366)) (q (w 0x22bc25186a68b37 0x1de4070877114fa 0x107c3bf80c70602 0x1fb231fc5dd0792) (w 0x166c452464f863e 0xc043bc8a7d115e 0x177431f864f0ee6 0x1dc420f877f018e)))) (q (q (q (w 0x17cc260441f81c2 0x2a2c2d384870c5e 0x29f445785dd083e 0x237c3bc80e10ee2) (w 0x88413e40e18792 0x107e11785a88793 0x145a2cdc1930a41 0x16722eec34b0312)) (q (w 0xea2f9c5810afe 0x1334423463f8712 0x7e40b784ce8d4f 0xcb422146e9835e) (w 0x1db60c981e88eab 0x1c923b8c4570885 0x6bc16147f785b6 0x110c204884c9073))) (q (q (w 0x1672431c98b065a 0x16da452c50f0a22 0xbba46fc0cb019e 0x168a48cc29905aa) (w 0x26ce16a82ef049e 0x26f60ff82030b61 0x272e06680d10b69 0x2796250849f0619)) (q (w 0x287e0ff8203027d 0xb0a404c3651011 0x1fda516c2c104aa 0x10242b447f78942) (w 0x1440fc4a558826 0x2a2e0d782c094fb 0xfca546c4cd14a9 0x640fd4b1b8812)))))))) (q (q (q (q (q (q (q (w 0x25de2088976963b 0x24d60fc893503f5 0x198e23a8663085d 0x14d4297838706d5) (w 0x1ff63fe84f0963f 0x1b2590c78d0299 0x1540fc4b23801a 0x27c628389f0964b)) (q (w 0x13345104b278412 0xd2c1864a21956e 0x2a362668a8d142a 0x7d2417c82f1271) (w 0x75401d4b2982c6 0x1c7a595c0f701f2 0x14c1da4b2d85a2 0x14c1dc4b2f865a))) (q (q (w 0x53c2814b31865a 0xc3420884809667 0x2cd60a781ea8823 0x153a59bc22b0abd) (w 0x10ac2ae49139226 0x2ce62f286488857 0x148259dc0150885 0x1a6c2a884f103be)) (q (w 0x7a259ec8f11076 0x1a6c49c4b3f8c0e 0x2d0e12a82e29683 0x2c4c2214b45839e) (w 0x120c2058ac0968f 0x2d2619f8ac1890a 0x8fa5a5c1410369 0x2d362b9856904b2)))) (q (q (q (w 0x16421a3c3470771 0xfc42b94b4f901a 0x15a412c857296a3 0x6ec4924b5387e2) (w 0x2d4c11f857296ab 0xd042084b5787e2 0x2d66222843f1306 0xa0a208c9830821)) (q (w 0xafc3cc4b5b82da 0x79a5aec2c50596 0x10242214b5f833a 0xac25b0c32d1316) (w 0x14b22ffc1e90bfe 0x140257ec53515fa 0xcac2814b638696 0xeec5a483b696cb))) (q (q (w 0x2d9e192830c9693 0x15725b4c1531249 0x17d42d84b6b898a 0xbd42f4831896db) (w 0x2dbe49585608bd3 0x9ba5b8c60703cd 0x2be43ee4b738456 0x293a5bac4df09c2)) (q (w 0xd1c4ef4a4f8412 0x21321a3c32b12e6 0x79a4b9c409086e 0x135c49245fd8bfa) (w 0x77c15849df85f6 0x2de60eb854496ef 0x140a5bdc011134d 0x24ca5bec0110026))))) (q (q (q (q (w 0x5c2814b7f8442 0x20b6226882c9703 0x79c158814f0791 0x16825c1c6070b86) (w 0x102c1fa491d923a 0x88c16682b0970b 0x2e1e1908b62859b 0x27c614f844d13e1)) (q (w 0x14d25c4c4c50abd 0x216a1c3c52f070e 0x134372485b8412 0x10c3784047808e) (w 0x3825c5c0470e8a 0xc5c1d64b8d91ae 0x2e461e18554971f 0x20925c9c60303d9))) (q (q (w 0x2742184b95809a 0x25d61b38974972f 0xb025ccc9c90e3d 0x2de61c3852f16f2) (w 0xb2c4b0c9610b4d 0x68c2da85f89737 0x2e763f2814c8347 0x2e7e0fb801103e9)) (q (w 0x2e863a6814d0352 0x5325d1c40b07ed 0x24742c84ba58e9a 0x5ac0508284923b) (w 0x15ac2068670974f 0x94c13b82a68ce3 0xcbc00d42778302 0x2eae26685029753)))) (q (q (q (w 0xaf25d6c4cd09f5 0x6040fa4baf84b6 0x102c1f94bb1830a 0x9e01380b69767) (w 0x2ed60fd81ab1269 0x2ede0d489590581 0xa125d7c253175d 0x1a1c2644bb984a6)) (q (w 0xe9a5dec5b91777 0xd5c1d54bbf86ae 0x2f0e0b582849783 0xafa2b0c9010ac1) (w 0x1f0a5e2c91b0482 0x15dc3f54bc78aee 0x2f2e2bb86fe9793 0x1e3a5e6c3170f09))) (q (q (w 0xe3c01e4bcf898a 0x1b621c7c06b00e6 0x7e21a9c35906a6 0x6bc58f4bd18302) (w 0x2a162ba8a84963f 0x128a5e9c4e11429 0x1d425eac3010606 0x5bc0fc4bd78a72)) (q (w 0x29f25edcb7d17b3 0x6a45d28bdd82c2 0x2f7c02881f697bf 0x58402881f297bf) (w 0xf441864be1842e 0x540fc4be3879e 0x51c5d04be5801e 0x259a5d0c1d30282)))))) (q (q (q (q (q (w 0x7040bc824d06fa 0x15442d0859f0a9e 0x5040da8bb08383 0x259e2838550836b) (w 0x18d42d84be78412 0x2fae1be883497d3 0x2fb64f186970a41 0x11ca5f7c3570e91)) (q (w 0x35c2404bf186ae 0x10ae21584ee97e7 0x145a4e8c53913a1 0x2fde0c68bf58696) (w 0x204a5fcc19d0a41 0x21fa5fdc34b0682 0x6341414bfd829e 0xc1c35a8a4897ff))) (q (q (w 0xcbc3a68c0186d6 0x3f45964c03899a 0xadc45080c10562 0x2e940e581c913c6) (w 0x160c20c823f17fe 0xc344d683ef0ad2 0x28544588c0306ce 0xcc41948019002e)) (q (w 0xcbc266874d0e82 0xc3207ec2210326 0x13343a68367135e 0x3f415d83291802) (w 0x3f619784cd0e9a 0xca4186836707e5 0x3f42b9840d0662 0x7aa07ec4cd0e9a)))) (q (q (q (w 0x50428b45838c0a 0xca42978545142a 0x3f626680fd070e 0x2922302c3071441) (w 0xcc430284cd07e6 0x1512302c0fd0e9a 0x112c31b4b2d860e 0xd8421786490892)) (q (w 0x153c35088d1117a 0xf5403786e50786 0xe3428b8a490312 0x2cb41868373072a) (w 0x28542828b7d001a 0x1d0c3a687471162 0x1d1418785190e96 0x2adc0e68537065e))) (q (q (w 0x117c26680fd0a6a 0x3f619483310c0a 0x15ac11d816f0361 0x181630485b0839b) (w 0x8d430489bd03cd 0x28c4139826f00f2 0xa442c886c10c0e 0x6c4155874b0e76)) (q (w 0x204c28285570e7a 0x15d41228193029e 0x97c00a827f0e7e 0x140c0a381cd04b2) (w 0x140c0b784cd01fa 0x16120e6c0fd099a 0x1aa412cc56b081a 0x60c0e68ba5035a))))) (q (q (q (q (w 0x3f440984cd0a06 0x18263548502839b 0x51c0b68ba1047d 0x133407e86088c93) (w 0xa2c1498b6c8c13 0x7ac137802d034e 0x1aac3038a3103ce 0x1bc372820b0aa2)) (q (w 0xaac11e873f16fa 0x884324873d0c12 0xd241a685850ad6 0x1d2c39d85170606) (w 0x60c0a785050a32 0x14dc07e88130a06 0x7640e981b7028e 0x73429783870a8a))) (q (q (w 0xda41db406f899a 0xf3402a83b681fb 0x131441e89ce839b 0x19261a485168c13) (w 0x9f2354c8930b41 0x28c05e483d8486 0x1bc3a94893804a 0x6240c181f8917b)) (q (w 0xc041b787f4965b 0x2a6e08c8a9a8feb 0x25da5b6c04d0f09 0x12b45cb497788aa) (w 0x2c662528b18972f 0x1a0a5d0c0a71785 0x12a45444683894e 0x28d62578a349513)))) (q (q (q (w 0x21ba539c4a714e5 0x12b4580486f8952 0x277e09e89de9603 0x1b72524c8ed1491) (w 0x4e40d146dd894e 0x176e25785da8347 0x198a2cec4db0b39 0x13644524663894a)) (q (w 0x17ce26d85f2914b 0x15925b4c13716d1 0x12944514565895e 0x26fe25389be9147) (w 0x13e2d785c7009d 0x269a2e3c00f1545 0xda40e64aa382d6 0x2ffe00b85009787))) (q (q (w 0x7e2600c4c509e1 0x132a601c03f029e 0xe0c1b54c058d0e 0x30262718630980f) (w 0xedc18783510cc5 0x13ec56885168cc7 0x30360d8852e9817 0x1512607c0571261)) (q (w 0x1fa2608c52f070e 0x141c3f34c138a0e 0x305e2bb87ce982b 0x15ba60cc3570a49) (w 0x6bc5cf456f8aea 0x3076052827e9837 0x133a60fc23d0ce1 0x8f4319825902ce))))))) (q (q (q (q (q (q (w 0x308e1ee855c9843 0x1f92612c4a11311 0x30a60a68c278aee 0x532615c4df0299) (w 0xf0c3e14c2d846e 0x6ec5354c2f8dfe 0x30ce28385909863 0x1e42587c057161d)) (q (w 0x30d629b8539119a 0x15a261bc16f09a1 0x35c2414c3987e2 0x30f616d89649877) (w 0xb0c61682df0581 0x310602881fa987f 0x2932621c17104f9 0x5c1414c45985a))) (q (q (w 0x594616827e988f 0x190431e4c49802a 0x31360d481f49897 0x10fc222834112f9) (w 0x313e06b871e92fb 0xa0a628c2c50579 0xed2629c011001e 0x5ac0fd4c558646)) (q (w 0x3166052870298af 0x316e60881d30a5d 0x9f262ec20b0dc9 0x59c6164c5f82da) (w 0x24ea630c27f0506 0x2a142d14c63940a 0x19443638a8588e2 0x1d12632c81f104e)))) (q (q (q (w 0xda451e4c67862e 0x31ae037875098d3 0x112c2c74c6d8ea6 0x153a637c59d114a) (w 0x1fec4788667073e 0x141c2d086c70d9e 0x2544154c718aee 0x9c2415c295089a)) (q (w 0x1aa42af4c738456 0x2ebc5d88c2a8d53 0xb2c11586a898eb 0x63400b8c608d53) (w 0x31de0b384fb0a06 0x31e638984a90e05 0x31ee38784af0e05 0x53263ec7e10299))) (q (q (w 0x55c3c24c7f8f7a 0x200c2784c818f7e 0x320e061872e9007 0x320a642c4c50fa9) (w 0x64c0fa4c8381a6 0x26464c88a36990f 0x322604e80910e21 0x1c7a49fc157127d)) (q (w 0x1d12645c0c901a6 0x1c9a646c4a70952 0x24c3cc4c8f818a 0x1e1a648c70b0e82) (w 0x324e64487090126 0x2f063c88bc10f09 0x53264ac6970a45 0xd442914c978fba))))) (q (q (q (q (w 0x2dc65b885a69933 0x1fb25acc3f116b1 0xeba1a1c3430696 0x9ca64dc317009a) (w 0x253c5f34c9d813a 0x1ff4176494f8412 0x13c42ba899c8ffb 0x16f44b8859110fe)) (q (w 0x73c0fa499d901a 0x25ec42a4c7598ea 0xbc264fc3f10b8e 0x31241414ca18412) (w 0x16e429e85a09947 0x132c2b586870aea 0xc40d24ca58986 0x1512653c2b10566))) (q (q (w 0x14f42a84395872a 0xc5c1ab87e69953 0x2202655c3ad0756 0x14e45fc48999132) (w 0x1b40c3821897f3 0x4843a74cad80e2 0xa4453b4caf8e32 0x32c611e856c94ef)) (q (w 0x1c2659c3c313cd 0x302a65ac1d903a6 0x6c40f38141029e 0x1c43794cb78326) (w 0x32e608b83bd00ba 0x1d1a0b0c16103f1 0xf3465dc6f30086 0x209c1d287b7076e)))) (q (q (q (w 0xd44283885b007e 0x216e3388a4c874b 0x14741d286a117cd 0x146c29687cc874b) (w 0x146e1a884c30a6e 0x1e6442dc23d10b5 0x15dc2c08aee997b 0x2a0616a8a8095df)) (q (w 0x45c260848715e5 0x155417883bd0676 0x273c2d388f10c5e 0x14ec5124af3888e) (w 0x15442bb857f0676 0x203447885910aaa 0x289617686290c56 0x1554200833b0b39))) (q (q (w 0x231447885a30b42 0x29b265fc6270c56 0x48c52b86f3079e 0x33063a3889d1162) (w 0x162c14c8cbf05e2 0x1ea45798a25053a 0x1f34261875f0f8e 0x165440782ec997f)) (q (w 0x154429e8aee901f 0x18ac40688f11036 0x32a2661c5070c52 0x20fc4e78aef11e2) (w 0x330c1788cc10a0e 0x1f1c65f880f053a 0x141c3e684c30ebe 0x6bc62d8b9e9953)))))) (q (q (q (q (w 0x330e1658799197f 0x33163e684c31952 0x1f1c3d48cc115e5 0x2841414af38ebe) (w 0x79c388814f198f 0x64c14388c1053e 0x14dc2cc852f0b22 0x205c40688f117ce)) (q (w 0x141c31286290c56 0x2f9c2cc85909993 0x273c43488f1101a 0x33241798cc10a0e) (w 0x2f41c389d29993 0xa0c651800b035a 0xa7c38881310142 0x1cb466482871182))) (q (q (w 0x32a416582db0f32 0x1dcc3e684c30f92 0x28944074ca9998a 0x28963478c44901f) (w 0x31163e4852f035a 0x18bc4138cc105dd 0x2bbc2c886c10d6e 0x1f34261875f0f8e)) (q (w 0x227457a88b0998b 0xcdc1d387b69997 0x152c260859d079a 0x121c22384010a36) (w 0x318c41f887d112e 0x2bbc09a8ccb139e 0x1c443e684c30f52 0x1a1c2658557053e)))) (q (q (q (w 0x1bcc66282990c82 0x141c10682110426 0x330c65487c70ebe 0x8243b987cd0986) (w 0x27bc60b451b9952 0x4243a34ca98aea 0x1e1c1108271198b 0x1e642ba8ca90ad6)) (q (w 0x3336440859105e6 0xacc082c1050e8d 0x15ac668c221199f 0xb2c51385a10aea) (w 0x334c576879899a7 0x203466682871182 0x28c42e18827118a 0x1a8435186a50c5e))) (w 0x66ac5510d56 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1805979736741134346),(19,7969898751338826875028),(35,79170139185167),(39,193138595101796551330933891082),(55,133606435250206),(68,65289853400927223210492040),(99,133604085973038),(112,11677712430),(121,14832607381),(126,1058466322915647630),(130,963822552831238171),(159,14905419600110310195234),(172,1324087980348211239),(173,1324114368627277863),(174,1324114369164148775),(176,96768768680078),(209,19949416053143706691321866),(210,10994736874783114616842),(211,10994736881380184383498),(218,1053944579802652841),(224,517290344560659511102323449399971143950370),(230,113813010899089),(269,11879694480),(270,7969961829225159319755),(280,11289668611578937106450),(281,11289920813158069854226),(282,11289920815357093109778),(300,133605830852786),(308,13872474018164653842471),(315,12416606375),(336,120960977158219),(347,423370803921633306),(358,1414162722278776874),(383,14794739153262386675778),(396,1468220762757857351),(397,1468229558850879559),(398,6775131975356348764950071230414920),(417,1094502817254269129),(419,8523422700980246069390),(425,247615514129579598823826194466),(430,12175256455500821782538),(431,12175328513094859710474),(432,6775141880085588885621298107613254),(451,129207784546474),(455,53199082463666751791022216),(458,15906209933),(466,529870981759339509611602993199),(472,112163609231406),(484,101167352037427),(489,3468343687822224605201),(497,284756435538809092576119423010),(498,12470404365078758055954),(499,12470512451469814947858),(500,12470512453668838203410),(518,133605831123122),(520,8412701705241055789210),(527,117572279005929654859350026),(530,35063091947850996377903154),(533,35063091988392191936053318),(557,111838699131638170830815314),(563,1020159310126485702345331540002),(589,1026942225773822109),(611,194620672491619),(612,194621209362531),(613,194621209395299),(615,15705358563),(616,16242229475),(617,16242262243),(633,19441987909594579362542394847122489378),(638,1044962122311188519),(645,8634067138824441004186),(646,1612345298024587305),(649,15638249672),(650,15638249640),(651,15638003880),(653,963828601286582358),(672,15906717900),(673,15906717868),(674,15906472108),(688,1860050425496617010),(690,27506272499040244306853919),(695,1094498968359288949),(705,1508732266602610702),(706,16443408564),(717,1630397080600928354),(718,32946327961798488759795746),(723,3539038),(724,1751936541212688394),(725,1860046026913366058),(726,1769950939722170378),(727,1787965338231652362),(728,14315123789751604543522),(729,2312442300355490579888528234397714),(730,1823994135250616330),(731,1842008533760098314),(732,15089887040847405711394),(733,467996951341241270804879163528),(734,3449143),(735,468418345470132256),(736,3514655),(737,3547451),(738,127008023134358),(739,14430126223),(740,3481873),(741,3514641),(746,3383583),(748,1292563883072307222),(749,2914918847612801204241),(750,15638143153),(751,3547423),(752,3318049),(753,14499591230488700059682),(754,14647165183078376472610),(755,14794739135668052885538),(756,30226318708691662164000839),(757,3187043),(758,133606032556210),(759,3186983),(761,4317029045194266574882),(762,3186987),(765,3350827),(766,1445681871819456550),(767,18136064235226508149735438),(769,2482270),(770,11326751249810657181730),(771,3547439),(772,4243233078744483151910),(775,3383607),(776,2974007),(777,1400645325454360590),(779,1040456873416450248),(780,3383611),(781,423371354281492506),(784,599233709292125307270466224332),(785,10551929453568162258970),(790,157783677075488),(791,3547457),(792,8707921672962785788108),(793,1094477526137757862),(794,3187015),(795,14647165200672710262850),(796,3285347),(797,14942313105852063088706),(798,15052993570294320398402),(799,111611974123661),(800,1842027226665984034),(801,3318091),(803,2028463814962558657141726528421898),(804,15638077608),(805,3318097),(807,8966104026902922125513),(808,3514715),(809,3514703),(812,3318109),(813,2028463815567242959403672777801746),(816,1058470170937868475),(817,4219253764885110406635521900691482),(818,3449175),(819,196819494387782),(823,32342234076958386819817532),(824,133605830893746),(826,11437373169657520209951),(827,247616118703174372530829410332),(828,396364600662482975),(830,14942313108601580388418),(831,12765845008632473411666),(832,14757656497436332810258),(833,100949254004974105169363023),(836,118761685827607),(838,10551947470165694996502),(839,12282306713),(842,202867680837692),(843,3416427),(845,3481963),(847,8929264583050610270409),(851,8966176092744169619654),(852,4280162598437968633911),(854,1860050425496748114),(855,828762946816860199),(856,3449203),(858,1040451374918820039),(861,3088753),(862,282280554095039643588122443794),(865,114363102478407),(866,202317321011280),(868,58830181072956),(869,56631157784632),(873,32039412254177977467813898),(874,264949393987766175309473579026),(875,247615514018881117783834509330),(876,247615514129579597174357114890),(877,14430150866),(878,4243215057748501389391),(879,1950089428668399638),(884,8375664079363223412878),(938,118761685901462),(950,1360181098931675150),(952,118210788794518),(1014,1094495120471548102),(1015,11678122033),(1016,196819561537603),(1017,196819561537571),(1018,1053962173465305230),(1019,995408229805039670),(1020,11142049619144025038865),(1021,3383655),(1022,31435871780645295299624998),(1023,2629919),(1024,117659421892654),(1025,1364647868610920486),(1026,51681073430560),(1027,1693417238545539121),(1028,1058459725644292241),(1029,102816283074587),(1030,3449209),(1031,262474724089605306030087405616),(1032,175925618802705),(1033,1094503917638443206),(1034,1026940026482163865),(1035,3383599),(1036,3088687),(1037,206715971493976),(1038,8486484160886587252763),(1039,3506270),(1040,2842718),(1041,522465939246284825),(1042,423355959239426062),(1043,3383390),(1044,57180913598520),(1045,468422193693638681),(1046,206715971362841),(1047,13356541721272637874250),(1048,423388948615282714),(1049,522474188201197638),(1050,2028448957264014187371642338213922),(1051,63777983365176),(1052,1058448728716075162),(1053,3481959),(1054,8929061902373466046630),(1055,63778587394136),(1056,226507180802104),(1057,1058466873409683663),(1058,7674566194725924225164),(1059,1040456873416392902),(1060,1094495670428688586),(1061,118761685909711),(1062,8412692695292820635790),(1063,184175177629744),(1064,56631157719088),(1065,129758144512043),(1066,1058448728514674830),(1067,11142297321521979711530),(1068,1094477526137757846),(1069,133605830910135),(1070,1094478076094898346),(1071,175925618925600),(1072,423369154989801494),(1073,1026938926433222798),(1074,1058439924568932382),(1075,101167351095319),(1076,3440734),(1077,2941022),(1078,1026938926232289433),(1079,10551947470165694996494),(1080,1049439330438029478),(1081,1040440377856114857),(1082,11142315338119512449038),(1083,1657373596508954672),(1084,127558852591791),(1085,113812742217870),(1086,63778923020382),(1087,170427993702438),(1088,175925820325936),(1089,1441184320109936669),(1090,208914457518133),(1091,202317387653161),(1092,175925887434793),(1093,481941790883512368),(1094,2629947),(1095,247613398288011824690650169360),(1096,1044962122311065775),(1097,7969961814928823419033),(1098,55314591967526261657600136),(1099,3481935),(1100,3984911084076289949744),(1101,129207784677578),(1102,14631485535),(1103,3383643),(1104,3416379),(1105,12618090910408166268998),(1106,4021863132213474132002),(1107,1026942225773895887),(1108,1040449725382910154),(1109,119861130412127),(1110,3481903),(1111,125358554357967),(1112,14362984543),(1113,14362075215),(1114,522465939313590304),(1115,2629943),(1116,777500098112323837167787278395),(1117,199018786103370),(1118,129208119345182),(1119,423364756406321166),(1120,117659958689849),(1121,1040432131183337622),(1122,3416445),(1123,963869287847886934),(1124,14315123807345938333762),(1125,16309330098),(1126,1062978718233223343),(1127,1094504467595583658),(1128,3383631),(1129,3416411),(1130,15369683039),(1131,113261375381550),(1132,1040432130981970062),(1133,8486484121853924925523),(1134,51680267993117),(1135,15089733922307694649371),(1136,196819494158374),(1137,28411823012470417455759374),(1138,1053905541636317214),(1139,1089999759597133854),(1140,116560246309013),(1141,66196252509633430609363084),(1142,16309330130),(1143,1035930179346415643),(1144,3481969),(1145,3383659),(1146,517972787932627018),(1147,127007553347726),(1148,1053962173465280654),(1149,3023211),(1150,199568609050672),(1151,199569145921592),(1152,3383667),(1153,3039553),(1154,12416630957),(1155,1053962723422486682),(1156,7933032288087505485960),(1157,209460992081952),(1158,8486484158686758821927),(1159,3121515),(1160,3984978658963636174908),(1161,203966655561808),(1162,3039543),(1163,103366643761203),(1164,21475270688),(1165,102816753819802),(1166,522476937382690872),(1167,522476937382953016),(1168,2213875032012842336282),(1169,247613398103517356855681761290),(1170,247607957051759260403119570954),(1171,118761685852310),(1172,102816283836477),(1173,3416435),(1174,3088755),(1175,35063091961344752762634262),(1176,114363102060686),(1177,203417369329714),(1178,1053944579131490446),(1179,2150183021712667094620374800023562),(1180,199018786078794),(1181,208914927550524),(1182,13208332681418425950255),(1183,31435871654542306642878486),(1184,1058466322848465038),(1185,4243179026750311424050),(1186,4243179026750512758839),(1187,175925551824928),(1188,206715098955832),(1189,96218408665131),(1190,109413219557518),(1191,486445388363325472),(1192,133606435258599),(1193,13651108582383788974135),(1194,34758831188952601950683158),(1195,32644945174212514352021530),(1196,103915594293390),(1197,96218677321870),(1198,11585073225236054728730),(1199,32644945066126123295170586),(1200,423371354281492522),(1201,206723823108152),(1202,208914390679612),(1203,202317388111920),(1204,113812742348942),(1205,8412683686994054316182),(1206,118211393167510),(1207,202317320814640),(1208,3449191),(1209,8412692696942356586638),(1210,129207314784410),(1211,1026942225773961431),(1212,119858445148206),(1213,14430126247),(1214,8412710711340798935190),(1215,114363102478503),(1216,118761685573782),(1217,120410617782426),(1218,99517681959056),(1219,118211795796118),(1220,125358889951436),(1221,118211594543254),(1222,517962341162614834),(1223,15237533085669964701778),(1224,8412710711890890293448),(1225,125359158419656),(1226,1693417237404647449),(1227,1693416687648833561),(1228,1914089222441615402),(1229,1914056233065988110),(1230,127248408100490533333819430),(1231,1094477526070509718),(1232,1094477526070542490),(1233,940931147612221364751787589666),(1234,3023163),(1235,1089973376687325334),(1236,8670987640872774353070),(1237,1094495120471548054),(1238,133605831188693),(1239,1094498968963555482),(1240,1058466322915647686),(1241,1711543786435682336),(1242,10551929440923711389721),(1243,1094498968359362743),(1244,133056142303399),(1245,63228227551288),(1246,14315123789751940145186),(1247,481935743771099215),(1248,1053945129088696474),(1249,127007620407462),(1250,1099011915513651410),(1251,8634067138824709456076),(1252,175925618802717),(1253,14942272563556993196059),(1254,202317119479885),(1255,3473502),(1256,58830852178000),(1257,125358889861273),(1258,127008090284215),(1259,86441664356061815668711446),(1260,68916704768358342830153928),(1261,5756068777307792465944),(1262,936845490254913676),(1263,3652689537967054798858),(1264,114363102445735),(1265,3407966),(1266,125359158263965),(1267,58830180974640),(1268,8929215044004330766538),(1269,824256049930616982),(1270,24696946729),(1271,1099011914909311159),(1272,463918593596456985),(1273,134156727762995),(1274,806196014104371222),(1275,486432744248049696),(1276,423381800648753166),(1277,133604756594739),(1278,423355959239458838),(1279,102815746965565),(1280,3468343687822224572433),(1281,423371354281426970),(1282,3121246),(1283,120960976511003),(1284,8006855317920656318642),(1285,3468397745861227175958),(1286,63778922938460),(1287,1382641371768307722),(1288,2028466291749552967052931537059858),(1289,129206576603341),(1290,15571149026),(1291,1040450275608510671),(1292,1058471270986408141),(1293,175925820325920),(1294,1414162721943052317),(1295,14905419600110645796898),(1296,1094503917571113162),(1297,3514711),(1298,8412557571909225906329),(1299,175925820260384),(1300,1612380482799722594),(1301,118211594469465),(1302,102816485294234),(1303,4280131071041889566800),(1304,3547447),(1305,423386197420032025),(1306,10551893412126692425745),(1307,14497276114),(1308,125358755692748),(1309,1058471270986408136),(1310,13960339658),(1311,990910679237206161),(1312,1058466873409659034),(1313,1950088878576943126),(1314,120960976576587),(1315,8634058125577939419334),(1316,133605831114962),(1317,16617114724944771795730637837180223498),(1318,12349530290),(1319,1441182120482701337),(1320,8966176092744169717970),(1321,1526756559844163594),(1322,133605831155925),(1323,1058470171944542412),(1324,8929070911221921120426),(1325,118761685434451),(1326,468418345671458848),(1327,109413689344166),(1328,1044962122311065769),(1329,15503999081),(1330,127008761307302),(1331,129207314825421),(1332,14905419600110645772322),(1333,2028384577127457100133599765872650),(1334,120410483581133),(1335,522480785271013458),(1336,259997634494815537700442308642),(1337,12765628834200219279389),(1338,232756605736840407239085965329),(1339,51680737886240),(1340,129207783759947),(1341,6369414459848786694577464793055242),(1342,96768768655505),(1343,120411020517589),(1344,1842027227269890082),(1345,51681006321696),(1346,7708172377343631250118097261527066),(1347,127000640020519),(1348,1558295504352436253),(1349,1058449279075868826),(1350,8966176092744169758924),(1351,8966176069101918019757),(1352,238048294404128),(1353,103366643630131),(1354,8670987648019868516461),(1355,51681073496096),(1356,1693417238545489945),(1357,86441664338046867269173273),(1358,7969822202790015082644),(1359,103366642786331),(1360,544757697290793403921059741836),(1361,1089973376687399062),(1362,12766097270135124099163),(1363,2744641),(1364,1094504467595583531),(1365,229255959904348),(1366,1693555777816100905),(1367,208914994782300),(1368,8929206035155875651785),(1369,1666456668710273139),(1370,14905419605058649391138),(1371,1094504467595583690),(1372,972895730301067417),(1373,12322848430735546228806),(1374,14905419602859626168354),(1375,282281160255261593010564563010),(1376,8412701700842472407194),(1377,916177787583101432530488442964),(1378,127008023134391),(1379,1094478076094898330),(1380,1630361895557636173),(1381,133605361385687),(1382,1040450275608510665),(1383,208914927673436),(1384,127008761258150),(1385,16443408573),(1386,73450951463264434129682638),(1387,127008090284182),(1388,133053592027315),(1389,1089973926376063130),(1390,1026938926769209543),(1391,1396214294534086678),(1392,226503153811488),(1393,1090000317138518221),(1394,21475319849),(1395,1693417238881042481),(1396,1914087023150121030),(1397,9003105606939157643476),(1398,133603213639863),(1399,35364991383885921300840482),(1400,114363101438023),(1401,4766925870437268214529500752773153),(1402,8929282601847367581903),(1403,599234011523580212577161568458),(1404,1044962122311327951),(1405,73148129640483477639520461),(1406,1058470170803519662),(1407,1040445877025063113),(1408,10551929453568162258958),(1409,282280554205729115229634494482),(1410,1058460275534569670),(1411,86441553801713007995387935),(1412,1026942225236975816),(1413,1666430276136091730),(1414,1040455773233799366),(1415,127007486197935),(1416,127558852665527),(1417,133055538471123),(1418,1040456873416532166),(1419,114363102470286),(1420,12618090910408166268950),(1421,119861331804371),(1422,109413152407694),(1423,8670987648019868377263),(1424,819754099772031030),(1425,7674741838959682371724),(1426,932341891634348177),(1427,463919143889264672),(1428,1040428282691272873),(1429,66498447071048940483936400),(1430,128104850071694),(1431,968388282987135121),(1432,118211460325521),(1433,127008761233447),(1434,1360178899908419598),(1435,13651113095330338922551),(1436,12212194965348715659298),(1437,118761685827751),(1438,128452353312716612721983535),(1439,1950085030084952078),(1440,233653402353738),(1441,103915862720668),(1442,103915862761628),(1443,8929206034605851328662),(1444,8412701699742960402574),(1445,128655344099497),(1446,1094498968359354550),(1447,231454983127096),(1448,1094498968963571890),(1449,1094498968963571893),(1450,2028404386888390116774549011972106),(1451,8966135553749580988598),(1452,8966144560948835467414),(1453,1040432681274695830),(1454,963868187127627837),(1455,11142315338119512449062),(1456,118211795869846),(1457,1040450824424702118),(1458,1040455773166624934),(1459,8523422700980582056135),(1460,2089335797133173826439968242941962),(1461,13651113095330943262802),(1462,7600878243190485016591),(1463,1878064824006098994),(1464,423364756406353958),(1465,11437499272096421175334),(1466,125908511481958),(1467,94902890714777104454901799),(1468,1058470169796755610),(1469,1089973376687194255),(1470,15503999119),(1471,203421664567378),(1472,127008760971415),(1473,1072111691360620170398830813226),(1474,133055739773139),(1475,1040450824827379878),(1476,13651113095330943262770),(1477,113259361722383),(1478,13825851438),(1479,100949106390486919353589774),(1480,1657381842778980369),(1481,423364206314962958),(1482,3468343696068628963350),(1483,12617969311018801094687),(1484,1441237646423883806),(1485,51681006338090),(1486,1089970077414260850),(1487,11812593834),(1488,118209782366383),(1489,133055739805907),(1490,98967590600734),(1491,100617260753049),(1492,8523328098446211137672),(1493,1094503917571063974),(1494,1094503917638443174),(1495,102816753819818),(1496,101716571013289),(1497,121510666354899),(1498,837765749569536142),(1499,842269349196808334),(1500,833266548525547670),(1501,224308023312483),(1502,282281160255261575416230772770),(1503,100949253964441708053258310),(1504,6774904225824438227951665614864398),(1505,1058466322848276625),(1506,8929070911222122463386),(1507,133054732345422),(1508,133056611393642),(1509,133050571595792),(1510,7600878270131204579382),(1511,8486321992267675230262),(1512,833262699832221838),(1513,15504023778),(1514,121510666248348),(1515,15704367134),(1516,127005405601934),(1517,127008761053359),(1518,96768768680081),(1519,6899893028269067477022),(1520,96218677321873),(1521,125358554357905),(1522,11812593815),(1523,202317388111919),(1524,12064621012759039246370),(1525,16617236419402998021066510551551901730),(1526,486447590205538346),(1527,981843547941068830),(1528,104576031423286146071388186),(1529,990912328639144093),(1530,15638143144),(1531,15638143161),(1532,1630361895557357615),(1533,1094503917571219657),(1534,170435509936178),(1535,127558852329623),(1536,13208386729564038815782),(1537,96768767614991),(1538,224308023345251),(1539,119860794867915),(1540,8671001163217602461900),(1541,127008760987814),(1542,8707921672960638042284),(1543,114363102257303),(1544,129207784276138),(1545,133056342933609),(1546,128658296356969),(1547,133055269216342),(1548,13355924648408021327914),(1549,129205167063215),(1550,968375087236792473),(1551,1094498966815842487),(1552,73450877460089516103991465),(1553,13651113095330339184727),(1554,1026942225639727261),(1555,16242221173),(1556,1089970077414260853),(1557,124806650757288),(1558,8412557571359201657000),(1559,1089984369185931345),(1560,2028392006581302911773276692037642),(1561,206715971493944),(1562,7453326878976280207414),(1563,133056142106791),(1564,1099011914909573335),(1565,990912328102273181),(1566,208914390679581),(1567,68915671624569631903293594),(1568,96218677297297),(1569,127005942538418),(1570,4787230566592463205745147621089366),(1571,109413756493990),(1572,8412557571909225906343),(1573,247613398103517356856889974818),(1574,842269899086995622),(1575,986391133133455388),(1576,102816283967549),(1577,12349530255),(1578,936862535504175246),(1579,100617059385486),(1580,968374535332282392),(1581,129207784317098),(1582,79168125919262),(1583,1040432681274720431),(1584,69823878640316744065187990),(1585,63228227584060),(1586,73448811005867911578877978),(1587,927798153926205470),(1588,129207314809039),(1589,133606165790750),(1590,127001244287006),(1591,7626473246008580983934069625913378),(1592,34760602274565154100863036),(1593,11437499272096421175318),(1594,68613513974664914764382374),(1595,69823878815958778800079017),(1596,119856968753176),(1597,113259898986520),(1598,1053941280395296874),(1599,927840490828922958),(1600,8486430115490425069607),(1601,981870484633411611),(1602,8486484121854260568154),(1603,96768768655403),(1604,963853886832238615),(1605,85768014356507),(1606,13825204315),(1607,6862891406993494630427),(1608,963872585039691799),(1609,963870386016215063),(1610,1878060425422651434),(1611,1035926881885814886),(1612,1630414672786972714),(1613,826975079550868842794516340767),(1614,11437373169657520111647),(1615,8966176086146227331247),(1616,175925887361056),(1617,8412557571909225906326),(1618,517269576630749623103147273092798414651426),(1619,777516413555760094553181634604),(1620,8338892194453593694294),(1621,6774904233074746505169469876854798),(1622,62870562861605474578579596),(1623,126454038577185),(1624,1099011913835569335),(1625,481936842477142033),(1626,8744693534779314937998),(1627,747785607533218517390306181167),(1628,529891534789711669506292850703),(1629,963849490866233359),(1630,8966135550998653616186),(1631,129207784399023),(1632,8670987645813395210273),(1633,8670987645818763919421),(1634,963822552831238167),(1635,101167352037529),(1636,4766925870437231307516810287775791),(1637,1090000317608280159),(1638,511837855257071529987146571213729356513328),(1639,777491025707836911859574128673),(1640,777491028806930462933143478305),(1641,517282373208936183817167264642825162547248),(1642,73450582433739739945943088)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2563694,get4 s2563694 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2563694 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x335e24384470981 0xbbc2d28595022e 0x21a431788c5101a 0xee266cc5a713c6) (w 0x25364588053129a 0xcec31d4cd999b2 0x15fc291859506ea 0x21a443e869b101a)) (q (w 0x64c4a68539139e 0x336416a8b9f027e 0x1d7c3e387a9077a 0xbba66cc5390a0e) (w 0x29f2667c2cb199e 0x1e1c43f8cdb829e 0x88466787991952 0x20342c885750ad6))) (q (q (w 0x1a943178a310b86 0x33644e8854f0d56 0x1eda66cc5390a0e 0x274c58d83c114da) (w 0x121c1be84c10c76 0x15d42bf85a50ad2 0x1ea44f1887d118a 0x33761de87c90f8e)) (q (w 0xd440fb81930a45 0x337e0e6805511e6 0x27442a788b10d42 0x253466e4ce18a72) (w 0x4fc09a8ce1077a 0xb9414f82990e22 0x83410886f319b2 0x1f1c66a81fd0426)))) (q (q (q (w 0x253629c85070ebe 0x148c460819d1979 0x23cc413880d199a 0x1a84352862f1462) (w 0x8245f383a50d56 0x1f3c261894d0ee6 0x146c29c8507098a 0xedc0c98c98874b)) (q (w 0x69a28dc05503ee 0xa742c84c99805a 0x6dc0c98c10997b 0x1c42666cca70562) (w 0xa7c5ad8cd98142 0x1f2c44082871182 0x155c6654cdd874a 0x144465e4ce38986))) (q (q (w 0x9642ba8245194a 0x209c67187cf0ad6 0x23144068ccd0442 0x189431386290c32) (w 0x1d7c3e381dd19ba 0x1a1c2fd87cd0986 0x1e6416583a5098e 0x32de65b852e994b)) (q (w 0x15fc287837d0c75 0x16842d285510aa6 0x23144788cb70a6e 0x1894313862b102e) (w 0x6dc0d88c10996f 0x220457282990b72 0xb2c6528773196e 0x1d7c3e387a90f32))))) (q (q (q (q (w 0x1a143e687cb0986 0x32961d284c70d0e 0x141463b88c10b21 0x79c0a784fb1816) (w 0x1f242978193035a 0x205c1d287cb0986 0x32de314880d0c4a 0x14dc4438a810b41)) (q (w 0x1a1c3af87c7196e 0x32fc3b983a5098e 0x231426187cd194a 0x32de31588f10c4e) (w 0x13ec16c8505101d 0x9bc0a8814f15de 0x15ac3c388c10442 0x1ea42ba8c171952))) (q (q (w 0xe943e5875f0f8e 0x1f346528cbf0ee6 0x183c65b880f8986 0x2846304cb78c4a) (w 0xa6438885b9036e 0xa1c14e88c1053e 0x1f2c3af87c90f8e 0x32f61d284c70d0e)) (q (w 0x32660f38c9903d5 0x20342de880f0b21 0x302c0a78c990c02 0xb642dc81730a22) (w 0x32dc65e82ed05aa 0x32941558cbf0ee6 0x1f2c261875f0f8e 0x131c34385fb0f9a)))) (q (q (q (w 0x51c608480f874a 0x884158823f0326 0x54443f4ca58ad6 0x32de2b587870442) (w 0x1c4465ec171198d 0xa645738884998f 0x834108864115de 0x131c343875f0f8e)) (q (w 0x189c462880f074a 0x1dca573c629101a 0x203c66eccbf0412 0x2b9c3cc84c30f9a) (w 0x884438878695cf 0x58c66682cd09f6 0x6ac36088c70b86 0x152429785910326))) (q (q (w 0x1f343e584c30a6e 0xe9426386870bf6 0x1e1a0b1c2450ee6 0x170c4488ccd0446) (w 0x221448e86d10a0a 0x1904577829902c6 0x1d7c3e38ae5041a 0x17ec3e687cb0986)) (q (w 0x1a1c4078ae70596 0x8243b983a5098e 0x33743cc4163901e 0x203c3e684c302c6) (w 0x203e2ab883c82c7 0x2afa438c6850991 0xcf41be84050aee 0x25bc4b285a10aa2)))))) (q (q (q (q (q (w 0x1f1c3d48abf8a72 0x23c431388c5074a 0x2ef2573c1630c56 0x1684577c5770b02) (w 0x2ef629c820d0422 0xe943af87c715ce 0x2b9e0b18627118a 0x14e4666ca630aa1)) (q (w 0x143c31e4cdd8986 0x164c2c883770802 0x64c56785770a46 0x1dcc3438b9f0992) (w 0x7f417282090c82 0x2b9c16a853919ba 0x23cc462880d11e2 0x189431386290c56))) (q (q (w 0x1f2c3af87c70f52 0x209a573c163074a 0x1aac35085c319a6 0x1ea42d08abf182e) (w 0xb2c1d284c30f8e 0x2afe57381630a72 0x22440a78b5f0ee5 0x23c42a8850509f6)) (q (w 0x2afc36886cf0c0e 0x1f2c26188811182 0x58c29c8ae7074a 0x302c5a581f4957f) (w 0x88c32086869697 0x23045b9887f0992 0x2d2c0a7816d0f0e 0x1dcc5de86d11462)))) (q (q (q (w 0x1f1c55f81fd0412 0xe943e584c30ebe 0x1e6416581630a32 0x7ac0858746957f) (w 0x22440a787730217 0x23c42a8850509f6 0x1b1c3678607104e 0x230465485a10da2)) (q (w 0x1f2c26182f105da 0x14e45738abf074a 0x50463b4b4b82c6 0x9ca5afc16d1816) (w 0x141427d814f198a 0x1e1c46082ef123a 0x1b1c518882716be 0x2ef43b98aef0da2))) (q (q (w 0x2d2c1048211041a 0x1d7c3e487c70a72 0x2afc1d287cb0986 0x33525a5c16315ce) (w 0x1f1c60b8aef0a22 0x2d2c16c84c30ebe 0x2ef60b18539074a 0x19b413980ad089d)) (q (w 0x22442dc814f0f0e 0x1414287851109f6 0xb9c2c985910802 0x1f2c261875f0f8e) (w 0x167c352880d074a 0xbcc5de853919ba 0x130c3e58b5f1182 0x2d2c16a82d90f92))))) (q (q (q (q (w 0x2b9c1d28163157e 0xc844554c778c1e 0x127c2508499061a 0x141422384f90982) (w 0x25bc2a88593077a 0x1b3c36688f1101a 0x2ef429c882718ee 0x2d7c46082f3022e)) (q (w 0x1cb43e484c30f96 0x58c55f8b4b05b6 0x335a455cae7074a 0x164c2cf8c77877a) (w 0x1a8435b86c712de 0x230417981171156 0x130c3e48bbd16be 0xe945738abf0f96))) (q (q (w 0x2bba455c1630a72 0x15d460b8ca9196e 0xe94261875f0f8e 0x2ef6531859096bf) (w 0x183c5af84c305ce 0x1a9440688ab0ee6 0x2afc5a582d919ba 0x32de1d287cb02c6)) (q (w 0x155c07c808707e9 0x227426480d717e6 0x1c442dc81310d0e 0x32dc179829f053a) (w 0x1d7c3e3859f090e 0x183c5af88270a72 0xb6c39688ab0ee6 0x58c57382c505aa)))) (q (q (q (w 0x2afc5a582d9074a 0x2b9e4788ccc9157 0x1f2c26188ab0d9e 0x22ae0b18539074a) (w 0x1f2c45586a119b9 0x79a455c3a502c6 0x126461d415d82ba 0x209c291889d06a2)) (q (w 0x5bc27d4b5f91e6 0x1adc2c88505196f 0x2bbc5cf819316be 0x14e410482110ee6) (w 0x1f2c261875f0f8e 0x2afc16c82db0e5a 0xb940fe83a502c6 0x56a0b1cb4b1156))) (q (q (w 0x22ae43f83a58bde 0x2afe27d8b2d1815 0x302c0c68c470a05 0x252c2904b4b89f6) (w 0x2d7e01a8a6a9297 0x140c60580131659 0x332a662c89102da 0x8840a7827d0ce2)) (q (w 0x1fec41382b109e2 0x14bc0c981630c32 0x8846608b9a999b 0x206c2ba8c170ad6) (w 0x189435b8a2715e6 0x141c2978193199a 0x1e646618cc50f96 0x305c34a4af3997e))))))) (q (q (q (q (q (q (w 0x2bcc29b8cd50aa2 0x33143e585071986 0x121c23f87c48d2b 0x2b3c1ea846b06a2) (w 0x24044628b6b1272 0x1a84351887d11e6 0x25342a887cf182e 0x58c34a87cd0a72)) (q (w 0x11ae66287cb0a0e 0x1e642ba8ca5182d 0x14bc0c982cc8d2b 0x144429b84010b3a) (w 0x16842d185930a1e 0x231440686950b22 0x189431386290c32 0x32fc661879905da))) (q (q (w 0x2bce3c3875f0f52 0x15440cc857f14e1 0x148456485a1110a 0x18ac47988c511e2) (w 0x220444c86250c4e 0x191a44cc5390596 0xddc2bf839d0a1e 0x25bc2a8803508c6)) (q (w 0x24e429089650b42 0x23cc41388c511e2 0xbb431286270c56 0x35c44e46478a72) (w 0x209c29081930582 0x2d7c2904a7191e6 0x1f2a5afc5391272 0x15442828507196e)))) (q (q (q (w 0xb6c3968a710d42 0x22643cc8647058a 0x1ea457987cd0a72 0x23040b1875f0f8e) (w 0xcdc2f9446b88d6 0x199c0a985910b2a 0x20345a587cb0a0e 0x1d7c3d482ed0c52)) (q (w 0xa0a579c14f02c6 0x2bcc143829f19b2 0x14bc0c981e7029e 0x2bce3fd88170a6e) (w 0x1f2c652c1711695 0x1dcc31588f117ce 0x7ac01f8cb8996f 0x154c3e58b4b029e))) (q (q (w 0x334c60b4cb997ce 0x76465c4cc38b42 0x64c62d852f1822 0x1b443678b8311e2) (w 0x186440b88271986 0xbb414382f115e6 0x216c66588269973 0x2bcc65b8cb90f32)) (q (w 0x41415a4af38ee6 0x2e0c66085a6996f 0x14bc62281930f32 0x16242d04b838ee6) (w 0x14dc660c5511973 0xa1c14f87111706 0x1a8436382f105da 0x1c42579caf30c4a))))) (q (q (q (q (w 0x3324143829f188a 0x1e643b98ca50f96 0x154a5c1caf30596 0xffc287851117d6) (w 0x283443e8a6f0d42 0x2e0c29b8ccb104e 0x1e64654885b0f9e 0x2bcc16a82cb05b2)) (q (w 0x58c3af87c70f52 0xcec2f94af388d6 0x14142c885950aaa 0x55c0a887cb142a) (w 0x14dc297819303ce 0x1e1c3b9875f0f52 0x18ac4788629101a 0x154453187ca9707))) (q (q (w 0x23c45c18a6397ce 0x29025c1c7730c56 0x2274458849901ae 0x1e6439688271483) (w 0x2e0c176888105b6 0x16642a84b83902e 0x28543e54beb8b22 0xbb45f585050a0e)) (q (w 0x2e0c31286a10d6e 0x11ac3e68af31182 0x13ec02e8b34942b 0x141428787cb078a) (w 0x15445f38375073a 0x23c432582f112de 0x1b44367813f0c5e 0x191c2d08299053a)))) (q (q (q (w 0x58c3af87c70f52 0x29c4396439d8a72 0xe74325c2c505b6 0x14843cc81971952) (w 0x23cc413893917f2 0xe7629c8163102e 0x1b3e29c8cb90c8d 0x14143e5817109f5)) (q (w 0xe74350855117ce 0x285429c846b0ee6 0x29c43508a62873b 0x1e6416282db0e5a) (w 0x1ea446088990c8e 0x1dcc0b1875f0f8e 0xe7450a853908d6 0x16c42f7815c873b))) (q (q (w 0x141c0ab84f082bb 0x215250ac7cb08d7 0xffc4524a6380ae 0x24ec538c5a10b22) (w 0x189c31488c5101a 0x89c13e828705da 0x305c2ae855f0442 0x1ea4266816d0f9e)) (q (w 0x2bce16581630ebe 0xe7c3db89b11139 0x9f25c1c30f077a 0x3116176828719a2) (w 0x29742aa86ab0c5e 0x199c278814f1706 0x209c57987cb0a0e 0x1fec30c81630596)))))) (q (q (q (q (q (w 0x298c4584a5d9202 0x298a579c16d14c7 0x1f2c28384f1029e 0x1fec0b1882715e6) (w 0x1dcc3e68a5d0f32 0x1f3c60b8b3694bb 0x199c5c1855494c7 0x298c26687cb0a0e)) (q (w 0x2304440862b11e2 0x1fec1ce8163104e 0x1cb2579c7871202 0x29c42d14b3781ae) (w 0x189c31488c5101a 0x89415e82c505da 0x305c2ae855f0442 0x58c3af87a90f9e))) (q (q (w 0xb6c520872c94e3 0x1aac31782ed1483 0x141c3338b830aaa 0x209c53884cd0f96) (w 0x6bc48087fb02c6 0xe7457987991182 0xe743b98a5d0f0e 0xf0417f4a5d8f9a)) (q (w 0x210c32e85550f6e 0xffc3e283e5114a 0x168c29d848708c2 0x18ac46288f10b42) (w 0x1d7c3e387a90c4e 0x53c08542ff87aa 0x289c176828704fa 0x204110822705fe)))) (q (q (q (w 0x1f3c60b855d0abe 0x209c480881702c6 0x10042d1410b8596 0xe7c2f985e90b1e) (w 0x2f9c2aa853b066a 0x18ac462880d11e2 0x1f1c3d486270c52 0x289a1cfc5070ebe)) (q (w 0x53c0a9839f188a 0x1f2c283866709e2 0x58c165810b099a 0x42e41387fb0c32) (w 0xf9623083ff0cb5 0x24ec16a86050461 0x143c29d853d07ca 0x2042aa8553155a))) (q (q (w 0x18a44068627118a 0x1672230c62b11e2 0xff419d8299053a 0x18162c785910aa2) (w 0x151c2cf837d07c9 0x23c423086050a1e 0x18a431588c5101a 0x310a1f2c0810c4e)) (q (w 0x8841f282ed050e 0x134460b855d0abe 0x1d7c3e387a90f9e 0x1e64520826702c6) (w 0xe7c14382ec87cb 0x13c40a781530c66 0x13343e585070cce 0x42c3cc8a4107ca))))) (q (q (q (q (w 0x24043fd8163104e 0xb6c59b8b5c8217 0x290417f82ec873f 0x157c3cc8081044a) (w 0x1f3c60b8a630aba 0x133450a42ff82c6 0x58c41388c105fe 0x42c3c389010ff6)) (q (w 0x42e3e68a5d073a 0xbfe179828715d9 0x2264323864b0f31 0x58c3af87c70f52) (w 0xa7c66343e58a72 0xf94230c2871182 0xe740858519099e 0xf9602988f68217))) (q (q (w 0x29bc4f483691161 0xfec24483ff0f8a 0x181624387cf02c6 0x18f42aa833b0b1d) (w 0x14f42dc8605114a 0x305c49d85a10702 0x1f1c3d484cd0f9e 0x105c54e46058ebe)) (q (w 0x121c4d183331476 0x1ea450989d30982 0x105e3af87c90f8e 0x17cc2ce84011035) (w 0x105c3db83c11346 0x141c2aa8551077a 0xa6438886050f96 0x1ea44608ae5053e)))) (q (q (q (w 0x1a841ce875f0f8e 0x45c16586c70d6e 0x18944408287144e 0xff453746058216) (w 0x164c16a8a41114a 0x58c3af87a905da 0x18942a9855508c2 0x1e6408586b70d42)) (q (w 0x133460b87cf0c0a 0x121c5064627873a 0x45c2a384470982 0xbcc2c885931482) (w 0x32f22a3c3bd05da 0x11842a34647850e 0xe742668c170c4e 0x1e6408586b70c4a))) (q (q (w 0x13c2230c7cd0c0a 0x53c20b88b110d6 0x230414f86330e22 0xef40b182ed050e) (w 0x1b1c26885070aaa 0x1a843e5839d0c4a 0xb9c5f544178216 0x141c35b8117082e)) (q (w 0x105e3e5810b0d42 0x105c17982ff1181 0x18143cc846109a2 0x1f340858625073a) (w 0x64c44e8bec85ff 0x58c11e885d073e 0x105e1658799058a 0xf1406b83570f89)))))))) (q (q (q (q (q (q (q (w 0x24e40c983750582 0x118629c81630a42 0x22740848adf073d 0x1a7434b8a3113c6) (w 0xb14173812308c2 0xb6c39682cb0f32 0x2304179439f8e8e 0x195c20b8787073e)) (q (w 0x143c16a82d90bca 0x25bc2a885110d9e 0x1d7c3e387a90a72 0x1b1c350862502c6) (w 0xe7428c84d30216 0x1524420410b85fe 0x230453186a91202 0x305c3e781630f0e))) (q (q (w 0x14dc66686b685ff 0x199a1cec91d0b22 0x20ec1ff844f066e 0x273c6318a6f107e) (w 0xa64320866d1996 0x1f2c283839d053e 0x1f3c60b82ff198a 0x1dcc0b1875f0f8e)) (q (w 0xe7e165810b0412 0x170c40686950b21 0x22aa20bc5a710d2 0x16042b585b10442) (w 0x20342de85910aea 0xad429b8aa888c3 0xbbc34a81050b42 0x1184314861d0d9a)))) (q (q (q (w 0xb2c3af87c7082e 0x151e3c384e70f32 0x170c46286950b41 0x21fa302c5a713c6) (w 0x15ac30e82210b7a 0x1e6416585750d2a 0x424177461d8f0e 0x18bc51882730e8e)) (q (w 0x181430e85a10da2 0x14142a484fb029e 0x33143c388c10a8e 0x8243b98211041a) (w 0x1e641cf82cb0216 0x5660ac84f08213 0x17bc653861f1076 0x17942d882210bee))) (q (q (w 0x141c2ba85810ad6 0x56628381588a8f 0x2274458880914ad 0x17bc0ac883b139e) (w 0x151c1ce82990b62 0x58c3af87c704ce 0x8243b98211041a 0xb2c08582130de6)) (q (w 0xe7628387cd073e 0xbba2a3ccdb0c39 0x18bc2e18193196e 0x164429b86c10a5e) (w 0x230420b8547123a 0x4243e58507073a 0x8243b981fd073e 0x1f3408582130de6))))) (q (q (q (q (w 0x29f2084c7990596 0x16042f1439d82da 0x20340ac85910be2 0x141c4e788691076) (w 0x1f40008a7a873f 0x18bc2e18ccf0d7a 0x17dc2f781590d26 0xe7c16585e50b62)) (q (w 0x42c10682090422 0x63e3875f02c6 0x4140a78c870569 0x170c3fd82ef09e2) (w 0x164436086b70c5e 0x1f1c1cf80010b02 0x8340fe81630ebe 0x42c10487730422))) (q (q (w 0x2272000c5070596 0x20ec4e788b11786 0xa642d885ef02b2 0x1f2c26885570002) (w 0x1d7c3e38267073a 0x84410681fd02c6 0x84c37982090ee6 0x4243cc87cd0216)) (q (w 0x5661be854e8003 0x19042f989a30c7a 0x16542c0857f066e 0x231440686670b22) (w 0x21a4478883b0c5e 0x8444e785a713c6 0x153a1cec5070596 0x25245c183370be6)))) (q (q (q (w 0x1fec40688f10cce 0x1ea431286290c56 0xe7e28381630ebe 0xc4c0a78b250f6d) (w 0x141c0b1866709e2 0x1541d487b6882f 0xcdc0fb8035005a 0xad44a48193034a)) (q (w 0x1fec2e186530d6e 0x17cc20b86930d22 0x17942fb81fd0a96 0xbbc082820d0b02) (w 0xb2c10887cd073e 0x1f1c3af8163073a 0x1dcc10986f30f52 0xc621d4c10b0412))) (q (q (w 0x58c33384171166 0x153c63b8948882f 0x231435086b70b4a 0xea420b868b0ff6) (w 0x19141cf82ef022e 0x8440fe85810c82 0x84c37982090ee6 0x1f2c1ce85070596)) (q (w 0x4243e682ff099a 0x42c3cc80011182 0x1ea43e3875f02c6 0x88c3208644873f) (w 0x170c3fd8ccf082e 0x164436086b70c5e 0x1f2c283839d073e 0x1e1c46082ff099a)))))) (q (q (q (q (q (w 0x1ea43cc81090002 0x7f40b1875f0f8e 0x84c37982090ee6 0x7f460d87cd0216) (w 0x1f3408582090ee6 0x4261d285b08003 0x31c43638cdf0f6d 0x1f3c60b887d0b42)) (q (w 0x58c29c82cb129a 0x1bcc104877303fa 0x4283810b0426 0x1dcc66287cb073b) (w 0x2d7a1cfc10b0412 0x2474363829911e6 0x2d7a1d2c5390b42 0xe9416a82e511fe))) (q (q (w 0x58c3af87c71952 0x1e641088209041a 0x33143e58507073e 0x408582090ee6) (w 0x143c1bb84f285cb 0x24e42d288850b42 0x21a434d88c508c2 0xb2c29c89cf13c6)) (q (w 0xe9602a88b0873f 0x255c34e81051521 0xe940fb81930a42 0x14e416582ff073e) (w 0x58c3af87c70f52 0x1dcc108820d03fa 0x42c10986f30412 0x417288c10f0e)))) (q (q (q (w 0x16042d04105873a 0x1a6c4628b5f05aa 0xbfe29c89cf13c6 0x8243b981fd17b5) (w 0x16ac35b439d8216 0x305c0fb85910326 0x14e417f894d074a 0x7f40b1875f0f8e)) (q (w 0x8243b98211041a 0x408582130de6 0x141c08282e51182 0x3382082c39d0f96) (w 0x18f43db850f0782 0xddc3208405039a 0x22142d285a106a2 0x278c34d88c51272))) (q (q (w 0x1d7c3e387a9139e 0x8243b981fd02c6 0x14e408582130de6 0x22c2172c2cb0002) (w 0xe940fc84f710f6 0x1dcc0fe82e5073b 0x42c10986f30412 0x428c8105099e)) (q (w 0x1f1c1ce82fe85cb 0x8340fe81630ebe 0x1bcc10487730422 0x414267810b0426) (w 0x617280010a32 0x24d2082c69b0a41 0x5ac0fc410b80ae 0x58a172c05702c7))))) (q (q (q (q (w 0x33c2d442ff98a6 0xe7e29c8bec873b 0xe9645883691139 0xfca1d4c2131721) (w 0x2a1220bc573081a 0x29b2230c8c511a6 0x125c57d44f3878e 0xf1c4e944f7860e)) (q (w 0x6860d082b48a8f 0x20a084c1750211 0x8ac30d4083880e 0x152e1048a82880f) (w 0x16ae0f6810d04e9 0x15421cec0cb0739 0xe742d845e58a72 0x16ac16781510bef))) (q (q (w 0x181c15b82b1059a 0xb362d385c31462 0x25822d5c0970b51 0x15ec2af4605833a) (w 0x1876342813f098e 0x1d1a30fc0490b69 0x19c413f46279926 0x71c0e985308c97)) (q (w 0x196e0ce82b083a7 0xad4158807d1605 0x19b65f28b5a8cbb 0x2982345c4c50ac5) (w 0x8244024691831a 0x278c34b85248d2b 0x96c13e46a9898a 0xfbc42146cf84aa)))) (q (q (q (w 0x201c4b3475f915e 0x23c14147738a0e 0x21062bb8738900f 0x24ca435c2910e49) (w 0x283c11a489987ba 0xb7416f8b209157 0x16bc2e880d49167 0x16be4108a8881ab)) (q (w 0x10d22e8c05703f1 0x382460c2f505f2 0xfc0a781e303f2 0x1f445548ff83fa) (w 0x15c5ec48ab8276 0x253618783b4923b 0x188a4abcb3f0b4d 0x14c22ecc09d0bb2))) (q (q (w 0xb6c395453f8a7e 0x24f618b893c92c3 0xb0a4f4c04b01a9 0x283e0d782c11686) (w 0x14fa50ac1af1881 0x15c0fd4a41835a 0x29861ee8a8894bb 0x6a4531c21503ed)) (q (w 0x29ee5b6873e94e3 0x2a16148829f0e11 0x106c64980950e05 0x2a4602681129513) (w 0x2a7610b815f03f1 0x1f9245fc157117d 0xa443754aa991da 0x2bee1488a9695e7))))))) (q (q (q (q (q (q (w 0xbe43d589bf0f65 0x2bee57d873e9607 0x160e0ab8583171d 0x20f2592c2210c35) (w 0x7844374b3782ce 0x207c5418a030b82 0x163a5aec0d30596 0xa0a5afc4dd09b2)) (q (w 0x7a25b6c14f050e 0x2db41794b83855e 0x2743c44b9183d6 0x3344914bdb8f8a) (w 0x31060c98c5097db 0x2ea2621c9cb0221 0x7c050805302e2 0x31160d6852e9753))) (q (q (w 0x3da628c0d30f01 0x173c04f4c718072 0x4e409b81ec813f 0x173e1048a7683db) (w 0x9d263bc8a50aa9 0x23c4fa46138c26 0x11cc1f1847093eb 0x321e18b84f487c7)) (q (w 0x329616f82dd1749 0x1e12654c5390f81 0xa445904cb78522 0x330e31782ec9973) (w 0x20d2663c087017d 0x20d63e887610f56 0x2dca664c03f00e1 0x140a5bbc22b16ee)))) (q (q (q (w 0xd6c23a416982d2 0x71c0a6435b81a2 0xd5c06285da9997 0x333e61987a0999b) (w 0x1f02668c015016d 0x1d02669c79710ea 0x2b7a66ac797009a 0x1f4c0a64adf813a)) (q (w 0x3366187850099af 0x13e266dc6f90299 0x10c3764cdd92c6 0x31ae635874e99bf) (w 0x169241ec6cf1079 0x3c4cf4ce19952 0x339652a8a4899c7 0x1bb2673cb150885))) (q (q (w 0x43c02186f501a6 0x2dd46734ce98226 0x206c39a4ce78656 0x19241dc4ceb9082) (w 0x33be00a8c0a99db 0x2cda673c4e719cd 0x138427c4b378286 0x33ce195844299e3)) (q (w 0x307a67ac32b1099 0x2a3e5478cf7899e 0x33e639380c50f35 0x2f2263bcc770aa5) (w 0x1a343974bc98a72 0x14e45064cfb93ae 0x59c0c484fa99fb 0x33fe4568b3482cf))))) (q (q (q (q (w 0x32d2680c7330299 0x15062a18541071a 0x2a220ecc1d90729 0x12ac5c7439584ce) (w 0x2a262538bbe8a87 0x326a1adc4a906b5 0x4e453544ab8956 0x2e3e09c8c3094d7)) (q (w 0x3332577c13d15dd 0x1294655411b8236 0x2e562578b94894b 0x27e25dfc1431841) (w 0x12bc1e949f9894e 0x2fc62538bf087a7 0xf8a577c4dd15dd 0xc1c28543e3894e))) (q (q (w 0x129e48383f50816 0x142e2e38013168d 0x1d3a5a3c30f069d 0x11343704c2198ce) (w 0x319e44b85429863 0x1c4a64dcc5311ed 0x32ae3a486f5023e 0x1c0a08fc11f0dc5)) (q (w 0x46408f49db93b6 0xc5c3ea411993b6 0x32d62198b19023f 0x150a666c53912cd) (w 0x23043d44d038786 0x34160eb8c109183 0x341e4b386bb1035 0x1a02684c16d1815)))) (q (q (q (w 0x113438c4681800a 0x15fc31e4d0b8f96 0xd41268b8e9a1b 0x14842d0859102ee) (w 0x231440684f10a3e 0x1a8c35287fb11e6 0x13142bb85510d42 0x1dfc3be85070a72)) (q (w 0x1a22351c7770ef6 0xd45354689861e 0x7c60f883b69a1f 0x28e61f88a671471) (w 0x33ba0e0c59d0381 0x2be45b28ce70306 0x2b36566830c8307 0x276c38f81250dc9))) (q (q (w 0x5d45c741198232 0x13c429080350492 0x131447a85a10abe 0x1ddc351877d0a72) (w 0x240447987fb0a0e 0x206c35c88c50d6e 0x4963bf85770ef6 0x2c9a0bac1a90299)) (q (w 0x8240f346a3853e 0xbbc16587a48eef 0x1df611e84168ef7 0x15b22fec5fd05e1) (w 0xc5c3e149db87da 0x4ec09e8562971f 0x1a2e1ee868a99cf 0x2c642198b8f0fd1)))))) (q (q (q (q (q (w 0x1d144df8750971f 0x3446151827e99df 0x1af2689c04d10e9 0x131460c4d158372) (w 0x34661f788ae9a2f 0xa1430c82210cb5 0x17f4178814f0c4a 0x12b43e645fd833a)) (q (w 0x14e447e46198ea2 0x12bc3dc465b97f2 0x3f247ecc8d0e92 0x269415a475f8ebe) (w 0x82429c82cb12ce 0xda45a449a5833a 0x27c40508702991b 0x17f610484ad0bfa))) (q (q (w 0x1cc03681d10431 0x1b94381801f0d1e 0x17f408b8129024e 0x186426789af115e) (w 0x36438f82c9191a 0x22c43a0880111aa 0x17f600084ad0e9e 0x13cc4578b170619)) (q (w 0x133c4d280c1135e 0x17f424c875f0c32 0x22c43a088d50e9e 0x17f64008001095a) (w 0x130c282865b0c31 0xcbc281850100de 0x22c410485fd02e2 0x425687411002)))) (q (q (q (w 0x2bf419784d08bfb 0x196a3afc3691282 0x1d3c26282090a0e 0x196e30c84ad0ea6) (w 0x196c4d2c17114c9 0x1d042fe875f09a6 0x20044588001095a 0x196e20483f48bfb)) (q (w 0x210a2ffc2cb0bfd 0x26c457e84b70ace 0x6742ff475f86d2 0x12b43a0875f0c32) (w 0xa1411080010412 0x440078013134e 0x22c440085fd007e 0x87c00b89ea8bfb))) (q (q (w 0x2ed449a8bc31282 0x17f40b5805703f2 0x108c21545fd9162 0x108e683841d883a) (w 0x216c3a988e70aee 0x1d3c10485390a0e 0x18642678001095a 0x21ca215c8010bfa)) (q (w 0x134c32485ff847a 0xcbc281850111ee 0x141c211475f82e2 0x1d3c26285770a72) (w 0x7f442d84ad0ea6 0x10ac0b581f90002 0x17f430c875f099e 0x15dc20e44239162))))) (q (q (q (q (w 0x1d4c28388e71116 0x186400084ad0e9e 0x14c3f78c53050e 0x3c4cf88b100ae) (w 0x2df42fe84230022 0x44007899f09a6 0x314a211c5fd0846 0x14044a08649031a)) (q (w 0x295c2688171065e 0x229c457884307de 0x108c1b48a3d078e 0x1612211c8d51162) (w 0x2b2c5a98c3908a2 0x2dec1da442b8846 0x2cf435f45fd86c6 0x141c40d84c50a72))) (q (q (w 0x1f743f087e5184e 0xec622389890762 0x10ac1d883c70bf9 0xcb4221896d099e) (w 0x42a2fec423014e 0x17f62fe810b82d6 0x1d7e3a684af0f79 0x28dc22183eb15b9)) (q (w 0x1a8c38149f19312 0x14e41048d0694cb 0x299425787c1178e 0x1d3c25787be94cb) (w 0x8242bb8d06967b 0x2d4e3a987510a72 0x12bc5bdc1210e1d 0x111c532ca6516a6)))) (q (q (q (w 0x269c00c87710886 0x2a8c59e80a711ae 0x10ac21180a70bfa 0x317444545fd899e) (w 0x2e2239ec7510e7a 0x222c10586ff1796 0x2d4e4a486b71202 0x24045a989330fd5)) (q (w 0x1fa25a9c9490d6e 0x8840928b53131a 0x25fc6298285050e 0xf1c1b18b2f076a) (w 0xaac267842b0762 0x262c1ea896d0bfa 0x29c1968443088e 0x12ec1dc41258846))) (q (q (w 0xcb4221812500ae 0x235a092c423014e 0x2e221d8cb3d14ca 0xed63a987510aee) (w 0x1f043e18bc71711 0x1adc48083b5095e 0xa0c11082871292 0x115c1d8816b1742)) (q (w 0xec659e80a7088e 0xed42c884af178d 0x18943148901101a 0x2da1dac50710be) (w 0x2b0406b811911d2 0x45c260838317c6 0x46624b83070602 0xed659e83b511ad))))))))) (q (q (q (q (q (q (q (q (w 0x7e40fd818502e9 0xa1c08c83b512ff 0xa141418221046e 0x110c00c8013001a) (w 0x4943af89f10762 0x10ac21180a70bfa 0xb6c3934119899e 0xfc42698502824b)) (q (w 0x4640b88ac50662 0x23b44f841198846 0x14ca1d8c3f114ce 0x138c3af81b106d2) (w 0xd9c4d441b18292 0x13440d889f1076b 0x108c05381190762 0x27c452b875e8363))) (q (q (w 0x14ce4578a3c8857 0x9fc62482bb0a7d 0x304229fc309014e 0x17f652082850576) (w 0x64c2ca881903cd 0x110c1438baf088e 0x59400c853f029a 0x290410485fd029e)) (q (w 0x14cc59e88d70a0e 0xc24183897506ce 0xec426881b10856 0x6c621180a70232) (w 0x10ac4d381af070d 0xec426881b102d6 0x6c621180a70232 0x5041408c610485)))) (q (q (q (w 0x138428b8bf70286 0x2754198850108aa 0x4641d881b102e2 0x227408cc423014e) (w 0x110c1f68adc8363 0x1d3a1d8c989146e 0x2c9a211c7d50952 0x14c39e84a91956)) (q (w 0xa1c154818b1212 0x46414282830472 0xcb422184470ee2 0x29c1d88301018e) (w 0x444b9442b8362 0x262c08c84230856 0x6c4053832d0886 0x10ac02b89728857))) (q (q (w 0x29c196898b0886 0x2d844c583f70362 0x6c4053811911fa 0x1d3425487d28857) (w 0x10ae08c842b0a7f 0x17f65b083f71315 0xec447e83071431 0x10ac0d880a70232)) (q (w 0x23f21d8c1190a7e 0x29c08c83b10bfa 0x240c49943b18362 0x14045fb82808857) (w 0x29c47e8b650ace 0x11441fb833102e2 0xec4562811913aa 0x2fac17641198362))))) (q (q (q (q (w 0x1fec31786a10d6e 0xa7c2df41b18d26 0x10dc1d943b18a0e 0x22bc1f6896a8e7b) (w 0x23d43a94819878e 0x12b43a749098e9e 0x10a44c747cb8f96 0x107440d88330d6e)) (q (w 0x141c3a988e70aee 0x28aa20ec619095a 0x2dac2c7830f07aa 0x1fec480880d0cce) (w 0x141c26286c70d9a 0x87610e847e8853 0x23d448484a90fb1 0x12a43a849098846))) (q (q (w 0x10a4567496b8fae 0x263e25787c2931b 0x23cc49c88e7098a 0x26a629c854f0d42) (w 0x28663a884af0f81 0x2daa4c7c98f0ea5 0x1a8423f890107aa 0x15dc4d4854f06a2)) (q (w 0x263c50c85390a0e 0x2dac496881a9353 0x2632496c4470aee 0x103c05b498d8aee) (w 0x1f6425487529457 0x20ce578883294cb 0x1f8461384c511ea 0x14e45174ac18fca)))) (q (q (q (w 0x28be28387e1184e 0x23ee28f88fb0a9d 0x244e29c891316d5 0x2c52562c20903d5) (w 0xa7c42f4add99e2 0x10dc2698846962b 0x1e5c2578740964f 0x2d4e1048550965f)) (q (w 0x2d8637884af0dc9 0x1d025fbc3eb115d 0x2cda3ccc799095a 0x12bc3c24b378d22) (w 0x211a257c1190e7e 0x1d7c22a8c498662 0x141427e4c5d9162 0xffc3dd85e889fb))) (q (q (w 0x24b447a83350736 0xdcc20d89a9131a 0x1fec333875f1312 0xa5422389490d6e) (w 0x12bc458845718f6 0xe6e4c78a19098a 0x22c21ffc90b0b41 0xc0462448f5946e)) (q (w 0x2b42485c75f1162 0x26a6192892d9676 0x23d41f5890b061a 0x3126458875f18ba) (w 0x24045b583d511e9 0x141c1cd85910d6e 0x28642698c49167a 0x12bc148898f0aee)))))) (q (q (q (q (q (w 0x1adc1ea85608737 0x111c4c4859314ce 0x24041ea89328ac3 0xbbc0478625087e) (w 0x1584260811712aa 0xa442bb822b0596 0x130c1ea86ac8ac3 0x164c4858a670d6e)) (q (w 0x1d7c45884471312 0x293c481855c8d5b 0x215428188d70986 0x28c00a800f18f6) (w 0x23d41ea8ad70662 0xa4435684c1022e 0x235a356c4af1162 0x14b40d7853717ce))) (q (q (w 0x2e32481c367070e 0x45c5bc885f035e 0x198426088f508fa 0x18bc47889031312) (w 0x141c2c886c10d7e 0x2cbc3568b3d09a2 0x15dc148839b0ac2 0x12bc4c7875f1162)) (q (w 0x8ac21588808ac3 0x2cfc359442b8522 0x64c46b855d1716 0x14b429888cd0986) (w 0x1ab64c78383071a 0x31ec59e812b0761 0xcfc00a80a30a02 0x1ab418689f10692)))) (q (q (q (w 0x2d84109842b165e 0x15dc1ea83eb17c6 0x1d7c45884bb11ea 0x15841de84af131e) (w 0xd8c4c4439b8736 0x1cfc14889448763 0x1f72215c119095a 0x2b043ee4561945e)) (q (w 0x134c0c184470762 0x1ab439e847e8d5b 0x10dc42146ad8736 0x212c1cd86ad1362) (w 0x12b43c346ad8736 0x1d4a39ec1190e7e 0x10ac3a94787895a 0x10ae0008799095a))) (q (q (w 0x10743a7832f15b9 0xe6c2698001095a 0xe9457b48d78d5a 0x235e35688d70736) (w 0xb1416d8c4f057d 0x18a44528b4e9207 0xffc45a82ef0892 0x250c11082251206)) (q (w 0x1d0c39d87530aee 0x45c256842b0522 0x1cf446b84c10002 0x60c2b043ff8d5a) (w 0x111c4c484df14ae 0x14e426288fa8857 0x1f7428389128ac3 0x22bc3f28c270fc2))))) (q (q (q (q (w 0x22ba356c3d507d6 0x210c52b83eb09be 0x1ab410e48b5878e 0x10ac45a84d30306) (w 0xe6c1ff83c7077a 0x305c2bb8786843b 0x23541e588468857 0x8741ff84d3065e)) (q (w 0x291448946ad8736 0x107428387cf0ac2 0x186421583ff077a 0x1ab43e5441d843a) (w 0x330a20ec21d083a 0x8843cc86b31206 0x10944a2855d0426 0x12b414887530dca))) (q (q (w 0x2bd41ea84c30002 0xf34215841d1086 0x8741cd83ff0e7a 0x1bcc25686e4843b) (w 0x1cfc25487888737 0x20cc48441198232 0x108c262857711fa 0x118c41a43ff94ca)) (q (w 0x143449c8ac9066e 0x1adc3fd88f309de 0xa4416a82d90b22 0x263421484010b42) (w 0x108c28384c507fe 0x23f444e81830a72 0x25ac53285770232 0x2e221ffc4d3043a)))) (q (q (q (w 0x240440684f104d2 0x153c35086a50ff6 0x14e42118507098a 0x134c1ff83bd0306) (w 0x46447e889d12d6 0x9a610e8a650aee 0x212c1ffc3651311 0x2044376441d9152)) (q (w 0x7f40fa44259046 0x168417484248853 0x14d429b81af1a0e 0x55c4bc88090a5a) (w 0x1fec462898911c2 0x1ae414a830f0c5e 0x31e41d986c10d6e 0x111c22b83ff1036))) (q (q (w 0x23f408c853f113a 0x1e6c2548740884b 0x7f44bc82cb1836 0x18bc179885f05de) (w 0x45c14885910d82 0x134428384250982 0x23f444e841d0846 0x29942bb81190a7e)) (q (w 0x2272134c21d04d2 0x2a6220ec53f1312 0x21b42808c790a0a 0xcac08c853f1676) (w 0x1adc20e889d11fa 0x130c1ea855d1202 0x299444e8183142e 0x109610e841d11fa))))))) (q (q (q (q (q (q (w 0x84c37a84a90dc9 0x164435f88f10aaa 0x109421185070522 0x9a41de83cd078e) (w 0x46453288fd0aee 0x23c2e2421d843a 0x15d42b6822104e2 0x1a64518880d0b26)) (q (w 0x31ec14a84470d3a 0xd4449c84af08ae 0x2b2c10e83f108fe 0xc1c52484c3099e) (w 0x8741f88a19138e 0x9a41d88aca84d3 0x8741f8847f11da 0x1096148873c84d3))) (q (q (w 0x147a231ca3d1161 0x53c26182730c22 0xd2c1a08b8709f2 0x88436f869c8697) (w 0x104c261856d0a3e 0xe6a254c3ef14aa 0x1f2c445821300a6 0xc341a0834b109a)) (q (w 0xd8c4e983950952 0x14e4148846306a2 0x2354458821d0002 0x111c13486190e7a) (w 0x4cc38f434b8976 0x45c40889c90736 0xc844f08ad08953 0x143646a88b1061a)))) (q (q (q (w 0x22c428683030c2d 0x146c1cd450d91aa 0x259c40081fd0426 0x130c28687cb129e) (w 0x18ac47988f11272 0xd441b184a90c4a 0x14e42608463022e 0xa4400084ad1162)) (q (w 0x2fcc38f44a98e7a 0x204444081290f32 0x84c4b786ab0c5e 0xf34457839b07de) (w 0x12b414884a9077a 0x1cf430c834b0002 0x87413488b111aa 0xd2e1ca862684d3))) (q (q (w 0x210c533898911e9 0x9a410e83f111da 0x210c68c8462872b 0xe5445888d5074a) (w 0x1402134c21d04d2 0x20342ca85050022 0x130c49c832b0d32 0xcac67a8add06a2)) (q (w 0xe5622884471152 0x8244b98057018d 0x108c267888b1492 0x115463c8295072a) (w 0x23f4223845708a2 0x25ac10e81190a7e 0x23f44258269113a 0x15ba1cac269113a))))) (q (q (q (q (w 0xa4413885910442 0x1aac3528a31101a 0x133c29c85070a9e 0xfb40478a170846) (w 0xf1c45788191312 0x23f44b58395077a 0x9a444e81190a7e 0x130c5244395843a)) (q (w 0x252435b87fb0cce 0xa54211830f086e 0xffc63c88a90766 0x464223845708a2) (w 0x23f429f8395043a 0x22744258269113a 0x28da08cc26911fa 0xf1c457841d07da))) (q (q (w 0x227447e853f0232 0x12ba08cc21d04d2 0x13f42c8421d8522 0x1b34518880d04e6) (w 0x110c567808f0da2 0x12bc08c8487064a 0x2cf2134c5771432 0x286410e8269131a)) (q (w 0x26244c7848709a6 0x46424a8497061a 0x24a449d42698ebe 0x88411586c7165e) (w 0x130c2ae892f1202 0x11dc23c808f1136 0x121c21e844307aa 0x125c3af8989095e)))) (q (q (q (w 0x87419381190aee 0x1d7c4c7830d04d2 0x87608c8495092e 0x46410e84b31095) (w 0x9c44fd8590843b 0x1a4c3fd8a310d6e 0xa4428384c309de 0xc3c1928b3d1492)) (q (w 0x12bc4c4830d0fda 0x125c4be808f092a 0x8741f888ed0232 0x2624327830c84d3) (w 0x87413483f111da 0x87608c8495092e 0x87610e84b70231 0x126439684ad0e3d))) (q (q (w 0x1092134c21d0232 0x14e45554395843a 0x2bd42c886190d72 0x121c3e584d10a0e) (w 0x87408c842b1162 0x14e4282891e8737 0x26c4269861909f2 0x10ac1ca839b0642)) (q (w 0xc3445888a7090e 0x46424a849711aa 0xb6c4884395843a 0xe9625981188737) (w 0x11dc52484c30735 0x121c19083b306a2 0x235418688b1114e 0xe541348495092e)))))) (q (q (q (q (q (w 0x9a608c821d0a72 0x235418683231161 0x87408c8495092e 0x133c52484770766) (w 0x229c24a861904d2 0xe54458811911aa 0xda42994269843a 0x46446a849504d2)) (q (w 0x212a10ec21d1162 0x87444e88fd074a 0x2924584889a84d3 0xf2c4c84395935a) (w 0x46413483c70962 0x87429f88fd113a 0xc1c1f789c68233 0x9a6226870e843b))) (q (q (w 0xf21cdca851391 0xe96036807303a2 0x1baa1ffcb670fd9 0x148a20ec7850752) (w 0x30f43d144238a72 0x97404644258e4e 0x14b2215c0b7017a 0x464413438d871a)) (q (w 0x11e64b287d688c7 0x46446288d308e2 0x12b608c8afa8953 0x12be009800f0885) (w 0x12c6091811d0dc5 0x13f63c680910e2d 0x29d2286ccef0e91 0x1bb41098091051e)))) (q (q (q (w 0x45c09881330e16 0xf544df45338232 0x14fe16584ac8a6b 0x12a60478a5b0951) (w 0x20822b0c1191505 0x474397456f8232 0x48438045c58e92 0x2fc415789648c23)) (q (w 0x1a6c32886c70a46 0x14e44e7881f104e 0xb2c23c42af8232 0x4645928c648c2f) (w 0x1862064c0c90c33 0x1862313c2cb1916 0x137c604464f8596 0x193e069864e8d33))) (q (q (w 0x1a7608c81571725 0xaba355c2cb19c1 0x2314355875106ae 0xabe08c848713c6) (w 0x19ba355c8ed1599 0x193c157466f8232 0xccc4d142af890e 0x281430b464f93ca)) (q (w 0xabe08c8487055e 0x1caa064c2d10191 0x32431788c50c9e 0x1eec24385a713c6) (w 0xb2c3de875d0f4e 0x121c31346178232 0x2794199859c8c4f 0x193e3ee87b10eca))))) (q (q (q (q (w 0xc4c34384cb0ccd 0x1fcc3f889a30b72 0x121c572864f0a0e 0x2882327c53d09b6) (w 0x1ab608c8a51154a 0x16042bf806f0c9d 0x18642d285a301a6 0x18bc28c8557090e)) (q (w 0x25c44f188c50b4e 0x189c165811910d2 0x9ca30bc2af0c2e 0xd8230cc29302aa) (w 0x4fc3ea86430626 0x14dc29e858115aa 0x16942d182fd0782 0x23143298ae51346))) (q (q (w 0x169c4f1881f0c5e 0x1f443d58519090e 0x46416587b90ec2 0x1842157c2af0c2e) (w 0xd5c49c42fd823a 0x1d1409186f08627 0x185e193886c8c23 0x249a313c4df17a5)) (q (w 0x8241764643814e 0x1ace26689a88c9f 0x1f8235cc6670e9d 0x14d63de88ed0a6a) (w 0x2012366ca8505e5 0x29dc3fb46d18232 0x130c18946df8232 0x1d7e4798a490e7b)))) (q (q (q (w 0x109433786c707aa 0x1e5c3d1872705b6 0x1e1e08c8a96884b 0x1e6608c8a85152d) (w 0x1f2e08c85cf0fed 0xbf438181270e3d 0x1cac4df873685fb 0x278c4698471018a)) (q (w 0x1fc61ea81190a1a 0xd5c29c8c9513c5 0x64c4b082db0e6e 0x1f2c0fe80e1173e) (w 0x1b7e08c87990dbe 0x1f2e25984a313aa 0x1f2c267885b0dbd 0x121c15784250946))) (q (q (w 0x1fc451b442585fa 0x4645028ce08dbf 0x278c25489fc8f97 0x1b2439b44a98232) (w 0x46425684a9018a 0x109422b86de8953 0x281461e4425890e 0x1b2608c811d0ea2)) (q (w 0x26fc34b8575105d 0x1cdc1ab89e319fa 0x1b2608c86c90e56 0x1c9c189890f1879) (w 0x1c9236fc7970f46 0x12a416d886b10c2 0x1b7c65886c90232 0x15b4261808f0442)))))))) (q (q (q (q (q (w 0x10544d6845112fa 0x109418583070816 0x1d0220ac2af090e 0x12d451b83d50b5e) (w 0x109608c82af0e4e 0x7f43768cc90221 0x169c40283d30bbe 0xb6c3cb8741018a)) (q (w 0x1d02254c1190e4e 0xe2c1c984a9023a 0x12a615787270946 0x12a225ac40b0db5) (w 0x255a212c4b5084a 0x12bc6568b8b0412 0xe2c2988a410326 0x233425c80c70726))) (q (q (w 0x128c1c88385084a 0x46420a8bd5096a 0x4743a4438b8966 0x121c50284788727) (w 0x4641c5872f05b6 0x31c1c98694882b 0x128c1c88385119a 0x1cbc16d8415096a)) (q (w 0x2f54157838b0f36 0x55c37540c78232 0x8ec0ba438b8df6 0xe465f28ad682eb) (w 0xafa1c9c1190c05 0x2e820bac2c102ea 0x5bc53e4415847a 0x128e01b81b2884b)))) (q (q (q (w 0x12a60b880a7133d 0x121c3cb89bf0f45 0x167c4f68aee896b 0x23c434d86c70626) (w 0x11bc16c8673113e 0x46429c83570cde 0x128461286aa8973 0x12e41ea85af893e)) (q (w 0x121c3cf87970f46 0x234c33f460389ce 0x1f2c16289e3057e 0x202c4d1467f8232) (w 0x234c462862508e2 0x1d9c3ef89e3104e 0xccc33f89bf0f66 0x121c26f856713ca))) (q (q (w 0x2ff2355c11907aa 0x21a41108ad10b7a 0x1ef43c2867f13ca 0x2792364c119090e) (w 0x1f8236dc4b31352 0x1aac2d744b98972 0x12e436d86ab89be 0xf5427384870d92)) (q (w 0x12a424f86ab1492 0x12a615780c70c06 0x148225cc33110f1 0x140a301c7c11952) (w 0x2c32355c33102de 0x310423c46c98662 0x278c34b88c50a42 0x121c36d84c30ace))))) (q (q (q (q (w 0x1f4c2d787d70a72 0xabc254879b0232 0x27d422144a9818e 0x30944f283270cfe) (w 0x121c3de8cb70f0a 0xb5453445af8232 0x268c5f589cb05b2 0x141c148833308e2)) (q (w 0x231431286a10d6e 0x1f9c3c889e511a6 0x209c58187670fbe 0x14344df853513c6) (w 0x12d4243885b0b5e 0x133c4d68a4907aa 0x46415780c70952 0x18f430c8a8088e3))) (q (q (w 0x15fc1df808f08f2 0x1e2422188c50b7a 0x278c4348a0d13a2 0x1f443d5885b064e) (w 0x141c3eb85390ec2 0x30944f281190666 0x1f543e984cf090e 0xabc23887b90f36)) (q (w 0x18f2238c4a9018e 0x141c4b38641139a 0x1e84128857f0b32 0x1adc35689a3199e) (w 0x234c46286250d42 0x1e0414889e3104e 0x1e543ce87590f3e 0x279419986430232)))) (q (q (q (w 0x121c24f84a1184a 0x1e5c238879f018e 0x7f45cf4479855e 0x28dc2b38b1e8953) (w 0x28da25ac1af057a 0x3bc5bc82c30ace 0x128434c8989096a 0x3be23881af018e)) (q (w 0x309435944b588f2 0xe562668627072a 0x824286c50717d5 0x1d743df8cb71346) (w 0x278c46287bb0f4e 0x209c35b86a10c4a 0x141c20e45358232 0x11ac30b8cae8b5f))) (w 0x173c1b5889b0986 0x464434897108e2 0x8d7 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1753174),(2,1805979736741134346),(19,7969898751338826875028),(35,79170139185167),(39,193138595101796551330933891082),(55,133606435250206),(65,10183021592041931055122),(68,65289853400927223210492040),(79,14462634693044667080722),(99,8966113035201688486044),(100,1094425293093298205),(106,222849156487367541195838472202),(112,11677712430),(119,73450397984372232077926575),(121,14832607381),(126,1058466322915647630),(130,1914089222441812010),(132,252569993078390027148044066850),(133,1053956124741918895),(140,95),(141,3948013102772724670481),(143,8486484108109022879815),(146,102265050865722),(159,14905419600110310195234),(172,1657384043480326221),(173,1324114368627277863),(174,411078048925814595148352666896638757109794),(176,96768768680078),(177,100617126535310),(179,1040455771018895529),(180,127008761233577),(186,73450656103665879947215002),(193,127008761372879),(208,11585037196439035527179),(209,19949416053143706691321866),(210,10994736874783114616842),(211,10994736881380184383498),(216,197369316966448),(218,1053944579802652841),(224,34714767381633774185717547384786136761868587696162),(230,113813010899089),(233,129206173704365),(236,1941645),(246,166029410197518),(248,7674777890848593273003),(269,11879694480),(270,8966171583096624423118),(280,11289668611578937106450),(281,11289920813158069854226),(282,11289920815357093109778),(300,133605830852786),(308,927825092095434830),(315,12416606375),(336,120960977158219),(343,1094496220117319739),(347,423370803921633306),(358,16617256657240110539194005292897812511),(370,113811735838895),(382,10470228001),(383,101167352119471),(393,1630361895557619791),(396,1468220762757857351),(397,1468229558850879559),(398,6775131975356348764950071230414920),(417,1094502817254269129),(419,8523422700980246069390),(421,963870386016411671),(425,247615514129579598823826194466),(429,12765628834200420605963),(430,12175256455500821782538),(431,12175328513094859710474),(432,6775141880085588885621298107613254),(451,129207784546474),(453,8486322008206566809616),(454,1058470171273437386),(455,53199082463666751791022216),(456,1040450275608232111),(457,303),(458,8966176092743699980445),(461,1441251946517495837),(462,14351864159359312584731),(463,58830449524778),(466,62871669612204502599975048),(468,202317119479825),(472,8412701705241391390923),(474,8670987648569557074094),(484,101167352037427),(489,355801964828901393),(497,7017998479299053705295269300813850),(498,127007553347729),(499,12470512451469814947858),(500,12470512453668838203410),(511,601708682971479263127449272524),(515,4243174508307478405146),(518,133605831123122),(520,8412701705241055789210),(522,1094492919501873327),(523,1094498968896454834),(526,13577731479838690967606),(527,117572279005929654859350026),(529,199018785882154),(530,127005405601937),(532,96218677297201),(533,65289816399338940839149704),(557,111838699131638170830815314),(560,1032515441575013017177448480794),(561,413),(563,1020159310126485702345331540002),(565,330792680576967627842081294420812509929519),(568,8966171583646313144526),(572,73450397984372232077918299),(589,1026942225773822109),(593,8633859946850014077069),(594,827014676888993628745944915982),(595,8929278094399113904282),(596,11745443889),(597,100949106358957323512569887),(598,100059584921630),(599,14497276047),(600,85771570913311),(602,73450397984372232077828187),(604,127558852731055),(611,194620672491619),(612,194621209362531),(613,194621209395299),(615,15705358563),(616,16242229475),(617,16242262243),(633,14698537165),(635,1089991520709894349),(638,1031424380426772503),(645,1089990971020722319),(646,13873608924721398087728),(649,15638249672),(650,15638249640),(651,15638003880),(653,896331460222980056011221336171),(665,56220991170780567198687263),(666,69520835506105260832260143),(671,100059517812766),(672,1067481765285863566),(673,12322888959833724805134),(674,15906472108),(675,1026940026079535257),(677,51681006313504),(688,3959816224),(690,27506272499040244306853919),(695,347),(705,2089320948200596116642836349575182),(706,16443408564),(717,1630397080600928354),(718,32946327961798488759795746),(723,3539038),(724,1751936541212688394),(725,117570471175457090184601610),(726,1769950939722170378),(727,13577731479838690959414),(728,14315123789751604543522),(729,2312442300355490579888528234397714),(730,1823994135250616330),(731,1842008533760098314),(732,15089887040847405711394),(733,467996951341241270804879163528),(734,3449143),(735,468418345470132256),(736,3514655),(737,3547451),(738,119857237147681),(739,14430126223),(740,3481873),(741,3514641),(743,51680737878048),(744,113811266068646),(746,3383583),(748,26296202859679909463449626),(749,2914918847612801204241),(750,15638143153),(751,3547423),(752,3318049),(753,14499591230488700059682),(754,202317321011248),(755,14794739135668052885538),(756,30226318708691662164000839),(757,3187043),(758,133606032556210),(759,3186983),(761,4317029045194266574882),(762,3186987),(763,2028404386283927211470834052096027),(765,3350827),(766,1089990971021189270),(767,8966158060200966676649),(769,13356496664934795034666),(770,3948026603128125538351),(771,3547439),(772,4243233078744483151910),(775,3383607),(776,113259361976353),(777,16624574905800796888285198),(779,1026938926232314009),(780,1396172513025007638),(781,423371354281492506),(782,67133518563449852033142546417290903586),(783,122406174417886809864421391),(784,599233709292125307270466224332),(785,10551929453568162258970),(787,1892581),(790,157783677075488),(791,3547457),(792,8707921672962785788108),(793,1094477526137757862),(794,3187015),(795,14647165200672710262850),(796,3285347),(797,14942313105852063088706),(798,15052993570294320398402),(799,111611974123661),(800,1842027226665984034),(801,118761685852343),(803,127005875183673),(804,15638077608),(805,1094498966547349654),(807,175925887434799),(808,3514715),(809,3514703),(812,3318109),(813,133055471337683),(814,52174511276858908223245567086349860904),(816,1058470170937868475),(817,4219253764885110406635521900691482),(818,3449175),(819,196819494387782),(822,1040432681274704047),(823,3948017612972844769340),(824,133605830893746),(826,11437373169657520209951),(827,247616118703174372530829410332),(828,396364600662482975),(830,14942313108601580388418),(832,163425616602537183590800834570),(833,100949254004974105169363023),(836,118761684787223),(837,111829881547431942942285874),(838,10551947470165694996502),(839,12282306713),(840,1040455771153162409),(842,51681073422368),(843,3416427),(845,3481963),(846,463901001343385614),(847,8929264583050610270409),(849,463919143285162009),(851,8966176092744169619654),(852,4243233078744483184682),(853,127008761372847),(855,828762946816860199),(856,3449203),(857,8966176092743364436169),(858,1040451374918820039),(860,1612415117013073950),(861,3088753),(862,282280554095039643588122443794),(865,114363102478407),(866,202317321011280),(868,127008761381079),(869,56631157784632),(870,1441251946517626912),(871,103916131229862),(872,4026925088),(873,32039412254177977467813898),(874,264949393987766175309473579026),(875,247615514018881117783834509330),(876,247615514129579597174357114890),(878,4243215057748501389391),(884,8375664079363223412878),(926,1630427866859266127),(938,118761685901462),(943,124830556947708862035353679),(950,1360181098931675150),(952,118210788794518),(953,13873608931871378169917),(955,166029410254886),(957,11807006180546168946720),(958,8966135553199758074039),(963,4026990624),(972,100065759166496),(1014,1094495120471548102),(1015,11678122033),(1017,196819561537571),(1018,1053962173465305230),(1020,11142049619144025038865),(1021,3383655),(1022,31435871780645295299624998),(1023,2629919),(1025,1364647868610920486),(1027,101167352037399),(1029,102816283074587),(1030,3449209),(1031,6863017558368784269427),(1033,1094503917638443206),(1034,1026940026482163865),(1035,3383599),(1036,8966144558749409992854),(1037,206715971493976),(1038,8486484160886587252763),(1039,3506270),(1042,423355959239426062),(1043,3383390),(1044,57180913598520),(1045,468422193693638681),(1046,206715971362841),(1048,423388948615282714),(1051,63777983365176),(1052,1058448728716075162),(1053,3481959),(1054,8929075414271926919334),(1055,63778587394136),(1056,133051376902172),(1057,1058466873409683663),(1058,7674566194725924225164),(1059,1040456873416392902),(1060,1094495670428688586),(1061,118761685909711),(1062,8412692695292820635790),(1063,184175177629744),(1064,56631157719088),(1065,129758144512043),(1066,1058448728514674830),(1067,11142297321521979711530),(1068,1094477526137757846),(1069,133605830910135),(1070,1094478076094898346),(1071,175925618925600),(1072,423369154989801494),(1073,1026938926433222798),(1074,1058439924568932382),(1075,101167351095319),(1076,3440734),(1077,100066027577372),(1079,10551947470165694996494),(1080,222109000056931),(1081,1040440377856114857),(1082,11142315338119512449038),(1083,1657373596508954672),(1084,127558852591791),(1085,113812742217870),(1086,63778923020382),(1087,170427993702438),(1088,175925820325936),(1089,1441184320109936669),(1090,208914457518133),(1091,202317387653161),(1092,175925887434793),(1094,2629947),(1095,247613398288011824690650169360),(1096,1044962122311065775),(1097,7969961814928823419033),(1098,55314591967526261657600136),(1099,3481935),(1100,1666395090153300018),(1101,129207784677578),(1104,3416379),(1105,12618090910408166268998),(1106,4021863132213474132002),(1107,1026942225773895887),(1108,1040449725382910154),(1109,34456821090472030252523530),(1110,3481903),(1111,125358554357967),(1113,6973711533059362496566),(1115,2629943),(1116,777500098112323837167787278395),(1117,199018786103370),(1118,129208119345182),(1119,3800452647788931833870),(1120,1540348726613663766),(1121,1040432131183337622),(1122,3416445),(1123,963869287847886934),(1124,14315123807345938333762),(1125,16309330098),(1126,1062978718233223343),(1127,1094504467595583658),(1128,3383631),(1129,3416411),(1132,1040432130981970062),(1133,8486484121853924925523),(1134,51680267993117),(1135,15089733922307694649371),(1136,196819494158374),(1137,28411823012470417455759374),(1138,1053905541636317214),(1139,1089999759597133854),(1140,116560246309013),(1141,66196252509633430609363084),(1143,1035930179346415643),(1144,3481969),(1147,127007553347726),(1148,1053962173465280654),(1151,51680335159311),(1154,12416630957),(1155,1053962723422486682),(1158,8486484158686758821927),(1162,3039543),(1163,103366643761203),(1164,21475270688),(1165,102816753819802),(1166,127007485984943),(1168,2213875032012842336282),(1169,247613398103517356855681761290),(1170,247607957051759260403119570954),(1173,3416435),(1174,8523413694331284431046),(1176,114363102060686),(1177,203417369329714),(1178,1053944579131490446),(1179,2150183021712667094620374800023562),(1180,199018786078794),(1181,208914927550524),(1182,108202661326189092844003375),(1183,31435871654542306642878486),(1184,1058466322848465038),(1187,175925551824928),(1189,109414243783225349371682914),(1190,936862535503691847),(1192,133606435258599),(1193,13651108582383788974135),(1196,103915594293390),(1197,96218677321870),(1198,11585073225236054728730),(1199,32644945066126123295170586),(1201,206723823108152),(1202,208914390679612),(1203,202317388111920),(1204,113812742348942),(1206,118211393167510),(1207,202317320814640),(1208,3449191),(1209,8412692696942356586638),(1210,129207314784410),(1211,1026942225773961431),(1213,14430126247),(1215,68915671633582329186009230),(1216,118761685573782),(1217,120410617782426),(1218,99517681959056),(1219,118211795796118),(1220,125358889951436),(1221,118211594543254),(1225,125359158419656),(1226,1693417237404647449),(1227,1693416687648833561),(1228,1914089222441615402),(1229,1914056233065988110),(1230,127248408100490533333819430),(1231,1094477526070509718),(1232,1094477526070542490),(1233,940931147612221364751787589666),(1234,127008761307319),(1235,1089973376687325334),(1237,1094495120471548054),(1239,1094498968963555482),(1241,1711543786435682336),(1242,10551929440923711389721),(1243,1094498968359362743),(1244,133056142303399),(1245,63228227551288),(1246,14315123789751940145186),(1247,481935743771099215),(1248,1053945129088696474),(1249,127007620407462),(1250,1099011915513651410),(1251,8634067138824709456076),(1252,175925618802717),(1253,14942272563556993196059),(1254,202317119479885),(1255,3473502),(1256,58830852178000),(1257,125358889861273),(1258,127008090284215),(1259,86441664356061815668711446),(1260,68916704768358342830153928),(1261,1099011914171326642),(1262,936845490254913676),(1263,3652689537967054798858),(1264,114363102445735),(1265,3407966),(1266,125359158263965),(1267,58830180974640),(1268,14955417426364607916704153666395979791),(1269,824256049930616982),(1270,24696946729),(1271,1099011914909311159),(1273,134156727762995),(1275,486432744248049696),(1276,409871001766641678),(1278,423355959239458838),(1279,102815746965565),(1280,3468343687822224572433),(1281,423371354281426970),(1283,120960976511003),(1284,8006855317920656318642),(1285,3468397745861227175958),(1286,63778922938460),(1287,8670811983992618975386),(1288,2028466291749552967052931537059858),(1289,129206576603341),(1290,1058448728514674833),(1291,1040450275608510671),(1293,175925820325920),(1294,1414162721943052317),(1295,14905419600110645796898),(1296,1094503917571113162),(1297,3514711),(1298,8412557571909225906329),(1299,175925820260384),(1300,1612380482799722594),(1301,65289853522512868277403784),(1302,102816485294234),(1304,3547447),(1305,423386197420032025),(1306,10551893412126692425745),(1307,14497276114),(1308,1094503917369909463),(1309,1058471270986408136),(1310,13960339658),(1311,990910679237206161),(1313,1950088878576943126),(1315,8634058125577939419334),(1316,133605831114962),(1317,16617114724944771795730637837180223498),(1318,12349530290),(1320,8966176092744169717970),(1321,1526756559844163594),(1322,133605831155925),(1323,1058470171944542412),(1324,8929070911221921120426),(1326,113811198918822),(1327,109413689344166),(1328,12765664862997775114269),(1329,788225053955334286),(1331,129207314825421),(1333,247605539200129040543652315146),(1334,120410483581133),(1335,522480785271013458),(1336,842269349196734606),(1337,12765628834200219279389),(1339,51680737886240),(1340,129207783759947),(1341,927841582420713487),(1343,120411020517589),(1344,1842027227269890082),(1346,12215058489),(1347,127000640020519),(1348,12322906976431257542726),(1349,1058449279075868826),(1350,8966176092744169758924),(1351,73450729890642175456633005),(1352,86441664446142054620454934),(1353,103366643630131),(1354,8670987648019868516461),(1357,86441664338046867269173273),(1358,824254950418817166),(1359,103366642786331),(1360,544757697290793403921059741836),(1361,1089973376687399062),(1363,2744641),(1364,15369650290),(1366,1693555777816100905),(1367,208914994782300),(1368,8929206035155875651785),(1369,1666456668710273139),(1370,14905419605058649391138),(1371,1094504467595583690),(1372,972895730301067417),(1373,12322848430735546228806),(1374,14905419602859626168354),(1375,1040455770481934478),(1377,916177787583101432530488442964),(1378,166029410222094),(1379,1094478076094898330),(1380,1630361895557636173),(1381,133605361385687),(1383,208914927673436),(1384,127008761258150),(1385,16443408573),(1387,127008090284182),(1388,133053592027315),(1389,1089973926376063130),(1390,127008761389254),(1391,11437787517865735675935),(1392,226503153811488),(1393,1090000317138518221),(1394,21475319849),(1395,1914156850392956976),(1396,1914087023150121030),(1397,9003105606939157643476),(1398,133603213639863),(1399,526977238139502632),(1400,114363101438023),(1401,100065222270992),(1402,8929282601847367581903),(1404,1044962122311327951),(1406,1058470170803519662),(1407,1040445877025063113),(1408,10551929453568162258958),(1410,1058460275534569670),(1411,86441553801713007995387935),(1412,1026942225236975816),(1413,1666430276136091730),(1415,127007486197935),(1416,127558852665527),(1417,133055538471123),(1418,175925014822937),(1419,114363102470286),(1420,12618090910408166268950),(1421,119861331804371),(1422,109413152407694),(1423,8670987648019868377263),(1424,819754099772031030),(1425,7674741838959682371724),(1427,599233709697994210938191503560),(1428,1040428282691272873),(1429,66498447071048940483936400),(1430,128104850071694),(1432,118211460325521),(1433,127008761233447),(1434,1360178899908419598),(1435,8929264587446643253417),(1436,12212194965348715659298),(1437,118761685827751),(1440,233653402353738),(1441,103915862720668),(1442,103915862761628),(1443,8560262142083443261511),(1444,8412701699742960402574),(1445,127008761110694),(1446,1094498968359354550),(1448,1094498968963571890),(1449,202317388120111),(1450,2028404386888390116774549011972106),(1451,8966135553749580988598),(1452,8966144560948835467414),(1453,1040432681274695830),(1454,3468397745862233817119),(1455,25233760344),(1457,1040450824424702118),(1458,1040455773166624934),(1460,2089335797133173826439968242941962),(1462,100615380738087),(1463,1878064824006098994),(1464,423364756406353958),(1465,11437499272096421175334),(1466,125908511481958),(1467,6369444173129812637842476311650351),(1468,1058470169796755610),(1469,927825091356794911),(1470,15503999119),(1471,203421664567378),(1472,127008760971415),(1473,91276150149420264703877134),(1474,133055739773139),(1475,1040450824827379878),(1477,113259361722383),(1479,6937183316948720518830955654995990),(1480,792372905794208177751364730894),(1482,355810211233259542),(1483,12617969311018801094687),(1484,1441237646423883806),(1485,51681006338090),(1486,1089970077414260850),(1487,11812593834),(1488,118209782366383),(1489,133055739805907),(1490,98967590600734),(1491,100617260753049),(1492,1040445325658235025),(1493,1094503917571063974),(1494,1094503917638443174),(1495,102816753819818),(1496,101716571013289),(1497,121510666354899),(1498,837765749569536142),(1499,842269349196808334),(1500,833266548525547670),(1501,224308023312483),(1502,1693480468651868216),(1503,8966171564952333508777),(1504,6774904225824438227951665614864398),(1505,1058466322848276625),(1506,8929070911222122463386),(1507,133054732345422),(1508,133056611393645),(1509,133050571595792),(1510,7600878270131204579382),(1511,8486321992267675230262),(1512,833262699832221838),(1515,15704367134),(1516,127005405601934),(1517,8043744286519219970071),(1518,96768768680081),(1519,6899893028269067477022),(1520,96218677321873),(1521,125358554357905),(1522,11812593815),(1523,202317388111919),(1524,12064621012759039246370),(1525,13873608925271153901616),(1526,16617195854582279560451134474103775242),(1527,981843547941068830),(1528,12765628834750780792858),(1529,990912328639144093),(1530,15638143144),(1531,8412701704141611344079),(1532,1630361895557357615),(1533,1094503917571219657),(1534,170435509936178),(1535,127558852329623),(1536,13208386729564038815782),(1537,96768767614991),(1538,224308023345251),(1539,119860794867915),(1541,127008760987814),(1542,8707921672960638042284),(1543,114363102257303),(1544,129207784276138),(1545,133056342933609),(1546,128658296356969),(1548,13355924648408021327914),(1549,129205167063215),(1550,968375087236792473),(1551,1094498966815842487),(1552,1035941169831927838),(1553,13651113095330339184727),(1554,1026942225639727261),(1555,16242221173),(1556,1089970077414260853),(1557,124806650757288),(1558,8412557571359201657000),(1559,1089984369185931345),(1560,684626314170916880),(1561,206715971493944),(1562,7453326878976280207414),(1563,133056142106791),(1564,1099011914909573335),(1565,990912328102273181),(1566,208914390679581),(1567,68915671624569631903293594),(1569,8215084019594512124837349065744398),(1570,1062978719843836077),(1571,109413756493990),(1573,247613398103517356856889974818),(1574,842269899086995622),(1576,6863008500583537827867),(1577,12349530255),(1578,936862535504175246),(1579,100617059385486),(1580,968374535332282392),(1581,129207784317098),(1583,1040432681274720431),(1585,63228227584060),(1586,73448811005867911578877978),(1587,15680196381248863199246),(1588,129207314809039),(1589,133597777149982),(1590,127001244287006),(1591,7626473246008580983934069625913378),(1592,66498483964537087903039633),(1593,11437499272096421175318),(1594,68613513974664914764382374),(1595,111224274817874524841050146),(1598,1053941280395296874),(1599,927840490828922958),(1600,8486430115490425069607),(1601,981870484633411611),(1602,8486484121854260568154),(1603,13208332681419566997542),(1604,963853886832238615),(1606,8670996655768945770638),(1607,6862891406993494630427),(1608,963872585039691799),(1609,963870386016215063),(1611,1035926881885814886),(1612,747805852612901954708832616486),(1613,1040445877024915639),(1614,11437373169657520111647),(1615,8966176086146227331247),(1616,175925887361056),(1617,8412557571909225906326),(1618,851283145185796126),(1619,777516413555760094553181634604),(1620,128656685768782),(1622,62870562861605474578579596),(1623,126454038577185),(1624,1099011913835569335),(1625,481936842477142033),(1626,6937153602757642903437406078885910),(1627,113261912113209),(1628,819754099772031033),(1629,963849490866233359),(1630,127005942538393),(1631,129207784399023),(1632,14021182880059786469424),(1634,127008761110703),(1635,65289853400915678606860424),(1637,1026919682966642856),(1638,202317321003056),(1639,13872987473606244515896),(1640,7969745628951496261768),(1641,747786513489713412628992614414),(1642,927843781712404495),(1643,981883686357368922),(1644,127558852329543),(1645,810742502202146832),(1646,13872991999201607614520),(1647,6862837345655286128655),(1649,1094477526070509711),(1650,133605831155922),(1651,203417369329699),(1652,5801308944721869864786460504481814),(1653,13873041540993713373212),(1654,1049452525919731854),(1657,1040450275608486038),(1658,69823878775441777262977166),(1659,8966171588592034848951),(1660,8043618171433854951451),(1661,708167594684214036332414230550),(1663,1914121654074990606),(1664,810742502202245148),(1665,12322888959833657188366),(1666,1067482319471222954),(1668,1040455771018879144),(1669,1035945572240769113),(1670,15053070140284078719042),(1671,247610677356250354299502420008),(1672,824258249557745814),(1673,91277847339953085911261215),(1674,2312442299146564760276648040136722),(1675,109412029908202684592807978)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2563694 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa741738c43027d 0xb54283804d17d6 0x1e3c39f89a305b2 0x11ac3c187570f16) (w 0x128424385350412 0x231407089e50666 0x189440f85c113c6 0xe5441386b70d42)) (q (w 0x4640638471096a 0x14d6148899c88d7 0x19fe283815710d2 0x11ac3ee878d0ef2) (w 0x31c25a8471072a 0x190c4f243958232 0x8f4465846b984a 0xe5623c80c7072a))) (q (q (w 0x1f5223cc4c31005 0x3bc35987750cfe 0x11c40638c2513ca 0x1e24157879b0fa6) (w 0x11aa077c119072a 0xe5407780c70fa6 0x3be08c8868818f 0x464022821311c5)) (q (w 0xe5608c8a76855f 0x12c438f81290dc9 0x11ae25482f28253 0x1d42238c1191061) (w 0x309434f44a997de 0x88449044b193ca 0x5b45ad8285050e 0x43e08c810e896b)))) (q (q (q (w 0x10ba089c1190225 0x464088442f8232 0x45608c81148223 0x11ba239c11908e5) (w 0x464219446f8232 0x10d608c84348867 0x11d2218c1190861 0x4641d544758232)) (q (w 0xeb608c83ac8757 0xeba1d3c119074d 0x46441243af8232 0x19fe08c88e28c87) (w 0x26ea34cc11911b9 0x4644eb469f8232 0x1ace08c88608d5b 0x20da36dc1191465))) (q (q (w 0x46443e46df8232 0x169e08c85a68e5f 0x207a3bac11913c5 0x4644e747798232) (w 0xd8608c83608f97 0xada18ec1190639 0x4644fe42b78232 0x1fde08c8aba8fe3)) (q (w 0x2e6a070c11901c1 0x4644e848018232 0x182608c86089007 0x20fa402c11914dd) (w 0x46454d48098232 0x207e08c8bc09023 0x318a410c1191419 0x46430d48238232))))) (q (q (q (q (w 0x209608c8c648c37 0xe7a413c1191965 0x464302439f8232 0x20be08c89e68c0b) (w 0x11822a5c1190a95 0x46416644618232 0x1aa608c86a8859b 0x22fa418c11916e1)) (q (w 0x4642c148338232 0x20d608c88fe8b07 0x280241bc1191405 0x4645ae483f8232) (w 0x173e08c85ce90c3 0x101a34ac1190d29 0x46436544078232 0x21a608c8cb48d97))) (q (q (w 0x33a2436c11919f5 0x464414487d8232 0x222e08c88c09053 0x214244ec119171d) (w 0x46450548518232 0x46608c8a90913f 0x9e613c800f03f5 0x11d2458c00f18ad)) (q (w 0x15bc53948b58182 0x23060fb80e0917f 0x1cfa46aca230865 0x311a1a5cc930696) (w 0x7e407048d78032 0x1f32471c14f11bb 0x323a252c357094a 0x11ba476c10f0d1a)))) (q (q (q (w 0x11408948f386a2 0x23ee021811291eb 0x23d2285c00f0a15 0x1a241d648fd8bbe) (w 0x12c624c84b08d13 0x38247fc30f0759 0xa1c0fe89018cda 0x240e1788ca105de)) (q (w 0x1d52484c2150849 0x1341d64755814e 0x243e24389649217 0x30fa488c0c30221) (w 0x5dc0f3491381ae 0xc40bb8b54923f 0x4440f581e900ee 0x9342ef86070226))) (q (q (w 0x57648f815c9243 0x18bc179892105e1 0x18bc3038b90923f 0x249e2ef85a69243) (w 0x178409f4929822a 0x118c31784668bc3 0x1d4a233c2cb0b4e 0xd3a497c6ff0246)) (q (w 0x2fac2828c130652 0x1b1c4d182e905ce 0x118c31786a10d6e 0x12cc19980290b4e) (w 0x47439c89e5096e 0x1ed43f187e50ea6 0x250e49784870ed2 0x251639c811d0ea5)))))) (q (q (q (q (q (w 0xbb44a4c4630c49 0x4c28087e8929f 0x2c403686cb0022 0xb1416d873901fe) (w 0x2556223894905da 0x191e14886470f25 0x17cc1b283c10f85 0x1a842aa85511792)) (q (w 0x1da43da880908c6 0x274c2238955053a 0x1fa24abc5070fca 0xe5c4aa89570c8e) (w 0x45c26085dd13a6 0x2512323c7e51286 0x274c32389458072 0x1f9408b89430982))) (q (q (w 0x1f944a289d28c8f 0x45c260864713ba 0x304c2a846479286 0x177423185010d42) (w 0x7c008801300ea 0x76442281d90a6e 0x45c4a184c10c8e 0x211646287748c8f)) (q (w 0x20da4a2c4630d41 0x64c3d289558596 0x3043188c1101ae 0x14040c6864892af) (w 0x5c482895709a2 0x2fc05b80a1002a 0x1db24abc087003e 0x2b643bf82c3009a)))) (q (q (q (w 0xa940c08855102e 0xbb45ce82e10c4a 0x19c05f828704b6 0x3dc16281d500ca) (w 0x3fa0eac08701f2 0x75e2a281d903ae 0x1fac04381d512ae 0x1d4c08e882f0e72)) (q (w 0xf3c5f183cd0f86 0x45c32383bd0976 0x304a0eac7e51286 0x255c3f58803084a) (w 0x47439c808703ae 0xf3c5f183cd0ea6 0x38408b83bd0976 0x250c0ea81fd0412))) (q (q (w 0x10943f441d98fca 0x76426084470d96 0x38417581fd022e 0x7660ea89430412) (w 0xe407b80b100e9 0x255e26089d30c8f 0x96c5ce806517a1 0x3e40338037017e)) (q (w 0x12ec5f1808701ee 0x1d4c08e873912ae 0x7f410480e103b2 0x250c08b87e503aa) (w 0x4843a941d5925e 0x7560ea871d03b3 0x1fe2497c19d056d 0x5ac42a420b8416))))) (q (q (q (q (w 0x250e46984748ff3 0xa0a487c2c5121d 0xf74238495782d6 0x25ae1de83a692c3) (w 0xdaa4bcc3dd08e9 0x7c40d9497d870a 0x25e20f8c1c706de 0x7ec070498d86a2)) (q (w 0x7140df82b4931f 0x195647e86549323 0x166a47ec10d0869 0x6d4070459b8d2e) (w 0x26762318ae0836b 0x10d24d4c0430221 0xa1c4ce49ad87ba 0x21b4476879a9363))) (q (q (w 0x14b41c1863090db 0x26ee35880ee91db 0x25142aa49cf8abe 0x275e0d7846a93a3) (w 0x22924f1c31509dd 0x24c21849e785aa 0x288c3bc4093889a 0x27d6109855293e3)) (q (w 0x1f2c4ce88f110ed 0x32624680c890ef 0x298a4fdc22b0d65 0x4844da49fd8356) (w 0x28064f88434936b 0x1682501ca310b4d 0x2743f84a05908a 0x45421683ae9417)))) (q (q (q (w 0x8244ce4a0d8ca6 0x129625283aa9433 0xf74517cb6f0ee9 0x11d41ad8bec9467) (w 0xc44469848b0912 0xd5c2b28775137e 0x137426b88048623 0x4e409e85249483)) (q (w 0x290417a8310948b 0x1a5c52283dd0aca 0x452188c3570eea 0xe8c21a4565809a) (w 0x30da1d1c475022a 0x1f2a520ca150476 0xa1c3c34a4f912e 0x298e4eb80e094b7))) (q (q (w 0x2996028801f00e5 0x31c24ccc9990f95 0x28444a4a698942 0x23c3f84025804a) (w 0x29be3ff810e912b 0x29d60a181470431 0x281253bc69b0f95 0x343c2904a058a72)) (q (w 0x23fc2804a7d9272 0x2a0e41a827291ff 0x13c4548c83b0f95 0x2a6603c85b2952f) (w 0xbbc137827305aa 0x844106862f1462 0x16ca54dc99d0b4e 0x156c23a4aa58492))))))) (q (q (q (q (q (q (w 0x29722adc3571832 0xa443c34aab82de 0x26661ab89989577 0x2722560ca0304dd) (w 0x249c08849c99292 0x2b561b38c3a959b 0x2b6616f82dd0299 0xf74570c35708e9)) (q (w 0x1e243c2879115ef 0x1d4457b875295f7 0x169257bc7450e92 0xdd41ae4b03908a) (w 0xb40cc8924961b 0x1de42e08111056a 0x1a0a492c7751142 0xefc31e4683949e))) (q (q (w 0x23543bc4b258782 0xb2c58148d5862e 0x2cbe2bb88209607 0x2cf6542834b0cfd) (w 0x2672441c11d1105 0xbba59fc1f503fa 0x47434c4a6f94de 0x2d564f8842e969f)) (q (w 0x1302292ca770a49 0x2f6c3a44a7793a6 0xee25aec8a30866 0xe2402983cd1646) (w 0x279401e4b6193a6 0xee4036832303a2 0xe141e68053003e 0xc8e1e68b610982)))) (q (q (q (w 0xc8c1c2c3cd1479 0x1d4c0ea8b008647 0x20e40704b618f26 0x2d9e34a80e09073) (w 0x1492521ca430b4d 0x15dc2af4b6b833a 0x2dc61658a0496df 0x23825c4c1931001)) (q (w 0x8ac15b4427884e 0x31cc45b8a1a856f 0x10d41fe83e8916f 0x249c4374b8d8866) (w 0x2e3e22686a290df 0x6bc0fb817f10a9 0xa941518cd69723 0x24fe283893e8547))) (q (q (w 0x23ea5c9c04d075d 0x82446e48fb8246 0x134433048dd83fa 0x1efc34587b68cc3) (w 0x1a2e3dc87c30f82 0x15425cdc20912dd 0xc5c4d64b9d97ae 0xf61c4803c935b)) (q (w 0xe2616082c50d29 0x25925e0c04d0e9d 0x239c4e74bc9908a 0x14ba4e7c7530e9e) (w 0x8e46884bd1835e 0x2f5620783f497a7 0xf441e687bd0619 0x2fbe10a80e097db))))) (q (q (q (q (w 0x532604c3c30759 0x24e260bc1811236 0x10a40704c3786a2 0x10ca214cb9b12de) (w 0x2c5c51d4c41812a 0xe0c1dc4c43915e 0x30c465d4c478776 0x219c30d4c318086)) (q (w 0xf542174c498fe2 0x267a62bc30f189f 0x145a62ec019002e 0x318643985011386) (w 0x36a631ccf715d9 0xa140b28c2b05be 0x8244a74c65847a 0xb1463288b101c2))) (q (q (w 0x14ac42e82c3175e 0xa1c62e823d1282 0x5c46304c6595da 0xee41dd8c6518c6) (w 0x2bb460f8c5d047a 0x318e0088ce298c3 0x1404282844d1051 0x1edc1438c1f099e)) (q (w 0x2e3c3df4c658e1e 0x246c0e48c7f10e6 0x26d406089a1158e 0x38442f86250baa) (w 0x1d140908c6510aa 0x284053870f0f6e 0xa1c62e823d133e 0x1dda439cc6315da)))) (q (q (q (w 0x97c0c989ef08f2 0x130c3fe4479975e 0x31fc5478c1f058a 0x1efc143850708f2) (w 0x5940a78aed0412 0x21cc0b8816b01c2 0x1d1223ccc6318c2 0x30ac2f647fd96f6)) (q (w 0x8f44d081c9182e 0xa14563825b0302 0x313a0e4c23d04fe 0xfac4e345ed862e) (w 0xeb2439cbe3079a 0xf3c5f649c7877a 0x29a60998a68951f 0xc8a30bc3010c2d))) (q (q (w 0x4e449b4323826a 0x9e615d8278926f 0x2d72097c12f0c8d 0x6bc0fb46478836) (w 0xc16182861683ef 0x642157c123055d 0xca443c41918012 0x62402b8cec8653)) (q (w 0x185e1978879123a 0xeaa43cc2910e7d 0x20d464e42a18542 0xcac67a8b3a923b) (w 0x25aa5aecb6516fa 0x15d436f496b86a2 0xeb408f87c496cb 0x3084470411f894a)))))) (q (q (q (q (q (w 0x1f52252c7470e9e 0x2dee3e286f51a06 0x340a5c7c15f01c1 0x319c3e54bed949e) (w 0x307e0478642982f 0x1c2a092c2cb0249 0x34c3cb4c4f853e 0x2b82630c7450f72)) (q (w 0x6ac5cf4ae181a6 0x27ae0bf89ea98cb 0xeaa633c2471155 0x84c43b4c718ca6) (w 0x31ee148878098f3 0x2f2645cc330e9d 0x104c2c24c8f850e 0x32561488a1a8827))) (q (q (w 0x2672650c2130dc9 0xe543754cab853e 0x32d606e80f89967 0x1212661c317085d) (w 0x13d2242c483170a 0x14b25c2c0ef12e2 0x1d3a4bec4c112fa 0x10c2664c78f013a)) (q (w 0xfc1d74ce187aa 0x2e5c5e68cc899c7 0x10bc6108431085e 0x33a63f786d0979b) (w 0x16944d981c30b61 0x26ce17882ef02f2 0xc4676c1b9126d 0x1c0a677c2b30562)))) (q (q (q (w 0xa1c60e8cf1853e 0x85410b8ba499eb 0x7da5efcbdf19ef 0x315c2804cfb80a2) (w 0x1d4c2ba85050ada 0x11344cb89951052 0x1adc3bc8a230e8e 0xe0433b499588c6)) (q (w 0xbf416e8bde98af 0x2f7e0a18bde99fb 0xa5413980ad0d95 0x7e40a7816b0e7e) (w 0x1c0c02880ef0b7a 0x1d3a681c4250e9e 0xd2c05686ab0d96 0x1cfc269828f0d66))) (q (q (w 0x1c0c11082370476 0x1d3a683cd0319ee 0x1544473850509f6 0x1f2c34b88f10a42) (w 0x239e3a884d30eea 0x265620b8995099d 0x20bc3a283bd1661 0x1d2414f89951332)) (q (w 0x2f5c473817501ae 0x341c15e819303de 0x1d343a88d0303fa 0x239e67e8bdf0e06) (w 0x1cfc0a7828f1581 0xaf41108237142a 0x239c4328c1b19ee 0x33f438182ab03ba))))) (q (q (q (q (w 0xf403848e785fa 0xf340e6805514e2 0x26562bb8a04807b 0x1d444c9821d0ea6) (w 0x2b063a68be307a2 0x2b043a4848d1791 0x299460d875105b6 0x45c473803d0e3e)) (q (w 0x166e2cd8774807b 0x8ec2b582bd0986 0x16842ba85770ea6 0xb6c3a88bd7108a) (w 0x1dd44958b6e94cb 0x130c110823b0ea6 0x29944328c11057a 0x33dc10a82ab03ba))) (q (q (w 0x1b3c43c894e94cb 0x7be16281fd03de 0x144267816f03f5 0x16842bb87530ad6) (w 0x95416281ef108a 0x7be67b8bd704c6 0x285400f80150169 0x2994130825b03de)) (q (w 0x239c38f803d19ee 0x290462d403d822e 0x219460d8cf7057a 0x9c20f7c2ab03ba) (w 0x16f405a808f10f2 0x94c39f80ef003e 0x21408b8221046e 0x148c1a881cc84ab)))) (q (q (q (w 0x266434b874504c7 0x7bc5eb87510eea 0x1d2401e8bdf194a 0xaf415f819301ae) (w 0xf45ef8ca504aa 0x1442a0425591ce 0x2e940d4803703b6 0x7bc08b825519ee)) (q (w 0x7be01e8bdf194a 0x1b4212ac9f11631 0x2ba43e546cf9942 0x213c2a148658986) (w 0x474399484f8a0e 0x46c3c848e78e9a 0x1e4208dc7250dd6 0x141c2aa4947928e))) (q (q (w 0x1f2c44b83ae9483 0x2b061ab83aa94cb 0x2ba618b84c50ccd 0x3024282801d168d) (w 0x172444b83a900c2 0x7610983c311e2 0x18605e825d016d 0x1f0212ecc8319f1)) (q (w 0x170450645c9833a 0x2d1e0ce8836941b 0x47a5efc4c71009 0x88430d411f949e) (w 0x2b042a18c6a9823 0x320e09186ea98d7 0x1e22652c1230de9 0x2cb40704c5198a2)))))))) (q (q (q (q (q (q (q (w 0x33de60d80e0965b 0x1edc3dc8a330f85 0x1f14416871299f3 0x33f65c880e0905b) (w 0x340e3e5869b0a3d 0x21e235ccc210d71 0x250a683c86b023a 0xd5c3ba8779141a)) (q (w 0xf0c4fa4943809a 0x2836104855293eb 0x1f5c3e28ae90fa9 0x258454f8a2e8f8b) (w 0x1b410d4a9f87ba 0x11343814d0f83a2 0x13be2f484ee9a23 0x147a2f4c29f0e01))) (q (q (w 0x13c21bac37506fe 0x1b8268cc17d02ee 0x1b9437c812113a6 0x1a463488c0a9a37) (w 0x114e1f68453087d 0x13341928bfb1259 0x24b65e78790864b 0x3bc28e89711279)) (q (w 0xc5c52783af0d3a 0x2f3e0608acc927b 0x330a5fdc3f10b8d 0x259a68ec3d513e2) (w 0x30b41424945928a 0x149c29581da9a3f 0x3cc24c80f1148e 0x1641d984c10a06)))) (q (q (q (w 0x2840b880b70036 0x320c39f4059920a 0x2fac282832881e7 0x1adc36389a305d2) (w 0x1bdc23186250d42 0x48c57986e70dde 0x1be44f284870666 0xba45f541db8246)) (q (w 0x1a8435b86c71346 0xca628384630c4a 0xc8452389e11755 0x53c5d64527915e) (w 0x2e2c18981eb0dfa 0x1a1c26485270c22 0x2fac28285111502 0x1adc456869b05da))) (q (q (w 0x118c3e586250d42 0x1bec0ed80e10fde 0x2bcc4f283330652 0x1bdc37c86ef0dce) (w 0x127c25084870246 0x155c0948499194a 0xca652e80e083b7 0x149e22e83cb0981)) (q (w 0x3ea4f0c01f19a1 0x126c4214a4784c2 0xc0c64683ef01b2 0x320e06984748937) (w 0x11e23fcc0570ff1 0x4a44ce4cd18732 0xa1c4bf891b01ae 0x9ea690c1f903fa))))) (q (q (q (q (w 0x12141dd82bb002e 0x297402b839908f2 0x32bc655427b82d6 0x155460a86a90e32) (w 0x328c0508c0f077a 0x6a40c984630d42 0x15c0fc81fd14ba 0x11e43fc84d3134a)) (q (w 0x1c72655c16b0732 0x7544ce829f144a 0x348413d83511956 0x7e40fe8a5d0352) (w 0xe6423c805702d6 0x2674143827a944b 0x1d34354812306a2 0x1be43f287dd0fc2))) (q (q (w 0x7e40fe8a5d0326 0x134c4d2805702d6 0x28941cc84790ff2 0x71459c835c84f7) (w 0x1cd2512c4db06f2 0x135c262815d05ae 0x4dc0bb8a250a42 0x181c0f48831005e)) (q (w 0x9343e5869b0b4e 0x1bec1bd806282ef 0x34640bd8b0d06ba 0xf842db86d50c9a) (w 0x8842af856309ba 0x64c28e819f057a 0x1f2c41d81770272 0x267412687751256)))) (q (q (q (w 0x18e17b86d1058a 0x1bfc0bbc043123d 0x1f8c3b4817b8ea6 0x4a42d382f700c6) (w 0x5ee3da817a80c7 0x1b5415e83e11615 0x13143548d190326 0x1dd449587cb1076)) (q (w 0x67c0bb874e833f 0xb144ce824d0b4e 0x1f2c34d8a450da2 0xd744d4874286bb) (w 0x1bbc0cf86fa86bb 0x42d3817b06ba 0x1b44162899d049a 0x22ec3e5869b148a))) (q (q (w 0x35c000812900c6 0x1f2c34d845f0182 0x5740cf817a80c7 0x6dc65d84db05f6) (w 0x6cc0f485230a4a 0x93416282c10326 0x384133899d0da2 0x1a6c52285a70c0e)) (q (w 0x2f54595415d8f96 0x45c09484990902 0x12141a8836302ba 0x17042e5826700c6) (w 0x38426989a50ef2 0x8241cc847904f6 0x5da031c27b01c2 0x1d44091815d840e)))))) (q (q (q (q (q (w 0x1ecc3ef87670dfa 0x9ec07085a700c6 0xb4c5b48c9880c7 0x82416b85f90df6) (w 0x1b8c2da832f19d2 0x250437b86ef0dce 0x26401f80430092 0x170430380010222)) (q (w 0xaac3bc85a70fe2 0x4a4060851901c2 0x5de1b4848501ae 0x1b9438f82070d31) (w 0x121406b812902ee 0x9ec070806306d2 0x2da031c39908f2 0x196c24041778812))) (q (q (w 0x45c06b84990982 0xe920cfc39908f2 0x67c17e84f7003e 0xe6423c8053022e) (w 0x1c6a0cfc063079a 0x6ce3e68751136a 0xf341dc828711ad 0x382103c06300a6)) (q (w 0x18bc0fe885f02c6 0x14c0cf85a7133a 0x2742031c063040e 0x58e28283bd0412) (w 0x267408b80590251 0xaa44e9821b0412 0xa1c0c68baf185a 0x3c629852b050a)))) (q (q (q (w 0x23dc51e8b05000e 0x134c3fc80e102c6 0xcbc58889a509c2 0x1661cc847902e2) (w 0x58e02c818d0a29 0x1f443f18c230f8d 0x1bd20cfc4dd09ae 0xd2428942079132)) (q (w 0x58c62988d70772 0x21443ee416380b2 0x14dc506427b9476 0x9ec1858c2d188a) (w 0xee41de84d10796 0x118c35080e10412 0x1fe4526839908f2 0xeec0318c4706de))) (q (q (w 0x9ee02c8c5311ae 0x5140b281911945 0x58c10d827b0282 0x18c623836f0ff2) (w 0x58e62988d70776 0x25fc47c823714bd 0x59602b816b0ff2 0x322a0c8cca50e91)) (q (w 0x143437d421b8aee 0x754176821b0246 0x267431786a10d6e 0x9ee10485a708c6) (w 0x7e40d48145043d 0x15c0b58a5d02ca 0x59413d80e082cb 0xe6423c8163050e))))) (q (q (q (q (w 0x1faa02cc05900c6 0x30b20b1c7e9199a 0x13841418285031a 0x9ee58a871882cb) (w 0xb4e2d3862f0d46 0xc541bf8579111d 0x8244288be71036 0x1c3438e82d79146)) (q (w 0x16c16987130e22 0x1adc35087791446 0x1dd4495819f08c6 0x169c317827b00b2) (w 0x223a169c39900c6 0x8244288be706fe 0x1c44386844b0892 0x9ec1698b1506bb))) (q (q (w 0x1a842d3862f00b6 0x1dd4495819f08c6 0x9ee02c80630732 0xb4e226829f0d95) (w 0x1c4c386835d05ad 0x40ea8caf05a6 0x1adc495819f04f6 0x118c3ba8a230d42)) (q (w 0x38402c805b0ef2 0x9ee0318cd10732 0xc8c68781450431 0xb4e1e6813500e6) (w 0x164029827b003e 0x23dc1e6805884f7 0x9ee02c805304f6 0x7c460783091a3d)))) (q (q (q (w 0x2a7450a8a5d079a 0x14c538816b03f2 0x16613d805900c6 0x1a32031c15d0b4d) (w 0x24c20aeca1b0ffe 0x103c0bb41f1801e 0x9ee053898a82ef 0xf3c186800d02ed)) (q (w 0x10fc094877107a2 0xbf422b8117014a 0x2e8c21f42d791ce 0x239c26080a51326) (w 0x45c17e845705ae 0xd7442580c686bb 0xb5c26088e71326 0xd7608b82fd08ae))) (q (q (w 0x102c1ae83450855 0x1dc422b84c1087e 0xbf408b82d7014a 0x7c191807285af) (w 0x45c1a2c3cd00a6 0xd76473812905fa 0x1caa1b1c05101c1 0x5ac070435d86ba)) (q (w 0xe96262839e86f7 0x23021f0cbe501c1 0x1e1a26bc1fd0412 0x84c4ce44f7824a) (w 0x1de41de8c708a1b 0x50c4c245138982 0x14760528b5a8a2b 0x2a5a2e5cce5146d))))))) (q (q (q (q (q (q (w 0x6dc2d885eb0996 0x8e40708d010c0a 0x53c0b585070442 0xa0c393873504fe) (w 0x2bb465e80a10d1e 0x17a414c829d10d6 0x155c3908731050e 0x196e00a8b808c0b)) (q (w 0x5cc2c885f30aa1 0x13ec60588dd0a0a 0x20345be87290e42 0x1a8e31588f10c52) (w 0x53c0b88c9d0e49 0x1cb4225871f0d46 0x189430784470d92 0x1aa600c8cdc8d47))) (q (q (w 0x1a8c354896309f5 0xe3a351c629101a 0x135c371806b0396 0xbb408b81fd0426) (w 0x44005894905de 0x14439141cb8c0a 0x237410982090dc6 0x18140e5894905da)) (q (w 0x72c42d81248397 0x1aa629a80ee8c0b 0x1b265be816f157d 0x215439b85391289) (w 0x19d438f46d591ba 0x15ac25782210e5a 0x53c2ba84470daa 0x16f429a8c330b2a)))) (q (q (q (w 0x1cd428380ef101a 0x1c9443581250d92 0x1aa2302c1cb0c0a 0x49442d872502ae) (w 0x141c30280e10396 0x5c434882828397 0x13ec0c68c0a8d23 0x1aa413b86708d53)) (q (w 0x23a4132856a84ef 0x20ac38080bb011a 0xc0c56b85050e5a 0x644238add09f2) (w 0x1c94399814f0016 0x1cd432d869104ee 0xe3c371408d8396 0x23c442f83a9022e))) (q (q (w 0x99636086bf0c5e 0x1a8c05e811710bd 0x1654223844d0e02 0x624395872d04ca) (w 0xcbc19885050282 0x140c27d8c0b001a 0x1a444358277011a 0x72c39a8b7d0cb6)) (q (w 0x145a046c60501c2 0xeb20c7c34d031e 0xa0c43541cb949e 0x14144144265850e) (w 0x247458042778a02 0x18bc2ef8a3105e6 0x181602a872a869b 0x10a45cd816f0e45))))) (q (q (q (q (w 0x10042cf44298326 0x2a0431e857f0dbe 0x118c363862505da 0x17a465e886a8b3f) (w 0x143c2cf4671850e 0x167e23186a10aa2 0x15fc2c0833b1895 0x167c2a6872f1052)) (q (w 0x1c84398842906ea 0x148423186a10e52 0x27b429c87cb0d36 0x133c23186a10ce2) (w 0x23426185190a72 0x1b8c59286048853 0x84c46e86410e46 0x1cc42a88be70a9e))) (q (q (w 0x181628387290e42 0x18142ce85991111 0x30cc20183370b02 0x189439487210d96) (w 0x166623186b70d42 0x17a443580a104c9 0x199c278814f0b32 0x1cd428380ef12e2)) (q (w 0x130c2148737099a 0x19a45cb408d811a 0x166646e899c8853 0x12bc221801904ca) (w 0x54435859884cb 0x9962578265014e 0x494572859d0b41 0x210439487210e4e)))) (q (q (q (w 0x323c4ce4599811a 0x1b8c3208135003e 0x1c8439883c3164a 0x118c31289190e52) (w 0x144538838e8c0b 0x1b8c3918135003e 0x21dc63c81fd0412 0x994396844d0e02)) (q (w 0x21ac1a64671888e 0x181439546a38e4a 0x19c435180a100b2 0x1c0422485a70e3e) (w 0x111c132872d089a 0x1b1c14c85988c0b 0x181423184f70c4a 0x994396844b0892))) (q (q (w 0x166617e8265888e 0x21ac6198ad70e69 0x99422380a305ae 0x23423186b71082) (w 0x15242d042d78b32 0x702302c2ed0b33 0x163614c829d0b1a 0x18f4597837d0aa5)) (q (w 0xb541748a810b3a 0x16342c885110c0a 0xb5c396844b0892 0x189435086b70d8e) (w 0x1c84398884108c6 0x99404687390e52 0x118c35b8cea84cb 0xa1c2f4886b197a)))))) (q (q (q (q (q (w 0x1ce434f8265011a 0x1872046c265011a 0x34142974265848e 0x554213882885af) (w 0x28c428382930c32 0x187c43842938b4e 0x109e0ce887510ae 0x17ac30f869d0991)) (q (w 0x80410285b1027e 0x8060ce8bf9084e 0x9ac3c587831249 0x83c123813900f2) (w 0x1e1c41b861b0fe2 0x1bf2102c2cb0ac2 0x15f45ef420f8426 0xd5c2da86d70d0a))) (q (q (w 0x8e420b442786b2 0x4f460c87668afb 0x48c28645e98272 0x18760cc8aee8a1b) (w 0x53c1488a1b1535 0x1dfc44884fb0f26 0x200c10485051826 0x134c3f18769105e)) (q (w 0x19c62d3862f0a32 0x146c2bf8b250f85 0x19043bf86ff0e5e 0x7f410482130a9a) (w 0x14e43f187b50ed2 0x33143c9469d877a 0x1dfc34e8163072a 0x23c428c84d3009a)))) (q (q (q (w 0x75448c87cb0d36 0x1322351c5a70c5e 0x16d4342869d12ce 0x1a8c08880cd01a2) (w 0x14e43da87691232 0x18bc3bc85c103aa 0x1a6c18988f10b4e 0xf5c4df46a38f96)) (q (w 0x1a8c3a943d78912 0x1d4c09183d28d47 0x5bc50a87c30dfe 0x30426881af1556) (w 0x28621e9c1af0582 0xa7c38e46bf851e 0x1dfc38e81d91432 0x1b06104877e83b3))) (q (q (w 0x247c02683450f85 0x1ce4098875302f6 0x1da436086d105b6 0x1dfc3f287e30f6a) (w 0x5ee0ea85a703b2 0x1ce20ecc0f1017d 0x1ec23a46c185b6 0x1de432880cd0fe2)) (q (w 0x5400788548dab 0x1e4c050871c8dc7 0x7f44ce8291053e 0x1bfe0ea817b17ca) (w 0x1e4a388c29504e5 0x7f414382910cda 0xb2c0bd85610f0e 0x113462047218f4a))))) (q (q (q (q (w 0x1c9e10886bc8e47 0xe8e1ef80990745 0x1dea394c2531185 0xa440ea817b13ae) (w 0x1e4c28e871c8e5b 0xa1c0bd8291053e 0x6240bf85008a3b 0xf1e1e38b0482ff)) (q (w 0x7f40ea851d1339 0x293c544471d8f9e 0x6bc4dc81f48e63 0x1c8439ac443197e) (w 0x5ec0ea84b30dfe 0x1b0239bc71d0f9e 0x1dd446289650962 0x1f9424387370fd6))) (q (q (w 0x14743c346c18f9e 0x1f3c0ea873905b6 0x30bc09984c08a3b 0x134c0c18671077a) (w 0x1b043e781d50a32 0x1bfc39a47378a3a 0x1cdc3f5872102f6 0x1cd638e87cf03aa)) (q (w 0x35c5f98975164d 0x1a8c3e1473788aa 0x134c3f581830ce2 0x1f6460d87cf03aa) (w 0x1b0438e817b0e6e 0x1f943e787351312 0x14760ea87210a3a 0x1e1a351c1d50e41)))) (q (q (q (w 0xb143c9829103aa 0x5b463a8b5a8d83 0x32fc0d786ff0d82 0x32fc1e9817b0d46) (w 0x32521e9c17b0d46 0x7543c984630c4a 0x1a8c52d866c8d47 0x1a8e0bd81d50596)) (q (w 0x1fc43c382ad0d65 0xa4454183948d83 0x7543c98b61013a 0x169c51885df0a3a) (w 0x224462681648e3b 0xfc5ec472182da 0x169c2ef872116c2 0x5ec35187a50dfe))) (q (q (w 0x14761e984d30a3a 0x1792351c65f1719 0x1fac2f2c4630d42 0x2244282851d03fa) (w 0x1c740bd83d309a6 0x75433843d38ea6 0x30cc2c0869c8a3b 0x1a6c3388291072a)) (q (w 0x75423187cb0d6e 0x19c63f583d30fd2 0x19c423186250e59 0x147634e851c8ce3) (w 0x9fc2fa8221194e 0x2b9410682870b62 0x1da416585611436 0x170c0bd81dd0fc6))))))))) (q (q (q (q (q (q (q (q (w 0x1bfc3e5869b0b4e 0x118c31281d51232 0x58a338c6710f26 0x1e9465f87eb0a3a) (w 0x7540bd89190ce2 0x118c350862509a2 0x58e1e987cb0d36 0xb020bdc5890f0d)) (q (w 0xd440c98483121e 0xf4e29c89390a42 0x292228ec5771011 0x1474338c16310ca) (w 0xc3c21b87190a0e 0x111c1b28b051152 0x1c3c22887171312 0x1bfe08580e08d3b))) (q (q (w 0x238454281df08f2 0x6e409f863b066a 0x148c127857f02f2 0x202436588030aa2) (w 0x1c3438285070a72 0x1a841b984470e2a 0x1f2c34d883b08c6 0x262438783510e36)) (q (w 0x2a1238ec7190e2e 0x5c470814f0506 0xecc1438719061e 0x1f2c41d871d0d96) (w 0x1c5c38788af088e 0x199a1d9c71908a2 0x22bc3e5883b0d86 0x1b0e22887170e1e)))) (q (q (q (w 0x77c38ec1f501c1 0x53c19a8a4103fa 0x149427886670326 0xd44350883b09de) (w 0x1b0c23187cb0af2 0x58c26285071012 0x106c38a87190766 0x1c5c4c48373088e)) (q (w 0x130c49c43358e36 0x1c6c3e5869b15ba 0xcd445483510656 0x1c5c3878451115e) (w 0x1c5c38788af0d3a 0x14740b1433588a2 0x216421c8cb08767 0x884504856c89df))) (q (q (w 0x1c2c06982cb0566 0xa1c542870309de 0x202436585c30aea 0xecc51c87130b4e) (w 0xece38c8717088e 0x16c41ed85eb08b5 0x7162bb81c5114a 0x2cbc2448a810c79)) (q (w 0x1c34382824d038a 0x5f407786b10e2a 0x18ec13241c58a1e 0x1684244853d114a) (w 0x1c3438281c50b46 0x118c36385770e2a 0x143c0be80ef0d62 0x15742618adc838b))))) (q (q (q (q (w 0x1c4c53383d5086e 0x1adc358858f038a 0x15dc34f846301de 0x26241b9844702c6) (w 0xecc27385190e2e 0x1a9c21b8a5084cb 0x114422a871704ca 0xfc445c42658766)) (q (w 0x1a7c0ea85750767 0x170c3178a1b0dbe 0x2a220eac2cb0b4e 0x211c3e5830f112e) (w 0x1a6c39e43db8786 0x2c8a1edc7cb07b6 0x130c56e830f19c6 0xd5c44b869b0626))) (q (q (w 0x58a21bc0390f96 0x2cbc36383d50ebe 0x123416d8c3d0cde 0xf6c370445b8a72) (w 0x115422d8701086e 0xcd422887171312 0x99438d84bd0976 0x2fcc1f8873687b7)) (q (w 0x116e49a80e0886f 0x3044bd8bfb12be 0x21241f883510822 0x1046385871b0e2e) (w 0xb2c208899502c5 0x262422a84370e16 0x1c6c29c84b30e2e 0x10461ed871304ca)))) (q (q (q (w 0xd4452484c31a05 0x26540b1884907e2 0x1c4c208808d05b6 0x1144259853907b6) (w 0x259a1edc2650e36 0x93c2bf863d0c82 0x20a440483c10d42 0x1c1429c880308c6)) (q (w 0xdcc22387150e1a 0xcd438d87171312 0xf6c38c850704ca 0x9961108c5e849f) (w 0xcd610981230ac1 0x7f414382ff1509 0x1a54368878701c2 0xbac2aa42ff8596))) (q (q (w 0x71433b43db8b22 0xf6c283850f0c0a 0x13041de8be307f6 0x14ec17f8117023a) (w 0x1adc36384870b42 0x208c47886e10c4a 0x15dc3e5833508c6 0x1c340b182cb132a)) (q (w 0x1c0c12787170e2a 0x159c13e41c58e16 0xc3c278843d029e 0x132c38c86670a0e) (w 0x64c34388cf0a5e 0x1c54382865d0b72 0x14f4143871b0aae 0xa4414c8cc10a6e)))))) (q (q (q (q (q (w 0x23c416582eb150a 0x1c6217fc7cb1076 0x1a1c1c884cb0cce 0x16042f98641066e) (w 0x1c142a485910b2a 0x7f42ab87150e1a 0x8844ed8be28723 0x121c2ba8cef0982)) (q (w 0xe4458185a1110a 0xbfc440820901c2 0x20ec16581c50e2a 0x1dd446288a10f96) (w 0x18bc57284630d6e 0x1c5c08b870b0b4e 0x93c38181230dc2 0xfb44f9861a85ff))) (q (q (w 0x13043898be301a6 0x25942ba84870766 0x228446282ff140a 0x1c5c08b81c50eea) (w 0x1c0c09186e10596 0x227a17fc70b049e 0x2b2c56b8713011e 0x71417f870b0e06)) (q (w 0x1d543cc4391849e 0x93c17f870b0596 0x28143208d0c8767 0x273416589190782) (w 0x1c1428385610d8a 0xbfc38587150e1a 0x1a8431283910e32 0xe4623183b30e1e)))) (q (q (q (w 0x83402589370569 0xb2c48c8ae51142 0x152c3ba856110de 0x1c3c31282ff0e2a) (w 0x1c4c06984630766 0x93c0e283911596 0x2b2a0e2c70b0e06 0xf5451b42b5849e)) (q (w 0x93c15a871308e2 0x121c41142b5890e 0xad41c8c16305ff 0x19444798c54856b) (w 0x10f41ea8779095e 0x1c4c063831f0796 0x93c38b849913ca 0x2b2c38943b3890e))) (q (q (w 0x93c3818701018a 0xad615a83910766 0xad416d83b30e01 0xece1fb8a368723) (w 0xf8a208c4c50625 0x7ac0a9813f1396 0x32fc3838209009a 0x181c34b84110e36)) (q (w 0x1de42d387750ca2 0x2ac438c84d10e1e 0xccc1c881630962 0x1c0424c89e50e26) (w 0xad416d82d905aa 0x1c5c38a870d0e0a 0x121c0e28703049e 0x1c6459d850082a7))))) (q (q (q (q (w 0x1cc42828507061e 0x1c3c43987131006 0x54c38b83cd079e 0x38215ac519049e) (w 0x26541048163082a 0x1c0416d89f70f32 0xad426081170266 0x93c0a981c50a72)) (q (w 0x82467d80e0856b 0xb6c368839183fa 0x45c099870107c7 0x105615a871b038a) (w 0x27541f689d90cc1 0x155221bc717146e 0x1a84176855313ce 0x2a142d384630c5e))) (q (q (w 0xfec3868705086e 0x2f8c1e883cf0722 0x1c6c20a84c1079a 0x7141278717056a) (w 0x5ec2a842b582a6 0x211431585a111e2 0x2e84070417b85e2 0x8f40bd82090723)) (q (w 0x1c6c29c899502c6 0x1c0416d879907c6 0xef426081170266 0x93c0a981c5056a) (w 0x384053895682a7 0x2674031817b850e 0x1c2438a870d0e0a 0x1b840918213072a)))) (q (q (q (w 0x23d20a9c70302a6 0x186a0e2c0450d12 0x2eac0b142b585a2 0x20dc174883085a3) (w 0x6760ce82cc85d3 0x8ac11182290401 0x1f2c0ce86070d36 0x2d440b1419d8b4e)) (q (w 0x1bac02287848403 0xf7422687128453 0x337a166c433086a 0xf8e3f886430186) (w 0xd2c20ac09102a5 0x11362b98162886f 0xd0e06383431325 0x322225ec4430001))) (q (q (w 0x165c4024415882a 0x1f2c34d851f137e 0xb6c4d944ef86ae 0x32844ce451d890e) (w 0x2fa2b9c8790a4b 0x15e60c78517031a 0xf042aa82eb1051 0x18ae23186a10a1e)) (q (w 0xa6414e859d1981 0x474046463b85da 0xf546108b548cc3 0x1bc5338367147a) (w 0x274c25d84470cc2 0xbf422b800111ce 0x18f4320863a8cdf 0x20a41758b9c8d13))))))) (q (q (q (q (q (q (w 0x1a8436386890a1e 0x118c2bf85810c4a 0xdcc3378751140a 0xbf4473844713a6) (w 0xb6c39d87430e96 0x153a337c08d0cc2 0x130434483bd0a1e 0x1b1c4b284870922)) (q (w 0x15fc2c086250d42 0x1d445eb8a0508c6 0xb6c39d87430e96 0x18ae225862a8d3b) (w 0x2b2c1e680010e8a 0x45c19989930982 0xef42c083da8d87 0x124424784c10d12))) (q (q (w 0x1b1c36189a3090e 0x118c40686250d42 0x1d0c3a5811701de 0x1d3c28382db0e76) (w 0x45c337869d00de 0x234330812911ce 0xf0423c8d0680df 0x143c10489d105da)) (q (w 0x1b1c01e89a301c2 0x32423187410c4a 0xb6c03785c5091a 0x19843a587430e76) (w 0x2b3201ec129011a 0x48c37d406f809a 0x124644087408193 0x7460e881cf1541)))) (q (q (q (w 0x19be37281210dc1 0x19bc09581230e05 0x1bd419a879a8257 0x4dc309466f8e92) (w 0x2012309c1390276 0x1b0e1ee869d8aee 0x1b8606982cb0565 0xd843fb83791041)) (q (w 0xeb401785b70c9a 0xbe3bc8653074e 0xd86245853b1041 0xde6068835908e9) (w 0x1e821d1c0cd0745 0x28441d547018cce 0x8ac1448cee8e0f 0x794521472182f2))) (q (q (w 0x58a15bc2b70456 0xfc40b1472d919e 0x90e2ab824287e3 0x58a11cc23902c5) (w 0x15ac0b1423b8476 0x15a62b481628ad7 0x58a2b6c56d02c5 0x13340b145718ae2)) (q (w 0x134e2ab84d2899b 0x9022b3c56702c5 0x155c1fb42418aae 0xfb61f6816287ef) (w 0xfd21f7c3ef02c5 0x155c1fc43f58aae 0x8f611e816287f3 0x58a268c55709a1))))) (q (q (q (q (w 0x26bc0b14731936e 0x1cde52481628e6b 0x58a39cc99f02c5 0x204c0b1473d94a2) (w 0x103620681628ea7 0x58a3afcab702c5 0x155c31047698fda 0x1dee45c81628c43)) (q (w 0x58a3bfcaeb02c5 0x155c571479395da 0x1a9e35381628f33 0x2bd23d2ca5502c5) (w 0x2d5c0b147b58aae 0x1f1e2ab89a68f87 0x58a3e7ca2102c5 0x155c5e247d9951a))) (q (q (w 0x1f962ab8bca8fc7 0x58a12cc25902c5 0x2b2c0b147e992a2 0x1fb661c81628fd7) (w 0x30a23fcc557184d 0x27bc0b148138aae 0x20ae42e81629043 0x58a319c63302c5)) (q (w 0x2d340b14841977e 0x216664f8162908b 0x58a412c82502c5 0x2d640b1485d9356) (w 0x105e20b816290cb 0x58a230c46102c5 0x155c52c464b8c96 0x21ce4e2816290e3)))) (q (q (q (w 0x227241ec5571079 0x155c28548778aae 0x17f62ab85fc8a17 0x58a40cc81902c5) (w 0x155c59b485b90b6 0x31e0638162910b 0x58a10ec21d02c5 0x5d40b148499092)) (q (w 0xffe1ff816282eb 0x2f1a29ac53502c5 0x26840b148898aae 0x129e2ab84a69133) (w 0x58a44ecbad02c5 0x155c57b48a9958e 0x11e623c81629173 0x58a345c5570d15))) (q (q (w 0x155c56d41c98392 0x23062ab8b129177 0x58a467c557139d 0x232c0b148f398c6) (w 0x23de62e81629197 0x58a242c5570909 0x155c67c45ff8bfe 0x24766358162921f)) (q (w 0x58a192c32502c5 0x155c0cf457d8afa 0x24c62ab8aa2833f 0x58a229c45302c5) (w 0x76c0b145cb8b96 0x1df63be816283b7 0x58a24dc49b02c5 0x155c258494597f6)))))) (q (q (q (q (q (w 0xece2ab83b28963 0x58a1a1c34302c5 0xf40b1455797a6 0x2e400480be807b) (w 0xb243c34163810e 0x257e1f8890692a3 0x26724b1c5770b21 0x26643c24975950a)) (q (w 0x1f2c262810492ff 0x1482082c7bf0f82 0x1f2c34d8999190a 0x25fe4bf87908a43) (w 0x15b24c2c5071801 0x1fc439f498b96ca 0xb6c2cc8b4e933f 0x1b1c2bb858f0e7e))) (q (q (w 0x111c39284630d6e 0xe740d084c68b33 0x16c20d0c5eb0b52 0xb2c2d081a10a7a) (w 0x131c16c89948343 0x8c430586390bce 0x24cc40284e90342 0x1e0c3ab878b085a)) (q (w 0x170c07786b10d8e 0x1adc2c7817d0b4e 0x1a7c14c857708c6 0x1e020d0c099088e) (w 0xf545f9879116e2 0x4323842f0f32 0x19dc54088228463 0x2c6421883d90c7a)))) (q (q (q (w 0xdcc11883390342 0x11744e9800113ca 0x1e0c3ab878b08ae 0x1cfc2cc80df0f1a) (w 0x163c0be87791446 0x1a7c2bb84630d6e 0x315c2d0417d888e 0x2a120d0c5771276)) (q (w 0x5f6223869f02fa 0x1cfa118c40907e9 0x1cfa19cc7090242 0x1302216c725023a) (w 0x76601c89d303b2 0x10b408b878d00da 0x2f8c25d8cc6885f 0x45c3c6842f08bb))) (q (q (w 0x1174216442f885a 0x2d222ec78d022e 0x13a62178117001e 0x19c22ccc00f085d) (w 0x34744c145e787e6 0x1e3c18b85070bce 0x5f44e985dd0a02 0x18e600084470f1a)) (q (w 0x45c3c681d900e9 0x19da0ecc45d085a 0x1e042338809080a 0x179c1e0845f01ae) (w 0x1e3c18b8507109e 0x1e2c00086390a02 0x21c06f87830eae 0x17740be81fd088e))))) (q (q (q (q (w 0x1e3421689d306e6 0x4400981d908ae 0x14c3c28599017a 0x45c217803f09d2) (w 0x61412d8b2083b3 0x1284482807501fe 0x10b408b878d17c6 0x274c0ec80b3060e)) (q (w 0xe44e940b38f1a 0x2ce216878d0166 0x3c4217cbe30981 0x246c3c0445d810e) (w 0x1cc0c284671642 0x1e0c3ab878b001e 0x130424380ed022e 0xe41868be30666))) (q (q (w 0x10b422e80b7006e 0x213a01bc1170f1a 0x43b5878f14f6 0x28c5f288dd0a02) (w 0xf343c28017002a 0x13041de806500d2 0xdc181849f0af2 0x45c3c6845d016e)) (q (w 0xde05981d9085a 0x2c840c2800f00d5 0x127c48280ff04b6 0x2bc01b842d022e) (w 0x2f8c036406583b2 0x45c3c68065001e 0x61403a4065806e 0x7643c68be3054e)))) (q (q (q (w 0x2dc0438061006e 0x10b4059811700ca 0x96c1534037803e 0x21c058842e80cb) (w 0x29da034c02913ca 0xa44f2803900ce 0xde01b80f28053 0xce2033c3d50ad1)) (q (w 0x22cc5454037806e 0xb2c3c340af9722 0x2ce3c080370163 0x3b60478cf30695) (w 0x84c40f8aa70d99 0xdc3c686a70786 0x18c3b540f38f0a 0x14e45e8879081ff))) (q (q (w 0x1cbc3b587810a6e 0x1d5c3c58063066a 0x141c39f80370f06 0x2e403480bc83b3) (w 0x4fc33e80010146 0x1cbc14e853b0a7a 0x7643758a851232 0x141c40d8c33050e)) (q (w 0x1e0c3ab878b0aee 0x13440be80370f1a 0x1e3c23186b70c4a 0x24b429c8a7c83b3) (w 0x1e0416c8cbf0f22 0xa6c14b876b05e2 0x18c109833505e6 0x4c409987090dd6)))))))) (q (q (q (q (q (q (w 0x1f2c312869b03b2 0x1e0c3ab878b08c6 0x766268873f006e 0x15742b1824b0d01) (w 0x11b44e58685098e 0x2b041d5807701a2 0x8a447a8a3510de 0xdc3c187570dd6)) (q (w 0x1de432985c10f0a 0x24ca125c0ef0d62 0x1dc068846d0d02 0x190c43781110756) (w 0x1e2401b87830eae 0x1ac43bc86530b82 0x25543c0425b81de 0x151429888cd0326))) (q (q (w 0xd441ab879113fa 0x25e418784bc852f 0x23c0868297074e 0x8344174297807e) (w 0x272c057813f0f22 0x227c3f887810182 0xfc53d876b052e 0x15dc556891904b6)) (q (w 0x1e2c1de824b079e 0x1cfc01b87830eae 0x1e140ec84e702fa 0x1adc35086250f12) (w 0x1de4328865308c6 0x96e54f8780815f 0x208c00082c50596 0x130424384b10aee)))) (q (q (q (w 0x7640be878d0266 0xf0c12542978f12 0xa5a125c7850dd6 0x1cfc3c4824b015e) (w 0x31e2057c1d909ce 0x2a14375869f0786 0xdc26081310266 0x2bc24c878502fa)) (q (w 0x28d450383aa8497 0x1cfc01b86eb0452 0x194c2e084990f0a 0x7f4212876a852f) (w 0x46378553141a 0x15dc556891914fe 0x1adc14b8be307f6 0x118c3bc86250d42))) (q (q (w 0xdc3c687830eae 0xef405781d902fa 0x26c40b140af8496 0xdc25f821312ea) (w 0xf3437588af02fa 0x96a0b1c78d015e 0x208c2338789058a 0x4c429384870932)) (q (w 0xee401f864301da 0x1d5c3c583330642 0x439f80370f06 0x15dc0ec817d1096) (w 0x265a076c0af02c6 0x13040988709150a 0x118c35b80ed13ca 0x2bc0b1884b0002))))) (q (q (q (q (w 0x712057c17d0f1a 0x31a076c5d511a2 0x83435e41638932 0x20dc0c984d682fb) (w 0x17da0e2c2cb0ac2 0x71414e8299041a 0x1e2c01f80b30ac2 0x1cfc01b87830eae)) (q (w 0x8342d841c58f02 0x2cc2b0829d0532 0x1e2c0e28111073a 0x1cfc01b87830eae) (w 0x19520e2c9270f02 0xd441f883ab0696 0x3ca0eccc3b17e6 0x302422a8789061e))) (q (q (w 0x234407681d90f1e 0x16fc31281630a0e 0xdc54286cd167a 0xe6410981c5015e) (w 0x3ce1e1873f008a 0x1e3c3af87eb180d 0x25bc28385370f22 0x1304350841d13ea)) (q (w 0x1cfc01b845701da 0xe64109805b015e 0x3b607981310786 0x27443c785050fd1) (w 0x1140578001182e 0x209c3c883c30e7e 0x1f2a076c21301da 0x279425984b7003a)))) (q (q (q (w 0xdc3c6804501da 0x133465f401d8e7e 0x7430b878481db 0x58e2f2879081e7) (w 0x3bc4b88a2914b9 0x1dac0d78cbf0986 0x1e2c283806302c6 0x84c01b87830eae)) (q (w 0x1e3c07980fe83b3 0x1e2c00e878503b2 0x1cfc01b87830eae 0x130c4a5401d838a) (w 0x3ce02886c902de 0x1bac07687910a72 0x1dd434b878f003a 0x1c207fc0af038a))) (q (q (w 0xb4c1e681d98052 0x1b3401f8a7b0646 0x3fc3b58209123e 0x1e2c23185a70c4a) (w 0xdc3c687830eae 0x7437581330e7e 0xc8c0ec82d281ff 0x1b341de803f14f6)) (q (w 0x7741048851123e 0x1e343c187570f16 0x1bac099873f006e 0x118c31285a7003a) (w 0x8ec61541d981fe 0x6bc65f8b91057a 0xdc1788163058a 0xef4005807282c7)))))) (q (q (q (q (q (w 0x23740fb87911006 0x144538816303fa 0x118c31281d90ed6 0x2bc0e280ff0a0e) (w 0x7600e86eb0266 0x1d0207fc03f1065 0x1ba0b1cc9d16e6 0x2d8a062c11d018a)) (q (w 0xadc49441c58682 0x1c5c093873283b3 0x1e941f88736824f 0xdc1cd424b8fd6) (w 0xdc08785d50c4a 0xcc4222808f0146 0x21241258367099e 0x2fcc39284810182))) (q (q (w 0x1e344c483f10e7e 0x2a140ea425b8fd6 0xcc42678367102a 0x92c1f8878d088a) (w 0x1e043f584471092 0xdc4cf41d584b6 0x120406081d5011e 0x1fac3c6897707e2)) (q (w 0xa64106872683ab 0x30c2b082b50166 0xdc3c5801d0e4a 0x75400080990f02) (w 0xa5e01b854a84b7 0xa6e1ec84051009 0x90215ac33d13c5 0xade15f80f904ae)))) (q (q (q (w 0xbba169c08f1241 0xa444a743338522 0x112c14581c08673 0x13544048c330892) (w 0x203428387af0ec6 0x1f2c4788775118a 0x70607789710526 0x1b0a145cbd101c1)) (q (w 0xcf63f08293898a 0x139441084e317a2 0x1643de434189be 0x137c27288210dba) (w 0x5140a48c97118e 0x1db4297439b8296 0xf6627184df0092 0xf120dfc1bf034d))) (q (q (w 0x6fc10581e9009a 0x18dc2fd865707b2 0x259c428837f0c7a 0xaac3d784d50fc2) (w 0xe6c224844b0526 0x22b41a080e10412 0x137c41087cb11e2 0x325c5d287d309ca)) (q (w 0x5140a58149118e 0xd44298833c837f 0x20dc469819312f2 0xb2c64b84e30eea) (w 0x524463879f01a6 0x15c2105c1450296 0x186c105822107e6 0x6fc3cf82cb01a6))))) (q (q (q (q (w 0x1f4c18584e509be 0x52c0a28149174a 0x186c110856a837f 0x82e06984e509be) (w 0x14bc149c9950fc1 0x34c10588370326 0x138c26f879f0596 0x5140a48ba50fa6)) (q (w 0xaa4141420b8296 0x10fc22284570032 0xfdc05381450296 0x82c41081bf0616) (w 0x18a0dfc4df09ca 0x1d8c26a86f90246 0x53c66c420b8f5e 0x2a3c02681eb1216))) (q (q (w 0x82418583bd0416 0x137c270889101c2 0x7ac0a784fa8417 0xcf627084df009a) (w 0x1cb41ee88fd12f1 0xfc1db835106de 0xc3c41881eb0326 0x13ec27c88c7029e)) (q (w 0x82c19e87bd15f2 0x199446988ad112e 0x82407787750f96 0x2e940df889101c2) (w 0x138c270830909be 0x1f4c0a4814b028a 0x23c3b884fc837f 0x52c0a28cb904e6)))) (q (q (q (w 0x32e2105c78d0292 0xcf60a481450296 0x25c447086270fb9 0x1f24105830f01de) (w 0x1e3419e8a03193a 0x1fe42c8420b837e 0xc3c27f8c9709d6 0x137c0a583dd086a)) (q (w 0x53c2708149028a 0x137c3bf8665101a 0x2743e9830b09ca 0x5140a58149118e) (w 0x6fc3c6833d01de 0x19ac22743418416 0xd6c36285ab0676 0x1acc5e880910fc2))) (q (q (w 0x2aa411083d5047e 0x3843fc84031196 0x1b2c0ab85071866 0x137c0a584fb192e) (w 0x138c2708149028a 0x106c0a787af0ec6 0x1dd446980ef101a 0xd043c687cb11e2)) (w 0x1f4c0df833d0416 0x37f 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1753174),(2,1805979736741134346),(14,12215099446),(18,824251651280019604),(19,7969898751338826875028),(20,68914675383286713883402377),(23,2353021984515705045999967621365778),(27,12214255649),(30,10469916705),(35,79170139185167),(39,193138595101796551330933891082),(44,117661637238967),(48,7969808679346279465096),(49,30225580672271335360290833),(50,103916265455784),(51,134155586125907),(52,68914675383286714151870601),(55,355810211233259546),(65,10183021592041931055122),(68,65289853400927223210492040),(70,1277980),(73,1540278906819698713),(79,14462634693044667080722),(87,100066095161398),(88,3959881760),(89,102266795655222),(98,409870999954382877),(99,995415378846400626),(100,1035907085977788447),(106,222849156487367541195838472202),(112,1425454),(118,1058472918575865970),(119,420),(121,13356483137096637055083),(126,1058466322915647630),(127,644071375254192175),(130,70730646877534465519370282),(132,252569993078390027148044066850),(133,1053956124741918895),(135,1288047087694594070),(136,1288047087694594062),(137,1288047087694561294),(138,1288046537603203086),(140,10551893420373096783894),(141,579410950266383153657041829919),(143,70730646931632084994351118),(146,12483526717),(147,125904551608353),(148,10470162465),(149,10201727009),(151,4462667441652123926058495919726737),(159,14905419600110310195234),(169,14429650968),(172,1657384043480326221),(173,1324114368627277863),(174,3357573164581626568726),(176,96768768680078),(177,93698613726890970654892070),(178,8597025012095827361942),(179,1040455771018895529),(180,127008761233577),(186,68915708536074926610923634),(187,7859263322892843270280),(189,118209781375022),(190,282280554095039643588457988114),(191,127006882013353),(193,127008761372879),(199,1908873),(200,119856431841313),(206,264949393987797704905180069919),(207,1666451723256750181),(208,7707600405823136681204134921601052),(209,19949416053143706691321866),(210,10994736874783114616842),(211,10994736881380184383498),(216,197369316966448),(217,10552591570132613808154),(218,1053944579802603566),(223,15369715743),(224,1031388093255180343),(226,127008157278374),(228,842273745968218226),(229,43985767284750),(230,113813010899089),(232,544757696995631995089851752600),(233,129206173704365),(234,986406528108871734),(235,8744747595017273712788),(236,34758794277445106609111062),(237,8154280614884291125279),(246,166029410197518),(247,842269347316768798),(248,13960339607),(251,1058448728581857422),(256,1017933926738837618),(258,55010072661427373574668305),(259,111833681743350910123655184),(263,128652524994609),(269,1693479911446478878),(270,8634067138824910782578),(276,7600878292668978028559),(280,119311374639219),(281,11289920813158069854226),(282,11289920815357093109778),(284,100617462112370),(285,102816485367922),(286,102816619585650),(288,100067639189619),(289,102266662445171),(293,124259512541298),(295,119311441264664),(298,517963990832963606),(300,124256894992498),(301,66195551632414175236710423),(302,981886983817388059),(305,109415424415380112696762410),(306,1040432681274695731),(308,927825092095434830),(315,1040440376714526776),(316,6899906540717217112215),(317,118211594543287),(325,1062978719843835950),(329,128658229321788),(331,100059517993007),(333,517967839459205205),(336,100953423491586954449510414),(337,8043613682685285965914),(343,355815158968401937),(346,13208332681419567013961),(347,544750443698991235197847158899),(358,103371201042077302919839766),(360,1058472919313989746),(361,130872971697813208642543630),(363,129207784415402),(370,113811735838895),(372,2176927492972508094490),(382,10470228001),(383,14832001084),(386,14430052505),(392,4243233072146943696927),(393,1630361895557619791),(396,1468220762757857351),(397,1468229558850879559),(398,827042477460455760500823244872),(401,1026934526373470353),(402,1058472920455127154),(404,113810863341614),(409,175925887426592),(410,3959676945),(412,4026982448),(414,15369420857),(417,8597209680574156488818),(418,1026934525232619665),(419,8523422700980246069390),(421,117659959230487),(422,15975272211790069760031),(425,247615514129579598823826194466),(430,85767141728284),(431,12175328513094859710474),(432,7785373773),(433,9731956782),(442,1630361895557537869),(444,12765556771658379026443),(445,12282290222),(450,13893189777),(451,129207784546474),(452,842266599141793824),(453,8486322008206566809616),(454,1058470171273437386),(455,53199082463666751791022216),(456,118209782366254),(457,303),(458,3691380768),(462,14351864159359312584731),(463,7181451306),(465,856757880895007686586643243027),(466,63229100089386),(467,1504246261309063238),(468,202317119479825),(469,1504246261309063182),(470,1504246261309030414),(471,1504245711217672206),(472,8412701705241391390923),(473,981903480452710515),(474,8670987648569557074094),(483,129206509478086),(484,101167352037427),(489,114861309292490270379434082),(491,481935193746874447),(493,13873608931871109546017),(496,11812397102),(497,56220363486060261727772694),(498,127007553347729),(499,12470512451469814947858),(500,12470512453668838203410),(502,118211795902578),(503,120410819158130),(504,120410953375858),(506,117661972979827),(508,119861130453107),(511,571997215002210520882378014834),(515,517946946456313882),(518,124259109585010),(520,13355960682153648021583),(521,16443449524),(522,83566574952471),(523,1017933376915914866),(527,117572279005929654859350026),(529,199018785882154),(530,127005405601937),(531,156546838469044241108743050036491812356114),(532,15938383244286520385567),(533,65289816399338940839149704),(536,1540279456911474710),(537,1540279456911376406),(538,1540278906820018198),(539,819738698756382743),(550,124258908258418),(553,968391028141899890),(557,1053944578527313966),(560,126037084249176273226006554),(561,413),(563,3689763185494476677154),(565,1441248099434954784),(567,1558296054712647754),(568,50583642456090),(569,1558296054712582170),(570,1558295504352788506),(572,102816619053134),(578,986405979695562867),(584,1441254139098431518),(589,581900735316480047882897047666),(593,8633859946850014077069),(594,13208904702351903080478),(595,8634062632476034154611),(596,1053962164874338334),(597,100949106358957323512569887),(598,100059584921630),(599,14497276047),(602,571983612963129055019895357466),(604,127558852731055),(611,194620672491619),(612,194621209362531),(613,194621209395299),(614,129208120270962),(615,15705358563),(616,15436898419),(617,15705333875),(619,11409670193),(631,4243233075995502854223),(633,14698537165),(635,102265050824736),(645,119861197004915),(646,3758350353),(649,8117540257917947166734),(650,12148154512),(651,15638003880),(653,896331460222980056011221336171),(654,960756330245230040762942750749),(656,69521277926230652866912298),(658,79168595558430),(659,990905730965176473),(665,56220991170780567198687263),(666,15532671977602480005158),(671,100059517812766),(672,1067481765285863566),(673,12322888959833724805134),(674,15906472108),(675,1026940026079535257),(677,3959808032),(683,824258247879999602),(685,7343088965789655503642497999257626),(688,3959816224),(690,10551893420373029634070),(691,124808731189362),(692,134155586912370),(693,134155586650226),(694,134154512908402),(695,347),(697,100065222066206),(700,8597155625830064529556),(702,8338910223695510675570),(705,255041945181199821217651351566),(706,16443408564),(710,63145794013749963321244224533601656866),(717,94015492808802),(718,32946327961798488759795746),(719,267425274435334872676383916066),(723,432),(724,1751936541212688394),(725,117570471175457090184601610),(726,1769950939722170378),(727,13577731479838690959414),(728,14315123789751604543522),(729,2312442300355490579888528234397714),(730,1823994135250616330),(731,1842008533760098314),(732,15089887040847405711394),(733,467996951341241270804879163528),(734,3449143),(736,3514655),(737,3547451),(738,119857237147681),(739,14430126223),(740,8634004010904221769771),(741,124259244064882),(743,3691372576),(744,113811266068646),(746,3383583),(748,26296202859679909463449626),(749,2914918847612801204241),(750,15638143153),(751,3547423),(752,10662668463157113323554),(753,14499591230488700059682),(756,1630431714076123171),(757,3187043),(758,12618523262569463603279),(759,3186983),(761,4317029045194266574882),(762,3186987),(766,981902930159517811),(767,8523287577596651708530),(769,13356496664934795034666),(770,14020966711678739120184),(771,3547439),(772,517972787932479526),(775,3383607),(776,113259361976353),(777,247723820377620494),(779,15503843503),(780,1396172513025007638),(781,32989308665882),(782,35365028286381268981342248),(783,122406174417886809864421391),(784,579422437386274564424498511987),(785,10551929453568162258970),(787,1892581),(789,47834058006561),(790,157783677075488),(791,3547457),(792,8707921672962785788108),(793,842274297670320242),(794,3187015),(797,7708226869973713747452459506597922),(798,15052993570294320398402),(799,111611974123661),(800,1842027226665984034),(801,17594266599438),(804,15638077608),(805,1017914133046280306),(807,175925887434799),(808,3514715),(809,3514703),(812,3318109),(813,15503999127),(814,52174511276858908223245567086349860904),(816,10469253151),(817,4219253764885110406635521900691482),(818,3449175),(819,196819494387782),(822,1040432681274704047),(823,119859250856026),(826,11437373169657520209951),(827,247616118703174372530829410332),(828,396364600662482975),(830,14942313108601580388418),(831,2066251526631850164238),(832,163425616602537183590800834570),(833,3948067152569081397327),(836,517290348698251257161121031441038415659042),(837,7505070978810781986970028349177906),(838,10551947470165694996502),(839,12282306713),(840,127008761110678),(842,4026916896),(843,3416427),(844,3221487645),(845,3481963),(846,7718322258),(847,7718240312),(849,1010262439420710375717817466898),(851,8671010171515160805490),(852,127008761127078),(853,127008761372847),(854,10551803340134145040406),(855,828762946816860199),(856,3449203),(857,30790016974870),(858,1040451374918820039),(860,13208904697946609213470),(861,3088753),(862,282280554095039643588122443794),(863,30239724142617),(864,2176968032515577339926),(865,63228496011351),(866,202317321011280),(868,15503999151),(869,6912933944),(870,1441251946517626912),(871,79168863993886),(872,4026925088),(873,32039412254177977467813898),(874,409868250168680467),(875,247615514018881117783834509330),(876,247615514129579597174357114890),(877,47832447205401),(878,4243215057748501389391),(879,7785349176),(880,1414180314733232159),(881,129205167054999),(884,8375664079363223412878),(895,1053956124741918766),(896,13208904686951492796474),(899,454633859402235799525011484646539853447182),(904,1396146123604959254),(910,96768433111086),(912,52174531574135881641439197620817240110),(913,1540278906014588953),(916,8523229028602338467990),(918,1062978720179241074),(919,7785513064),(920,1017928977057505394),(922,1017933926604423282),(923,124259042738290),(924,842273746773524594),(926,8671010171515966210162),(937,1058473471284658290),(938,118761685901495),(948,986407080079966322),(952,118210788794518),(953,13873608931871378169917),(954,416),(955,166029410254886),(956,428),(957,777500097263769101223275757627),(958,8338910223695779127410),(963,4026990624),(969,102816686727282),(972,1058466323318284403),(978,124259378307186),(986,8670987648570161225843),(993,8338914727845095194738),(994,886435798775263908915116195919),(995,837770147146154099),(997,424),(999,1058472919716937842),(1004,8671010171516301705330),(1009,6936818046562150334579),(1010,79172689879056),(1013,120411020517490),(1014,1099002568590942322),(1015,11678122033),(1016,17594266632214),(1017,196819561537571),(1018,1053962173465305230),(1019,1504253408134668358),(1020,15368888435),(1021,3383655),(1022,113259898847265),(1023,2629919),(1024,3959832618),(1025,7181500496),(1026,63779392733266),(1027,101167352037399),(1028,7785472088),(1029,102816283074587),(1030,3449209),(1031,6863017558368784269427),(1032,10551785325185745502233),(1033,810742502201925747),(1035,3383599),(1036,8412683686444298059890),(1037,206715971493976),(1038,8486484160886587252763),(1040,1099002566443196530),(1041,7718273084),(1042,6567554351181762887706),(1043,58829174079505),(1044,6980042808),(1045,846779546565165170),(1046,13872933445806295253082),(1047,7181303856),(1048,26391433527334),(1049,463901001410535438),(1050,3288653839),(1051,32989308600346),(1052,1058448728715903022),(1053,3481959),(1054,6973707030560253460595),(1055,355801964828868625),(1056,8633918500793740501106),(1057,1058466873409683663),(1058,1017928976990388338),(1059,1040456873416392902),(1060,990912328974811250),(1061,118761685909711),(1062,8412692695292820635790),(1064,6912868400),(1065,129758144512043),(1066,1058448728514674830),(1067,11142297321521979711530),(1068,8670956121171934175346),(1069,124257364795506),(1070,986407080079573106),(1071,175925618925600),(1072,409860004838113311),(1073,1026938926433222798),(1074,8412701704137785655410),(1075,101167351095319),(1076,846820508149126327687409426454),(1077,100066027577372),(1078,86446239720617418101612566),(1079,409860003831472142),(1080,6936818044912748806259),(1081,1099007517198532722),(1082,11142315338119512449038),(1083,846820507706404471567714803734),(1084,12214280222),(1085,113812742217870),(1086,708167595791243854139286085654),(1087,170427993702438),(1088,175925820325936),(1089,1441184320109928477),(1090,8523413677836462268531),(1091,202317387653161),(1092,113257550340174),(1093,188030850195478),(1094,2629947),(1095,247613398288011824690650169360),(1096,1044962122311065775),(1097,7969961814928823419033),(1098,83015275634714),(1099,3481935),(1100,842273747041992818),(1101,129207784677578),(1102,1058473471284396146),(1103,409860003831472150),(1104,3416379),(1105,12618090910408166268998),(1106,4021863132213474132002),(1107,1026942225773895887),(1108,846779546565034098),(1109,34456821090472030252523530),(1110,3481903),(1111,125358554357967),(1112,100617059385495),(1114,1558330689328922698),(1115,4243016880121228558358),(1116,856725237389638826925274415130),(1117,842273197286178931),(1118,129208119345182),(1119,481935193209561117),(1120,119861331779699),(1121,1040432131183337622),(1122,3416445),(1123,963869287847886934),(1124,14315123807345938333762),(1125,15369388146),(1126,1062978718233223343),(1127,8634112118189757710366),(1129,3416411),(1130,463919145969901590),(1131,13356171447),(1132,1040432130981970062),(1133,8486484121853924925523),(1134,11141234737),(1135,15089733922307694649371),(1136,196819494158374),(1137,96766553079847),(1138,1053905541636317214),(1139,15369207841),(1140,116560246309013),(1141,66196252509633430609363084),(1142,8707921672962785812686),(1143,1035930179346415643),(1144,3481969),(1145,102816619290738),(1147,109413957820530),(1148,1053962173465280654),(1149,1288055334031769617),(1151,100953866267494516076961806),(1152,1040432681274703918),(1153,1441278886632980512),(1154,12416630957),(1155,1053962723422486682),(1156,127005338476689),(1158,8486484158686758821927),(1159,65894353303266140340469810),(1160,10551803340134145040398),(1161,68916852234211894783967389),(1162,3039543),(1163,103366643761203),(1164,21475270688),(1165,102816753819802),(1166,826978403986192319132580691982),(1167,8782530966338077492384473463119886),(1168,130872972157180921396854798),(1169,247613398103517356855681761290),(1170,1193225992035504769351963476334033625973735442),(1171,287),(1172,17044175241230),(1173,3416435),(1174,8634112154473641828406),(1175,481917599077490714),(1176,837770147750133875),(1177,203417369329714),(1178,1053944579131490446),(1179,262473513392659557448776220682),(1180,199018786078794),(1182,32342566095827116572925966),(1183,3800344561948100517910),(1184,1058466322848465038),(1185,32342123373969347006685210),(1186,120410952818802),(1187,11806970149549589790752),(1188,321),(1190,936862535503691847),(1191,4026990640),(1192,32439351377949),(1193,13651108582383788974135),(1195,101167352111254),(1196,103915594293390),(1197,96218677321870),(1198,11585073225236054728730),(1199,8634062633025789968498),(1200,517964540790104090),(1201,206715904393272),(1202,208914390679612),(1203,202317388111920),(1204,113812742348942),(1205,1504317188130594886),(1206,118211393167510),(1207,202317320814640),(1208,3449191),(1209,8412692696942356586638),(1211,1026942225773961431),(1212,12765664862997775466522),(1213,14430126247),(1214,584378731273512074013100851360),(1215,70729761325728686972256298),(1216,118761685573782),(1218,1612351895698726950),(1219,118211795796118),(1220,125358889951436),(1221,945853785933807672),(1222,12766061192959392145434),(1223,93469629595694),(1224,1414190210337841178),(1225,125359158419656),(1226,7718395964),(1227,1693416687648833561),(1228,486447589735653418),(1229,1914056233065988110),(1230,3758489632),(1234,127008761307319),(1238,103367400792108542871592982),(1240,12415533088),(1245,371),(1246,14315123789751940145186),(1248,1053945129088696474),(1249,127007620407462),(1251,1504317179809021966),(1252,3758358557),(1253,14942272563556993196059),(1254,202317119479885),(1256,6979977264),(1257,125358889861273),(1262,936845490254913676),(1263,3652689537967054798858),(1264,7969745628951496261777),(1266,125359158263965),(1268,14955417426364607916704153666395979791),(1269,100617193595030),(1272,343),(1276,409871001766641678),(1277,517946396499173398),(1279,102815746965565),(1280,47834259308566),(1281,311),(1282,7785504828),(1285,391843406298734618),(1286,202317387923503),(1287,8670811983992618975386),(1288,2028466291749552967052931537059858),(1289,129206576603341),(1290,1058448728514674833),(1291,1040450275608510671),(1292,3758481440),(1293,175925820325920),(1294,1414162721943052317),(1295,14905419600110645796898),(1297,3514711),(1299,175925820260384),(1301,65289853522512868277403784),(1302,102816485294234),(1303,63779392602162),(1304,3547447),(1305,522480784801194034),(1306,10551893412126692425745),(1307,14497276114),(1310,13960339658),(1311,990910679237206161),(1315,66497598520821549844570252),(1317,16617114724944771795730637837180223498),(1318,12349530290),(1321,1526756559844163594),(1323,1058470171944542412),(1326,113811198918822),(1328,12765664862997775114269),(1329,11806974655894640771104),(1330,43435675926542),(1331,129207314825421),(1332,923324245609709713),(1333,247605539200129040543652315146),(1334,120410483581133),(1335,2213861508018545573910),(1337,12765628834200219279389),(1338,12148154542),(1340,129207783759947),(1341,927841582420713487),(1344,1842027227269890082),(1346,12215058489),(1347,127000640020519),(1349,1058449279075868826),(1352,359),(1353,103366643630131),(1354,8670987648019868516461),(1356,2312442300355490579888528234397719),(1357,282280554242631612774928891936),(1358,824254950418817166),(1360,544757697290793403921059741836),(1362,2312442301262406305528384630046738),(1365,127007485976746),(1367,208914994782300),(1369,1666456668710273139),(1370,14905419605058649391138),(1372,972895730301067417),(1373,4026982432),(1374,14905419602859626168354),(1375,1040455770481934478),(1376,12322906976431257542670),(1377,916177787583101432530488442964),(1378,166029410222094),(1380,1630361895557636173),(1383,208914927673436),(1384,127008761258150),(1385,16443408573),(1386,8670960626971792859293),(1387,127008090284182),(1388,1026924631440031901),(1390,127008761389254),(1391,11437787517865735675935),(1392,104576031409769848825667615),(1394,21475319849),(1395,1914156850392956976),(1396,13208386729563971575887),(1399,526977238139502632),(1400,114363101438023),(1401,100065222270992),(1405,7018293144695921571928420030791706),(1406,1058470170803519662),(1407,1040445877025063113),(1408,10551929453568162258958),(1409,7248511035),(1411,86441553801713007995387935),(1412,1026942225236975816),(1415,127007486197935),(1416,127558852665527),(1419,114363102470286),(1421,119861331804371),(1422,109413152407694),(1423,8670987648019868377263),(1426,15052993570294656000066),(1428,1040428282691272873),(1429,66498447071048940483936400),(1430,128104447197230),(1431,7718404188),(1432,118211460325521),(1433,127008761233447),(1434,1360178899908419598),(1437,118761685827751),(1439,788223404418727968),(1440,233653402353738),(1441,103915862720668),(1442,103915862761628),(1443,481918149437284378),(1444,8412701699742960402574),(1445,127008761110694),(1449,202317388120111),(1453,1040432681274695830),(1454,8523422707028097401039),(1455,25233760344),(1459,11677433888),(1460,2089335797133173826439968242941962),(1461,481939041164943407),(1462,100615380738087),(1463,203417369460786),(1464,7785504827),(1466,125908511481958),(1467,6369444173129812637842476311650351),(1468,1058470169796755610),(1469,827013467521006130438660022286),(1470,15503999119),(1471,203421664567378),(1473,91276150149420264703877134),(1474,56631426072614),(1475,1040450824827379878),(1476,11476099122),(1477,113259361722383),(1479,100616656707630),(1480,1058448728514699406),(1481,12322780866295170981919),(1482,355810211233259542),(1483,12617969311018801094687),(1484,1441237646423883806),(1485,202317320814639),(1486,1657453312712507422),(1487,11812593834),(1488,118209782366383),(1490,98967590600734),(1491,100617260753049),(1492,1040445325658235025),(1495,102816753819818),(1496,101716571013289),(1497,121510666354899),(1498,837765749569536142),(1499,842269349196808334),(1500,833266548525547670),(1501,224308023312483),(1502,1693480468651868216),(1504,1035883994690215951),(1505,1058466322848276625),(1508,7181402172),(1510,103371644007166285533864018),(1511,85214298890254),(1512,1062978719843836079),(1515,15704367134),(1517,8043744286519219970071),(1518,96768768680081),(1520,96218677321873),(1521,125358554357905),(1522,11812593815),(1523,202317388111919),(1524,12064621012759039246370),(1525,13873608925271153901616),(1526,463918595676708878),(1527,97318390079534),(1528,12765628834750780792858),(1529,990912328639144093),(1530,15638143144),(1531,8412701704141611344079),(1534,170435509936178),(1535,127558852329623),(1536,13208386729564038815782),(1537,96768767614991),(1538,224308023345251),(1541,127008760987814),(1542,8707921672960638042284),(1544,98410317701146),(1546,128658296356969),(1550,968375087236792473),(1551,83015275634702),(1554,1026942225639727261),(1557,124806650757288),(1558,8412557571359201657000),(1560,64683139808148346313629711),(1561,206715971493944),(1562,7453326878976280207414),(1563,199025228603490),(1565,990912328102273181),(1567,68915671624569631903293594),(1569,1058471270986408078),(1571,113813212414094),(1572,55617339480852335115362330),(1575,102264782405689),(1576,8043618185727237677083),(1577,12349530255),(1580,968374535332282392),(1581,129207784317098),(1584,981897980947316763),(1586,129204428857517),(1587,34456821090474779031592970),(1588,129207314809039),(1590,127001244287006),(1591,7626473246008580983934069625913378),(1593,11437499272096421175318),(1595,111224274817874524841050146),(1597,102266795671609),(1598,1053941280395296874),(1599,927840490828922958),(1600,8486430115490425069607),(1601,12765556771658043711519),(1603,13208332681419566997542),(1605,1693479911513587742),(1606,8670996655768945770638),(1608,963872585039691799),(1609,963870386016215063),(1610,175925820317728),(1611,1035926881885814886),(1613,1040445877024915639),(1614,11437373169657520111647),(1616,9664077854),(1618,981863889644036127),(1620,128656685768782),(1622,62870562861605474578579596),(1623,126454038577185),(1625,819734300240117776),(1626,66498963705999737239085204),(1627,113261912113209),(1630,127005942538393),(1631,129207784399023),(1632,14021182880059786469424),(1633,12618036865563303231567),(1634,127008761110703),(1636,1035927976699158551),(1637,1026919682966642856),(1639,13872987473606244515896),(1641,747786513489713412628992614414),(1642,927843781712404495),(1643,981883686357368922),(1645,810742502202146832),(1648,1540347076943732758),(1651,203417369329699),(1654,262473513392673069347169959946),(1655,52174349017582079009859655311515041832),(1656,10201014302),(1657,1040450275608486038),(1658,968374537144442910),(1659,129205167063086),(1662,1058448728111824942),(1663,1914121654074990606),(1668,1040455771018879144),(1669,1035945572240769113),(1672,83568857112606),(1673,91277847339953085911261215),(1674,2312442299146564760276648040136722),(1675,109412029908202684592807978),(1676,1612345298024603689),(1677,977393278989377552)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2563694 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x82e44088351251 0x1e7a0dfc1bf0e99 0x307211fc2910162 0xa1c14f87170486) (w 0x137c27287ed0f0e 0x52c0df879f0596 0xd061438c488677 0x8240708bd10525)) (q (w 0x1fb419d84e30da2 0xa4e26f81bf09ca 0xafc1ea8221145d 0x1ccc24c80d717e6) (w 0x204c14982c505b6 0x5240a581450676 0x137c0df84e50fda 0x12641b68c3a8527))) (q (q (w 0x30cc3998bd116ea 0x82416d880d01c2 0xc241ca878701de 0x8fc409833d09c6) (w 0x13943f682930f1a 0x5140a584df037e 0x2a4c35942938292 0x1ccc06b8ba5013a)) (q (w 0x8fc3c382c505b6 0x231c0df8267067a 0x5140a581490526 0xcee18583f4847f) (w 0xa2a1adc49917e5 0x1643de862100de 0xc242408ba50182 0x52c0a484e30616)))) (q (q (q (w 0x1394410833b028a 0x82434c428b89be 0x208419d835b0e66 0x8fc3c684df09ca) (w 0x1f821bfc1bf0526 0xdfc0708bd11792 0x1ccc16d828b090e 0x137c410833b06b6)) (q (w 0xa4c0df84e309ca 0x1ef2145c23f0f1a 0x23843f083171786 0x53c1098cdb130a) (w 0x1b441438971101e 0x224464b878701de 0x1e340df84e109be 0x231c3cf82cb047e))) (q (q (w 0x5140a581490526 0x1e7c1658b670516 0x15843cf42938516 0x15fc249433b8516) (w 0x2f24502867b06fa 0x1f8450e86410d8a 0x14bc5d282990a0e 0x200445088f10326)) (q (w 0x325c3c387750f96 0xcec10480e11122 0xb2c14988cb0442 0x8fc3c6828b0f3e) (w 0x138c27084d509be 0x5240a581450ec6 0xdb211fc1bf08be 0xc2424384830216))))) (q (q (q (q (w 0xb2c581861b0182 0x2084465879f0442 0x1f8429c84e509be 0x1124637428b837e) (w 0x2024397829d0532 0x20343d787630b22 0x14ba149c50701de 0xa2c3cf82211712)) (q (w 0xa4c3fc88211196 0x231c27184e509be 0xa2e0a2814b0292 0x232c11086750e99) (w 0xa4e3c680ef0b7a 0xcf414988130381 0x524463828b0f1a 0x1d320e0c1450296))) (q (q (w 0xcf427d814f193a 0x7043ee88910f1a 0x51427084df118e 0x3bc2de81490296) (w 0x130408389c68383 0x53c187849904e6 0x13ec27c8ba511ce 0x13843ee8b750f7a)) (q (w 0x111c3c6823f022e 0x13943f6833d0d3e 0x5240a281bf09be 0x203419e8c330296) (w 0x1f2c44b80ef0b7a 0x137c27287ed1026 0x5140df81490296 0xef4260428b8382)))) (q (q (q (w 0x1c5c283845707b6 0x2e9447381210932 0x204c1458891192e 0x203447881c10fda) (w 0x139426f80ef0f96 0x5240a5814509c2 0x7060df823f022e 0x55c419810704e5)) (q (w 0x16f45d28627192e 0x8fc3c6833d01de 0x5140e080e10412 0xa12145c1490296) (w 0x88422b80a51302 0x137c410893307ea 0xa4e1ea830b09ca 0x10c446581011821))) (q (q (w 0x111c22b88c707ea 0xa1c00f80a1017a 0xa4c3cf82cb1102 0x45c18581210e2e) (w 0x7040708209047e 0x1994145814b028a 0x118c31280ef0d62 0x120c31f848107aa)) (q (w 0x5163a68149037e 0x52c093808b01ed 0x3ea093c1170616 0x49c473829305c2) (w 0x52c0a4823f022e 0xa2c0df8481028a 0x15aa07dc0ef0d62 0x66c0ca85b1083e)))))) (q (q (q (q (q (w 0x20dc123829d0442 0x1e7c16588810c36 0x135427284df01ae 0x30410487af0ec6) (w 0x38411f81bf11ce 0x3ec23186250382 0x49e473823e81f7 0x6fc093849901f5)) (q (w 0x49e05385fc81f7 0x34420a2c7710829 0x27c421841498142 0xf5404781490297) (w 0x10e43aa41498e8e 0x4a20a4c149032b 0x30c20cdc11701ee 0x3bc3328431079a))) (q (q (w 0x250408580e10c86 0x16400781f10002 0x6540a483d5011e 0x21ec43e41bf8142) (w 0x70607087790b82 0x3dc11fc1250da1 0x73207bc03b12d2 0x2a740a6857d0a56)) (q (w 0x22c45da81fd01ee 0x3740e081f90216 0x5240478059001e 0x103c1838bb3002a) (w 0x6540df83f907e6 0xfbc18640f781f6 0x7c462384d31386 0x3ec00785031282)))) (q (q (q (w 0x4ac007887a8293 0x280207bc0f70142 0x23c000830f07aa 0x28fa07bc0f70876) (w 0x10d40004195879a 0x8240218cb2837f 0x174407041c1879a 0x145448d83e30517)) (q (w 0x5343f181b48527 0x44c14982e30382 0x2cac4828129011a 0x1de42e084bf017e) (w 0x22bc23e840f07de 0x311c4538547079a 0x2a404781f10776 0x5c4a08009002a))) (q (q (w 0x6d607d80f7001e 0xf340e0cca110a1 0x6d43a781f1077a 0x52600b80150292) (w 0x6d6183840b1655 0x21b20e0c1c10e9d 0x6140cd80bf0262 0x71c10f80dd0076)) (q (w 0x23c5f28a5d0dc6 0x9ca05fc009002a 0x23ec375838b15e6 0x170451880bf01c2) (w 0x70420787790b4e 0x5416881f1077a 0x3c1dd830706de 0x2ecc1fc83f3002e))))) (q (q (q (q (w 0x3dc05481491636 0x2ecc0ca40bf811e 0x2a40a480bf1636 0x21e464540a981ee) (w 0x5261a883ba817f 0x1bf20e0c2910d81 0x1bbc37b86e7033a 0x2fdc1dc41c78dda)) (q (w 0x10ec00788f903e3 0x7c210fc0fb0152 0x7f411f41f181f6 0x12fc2e8819b036a) (w 0xf340fd81ab0076 0x22bc20783cb1612 0x215406e80fb10aa 0xee462383bb1282))) (q (q (w 0x82409586cc8077 0x3842318625079a 0x3c1dc80a30076 0x10ec07b8015043e) (w 0x21e450c40158152 0x2a6143827c8077 0x6fa07bc4771765 0xf54047830f0876)) (q (w 0x6d607d830c8337 0x26220dfc0fb115d 0x3ec423421f81f6 0xa4e07d884c847f) (w 0x1cf2184c0fb13a5 0x3ec0a6430b81f6 0xc3607d86a6829b 0xd1a19dc0fb10c5)))) (q (q (q (w 0x3ec5a4433d81f6 0xdbe07d87d8868f 0x2f8a1bfc0fb12e5 0x3ec453438b81f6) (w 0xf1607d8c2c8737 0x21921ecc0fb187d 0x3ec40c43e381f6 0xec607d83b087ef)) (q (w 0xffa0bac0fb02e9 0x3ec4c943f981f6 0x100e07d8c2487ff 0x244a205c0fb13c9) (w 0x3ec56c441d81f6 0xc8e07d8322883f 0x2d72216c0fb1995 0x3ec621442f81f6))) (q (q (w 0x10ee07d8c8c8873 0x126a1a2c0fb0689 0x3ec1a1444f81f6 0x1a607d80688687) (w 0x25da014c0fb0051 0x25438840fb81f6 0x1fc52983e8812b 0xc5c46a8a0107fa)) (q (w 0x1fe32187f10056 0xb141738adf057d 0xff629a80ee87d3 0x26721d6c7070759) (w 0x2f3c1c4445584da 0x7a40c988750f2a 0x27444543898726 0x2dac07043938f52))))))) (q (q (q (q (q (q (w 0x1e5422ec2fb05ee 0x285c00a8cf288ef 0x194c5c9874288fb 0x38417b82f50ef2) (w 0x286c3908a268937 0xbec4a944a18596 0xbdc64144b185f2 0x26ec25844b385f2)) (q (w 0xbe417d869c8963 0x1d0c2b784b2896f 0x12ce2598742897b 0x2e1225fc4b10f29) (w 0x1ec417d82f502ae 0x137e48b887e89ab 0xbdc270cb410f95 0x64c26f44e385f6))) (q (q (w 0x28c43278857058a 0x199c349862f0c0e 0x82417d82f502ae 0x1aec2c844e58522) (w 0x16c428282510aa2 0x1eb40a78151113a 0x2b9c30a42518eb6 0x14dc266820909be)) (q (w 0x1dbc27287b10e5a 0x69c29b85f504a2 0xc0c981bb0e5a 0x1ec414882090556) (w 0xb143b787b309ca 0x15ac2ba8bbc8007 0x2034266826f0442 0x14145f542518b7a)))) (q (q (q (w 0x1a84128814f113a 0x137e3008817101a 0x2f413880ad0e19 0x21cc2b5819b0442) (w 0x16442ca8575088e 0x133440685bd0cca 0x1cc37740ad822e 0x1a942aa83bd00ba)) (q (w 0x14140c78189015a 0xb4444e8c0b0d52 0x79c0f4814f007e 0xa44104800309be) (w 0x1dbc27287b1099a 0x2b2001c1170f66 0x22743548505031e 0x18a4128814f05a2))) (q (q (w 0xa44104800305da 0x1dbc27287b1099a 0x12dc3b785cf0f66 0xe4c3a1400389c6) (w 0x11f43d2842e80bb 0x1ecc1c984d5099a 0x1d0c23b84b713e2 0x1dbc001849b0f4e)) (q (w 0x2b602b833a8007 0xbd407789710ccd 0x2aaa0c4c7b105f6 0x13843d9419b835e) (w 0xbec17b819b03cf 0x66e25f80030312 0x1eca128c3c7043d 0x1f2c34d82fb1272))))) (q (q (q (q (w 0xb1419c439385ee 0x6bc0fb82bd03fa 0x1e542b182210726 0x3bc258803f0d62) (w 0xbd40cd87a7075e 0xc17c82fb05ee 0x1720cdc7790ca6 0x288c25987ab0f86)) (q (w 0x1e5426687790ca2 0xc0c4819b01da 0xbec17b81e704ce 0x304165861a8007) (w 0x113424087950442 0xc3c184cd0e62 0x23dc1da81b480bb 0x13340b882d115a2))) (q (q (w 0xfbc076c0030f06 0x1254076405d80ba 0x1341c4405d80ba 0x270406b8743007a) (w 0x11743ca8479047a 0x1dbc00187830412 0x79a02ec05d0f66 0xbdc02e8cc5099a)) (q (w 0x624001878305f6 0x3b625e879480bb 0x23c46988b50391 0xbdc17a8a010eea) (w 0x1eac001878305f2 0x13343d9418980ba 0x1a6c33389390f62 0x30423a86731076)))) (q (q (q (w 0xbdc17a81c90c96 0x1e0c11e82f905f6 0x29c02e87ab0006 0xc3c181890f52) (w 0xe02e87ab01da 0xcac23e84510525 0xe25b800280bb 0x2cec18183f30615)) (q (w 0xb442668add061a 0x50400c8c0a81db 0x1cb40c4c4cd0a8a 0x66e26680ed070e) (w 0x79e07686b50615 0x79c183832f0c61 0x1f3a076c0ed099a 0x66c0768529060e))) (q (q (w 0x50c2c240ed83ce 0x12c06881108337 0x7de29c859a83cf 0xa4e4ee81cf0431) (w 0x1d454281fd129d 0x35c285800711e6 0x50c0a082e1195a 0xe40ee82c50526)) (q (w 0x29d44ee42938266 0x77409982931542 0x1e1a099c039060e 0x6140c5806b0256) (w 0x1e4c0a68287054a 0x3ac16e82df11e6 0x1ae41582c501ce 0x442073c9b10505)))))) (q (q (q (q (q (w 0x9e44ff40eb8c5a 0x189413e828305e2 0x44407585d5050e 0x21540fa803f03fa) (w 0x13020c5c16d035e 0xe3463442798932 0x1302149ca5706d2 0x36424142e18716)) (q (w 0xbd65e08c8081b3 0x2e445db8a2d0299 0xac63342f7835e 0x188c5808275193a) (w 0xbe600185df1462 0xc3c19586790001 0x1fac533821e85f7 0xc94186430787e2))) (q (q (w 0x159c22243258662 0xce656b833115ba 0x247a1c4ccb71431 0x7ac09b84550f16) (w 0x22b42d38b95009a 0x82443c80030f96 0xbe21c6c3891432 0x190c2d3899d03c6)) (q (w 0x1fdc49141e3813a 0x27e423784750056 0xf7422584490dae 0x321c3b243938006) (w 0x1e1a09ec137027a 0xc52543418682 0xb7c0d68870878f 0xbbc0bc865c885f)))) (q (q (q (w 0x117631785c305e2 0x25223bc09d0d65 0xd342d3449b82ae 0xccc3ff8b008963) (w 0x1cc01480708967 0x9fa014c3cd0646 0xfc4374071912a 0x12de001867c80e7)) (q (w 0x16d2002c0030009 0xc2db44bd8006 0x135600188c8897f 0x16a226fc0030c79) (w 0xc2d644e18006 0x1396001867689c7 0x2292274c0030b39 0xc4e544eb8006))) (q (q (w 0x13ee00185f289f3 0x68a27ec00311bd 0xc5b441a38006 0x140e0018c6e89ff) (w 0x16aa294c0030c3d 0xc1ce45318006 0x35600180d4873b 0x27a229ac0031155)) (q (w 0xc63b45478006 0x1556001891e8aa7 0x2492233c00308cd 0xc447456f8006) (w 0x15f60018b248ae3 0x18a027c003009d 0xc2c640638006 0x1636001859e8b0b))))) (q (q (q (q (w 0x1a02213c003084d 0xc0ce45958006 0x16660018688833b 0xba2cdc0030c75) (w 0xc0d0402f8006 0xe001807e8343 0x1e1a035c06b1131 0x51c0e8407f9016)) (q (w 0x51e0a3842e83a3 0xa02217c1710f8d 0x19240a1818d0486 0x90e5c182f0831b) (w 0x170431786070222 0x20da140c7790b4e 0x84c579459d8186 0x169c31786d105de))) (q (q (w 0x324c5428a6e8b3f 0x1e4464a87a28b53 0x16b609288228b57 0x30022dac3f10901) (w 0x15542d345b79522 0x164c2ac82708b7f 0x1adc5f545598522 0x164e231894f0d42)) (q (w 0x1494165850d0dd9 0x1746231862505de 0xf0c37686e10dc9 0x22843bc865316f6) (w 0x143437d45e58eea 0x17945bd8543123a 0x17963bc86530002 0x267416c829d0b61)))) (q (q (q (w 0x118c31289190da2 0x145c180836a8bcf 0x14044f5816503a6 0x6bc47981f509a2) (w 0x3c009816b163e 0x10bc076416580ae 0x3c0b289308603 0x18443b885e486d7)) (q (w 0xa1c11085d10256 0xc041b58c53050a 0x4c01f816b02ca 0x59602b8051001e) (w 0x1e5c3768c91055d 0xaa45d881931002 0x6ac59f42a9850e 0x1a3c15485248603))) (q (q (w 0xa1c0b58301029a 0xc2428942a98442 0x7d40e9835106ce 0x1a3c24c814d0356) (w 0x45c09586110252 0x314c14282390552 0x3c01f816b128a 0x6ae0b2805700a2)) (q (w 0x6ae0d5800f1261 0x1344060818b0a49 0x73c0948cbf0582 0xa1c5d8814d083a) (w 0x1440b2851511e6 0x5ac0d581af03ea 0x6140a6416598a6 0x2ed45dc81f90506)))))))) (q (q (q (q (q (q (q (w 0x59442a828302d6 0x1584627418b82d6 0x2840fc81fd133a 0x5ac0b288550316) (w 0x200414383c88357 0x1894090870b1102 0x33c424842a988c6 0x6ac23186250552)) (q (w 0x7e40fe81fb0326 0x59442a818b0142 0x29c19d416582d6 0x6ae09a83448317) (w 0x594070803d0d29 0x330c2ba80668553 0xc415940679036 0x9ac3f840318562))) (q (q (w 0xb449b426b8c36 0xb3c4c885a48563 0xb3e27085b08567 0x1182180c4cd1089) (w 0x121c4b0436b8442 0x107629c89988793 0x33c2230c31714c9 0x1ca45ad4513814a)) (q (w 0x257444683328b4b 0x9b403f81108ba3 0x1de42e08455106a 0x79c44f859480ff) (w 0x27a136c7790b82 0x79c346809f89c6 0x194c28288fe8b2b 0x15b2282c77913a2)))) (q (q (q (w 0x382129c25f04a6 0xa5434f425f8c2e 0x208c246808c8bcb 0x17ce294813e891b) (w 0x10ae2158a2b087d 0x9e22c80a3004d 0x11664e88b9b1829 0xc1c095813308b5)) (q (w 0x25143f58457043e 0xf45f985b512f6 0xf43f5840307e2 0xffc18282fc860f) (w 0x4cc475445b8932 0x14453a80e10116 0xe4228806d00ea 0x115c17e812b043e))) (q (q (w 0x17de08b845b0982 0x17ee01c8a4714d1 0x243e385e5006d 0x7440a685fb01ae) (w 0x17dc010800b13ba 0x87c17e812b0072 0x111c22b824f08a2 0x116c18381170982)) (q (w 0xc1e257806c849f 0x45c26083050815 0x102c0118306860b 0x45c182812b0982) (w 0x212c1d98342860b 0x102c1938023069e 0x45c09584c1093e 0x3c40134023849e))))) (q (q (q (q (w 0xc1401184c10816 0x7c2154023822e 0x8c17e81290146 0x9e22b8023822e) (w 0x29d4099808b14d1 0x1b403a805101c2 0x4ac01c840308a2 0xbf408b8023043e)) (q (w 0x15041cb406d804e 0x17ec06e885506e2 0x27740e88219029a 0x1b4010800b000e) (w 0x87c20180391662 0x9c17e812b08a2 0x8608b824f0046 0x2400687710255))) (q (q (w 0x8c4c3838a8047 0x26010800d0012 0x194c1d381210951 0x134418786310ef2) (w 0x841de8ad70886 0x1adc090821a8047 0x9e269865b08c6 0x9c47684c30d39)) (q (w 0x75c01180a7150a 0xf541f583ed081e 0x102c22887fd146e 0xf441c583cf079a) (w 0x45c17e812b02a6 0x61421640238042 0x72a013c1f903f6 0x6401380e11716)))) (q (q (q (w 0xef43b884af061e 0x6fc3088061017a 0x28c05b80870716 0x84004811708ae) (w 0x28c22b842b0046 0x2600481170046 0x8620382e713f5 0x8e63681230df9)) (q (w 0x16c201cc1f301c1 0x5421e406d8422 0x1304205896d063e 0x22e02a80e080eb) (w 0x3d206ec2cb168d 0x1642042c08505ba 0x48c43c40f18c0a 0x8242df40f595e6))) (q (q (w 0x110c1bf84448267 0x45c0bb83f28397 0x18d418d41778012 0x6a407041d189aa) (w 0x75e5db80e08353 0x1f520f9c2cb0681 0x3820fcc7610006 0x11ac07041fb8d92)) (q (w 0x87e17b80e08433 0xd4c25f8c050569 0x19942ac8430849f 0x342215ac80d0b7a) (w 0xf7427742f7910a 0x1d1c47287490ea2 0x118c31284a0860b 0x1c92183c7751142)))))) (q (q (q (q (q (w 0xc6e00e878914c2 0x1302193c54b060d 0x280422381010792 0x1de451181171146) (w 0x102c260434387ba 0xd4e3118afa869f 0x31921bfc02716b5 0x14fc3a04215842a)) (q (w 0x96e04e825a872f 0x132c03384b70d09 0x1a1a033c9cd0986 0x16941bf43a7897e) (w 0x444047803f02da 0xdfe3bc85c10fe2 0x12fc34384c70d85 0xf2611084168767))) (q (q (w 0x12d21e7c78b19d9 0xa1c13243eb811e 0x175c450815d0dc2 0x34c16583eb0d1a) (w 0x1e5c64a878482bb 0x100e63d869e87d7 0x382216c6630771 0x14d20aec86102ba)) (q (w 0x1fc435980410492 0x1b52020c7870c86 0xdfc070435f86be 0x5b43e3443d80de) (w 0x157c26182f6888b 0x99c5ca826d01c2 0x230a136c43d019a 0x4cc07082f71566)))) (q (q (q (w 0x2464136808f021a 0x18bc495843d0aee 0x1d643cb85a70eea 0x1fc2136c15d0f3a) (w 0x14c418e8b2f08d2 0x143c2a68549096e 0x164409f85b10c8a 0x15dc16a8a8106c2)) (q (w 0x84435b81e70806 0x1e1c2e08653041a 0x31ec3bc839508c6 0x1e743ac87970f02) (w 0x101c057848c863b 0x9b418e80d30596 0xb2c481426d89ce 0x169c317879b063b))) (q (q (w 0x101c64a8788880f 0x9b43cd85a70c5e 0x19b428a880e84db 0x1434070828702da) (w 0x1d643ce86ed00c6 0x116e29588d888a3 0x73417b805509a6 0x4d4014812488d3)) (q (w 0x286401f8c4f08d7 0x114423480e10266 0x1e742d3862f1206 0xc72228c26d0eb2) (w 0x114418ec5a70c5e 0x11f4195825088a3 0x10d41a6866884a3 0xc3c00083dd013a))))) (q (q (q (q (w 0xf3402a83b900ba 0x173c070850d0dda 0x9b4228878118f6 0x2c1c05787248657) (w 0xfc164805d0002 0x169c437859f0bbe 0xedc4c6800088d3 0x21bc328803f00ba)) (q (w 0x11a41e680d30ef2 0xcae228826d0656 0x15402e8bdb116d 0x173c070850d0dea) (w 0xcac3cd87890522 0x2a52136c26d08a2 0x130c0c985a1070e 0x118c36188370d8e))) (q (q (w 0xde41d384c68657 0x194418886c30746 0x169c3bc85df1446 0xe1e1ee87590f2e) (w 0xe9e17b84c30d85 0x95419b844903a1 0x169c2ef85651402 0x1de4328847506ee)) (q (w 0xeca0e8c96107ba 0x2640f48875006a 0x38410481d1020e 0x11d40cf8ce7074e) (w 0x1dd430386511256 0x34c1ee85a70ef2 0x9b40048001070e 0x9942af43b389ce)))) (q (q (q (w 0xbdc48484c30546 0x20f412b8cb484cb 0x2cd212bc27d101e 0x193c1438257009a) (w 0x121c13280e10412 0x24ac16585771046 0x169c3ba862f0c0e 0x1e6c2e281910e26)) (q (w 0x48408b83b30f72 0x34c010425784da 0x24000809d070e 0x99614889fa8043) (w 0xdc04e80210f36 0x2400084e704ae 0xd4369402184da 0x41c04c887503d2))) (q (q (w 0xddc070820903a2 0x181c3288475074e 0x139c2d3877912c2 0xd6004800107ba) (w 0x95e3768ba90e15 0x24ac0cf8ce70069 0x41ee83990eea 0x8412b80d30012)) (q (w 0xd613681230242 0xa8e37683450e15 0x3d46398915040d 0xdc11580090002) (w 0x111c190834e86ef 0xf3402a842d0772 0x34c0ec80e106ee 0xdc04e835d0546))))))) (q (q (q (q (q (q (w 0x408b83dd006a 0x24090811d0246 0xd6010839904da 0xd40c883450e25) (w 0x9b408b81210042 0x27402e80008043 0xd6437889f007e 0x8ce11984bd0c19)) (q (w 0x1e6a136c4cd1989 0x2c63c482910162 0x1a1c2f586410bcd 0xd5c49c89190992) (w 0x17a4069879d0f46 0x169c31784e7087a 0x5743cb42a381da 0x843ba86970546))) (q (q (w 0x1324189415d880e 0xd5c36a84bf0d0e 0x18bc0f385e90b56 0x1dd434b85a70bbe) (w 0x2c60ae80b08547 0x18bc05882a307d5 0x139c076815d0b4e 0x152c07040b18042)) (q (w 0xfc23586ec82bb 0x8242aa8043189e 0x240c08580e11432 0x1e743ac85a70c5e) (w 0x10e01080b101da 0x1af449787670be5 0x136426d85508547 0x404c82a30643)))) (q (q (q (w 0xb1c01f86a100ba 0x118c44f8299053a 0x286434a82090502 0x10c069837f01c2) (w 0x2c4133802101da 0x840764043880e 0x455286748547 0x1541a8805d0daa)) (q (w 0x83410886ed039a 0x1e1c28680e11462 0x31ec2e785a7072a 0x843ce87590f02) (w 0x1721a7c0430162 0x2642b7405d80e6 0x1e44392889f0592 0xa743c58757003a))) (q (q (w 0x1ce06982910532 0xd400e89510e49 0xd3c02e800100e6 0xd602180b10546) (w 0x2f6c37a80550679 0x1b0428680e1011e 0x1e6c3c482910b9e 0xd60588043006a)) (q (w 0x1a1407084f91285 0x147c26184c9198a 0x1dd41ab85390d2e 0x1d643cb80ed0f46) (w 0x84004800109ce 0x8845d34043806a 0x170c090871b0dc2 0x1874502405d8b4e))))) (q (q (q (q (w 0xb2c1898ae5106e 0x169c31780d30c22 0x24d2039c7750d2e 0x14602880b182da) (w 0x3b4273805d00e6 0x17601a80210086 0x7ac0478b6d1101 0x1ce3e0804d0aca)) (q (w 0x174070820901ba 0x169c31786070bbe 0x8402180d301da 0x3841048d128087) (w 0x14e4303869701e6 0x3b43eb85a70eea 0x10c3dc879b0322 0x105a021c0350042))) (q (q (w 0xd5c11089390986 0x1e5c63d87a30d66 0x1a5c0008037013a 0x10c15180090eea) (w 0x220202ec021006a 0xa4464e814f11ba 0x24a401f80090002 0xdc04e805d01a6)) (q (w 0x169c518862f0002 0x17601a80430012 0x8340fa8aef03ed 0x2b9450280e103fa) (w 0x53c165819d1102 0x1f443cd8291193a 0x28c402e87d70ec2 0xdc15185a70c5e)))) (q (q (q (w 0x2400084e70086 0x11242b84043806a 0x54461405d8896 0x15d407082210ada) (w 0xb2c5028b470c36 0x48c0c886fd01a6 0x6761e683e481bb 0x84151825701ba)) (q (w 0x10c01a81210246 0x1c2c02a802881bb 0x82c64e40558dda 0x2740c880f501a6) (w 0x28c43178001006e 0x1540ce80090b4e 0x484091803d022e 0x8401a804301ba))) (q (q (w 0x24a406685b283eb 0x544124803f05b2 0x1acc64e864f0052 0x1d6463d86ed0e16) (w 0x18bc04e879b0f3a 0x22020fbc5a71462 0x38410481f70522 0x45c2d3862f03ea)) (q (w 0xdc0908123007a 0x10c06e80090002 0x17e2010c021006a 0xbda01ac1a5097a) (w 0xfc02680e108b6 0x376060843c8087 0x1e1c1ce82991379 0x696026806f0502)))))) (q (q (q (q (q (w 0x22da0fac04d0265 0x12642d641f7813a 0x374241420b890e 0x57206ec7970416) (w 0x8406e815d82ca 0x384047844481bb 0x1e5c02181330c86 0x57406e879d0eb2)) (q (w 0x2b0c1fd838a81bb 0x1a1c32f84c1098e 0x49432086ed0a66 0x15dc22386b105aa) (w 0x3bc3c3899d0a1a 0x1e0463d820b0806 0x117c3ce87590f2e 0x139c28c80dd0042))) (q (q (w 0x12c488415d8836 0x84414c85c1126e 0x2cc3bc8837041a 0x1744037878b0ac2) (w 0x2ce04681250186 0x23c20a83310ee1 0x2cc057829113f6 0xe24183420b8a32)) (q (w 0x57410587bb0f0a 0x151a0aec51901ba 0x1acc06f820b845a 0x27427b87f10c86) (w 0x1d643cb878118f6 0x2740e0424988be 0x2bc04e82648503 0x32dc0fb40b38166)))) (q (q (q (w 0x412480b30f0a 0x8428c80dd02ba 0x226c07b830a8167 0x303206ec4cd092a) (w 0xb4460581890282 0x133457e836702e2 0x2cc01080f784da 0x5761f783008283)) (q (w 0x13041a684470851 0xe2c3c381250a66 0x1e0463d82af0dda 0x30c3f841898f2e) (w 0x7de0928abb0e4a 0x6240fb81c10039 0x57418583d501ba 0x13343e1800104b6))) (q (q (w 0x2ce01080b30282 0x3761ff839b15fd 0x210c00a818d18d1 0xda406e81711622) (w 0x31ec04e81d8802b 0xfc00a80eb015e 0x1fbc1dd830d01c2 0xf3419780c1161e)) (q (w 0x31a424180d90796 0xda4128800101ba 0xf1a059c0210166 0xf5450084310892) (w 0x30406780cb0902 0x1de451185c10aca 0x3041df82a081b3 0x194c2e0856501b2))))) (q (q (q (q (w 0x28421740d98ef2 0x140a0a0c70b01bb 0x157c14d8189844e 0x1ac423186b70aee) (w 0x8240f4418d81de 0x14bc07080430326 0x63426182f70a5a 0x181c57285a10a6e)) (q (w 0x118c2d386250d8e 0x1c1416585771046 0x2cc00481210002 0x4840a080dd0ffa) (w 0x27ec37640438166 0xba06ec03701ea 0xef40b183db150e 0x1a8435b85bd0aee))) (q (q (w 0x118c077822d0982 0x31ec38586b30612 0x146422f87590f2e 0x2743cc8121022e) (w 0x10c0048001006e 0x8408e808d0932 0x2a144fd402f8166 0x27845ff80b68283)) (q (w 0xe2c0438579003e 0x126418484c107a2 0x27406e802f0282 0x408b8043006e) (w 0x1e6408e808d0246 0xbe01080b30012 0x27437681d901c1 0xdc1e68b0f0182)))) (q (q (q (w 0xda400a8c690906 0x48c0048001005e 0x2cc08e808d0932 0x2ccc64e402f8042) (w 0x3bc50085bd061e 0x96c01b84cd01ea 0xc041ea80090002 0xbc01080b301ee)) (q (w 0xdbc36483b48087 0x574021838b0982 0x23424c811701ee 0x133401080b3023a) (w 0x9ac441402f805e 0x118c31280c30592 0x21e05880e08087 0x23c06083e30001))) (q (q (w 0x31ec5ca806f03c6 0x56a058c7970f02 0x8442d885ef0c9e 0x118c312894f041a) (w 0x4dc3bb40b38596 0x37627e87f0816f 0x1e743ac8cd50265 0x7b41ce89bc81ef)) (q (w 0x3da0a0c1110486 0xbdc0aec0e10a96 0xfe20c6c02f09a6 0x76624a849701f6) (w 0x189424c81251205 0x307c46141f788c6 0x120449a8567007e 0x5b41bf8cc50182))))))))) (q (q (q (q (q (q (q (q (w 0xbc0fb815d044f 0x2b120aec021031a 0x1724174418d99aa 0x6345628103009a) (w 0x16320c6c5a70c0e 0xb9c116c3bf110e 0x8244ca8b9b0a72 0x1a843ce87970f46)) (q (w 0x2214605424388c6 0xbdc070818d029e 0x9260ae802f09a6 0x124c0cc8659027d) (w 0xe7c56484050b02 0xb2c5728a051792 0x1bb437386f70986 0x117c0288cc50046))) (q (q (w 0x118c312803d01be 0x3302028c7750d2e 0x221c1df858d05ce 0x1e8c29c82091736) (w 0x1b1c350879d0f2e 0x40406c419988c6 0x21d466987df00e6 0x118c31280090002)) (q (w 0x169c30387790b82 0xf424c818d026e 0x79430140738412 0x1dd434b8073009a) (w 0x3840c681370332 0x84124812300a2 0x2d2a039c02f02ba 0x6340a780730986)))) (q (q (q (w 0x924091805101c2 0x1ce017802102ba 0xbc03984d31349 0x283429c86fc81b3) (w 0x820aec3bd079a 0x32f4385418d83ee 0x217c143829f0a96 0x118c113862501c2)) (q (w 0x8406c802f031a 0x193c1438c9a831b 0x1a84070815d0596 0x95c23180510c4a) (w 0x3640c681230242 0x146017802100e6 0x1fc43ac820b0f2d 0x37c4fd86b30c86))) (q (q (w 0x366092899480e7 0x1cc04e86ab0001 0x2bc2e7829101c2 0x118c31285ab01b2) (w 0xbc010845f09a6 0xb64084407380a2 0xe541998a9b1232 0x1d643c08c7b0162)) (q (w 0x1cc01084e70f3a 0x2be02884630c4a 0x1d5c12380790add 0x10c50e86ad0f16) (w 0x1b4443581790186 0x1de42e081250f0e 0x2172021c5a70b86 0x4047841508ae))))) (q (q (q (q (w 0x7414882810d82 0x18942d580af0086 0xbc010807308c6 0x132461b407380a2) (w 0x37406086870906 0xec442440af8fe2 0x7402187908163 0x366028802f0f02)) (q (w 0x60c0008c7b0961 0x14406c84d300e6 0x36404e81c1005e 0x1cc26981830002) (w 0x76405840dd805e 0x1f402740b188fa 0x1fc402086b30056 0xe643ac81e30c86))) (q (q (w 0x27414886c1013a 0x37406c80b10002 0x2afa020c0730042 0x90c0a780e116fa) (w 0x27ec2de813b02c6 0x134c00080ef0d66 0x1ce00480370522 0x1c2c20184470329)) (q (w 0x126403989fb0dda 0x4740908291011a 0x24000809d0246 0xbc0208051006e) (w 0x3cc07040738042 0x1bb40cc80b18a72 0x1bdc05940d98f46 0x15b40cd85168167)))) (q (q (q (w 0x2e5c18783d50a02 0x9e422381c50cf2 0x36411180b30716 0x4ec1108c9d029e) (w 0x1acc51185bd0d2e 0x8743bc80ef0eea 0xa44091809d09ce 0xdc039803d0932)) (q (w 0x10408b80090002 0x2ce01780510042 0x13041e681c704bd 0xdc039803d0932) (w 0x48c0178051022e 0x8601080b30082 0x145c2b681430825 0xbec5cb850107aa))) (q (q (w 0x88464e814f170e 0x3bc3598a230b7a 0x84223809d0ef2 0xdc03982910166) (w 0x14402080090002 0x10629081048043 0x16c2028c2c90b39 0x1ce069839d0fa2)) (q (w 0x23840a7883501cd 0x3bc4b881cb061e 0x2fa418c40b3807e 0x37660e800081b3) (w 0x170402882b11221 0x8bc01a40e78ef2 0x4e40f081b9005a 0x17040288911143a)))))) (q (q (q (q (q (w 0xd62d385c30ef2 0xf5447086af1265 0x29455c843f061e 0x14f409f84b70002) (w 0x31ec627829d0a76 0x16443978919050e 0x189435b89710d62 0x118c0778507088e)) (q (w 0x1e743ac87a11012 0x12dc00040f38aee 0x1c640a9881b027e 0x12dc06e41098e0a) (w 0x4fc677858f0442 0xb2c3b2854b0a92 0x3720a1c1c309b6 0x1fcc20082210a06))) (q (q (w 0x152c283881b19de 0xd4046801d0286 0x170c07789710d6e 0xa4414381790b4e) (w 0xe0426d87870532 0x118c36385a11046 0x14e42b085770596 0x136c1c081c30212)) (q (w 0x5e414c829f0b42 0x1e1c41186b70d8e 0xb2c2bb84630ac2 0x120201ac02101e6) (w 0x157c1ea82ad05fe 0x3bc3588577100a 0x55443f40dd8182 0x1c9404e86c081e7)))) (q (q (q (w 0x434001410990d6 0x8e4013414388c2 0x29c0b58ba10506 0x3820aec0e102ab) (w 0xfc0aa40ad815a 0xf9c25f865e82ab 0x60e1f8827a82d7 0x62a0c6c16501c1)) (q (w 0x66e0888199807e 0x7061cc80f70319 0x4c4260838b0cdd 0x1c4c052845308ae) (w 0xb2c0698787053e 0x9741cc80c70382 0x664099818c818f 0x31c630879d0eb2))) (q (q (w 0x83449b845c818f 0x1e1c14c829d0a96 0x33c3e885610b4e 0x146406382cb01a6) (w 0x55408840c784ce 0x1de403785c101c2 0x66a0aac035018e 0x31c3cb87790b82)) (q (w 0xd4063815503e6 0x55627c813e818f 0x1d643cd82d90422 0xe5464a83330f3a) (w 0x118c312891918a2 0x14c416c806c8333 0x1d643c083950666 0x118c31289190f3a))))) (q (q (q (q (w 0x20dc14e83ce80db 0xb2c2b08a1b192a 0x1464037804b00da 0x1fc423186251232) (w 0x1de42e081990222 0xfdc1db406d818e 0x1c2c22981b506ca 0x72c18f87810122)) (q (w 0xb404f419b811e 0x20dc14f875700f2 0xb2c50d8c950c36 0xfc03683eb0336) (w 0x17040cc87f10222 0x31c23187790c4a 0x19a036c0350836 0x1e8418b87010a0e))) (q (q (w 0x118c35b86a10f3a 0x3bc4b887791446 0x8cc67740678002 0x286c3e8829d034a) (w 0x34c06780cb0ac2 0x146409e80670596 0x3bc4b88001006a 0x189448c85a70b86)) (q (w 0x99c010806d08c6 0x28642948abc80cf 0x1d643ce816501c2 0x4fc10885e6813f) (w 0x189448c84f909c2 0x34423187590f3a 0xb6436840c7819a 0x1e6c0638165841a)))) (q (q (q (w 0x19bc0298028818f 0x286c14f87130262 0x19c63080c701a6 0x14e231862504ba) (w 0x27a033c06f0319 0x118c312891902ca 0x2643bc85c10222 0x14c0f980010fe2)) (q (w 0x34429a405380da 0x1e0463d86230cea 0x345204fc0350f36 0x1fc430d88370132) (w 0x325414e8c510f16 0x27c16585611436 0x17042de891900a6 0x118c3bc80ef0c4a))) (q (q (w 0x14e01a806d0002 0x2664106821114d5 0xe6407b853912ce 0x1a843d187a10f3a) (w 0x34423186251232 0x146c376406d8f36 0x7f410980e1077a 0x141c4b38be70a9e)) (q (w 0x1e840368c610a72 0x1b623186a10f46 0x1b5423a848902d5 0x1944025835717e2) (w 0x31e3bc85c10222 0x23c06380b30f2d 0x1a5c03687f10222 0x1e8c3bc87750b82))))))) (q (q (q (q (q (q (w 0x843ac87a10f36 0x1b620d803500a6 0x2e405e80690cdd 0x29412e84570262) (w 0x1e1c143829f0e26 0xb2c1a082cb01a6 0x12fc2be406980da 0x1e74341806d87ae)) (q (w 0x2ce06680d10eb2 0x84c53582630dd9 0x259c070820d0422 0x2cc630853917ce) (w 0x1e6c3ce86a101a2 0x2ce23186251232 0x1e7434181e700d9 0x2f9c37f406d8eb2))) (q (q (w 0x26403687970a72 0x1e6c3d180b30fe2 0x118c35080010f42 0x1ca036c7790b82) (w 0x1d842b08179041a 0x118c3128a1b1232 0x1b4165834101a6 0x8403487750d2e)) (q (w 0x2a94138406980a6 0x3cc2d8406d8c32 0x33403685310a6a 0xfdc03a406d81a2) (w 0xfac38584570262 0x1fc4063808f0122 0xccc09282d900da 0x1e6c3c08c7b1232)))) (q (q (q (w 0x16f43ce87590f42 0x118c31285ab01de 0x106c03480530042 0x3254628406d806a) (w 0x13c2ca878880e7 0x9ac09d8079005a 0x186c41b8111168e 0x2ac03982050fe2)) (q (w 0x1b41658a1b150a 0x16ac3bc85c10836 0x1a402984630c4a 0x1b648c809e809f) (w 0x10c03986230039 0x16ac027800100da 0x3bc31285c10b7a 0x14c03484630ef2))) (q (q (w 0x313c24c84f68087 0x13e2da83e3014a 0x120c270851d01a9 0xc1a8803300ee) (w 0x1b1c312845f0286 0xaa2019c0c108c6 0xda42418499024a 0x1c2c0d586ec80a7)) (q (w 0xf54070809300c6 0x133c39a87370216 0x4019879700a6 0xd402180c1009e) (w 0x288c3d087590f3a 0x572019c0210ef2 0x13e01f818319aa 0x1e5c07e844f037d))))) (q (q (q (q (w 0x1704088803f00ce 0x287c2f340538ef2 0x2464024852909c2 0x1e5a031c4630c4a) (w 0xef42be86ed0a36 0x15fc0fe864100be 0x141c39789671006 0x1e8c03180e10a72)) (q (w 0x13c000809900a6 0x246401987f10222 0x189435085c10d2e 0xd423187790eea) (w 0x1e843ac879d0086 0x29c1f140338042 0x5f4677404f8182 0x5e400181190fb6))) (q (q (w 0x170c3bc85c10f0e 0x3bc4b8813d0b4e 0x137426d85a080a7 0x14c4338cee80bf) (w 0x169c2e1817904ce 0x2ba029c787050e 0x117c00188ef0932 0xe0778971027a)) (q (w 0x8e42d881b70299 0xa0c13f839d02be 0x3840298003011e 0x32c22f813d034a) (w 0x3bc4b8856102f2 0xa6414387750d2e 0x118c363805f0f0e 0x4bc18440038596)))) (q (q (q (w 0xcd4378838b0982 0x1264098848107de 0x1392029c72b0e1e 0x162c2d085a30702) (w 0x280421883370892 0x133c39a873707aa 0x117c321803f0876 0x1b1c02f87791446)) (q (w 0xb94070406388c6 0x14c031810d0282 0xa6414f805f0006 0x189436385c10c0e) (w 0x1de42d3878703fa 0x13c000856108c6 0xd401080c10186 0xe01982cb0086))) (q (q (w 0x1e40dc805f0d79 0x20dc0bc86c70532 0x118c3c387f10c36 0xc16582670ac2) (w 0x1c02001c0350066 0xccc18786250ff6 0x126407d81250ed2 0x843e185b50986)) (q (w 0xc3c080350086 0x186455240338182 0x1acc2de82d900fa 0x404e80ef0f0e) (w 0x1d643ce80350066 0x31ec3c080210f42 0x13e3f880338006 0x24442e84570e15)))))) (q (q (q (q (q (w 0x10c01a804f011e 0x2027c0030f02 0xcc02780539416 0xf8a019c0030f02) (w 0x75413580c10146 0x72027c2cb0f0e 0x18940618109192a 0x2a14027800108c6)) (q (w 0xc01982cb0f0e 0x3452001c0350086 0x20dc3f8829900f2 0x17c001826b0c36) (w 0x118c3c381790d8e 0xd401982cb0ac2 0xc5c1d183928007 0x288c32985c10dba))) (q (q (w 0x682019c7790ca2 0x20744d6879b0596 0x3184434844b0892 0x1b1c08e80010202) (w 0x67c3bc8a2308c6 0xd600480ef0d62 0x1f9c16585770655 0x1e843ea88db15c2)) (q (w 0x243bc86510002 0x10e0108003006a 0x112c027c4490b09 0x19e4048c3300c7) (w 0x409e80430aee 0x118c36386b70d42 0x3bc358819f12e2 0x10e01080030012)))) (q (q (q (w 0x141c3978ae50311 0x25842bb89330912 0x1ee43df875d07ba 0x401a80430f2e) (w 0x1ac423186b70c4a 0x84001800901de 0x7ac27686c2806b 0x3841e682090686)) (q (w 0x45c02a86ed0f36 0x48409180090002 0x172021c25d0206 0x168440483db0a76) (w 0x17628382cb0aee 0x48c000881d0086 0x118c36386b70d42 0x1ac40cf85a70c0e))) (q (q (w 0xc004802101de 0xd0a021c0350732 0x1f541e6897915e2 0x1a600480010192) (w 0xf6a036c3850dd9 0xef41e687e50a0e 0x25e41a88123147a 0x1adc35080090002)) (q (w 0x1ce3bc865108c6 0x1a4039805d0f35 0x67c01a83990086 0x1adc36386510d62) (w 0x118c3bc80ef0d42 0x48c01080090002 0x112c36c40358006 0x41c02588d50087))))) (q (q (q (q (w 0x24000847508c2 0x330c22586d680bb 0x122c244805d08ca 0x19442e08a230746) (w 0x1a600480010ef2 0x2fc41ab87f700b9 0x1760048001062e 0x1b2c2cb82eb12cd)) (q (w 0x18ac00040739036 0x160407840758012 0x165c2a840778532 0x143c414858f05d6) (w 0x122403b85990896 0x1b8411088250916 0x1adc36385c30596 0x118c2d386250d42))) (q (q (w 0x1f6c3b287d5103a 0x8400480010f42 0x10d2048c003006a 0x24e18b846108da) (w 0x164c29e829909fd 0x3841048be703d6 0x141c0498c6100aa 0x34c06880cd0f3a)) (q (w 0x408b81010206 0xd401e81210246 0x288c23186a10122 0x242d386070ef2) (w 0x93c2a140558006 0x17446a8359020e 0x1de43288653027a 0x41ef80ef12e2)))) (q (q (q (w 0xdac370405d8012 0x10c02e40938596 0x2400089cd06b2 0x141c3f984630d42) (w 0x11cc23880ef12e2 0x1e5a021c7790ca2 0x170c3ba80430126 0xd404880550b4e)) (q (w 0x1662021c0210006 0x1e5c22582cb00ee 0x122c244806900e6 0x1a8431280010086) (w 0x15423186c70d6e 0x25c404885070fe6 0x10e001800901de 0x137426d877300bd))) (q (q (w 0x1adc350804300bb 0x10e04884630d8e 0xc5422586790d79 0x1b8423382b300ee) (w 0xd4403682cb15ca 0x1894238847307be 0x194423186c70d6e 0x1fcc2d385c30ef2)) (q (w 0x1a607789710a0e 0x15c42a7859707b5 0x122c24480730896 0x1a84091800100d2) (w 0xe6400484630d6e 0x154021805d0a0e 0x1adc3508091006a 0xd600184630d8e)))))))) (q (q (q (q (q (w 0x119c272840100e5 0x1adc3508075139a 0x1ee2021c50708c6 0x6443898043068a) (w 0xd43cd87610fa2 0xc090811d022e 0x12fc35140358122 0x45421a804b0102)) (q (w 0x277a02aca230b82 0x1dc2d080dd0a7a 0xb2c06780cb15ca 0x1adc31280350f42) (w 0x15dc01084630d8e 0x111c1de827880bb 0x408b88d50a86 0x11240d040698012))) (q (q (w 0x1e5c40482cb0896 0x40c02e80690f76 0x1b1c22f80010202 0x243bc865308c6) (w 0xd4001811d011a 0x214c3f3405d8aee 0x16844ca88370a6e 0x118c36387a10596)) (q (w 0x1742bb802109a2 0x13e027880880bb 0x1a843ce8ccf00ea 0x4f423186c70d6e) (w 0x2400080ef12e2 0xb2c02f804280db 0x117c000813d00da 0x3bc4b884630d8e)))) (q (q (q (w 0xd4001811d0012 0x17e02e85770042 0xa64225844909d1 0x141c61988090e5e) (w 0x17c3cb875d15ca 0x1894000857700ba 0xc00484630d6e 0xe2c223827880bb)) (q (w 0x12041ea83ef0862 0x408b80c10202 0x24da02fc4990012 0x2204660896f1322) (w 0xfc02583a109ae 0x1a8408a856500aa 0x169c2e187790b82 0x1adc363807715ca))) (q (q (w 0x64c30d84630c4a 0x220202ac2cb106e 0x9fc35e8287041a 0x23c664809d0132) (w 0x17c30d822100aa 0x1efc1658ae500ee 0x1e843ed87650192 0x1adc312845f0002)) (q (w 0x1de451184630d8e 0x47404680210012 0x15601a805d0006 0x40c02f80690c21) (w 0x25ac23f40698202 0x10d422383d504f2 0x17b2036c4990866 0xd4413c847f088e))))) (q (q (q (w 0x41c2a18461077a 0x408b831700da 0x1de451186530012 0x293465b406d8932) (w 0x135a040c881050e 0x64c040820906c6 0xb2c30d88370442 0x1a403686110f2e)) (q (w 0x118c312805d00aa 0x2343bc8a230ca6 0x15601a8003023a 0xf340ca8a6d0611) (w 0x23424c80c9195e 0x2dc437e405d823a 0x111c40d40698dda 0x15dc03483cd04f2))) (w 0x1adc08b84d10f6a 0x1a6046800908c6 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1753174),(1,12482510879),(2,220454363217930),(4,1761313),(10,71032915284523648158195827),(14,12215099446),(16,15503671327),(17,8634116637182481219617),(18,824251651280019604),(19,833264898855452814),(20,7637672708778065272974),(23,129208119935007),(24,1414163272303001611),(25,284757342565251230070105980959),(26,14631256095),(27,12214255649),(28,792727004046802990),(29,100058712506398),(30,10469916705),(32,579425459663894030720105799722),(33,255045874559048452434743795740),(35,79170139185167),(39,7708226808319198049493507803389986),(40,32438411845661),(41,963800558974787610),(42,13825949727),(44,117661637238967),(46,8486488676031086731295),(47,846817181352754732743461691419),(48,7969808679346279465096),(49,940945655312388588804866777122),(50,103916265455784),(51,940948082461258896504322187298),(52,4665496489145865065891337567698960),(53,842273747042017394),(55,355810211233259546),(56,6789226075715606405146),(57,13873608924723545833505),(58,5302198305),(59,1711574588062138421),(63,56523849355593576647745559),(65,10183021592041931055122),(66,56523960509000859153277068),(67,8634116660276856209454),(68,65289853400927223210492040),(69,113809185431598),(70,1277980),(74,1396163716931960857),(84,100617260679225),(86,118211392749614),(88,1630430068432789550),(91,166029410254883),(95,1693479915943264286),(98,409870999954382877),(100,1035907085977788447),(108,2028453909628634261218054658916386),(112,1425454),(115,17614299331203142851646336048474349597),(117,2066251526631850197006),(118,129208120197234),(119,420),(122,100065222271009),(125,121510733488343),(127,644071375254192175),(130,70730646877534465519370282),(135,1288047087694594070),(136,1288047087694594062),(137,1288047087694561294),(140,10551893420373096783894),(141,579410950266383153657041829919),(143,70730646931632084994351118),(147,981902930159788147),(148,10470162465),(149,10201727009),(153,3689560502618242146318),(159,14905419600110310195234),(162,7932991746888389877783),(163,8670811987840976789619),(164,113812742193227),(165,48384350765078),(166,12081004712),(169,14429650968),(170,247615512838131851835461591067),(172,1657384043480326221),(173,1324114368627277863),(176,96768768680078),(177,93698613726890970654892070),(179,1040455771018895529),(180,127008761233577),(186,6936818041063652671602),(187,8043730759781446647841),(189,118209781375022),(191,127006882013353),(197,118211393020046),(198,15772082222),(199,1908873),(202,990910679170097297),(206,15503843473),(207,1666451723256750181),(209,2140029502325308669962),(211,10994736881380184383498),(212,102815948431406),(216,197369316966448),(217,10552591570132613808154),(218,14228750536),(223,14228791503),(228,842273745968218226),(230,113813010899089),(232,2332729674414459505956166010355734),(233,129206173704365),(234,986406528108871734),(235,842268248410013742),(237,8154280614884291125279),(241,282276625233717865230715060255),(243,10551947481160811274251),(246,166029410197518),(247,842269347316768798),(248,8080642294217038151822),(250,3689704624953277808671),(252,4665493985154719288114523450630166),(253,15503999022),(256,1017933926738837618),(259,111833681743350910123655184),(263,128652524994609),(266,129204361732241),(268,1441245343005392928),(269,1693479911446478878),(271,1058448727105191982),(276,7600878292668978028559),(278,7464194159418434576872797108559906),(280,119311374639219),(282,11289920815357093109778),(285,102816485367922),(286,102816619585650),(287,127008761249990),(288,100067639189619),(293,124259512541298),(296,129208120172751),(297,115461137539186),(298,517963990832963606),(300,124256894992498),(303,15503843374),(308,927825092095434830),(315,1040440376714526776),(316,986407079609893021),(325,113811265994798),(329,129207784661199),(331,100059517993007),(346,15532676472404940611606),(347,544750443698991235197847158899),(358,103371201042077302919839766),(359,30225064149929771279728650),(361,130872971697813208642543630),(363,129207784415402),(368,990910679505698961),(378,69520835506110756309753871),(380,8782565635006407006921444039057430),(382,10470228001),(386,70730204191705493173559326),(388,14564294809),(392,4243233072146943696927),(397,104580126996799920915529759),(398,127005874413600),(400,24696889392),(401,113811332997265),(402,129208120172658),(403,4243228573493239406624),(404,113810863341614),(409,175925887426592),(412,1040449723436286066),(413,118211392749710),(418,113810192146577),(419,986402131404865678),(421,117659959230487),(425,470998320466051795553780915749505871372314),(429,120410617634973),(431,6693457639999320171120349900070922),(432,7785373773),(433,9731956782),(439,1058472920589369458),(442,1630361895557537869),(444,12765556771658379026443),(445,12282290222),(452,927841584031326240),(453,14228791441),(454,113261911859232),(455,53199082463666751791022216),(456,118209782366254),(458,3691380768),(459,102266795458590),(465,856757880895007686586643243027),(466,63229100089386),(468,202317119479825),(469,1504246261309063182),(470,55497297290311987246705503494408912910),(471,1504245711217672206),(482,842273747646120104),(483,2028456387322359838346022978994186),(484,1017933376915390515),(489,114861309292490270379434082),(491,481935193746874447),(492,6899906535768945041562),(493,13873608931871109546017),(496,11812397102),(500,767579347320991775760293568543),(502,118211795902578),(503,120410819158130),(504,120410953375858),(506,117661972979827),(510,513467539037544486),(517,14832697501),(518,124259109585010),(520,13355960682153648021583),(522,83566574952471),(523,1017933376915914866),(526,58829979639850),(527,103916399558813),(529,199018785882154),(530,127005405601937),(531,19109721492803252088469610600157429778),(533,65289927079803383096459400),(536,1540279456911474710),(538,1540278906820018198),(539,819738698756382743),(540,129206845038734),(550,124258908258418),(554,247724370401951767),(556,13577857607012240982063),(558,8782565638935489725668479102959648),(560,463918595677175822),(561,413),(563,450410545104248866),(567,1558296054712647754),(570,1558295504352788506),(571,391843957598208031),(572,102816619053134),(578,986405979695562867),(582,85769625231420),(584,1441254139098431518),(589,11437445244293988343833),(593,8633859946850014077069),(594,13208904702351903080478),(595,8634062632476034154611),(596,1053962164874338334),(597,100949106358957323512569887),(598,100059584921630),(599,14497276047),(601,3210003715041821712398),(603,1824012830639841356),(604,127558852731055),(612,194621209362531),(614,129208120270962),(615,15705358563),(616,15436898419),(617,15705333875),(619,11409670193),(623,1837523629186318408),(624,213857293451274),(625,216056316706826),(629,490950089381412898),(633,14698537165),(636,1824007879146070043),(637,526981084618227746),(641,930965972413156858389449736226),(642,8523143403577723453454),(645,119861197004915),(649,968374535332503582),(650,12148154512),(651,15638003880),(653,896331460222980056011221336171),(656,69521277926230652866912298),(658,79168595558430),(659,990905730965176473),(660,14942074387581001416719),(666,4206118886174890352650),(674,15906472108),(677,3959808032),(681,13577181984602884276258),(682,1072086298937728802744458010638),(683,824258247879999602),(685,7343088965789655503642497999257626),(688,3959816224),(690,10551893420373029634070),(691,124808731189362),(692,134155586912370),(693,134155586650226),(694,134154512908402),(697,100065222066206),(705,255041945181199821217651351566),(710,32644686820714090854678562),(716,63145794518829499165175907157927165986),(717,940945662838588103936665059362),(719,100065222295584),(723,432),(724,64684246648805621980454938),(727,13577731479838690959414),(728,14315123789751604543522),(730,990912328974418034),(731,517972787999858726),(732,15089887040847405711394),(733,467996951341241270804879163528),(734,3449143),(736,3514655),(737,3547451),(739,14430126223),(741,124259244064882),(743,3691372576),(746,3383583),(748,26296202859679909463449626),(749,2914918847612801204241),(750,15638143153),(751,3547423),(752,10662668463157113323554),(753,14499591230488700059682),(756,1630431714076123171),(762,3186987),(767,8523287577596651708530),(769,13356496664934795034666),(771,3547439),(772,517972787932479526),(775,3383607),(776,113259361976353),(777,247723820377620494),(781,32989308665882),(785,10551929453568162258970),(791,3547457),(793,842274297670320242),(800,1842027226665984034),(801,17594266599438),(807,175925887434799),(808,3514715),(809,3514703),(816,10469253151),(819,196819494387782),(826,11437373169657520209951),(831,2066251526631850164238),(837,7505070978810781986970028349177906),(839,12282306713),(840,127008761110678),(842,4026916896),(843,3416427),(844,3221487645),(845,3481963),(847,7718240312),(852,127008761127078),(856,3449203),(857,30790016974870),(860,13208904697946609213470),(863,30239724142617),(865,63228496011351),(869,6912933944),(870,1441251946517626912),(871,79168863993886),(872,4026925088),(877,47832447205401),(879,7785349176),(881,129205167054999),(884,8375664079363223412878),(895,1053956124741918766),(904,1396146123604959254),(910,96768433111086),(913,1540278906014588953),(919,7785513064),(922,1017933926604423282),(923,124259042738290),(924,842273746773524594),(937,1058473471284658290),(938,118761685901495),(952,118210788794518),(954,416),(955,166029410254886),(956,428),(957,777500097263769101223275757627),(958,8338910223695779127410),(963,4026990624),(969,102816686727282),(994,886435798775263908915116195919),(995,837770147146154099),(997,424),(1013,120411020517490),(1016,17594266632214),(1018,1053962173465305230),(1022,113259898847265),(1025,7181500496),(1027,101167352037399),(1028,7785472088),(1032,10551785325185745502233),(1037,206715971493976),(1040,1099002566443196530),(1041,7718273084),(1043,58829174079505),(1044,6980042808),(1046,13872933445806295253082),(1047,7181303856),(1048,26391433527334),(1052,1058448728715903022),(1053,3481959),(1055,355801964828868625),(1056,8633918500793740501106),(1064,6912868400),(1066,1058448728514674830),(1067,11142297321521979711530),(1068,8670956121171934175346),(1069,124257364795506),(1071,175925618925600),(1076,846820508149126327687409426454),(1080,6936818044912748806259),(1083,846820507706404471567714803734),(1084,12214280222),(1085,113812742217870),(1087,170427993702438),(1088,175925820325936),(1091,202317387653161),(1092,113257550340174),(1097,7969961814928823419033),(1099,3481935),(1100,842273747041992818),(1104,3416379),(1108,846779546565034098),(1110,3481903),(1116,856725237389638826925274415130),(1117,842273197286178931),(1118,129208119345182),(1119,481935193209561117),(1120,119861331779699),(1122,3416445),(1126,1062978718233223343),(1127,8634112118189757710366),(1131,13356171447),(1134,11141234737),(1137,96766553079847),(1138,1053905541636317214),(1140,116560246309013),(1144,3481969),(1145,102816619290738),(1147,109413957820530),(1148,1053962173465280654),(1152,1040432681274703918),(1154,12416630957),(1155,1053962723422486682),(1158,8486484158686758821927),(1159,65894353303266140340469810),(1164,21475270688),(1165,102816753819802),(1168,130872972157180921396854798),(1171,287),(1172,17044175241230),(1173,3416435),(1174,8634112154473641828406),(1177,203417369329714),(1180,199018786078794),(1182,32342566095827116572925966),(1183,3800344561948100517910),(1185,32342123373969347006685210),(1186,120410952818802),(1187,11806970149549589790752),(1188,321),(1190,936862535503691847),(1191,4026990640),(1195,101167352111254),(1196,103915594293390),(1197,96218677321870),(1199,8634062633025789968498),(1201,206715904393272),(1202,208914390679612),(1203,202317388111920),(1208,3449191),(1213,14430126247),(1214,584378731273512074013100851360),(1215,70729761325728686972256298),(1218,1612351895698726950),(1221,945853785933807672),(1223,93469629595694),(1226,7718395964),(1227,1693416687648833561),(1228,486447589735653418),(1229,1914056233065988110),(1230,3758489632),(1234,127008761307319),(1238,103367400792108542871592982),(1248,1053945129088696474),(1252,3758358557),(1280,47834259308566),(1281,311),(1282,7785504828),(1287,8670811983992618975386),(1288,2028466291749552967052931537059858),(1289,129206576603341),(1290,1058448728514674833),(1292,3758481440),(1297,3514711),(1302,102816485294234),(1303,63779392602162),(1304,3547447),(1305,522480784801194034),(1306,10551893412126692425745),(1307,14497276114),(1329,11806974655894640771104),(1331,129207314825421),(1337,12765628834200219279389),(1340,129207783759947),(1341,927841582420713487),(1344,1842027227269890082),(1346,12215058489),(1349,1058449279075868826),(1356,2312442300355490579888528234397719),(1367,208914994782300),(1370,14905419605058649391138),(1376,12322906976431257542670),(1380,1630361895557636173),(1383,208914927673436),(1385,16443408573),(1386,8670960626971792859293),(1394,21475319849),(1396,13208386729563971575887),(1399,526977238139502632),(1401,100065222270992),(1408,10551929453568162258958),(1419,114363102470286),(1422,109413152407694),(1423,8670987648019868377263),(1428,1040428282691272873),(1430,128104447197230),(1431,7718404188),(1437,118761685827751),(1441,103915862720668),(1442,103915862761628),(1449,202317388120111),(1455,25233760344),(1463,203417369460786),(1467,6369444173129812637842476311650351),(1468,1058470169796755610),(1470,15503999119),(1471,203421664567378),(1477,113259361722383),(1479,100616656707630),(1482,355810211233259542),(1484,1441237646423883806),(1485,202317320814639),(1486,1657453312712507422),(1487,11812593834),(1495,102816753819818),(1501,224308023312483),(1510,103371644007166285533864018),(1515,15704367134),(1517,8043744286519219970071),(1518,96768768680081),(1520,96218677321873),(1523,202317388111919),(1526,463918595676708878),(1527,97318390079534),(1530,15638143144),(1534,170435509936178),(1537,96768767614991),(1546,128658296356969),(1557,124806650757288),(1562,7453326878976280207414),(1565,990912328102273181),(1580,968374535332282392),(1581,129207784317098),(1588,129207314809039),(1598,1053941280395296874),(1599,927840490828922958),(1600,8486430115490425069607),(1605,1693479911513587742),(1609,963870386016215063),(1611,1035926881885814886),(1614,11437373169657520111647),(1616,9664077854),(1618,981863889644036127),(1620,128656685768782),(1623,126454038577185),(1627,113261912113209),(1630,127005942538393),(1631,129207784399023),(1632,14021182880059786469424),(1636,1035927976699158551),(1643,981883686357368922),(1648,1540347076943732758),(1656,10201014302),(1658,968374537144442910),(1659,129205167063086),(1662,1058448728111824942),(1663,1914121654074990606),(1668,1040455771018879144),(1669,1035945572240769113),(1672,83568857112606),(1675,109412029908202684592807978),(1676,1612345298024603689),(1677,977393278989377552)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2563694 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfbc1ed85750ef5 0xb2c13c81b5077a 0x1bb468d85270a0e 0x1adc35081170256) (w 0x12642d385c308c6 0xb2c039896480db 0x111c184870b0e36 0x1b41e6827918d2)) (q (w 0x15402e806909e6 0x1a8435b86c7011a 0x48c010811708c6 0xd40018121023a) (w 0x181c0f685548007 0xa3410882f28043 0x3840fe8424806b 0x1a60a7827680ab))) (q (q (w 0x9d2036cb1d0775 0x3bc2de86431806 0x9cc123853480e7 0x44c015815704ea) (w 0xae2ef8a31021e 0x382040c11b0f09 0x15c0704091835e 0x24e0b780e080af)) (q (w 0x38204cc16d01c1 0x2564070409f842e 0x2be4ad80e08157 0x382059c8cd01c1) (w 0x2ca407040b98dd2 0x32e5f080e0818f 0x382066cb9f01c1 0x215407040cf963e)))) (q (q (q (w 0x3560e680e081a7 0x38206ecc3501c1 0x58407040f18a36 0x3de42c80e081e7) (w 0x38207eca1501c1 0x5d407041099a12 0x4560ee89c08217 0x38208dc1dd0945)) (q (w 0x255c07041258972 0x4ee54580e0825f 0x38209ec1ef01c1 0x32fc070414197ba) (w 0x57650780e08287 0x3820afc6e301c1 0x1cc0704027804e 0x1b603680e080e7))) (q (q (w 0x2070c21501c1 0xc3c03441618012 0x99c001839680d3 0x13ec0ac859882cb) (w 0x8442338c8b00ee 0x23c446286250d6e 0x118c4a784490896 0x141c36587cb0eea)) (q (w 0xb2c3a7874b0e76 0x584133887902b3 0x5ae001874102ca 0xc9a0b6c02f0e81) (w 0xbc28c87410e96 0xb1c018416f82d6 0x56c2f884e30bc6 0x26c288857b02c6))))) (q (q (q (q (w 0x20a436f88a11462 0x8ac3ba85a70d66 0x24ac21089328063 0x5843ba86b30062) (w 0x1d2c39d826710f2 0xbc27387410456 0x2202018c16f02d6 0x18bc51885c316ee)) (q (w 0x5b40b5409b8596 0x21e404d85a682b7 0xc40b5802f04ce 0x6040a6403182b6) (w 0x2f403089050137 0xbc01888bc82b7 0xc3a0402f82d6 0x2de09c80b68063))) (q (q (w 0x20a2034c0690e45 0x2b2425b84df0a1e 0x190409f840515de 0x2594273820d140a) (w 0x124457282cb00ee 0x1d4439d874b02b2 0xc4133800310f2 0x18943ba88c50d2e)) (q (w 0x5940b084630d6e 0x80c54c402f805e 0x2674137827305aa 0x28c4231862505de) (w 0x1a404a40318b4e 0x288c2d38a31052a 0x64c22e40698ef2 0x84412380e6812b)))) (q (q (q (w 0x1b4430d87870372 0x146406182c900a2 0x74392878b0f02 0x634017873f005e) (w 0x1440c6803680a3 0xef40784051805e 0x200c34b86cf03fa 0x141c165856117ae)) (q (w 0x1d043a8874f0eea 0x2e72061c0510006 0xda073c5071942 0xbc02880c30dfe) (w 0xa5c3c040c384be 0x1d02078c0c3005e 0x30c0b1c0030a96 0x2f4005828282cb))) (q (q (w 0xa1c67883090142 0x21441de8a130922 0x45c001874f0412 0x30c0b284630c4a) (w 0xbc39f40f181e2 0xd54291416b8006 0x5be2838b9c82db 0x118c350874f0412)) (q (w 0x3c600180c301e2 0x168441184890a05 0x15dc165807715ca 0x1adc36380150e92) (w 0x1cec3a084630c4a 0x5940b0802f0e7e 0x5600180f1117a 0x124416585891409)))))) (q (q (q (q (q (w 0x18943a08209173a 0x543a884630d42 0xee200ac0030186 0x1f1a061c23f0796) (w 0x1443a885b7029e 0x5ac001874f0a0e 0x316414f821a81e3 0x1443a88ae90002)) (q (w 0x1d3c23186b70e8a 0x5ac3e5883b0006 0x1cba078c0f1002a 0x141c57488891952) (w 0x21da0b2c7cb1076 0x21a20b5c7b904d2 0xb340b583171a16 0x5d61bd827c82d7))) (q (q (w 0x135a0bec0030e9d 0xb2c2b0820d012a 0x1d2c3a0802f06c6 0x344436540958b4e) (w 0x254372418199e2 0x1f2c28388f10752 0x3c400a80030e8a 0x1d0204ac16302fa)) (q (w 0xc017873f063a 0x12242cd4095812a 0x231431282eb01e3 0x564165846711e2) (w 0x1f2c3ba846300ea 0x58401e80df0086 0x1d143a5873b0e82 0x2ba4001874f002a)))) (q (q (q (w 0x1443a887cb1076 0x543a2809502c2 0x86a0acc0030e9e 0x1adc3638577009e) (w 0x58423180750d42 0x1d143a5873b012a 0x13e001874f002a 0x23c4462862501e1)) (q (w 0x1d402182cb08ce 0x37c3e5877508c6 0x1d0404a804f007a 0x543a2874b0e76) (w 0xc0ac82090e9e 0xdc1b180868087 0x1782017c095005e 0x3304247812d0a7a))) (q (q (w 0x2b9403b859b053e 0x82424882cb08ce 0x1a8435b86c700a2 0x25423180750c4a) (w 0x1d143a5873b0e82 0x13e02d80150006 0x12445eb82cb1981 0x2314312802f0412)) (q (w 0x1f2c3ba846311e2 0x10c0018741009e 0x1f2c67f8504805f 0x328402180511716) (w 0x1d1401786e50786 0x1d42021c0150006 0x32843728043104e 0xc00a8745005e))))) (q (q (q (q (w 0x1b200ac2ab0007 0xc048836900ae 0xc2688142805f 0x305414889628087) (w 0x13e23186b70f22 0xa028c8bb0005 0x8ec001405b846e 0x21e16e800280ef)) (q (w 0xa04ac1ad0005 0x35c00140918122 0x37e15d800281af 0xa078c2bd0005) (w 0xafc001412d8582 0x58e161800282b3 0x8d20bec015034d 0x8f40014183802a))) (q (q (w 0x6460d480028313 0xa0ccc2b90005 0x1ce4001419b85be 0x6963c980028343) (w 0xa059c0b30005 0x2de400140b98172 0x68e00a81a2834f 0xa067c0cf0005)) (q (w 0x75c00140d381a6 0x6ae48d80028353 0xa0d6cbaf0005 0xf6400141af878a) (w 0x37606e8002836f 0xa0dcc8210005 0x210400141c18c66 0x3de07b80028387)))) (q (q (q (w 0xa07ec0fd0005 0x42c00141c590b6 0x45608a80028217 0xa0e3cc3b0005) (w 0x21c400141cb9132 0x4ee09d8002839b 0xa0ebc8390005 0x33dc00141d9883e)) (q (w 0x786454800283bb 0xa0f6ccfd0005 0x11e400141ef94c6 0x7260e4800283e7) (w 0xa0fbc8f30005 0x4f4001420391ee 0x8162ff8002827b 0xa0a1c1430005))) (q (q (w 0x1df4001415d82ba 0x16602c80028417 0xa0afc15f0005 0x28b4001421187a6) (w 0x85e15b8002842b 0xa10ec35b0005 0xfa4001422395aa 0x1ae0358002844f)) (q (w 0xbe210fc21f0005 0x540f1422b802a 0x51e0a3800283c7 0xa042c0850005) (w 0x54015400380fe 0x5600a80308057 0x158a018c0af0299 0x25c03c807b125a))))))) (q (q (q (q (q (q (w 0x8540d4803080f3 0x80406f895e8063 0x1fe04f814080f7 0x1aca04bc0570061) (w 0x15c0c541418522 0x444292418b80b2 0x169c2ef803f06c6 0x3c2100c98f0353)) (q (w 0x6447c422f858a 0x8d602b828b0467 0x6459d88c112f5 0x261443f878e846f) (w 0x8ee1d2878e8473 0x8ca11ec2c50259 0x1e12119c32900ae 0x90e3c787891a2e))) (q (q (w 0x401f8237131d 0x169c2ef83530222 0x1cfa11bc7790ca2 0x1f143dc4247872a) (w 0x13441ee80cf0493 0x57c0d680b4849f 0xcb447c40b58122 0x95e00c80d2835b)) (q (w 0x110a082cca90209 0x87a12bc4af04ae 0x43c08980c1007e 0x7e60fc87b884b7) (w 0x7ba12ec4d1019d 0x7be2d382910c5e 0x884194860f17f9 0xa4410c80f10c4a)))) (q (q (q (w 0x98e43c821a8433 0x1f2c34d8423009d 0x1441a3819306a2 0x562132c02f00ae) (w 0x13c4ca82c516fe 0x241c1ea80ef0d62 0x99613280510122 0x99e0df8b170369)) (q (w 0x9a624a83ef0901 0x9a4279805704cd 0x16d407d8a3684d7 0x159c10e40fb87e2) (w 0x1c740e7815d0286 0x87c0eb813b0022 0x288c5e6413b8122 0x15aa0aec779088e))) (q (q (w 0x9a40ac826d95a6 0x9be132813b099e 0x120c2438587155d 0x14e4291855106a2) (w 0x288c34d8947179a 0x1f2c31286a10d8e 0x3cc0fe84630ef2 0xf541378077029a)) (q (w 0x4ec0c88193120e 0x99413580fb0002 0x2c042d78cc884df 0x118c35085730226) (w 0xfc1b187790b82 0x3ec000826f0227 0xc2137c26504d6 0x3ec000826f0226))))) (q (q (q (q (w 0x1d42089c26504d6 0x1f5a132c74f074a 0xb32137c7d5074a 0xc6a139c0010696) (w 0x9cc1918573072a 0x7f4187832d0002 0x194402b823511f2 0x9ce02187791446)) (q (w 0x14e402042778226 0x1060218193009e 0x1d443a28d170e91 0x9dc020427b8e9e) (w 0x8f44ca40418226 0x10c020804f04ef 0x37606e897e8083 0x2c045ed801d0101))) (q (q (w 0x43bc85c10c86 0x1c9416d82f08103 0x7f41ca8281803a 0x44c2318625046a) (w 0x274115428b8122 0x8ac01f88e28457 0x3743c4428d9602 0xa560cc826c81bb)) (q (w 0x3cc03980130289 0x56411080dd07c2 0x172c1f682950216 0x133c14583710326) (w 0x1ce08980410122 0x169c3bc85c10519 0x10403980dd0002 0x44c14583710326)))) (q (q (q (w 0x2f5c4cc40738122 0x3763a887450e92 0x2ee05d813111d1 0x1b3422b80a31126) (w 0x42c0ac8187030a 0x7f42e583ed052a 0x26741448ab48147 0x4dc27c803505e2)) (q (w 0x188c115832103f2 0xa040518001013a 0xa2c06e807303fa 0x169c31286a10b82) (w 0x10408984630ef2 0x1ce04884cf0326 0x1cc10f80110e39 0x425984ac8023))) (q (q (w 0x445a2801d0b8e 0x87c01f81430ace 0x1cc09682c502c6 0x29cc3c240118082) (w 0x1e2400e87910e4a 0x189404b83330083 0xb143bc865108c6 0x44c00884ad025a)) (q (w 0x46039812d058a 0x1102039c23b0f21 0x422b832d03e2 0x1fc40478623082a) (w 0x994051c7790b82 0x44060805700e6 0x15ca079c0910326 0x6b400041138222)))))) (q (q (q (q (q (w 0x3040888623007e 0x24403987790b82 0x4407982650326 0x1bea079c0910326) (w 0x10aa09bc6fd074a 0x115c09b801f026a 0x1fc451a808f082a 0x188c00087790b82)) (q (w 0x1704039810504ca 0x30406b81378ef2 0x24407980110326 0x6161218790828b) (w 0x13c2ad80030471 0x169c518826f020a 0x6143bc86511076 0x1a6c13d80c10fe2))) (q (q (w 0x37c07981450f96 0xe00881930122 0x3ce2688c5b0199 0x53c3c789850f21) (w 0x44401f898f0146 0x1f2c41d87790b82 0x5140b7874e828b 0x3340fe84630d42)) (q (w 0x4400180f30182 0x5be1628332828b 0x5bc0c2c9950f21 0x2044041416f858a) (w 0x6f40c280e501c6 0x13840d185cd0376 0x91409b8139005a 0x1fc403c816f039a)))) (q (q (q (w 0x174c31280c10222 0x1ac43bc85c108c6 0xc079814501de 0x98c00880d7011a) (w 0x263a03cc4630d6e 0x38e47c80838032 0x8da072c07904e5 0xc00880c104ba)) (q (w 0x1adc131807901ca 0xc24044400388c6 0x10e40a6806506ca 0x34c055834b0016) (w 0xfc05680af00da 0x244060825b0222 0x196493801102be 0x19406d82190039))) (q (q (w 0xbe01780110122 0xbe01781ef0e7d 0x304311801d01b5 0x103413340658002) (w 0x37c26784f300ae 0x1b60088003005e 0x1fc4032808f0159 0x1963bc85c10182)) (q (w 0x148c1a880d50ae5 0x1b4032875117ae 0x440c987cb0d36 0x18bc1404065805e) (w 0x21ec2b985a70146 0x7f419480570032 0x19400880c1019a 0x22c2e0811280db))))) (q (q (q (q (w 0x1b40718779007e 0x19401780110182 0x16a409a80b4805f 0x145413080fd0016) (w 0x19616281cf05c6 0x1b6070809f0299 0x1e665b85db15e5 0x2cc01f835101d6)) (q (w 0x1dc0a6854503da 0x44431182288113 0xa0403c85d88147 0xd4405185d50c4a) (w 0x299c036808903a6 0x3c411080770ace 0x50c0fe809100ca 0x6c2032c0f70002))) (q (q (w 0x1d3c35c88790a0e 0x3dc000806500db 0x3340fe81430986 0xc00880c101ae) (w 0x1b32032c02f0122 0x105412d85d50c4a 0x95c00e8457048e 0x7740fe80db02be)) (q (w 0xa02032c0650022 0x14c12340799292 0x1940ee81fd00f2 0x34a029c0110182) (w 0xe3a005c0070016 0xd8c1a58135003e 0x7e00080a3021e 0xa02032c8791731)))) (q (q (q (w 0x194311801f03fa 0x169c2e0862f003f 0x64403d80010ef2 0x14c26780030182) (w 0x19600880d7005e 0x1fc4317809d0501 0x30406681fd0b4e 0x133c12580650002)) (q (w 0x196008800300a6 0x19443c89c90e3d 0x962032c01101ae 0x1dc4098800d00c2) (w 0x1fc4047841508ae 0x1d242548474801b 0xf5400e800d0e8a 0x1de4328844d01b6))) (q (q (w 0x102006c0df0182 0x1de432885c10c46 0x64c06e40618002 0xc267800d00c2) (w 0x304017805300ca 0x9b4078400d8022 0x1054041877080f3 0x444047803f0082)) (q (w 0x1de432885c10fe2 0x19400680110182 0x2fa006c053005e 0x11d41ea85690aea) (w 0x343a287490952 0x1de432884cf0006 0x30403284630d6e 0xe01780530022)))))))) (q (q (q (q (q (q (q (w 0x12940a788dd048d 0x1d142548461007e 0xc00080610e9e 0x14c03287cb1076) (w 0xe00880c1005e 0x4ec006c0d70079 0xda008c0030086 0x1b92017c2210282)) (q (w 0x33243a2813d17da 0x25c01f802f013a 0xdc0b0821f03ae 0x4aa017c0910006) (w 0xee443d84bb02b6 0x15c194800b0032 0x244001811702be 0x2a142dd80f08033))) (q (q (w 0x9d464e8221050e 0x28c401f80d3029e 0x30404885a71252 0xdc0b08117013a) (w 0x57c261816100da 0x3340fe80cf0016 0x10c0178019007a 0x2e00180910022)) (q (w 0x58413282271329 0x440c982768023 0xdc02785a71462 0x22c1d280c88033) (w 0x288c21a830f11f2 0x9bc3bc809d07ba 0xdc0b0804f04ca 0x2c00c402f8326)))) (q (q (q (w 0x11ec0ca40198006 0xbf4094830901aa 0x8ca020c4f301ae 0x2c00c8041005e) (w 0x106439b402f8006 0x4ac0bb80f90ad2 0x61c04f80170816 0x8d40a688f90fea)) (q (w 0x105c03b819900ae 0x25c1358191007a 0x2c2678009022e 0x8ca00bc02f0006) (w 0xf406b841701be 0xc004802f002e 0x4f200bc00b099e 0x35c0468129023a))) (q (q (w 0x20bc1d087be805f 0x53c02788dd02ca 0x24a4148803f193a 0x22e4127809d1402) (w 0x20ec00c80c1005e 0x169c3e586511462 0xdc0b080090ef2 0x6600580170006)) (q (w 0xdb41c1815d0981 0x126410e81c707aa 0x5c01e8161022e 0x5e00180190016) (w 0x1063a7813d01cd 0x10e0c8807f0299 0x105c11082910ce9 0x118c51886a10082))))) (q (q (q (q (w 0x58400480170b4e 0x2c2678003006e 0xc143a240038032 0xc443f3400b8e9e) (w 0x5e1378105135a 0x31fa00cc1930259 0x335c64b8c7d0822 0x15e0c6800280a7)) (q (w 0x28ba032c18b0005 0xe441ea82210aee 0x1b600180fb120e 0x4b4162817b0f0d) (w 0xc25381c480f7 0x15c032806d099e 0x1fe054878680db 0x29c02d8027025d))) (q (q (w 0xc1bd850b0722 0x103414a405b80da 0xc02d818903c2 0xb3a02dc057099e) (w 0x5e41068053048a 0x1fc3c386d1171e 0x1de42e0819103ce 0x4143e5869b0bd2)) (q (w 0x20e162819304de 0x11d41e08033084d 0xf740838101023e 0x19445118161002e) (w 0x1f2c34d85e90ef2 0x1ac40cf826f020a 0x64c041801781de 0x82c07786b1033e)))) (q (q (q (w 0xdec03f4083899e 0xb1404183a302c2 0x1704082826f02b2 0x64c3bc86511446) (w 0x1fe26780030416 0x47a041c2070de5 0x1f32044c0450786 0x4bc047816b132a)) (q (w 0x133c1058787050e 0x22e00187791446 0x13e40d985390a41 0x22c16a82d9027e) (w 0x17a43bc85c10016 0x1ac40cf87cb0d36 0x133c001820b01de 0xe8c00b408b80ae))) (q (q (w 0x1704082826f02c2 0x5e3bc86511446 0x133c105807f0015 0xc032806d00b6) (w 0x1a3c045407f80ae 0x5c03f81af02e6 0x82c005826f020a 0x133c0c9819100b6)) (q (w 0x1b4001805700ca 0x1ee004807a80b7 0x72c5c781b70919 0x6ba03fc12d058a) (w 0xe2045c09f17de 0x20c045807f06c6 0x58c110868b0112 0x1ac403d800b0492)))))) (q (q (q (q (q (w 0x72c3e580ef1076 0x15c032806d00b6 0x23c14240398006 0x3041bd802f0fe2) (w 0x64c132803901be 0xa02dc0570006 0x1b601c80df0722 0x1fc4047837b0509)) (q (w 0x16c0368065002e 0x37c0c980c104ca 0x71402b80030072 0x5e02b84cf0006) (w 0xb14177828702e9 0x169c317801701e2 0x16e01c802f0006 0xa1c0388cf50015))) (q (q (w 0x8bc2d3862f05de 0x19400b80390182 0x2e001805700b6 0x14c06580250255) (w 0xc07480870336 0x3c401c811700ae 0x2c020811d011a 0x1a8400b805b00ca)) (q (w 0x15c3e5869b08c6 0x9640387f08017 0x92020c577119d 0x3041bd8201050e) (w 0x8840208039002e 0x9600180570016 0x584017824f1265 0x88403280250012)))) (q (q (q (w 0x3bc41d86b10016 0x1e2005c0390f96 0xc0058189081a 0xe00b8057099e) (w 0x7ec001400b84be 0x960eb801789a6 0x83c378841d0de9 0x1b4402a859e805f)) (q (w 0xe60018159058a 0x10c37e8211005d 0x64c148894f0426 0x118c3638037058a) (w 0x130c0eb87cb0d36 0x56401e808704b2 0x58c00580250072 0x5e0488016804b))) (q (q (w 0xce4198817f07c1 0x180c41f8af2805f 0x1a6c114810d0cea 0x169c3e580811462) (w 0xe600080dd00c2 0xdc06e80f508ed 0x241c01780010072 0x7ec02184c30ace)) (q (w 0x5c03b810b04be 0xc0c980910332 0x144017c0250442 0x4b40e780cc8073) (w 0xe5400e4041805e 0x53406381fd1686 0x4b401280770082 0x106001802f0072))))) (q (q (q (q (w 0x534063801302fd 0xc4020803d0336 0xbc01c8077025a 0x1c92012c003004a) (w 0x1e443c28789117e 0x2cb45fa402f8e7e 0xc63f58945024a 0x23c088803f0035)) (q (w 0x6e3bc87f10b82 0x372018c0310005 0x494198818f0036 0xc404881930126) (w 0x2c00180250182 0x35c00f401b802e 0x170406080010322 0x6c2d3862f0ef2))) (q (q (w 0x37200fc0250016 0x30400d801f00c2 0x2c04880250326 0x1f5c05886f48037) (w 0xbb416a8182803f 0x14148860b04e2 0x11400f83a30bd2 0x130c0fe86030096)) (q (w 0xc0c984170172 0x194451185c10012 0x169c518862f0ef2 0x24a401f87cb0d36) (w 0x24406f8161013a 0x64c00580dd0182 0x6c012800d006e 0x6a2002c091002e)))) (q (q (q (w 0x2ec05e400b950a 0x73c18180f10016 0x30ac15385dd0a2e 0x1c28a817f0a02) (w 0x263c1b1800f0026 0x30404981fb019a 0x2e0018005004a 0x140415385dd0179)) (q (w 0x1c095851502fe 0x263c1b1800f0026 0x2c08b80cd0126 0x2402002c0050006) (w 0x26408486a902ce 0x1c0c684d2800f 0x9a003c003000a 0x2640e081ab03ee))) (q (q (w 0xfcc006899c8017 0x140412985170606 0x80c01388dd040a 0xa1c1c8800b03ee) (w 0x26400381890382 0xe34001c003000a 0x7a442b82f4800b 0xdc003c2090eee)) (q (w 0xa4c3e58005115a 0xd7a002c00309a2 0x15dc326852906c2 0x24342dc813f0092) (w 0xb6416a832103d2 0x1a5405b82090eee 0x1f2c45684630d42 0x2e01d838d0732))))))) (q (q (q (q (q (q (w 0x1d3c664810303a1 0x1ddc0f48857121a 0x5843e588ad0412 0x24ac004819f006e) (w 0x2c006c0030eea 0x2540a68173000a 0x2e0c980030a32 0x1ca007c5cf00e5)) (q (w 0x3bc2de804f0022 0x64c0058003001e 0xc11e86948017 0x13440d3400f8016) (w 0x1f54245858c8023 0x1741488acf110e 0xc843ba88c512ce 0x1a8400185390412))) (q (q (w 0xa44116401388c6 0x2e6c00981650f7e 0x98c008804f0a72 0xdc10480b70642) (w 0x1adc456800f02c2 0x2c23187cb0d42 0x5543ea400b8006 0x115414987f105b2)) (q (w 0x1a544188857000e 0x28641448625006a 0x118c35082090642 0x643e588ad016e) (w 0x1e2688695058a 0x1c007c2090501 0x5f2003c4630c4a 0xb542d8802d0bea)))) (q (q (q (w 0xd43bb81eb05b2 0x1cfc0ab82090d2a 0x1c39d874b0e9e 0x118c3e58625115a) (w 0x64c0b140078a32 0x77c01040118442 0x64c10a401383ca 0x1e0038002802f)) (q (w 0xef41a8894d0c11 0x1cc5cd89390026 0x1e44099803f14f6 0x1e2c3c7873f125a) (w 0x1a6c00385cf0eae 0x118c3e585a70d42 0x55c41840078006 0x664cd87ca8027))) (q (q (w 0x32009c0170025 0x2c10a8193000a 0x46c0284005800e 0x474657808d010a) (w 0x45c002874f0192 0x16001800b000e 0x2c0038013006d 0xc10480050006)) (q (w 0x3c2e78002800b 0x1e00184630c4a 0x1c3a005cb950005 0x3e143829f197a) (w 0x1342d382d31729 0x82450c800f0027 0x33c2007c0070006 0x3c50c8287197a))))) (q (q (q (q (w 0x1c3a007c003000e 0xa7c05388d70ee2 0x217c10482870026 0xc00385a70c5e) (w 0x82419081f48027 0x4fa00bc4630d42 0x14ec29e829d096e 0x2f9c48c899d1036)) (q (w 0x1eec10487b71112 0x1adc05b80170f7e 0x118c31786070d42 0x3c00180130b4e) (w 0x111c13c897c8027 0x206c09883bd0a6e 0x15dc678885117ce 0x286438f86a10d6e))) (q (q (w 0x1d3c104869908c6 0xc00784d10026 0xe840528920802f 0x1ae433388510e8e) (w 0x3bc50c897119e2 0x3c3a784c50b4e 0x4c3a287510412 0x3e0038003002e)) (q (w 0x4e26c84db16a5 0x134402c8293024d 0x4cc01f833a802f 0x1d542238b5f014e) (w 0x2dc23186b700b2 0x3c00185a70c0e 0x944007401b800e 0x5c003800f00b2)))) (q (q (q (w 0x3a00bc007001e 0x1c00b84d3134a 0x14240cb80d8803f 0x8627884f50eee) (w 0x840a785130505 0xa1c3a5873b0836 0x1a5412680591a32 0x181c47283991432)) (q (w 0x1d3c07789710b4e 0x6c00b8751003e 0x3e003800f0006 0x253a00bc1d10f71) (w 0x5a40a6401b844e 0xc3c12081630a56 0x85c5008147010e 0x87424c83d5038e))) (q (q (w 0x27408b808d01ae 0x3c08e8161006e 0x824148801a803f 0x169c51881610006) (w 0x1de42e085650182 0x6e0b0809d0006 0x8940a884eb0b19 0x32741b085910892)) (q (w 0x82444487b90d66 0x2dc009801b196e 0x28c435086b7056a 0x169c23180ef0c0e) (w 0x58401b809d003e 0x129a00fc003001e 0x7c004808d01ae 0x1632010c00f023a)))))) (q (q (q (q (q (w 0x8243dc8ca906c2 0x15dc64e81510036 0x2dc00980210522 0x118c3038a310d42) (w 0xdc001801f0b4e 0x11ba00dc00f02c2 0xf1c50883ad06fa 0x8606b808c803f)) (q (w 0x1346408cb71939 0x2742d389291462 0xc0078161006e 0x6e00d80050182) (w 0xf442ae84c3047d 0xeaa012c6111112 0xef40128027809a 0x10c4187844704f2))) (q (q (w 0x8741ea81171402 0x194c24c81c706a2 0x3bc35887791446 0x8c4260402582c2) (w 0x2408b83ab077a 0x44517402d86a2 0xb410488890032 0x1de43298025020e)) (q (w 0x87424c83d5038e 0x3c08e8021011a 0x198400740118006 0x20b4188871a804b) (w 0x3c2016c1610012 0x130c110819305ae 0x1b0c0168a330032 0x1adc38985770412)))) (q (q (q (w 0xb6090816108c6 0xa14261822116dd 0x7ac0a780a10d22 0x1ac42d386070412) (w 0x1004237403181de 0x280419b801f084e 0x1de4328865304aa 0xc4016401f87ba)) (q (w 0x3c00d80030022 0x130c354827c805b 0x243c2ae814f0442 0x1ee444481eb07ba) (w 0x181c004802d0412 0x58407786b10b4e 0x3c00d80030022 0x41c0818016805b))) (q (q (w 0x1ac40cf802d009a 0x24001801101de 0x46273800f02c2 0x76434780270ff9) (w 0x103c13c80f9077a 0x12141fa83510812 0x9406b821d0932 0x2408b87790ca6)) (q (w 0x5e001801b001e 0x1f142558a7917cd 0x13440b080090faa 0x40421384748037) (w 0xde4019801f00ea 0x13400d83dd0746 0x194451186530b82 0x25c423186a10ef2))))) (q (q (q (q (w 0x2407786b1033e 0x5842d38607016e 0xc0078011002e 0x1efc44480668037) (w 0x1ac405b819f0036 0x181c35086b70d8e 0x5c2d3846301de 0x4400781610012)) (q (w 0xcbc11f40118006 0xda426983f50606 0x9410e8499038e 0x5e008800f0012) (w 0x9406b80590009 0x440078009002e 0x11d401f8148802f 0x6e3bc86511252))) (q (q (w 0x6200fc19d1949 0x58c0c980198412 0x1ac426185630442 0x2df4061402581de) (w 0x6c0608103004a 0x7c1ee8a01061e 0x58401b809d0006 0x6e0078011002e)) (q (w 0x3c00480590021 0x18c404401b8036 0x7941488c9c803f 0x3404e80c11252) (w 0x169c5188037000a 0x5c0b080030036 0x440048059001e 0x33c44cb4005801e)))) (q (q (q (w 0xdf4597400d8e06 0x13ac2dc84df0aa6 0xb6422584490a22 0x193c34f859105aa) (w 0x32f443c40118412 0x15dc0068011050e 0x169c317874b0e76 0x1423186b70d42)) (q (w 0x3600781610006 0x1d3c2bb801f0435 0x1a8435b86c7001a 0x1cec007816108c6) (w 0x1c3a002c0050e96 0x29ec0268c810e22 0x824312867f0c1e 0x3040e4400d90be))) (q (q (w 0xc08c8111011e 0xc026800503e6 0x3e493800503e6 0x46387828f0f09) (w 0x22f4001800b0711 0xdbc1704017800a 0x35c24c82230e6a 0x133408b803d0256)) (q (w 0xd2c00b800501da 0xa00bc005064a 0xac2d3401b9432 0x1c940628788803f) (w 0x10dc649801d03aa 0x360028003001a 0x1e143df8437003d 0x5c0018005001a))))))))) (q (q (q (q (q (q (w 0x26740ff8014801b 0x1d2c39f874f02ae 0xc002800d0e76 0x24fa006ca85002e) (w 0xd2c5428caf062e 0x240b080370ffa 0x360018017001a 0x5600284cd0389)) (q (w 0x6c00bc2870349 0x3c678801a803f 0x13400c4025801a 0x1ac0c9800303e6) (w 0xf46578181000a 0x3400a802502c2 0x440f1400d800a 0xc002800b0f0a))) (q (q (w 0xba000c0010696 0x1435f81d5003a 0x40a98003001a 0xf1c26483748003) (w 0x2b0406883af0d0a 0x1c4c1eb835709f2 0x288c34b807d00be 0x24f449486b30ca6)) (q (w 0x1c5438d87790eea 0x13454286130242 0xdc09587fd0696 0x40048161007a) (w 0x6001800d000a 0x1cfc381828f0035 0x288c670898a8017 0x344436d87790442)))) (q (q (q (w 0x2c00481610696 0x4381873f051e 0x33d450c4001800a 0x6240018009001e) (w 0xa005c001000a 0x460028189022a 0x140f9806f0005 0x1c6c4a18712802b)) (q (w 0x584090811d0042 0x140f98003002a 0x3400080110182 0x23c0b881a08023) (w 0x6e41ea84cf0862 0x1de42ba8a230ada 0x1d1c6788d110dbe 0x40c4800b0022))) (q (q (w 0x6a000c005001a 0x41cc81f3150a 0x674095400b800a 0x3272006c00b0002) (w 0x3465781571406 0x2a1401b81610006 0x41cc81f30016 0x280c24d400d800a)) (q (w 0x1c0c6888069195e 0x2c0b08037001a 0x41cc81f30006 0x12741114001800a) (w 0x82400b899c8017 0x360028003000e 0x26a008c0a10001 0x440d0827f0aae))))) (q (q (q (q (w 0x140c4806b012a 0x160c06440118002 0x1d4c30880470412 0xd2419f83bd0716) (w 0xc241b481b504f2 0x35c00581c704d2 0x58408b80030932 0xf40008011006e)) (q (w 0x89a005c005001a 0x16f4494894f0182 0xa44077804d0412 0xc0b0809d0f7e) (w 0x4401b800b01da 0x560068005007a 0x5e0ab850707f9 0x4401b8003002a))) (q (q (w 0x560068005007a 0x3b408b83450df5 0x6e0008123000a 0x3d417580ff0051) (w 0x55c07785bd193a 0xc00580150036 0x45c0088161006e 0x4002800d007a)) (q (w 0x22f400b874e8017 0xf400880370016 0x2e0028003001a 0x16345408bbb06e9) (w 0x1415281c2801b 0xeac30840118002 0xef40df838b1716 0x52c44b844704f2)))) (q (q (q (w 0xf541f783510f96 0x58424c821d038e 0x14003803d022e 0xa4432740158006) (w 0x189449480c1044e 0x27407785bd08c6 0xc003803702c2 0x16340f2816c802f)) (q (w 0x32a43e08c9d110e 0x13465b87b90412 0x16f43ba8697002e 0x1f2c45680b701de) (w 0x5423186a10026 0x1c01b8161013a 0x45c1a280030016 0xc2200ac001000e))) (q (q (w 0xef42c684c106e6 0x32745cd853902a2 0x76c10480f50046 0x22b405b8013002a) (w 0x3bc3e586a10b7a 0x4002811708c6 0x58401b800b0006 0x82422c4001800e)) (q (w 0x52c2238279077a 0x27408b821d07aa 0xdc00084630d42 0x5840058005007a) (w 0x502009c003000e 0x426780130792 0xdc0b08009013a 0x60058005000e)))))) (q (q (w 0x141c443800d129d 0x1a5c3508b9d10f2 0x8243ba8463105e 0x1cec3a5875117ae) (w 0x2c00280030002 0x782003c00f0003 0xa004c0d703b2 0xf403581930032)) (q (w 0x7cc001804d000e 0x7a001c001000a 0x2406e4007800a 0xf403580110326) (w 0x140f98399000e 0x1800b0002 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1963 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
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
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  intro h31 h32 h55 h56 h59 h60 h61 h62 h67 h79 h95 h96 h97 h123 h125 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u112 := (R u128 (R (R (R (R Z3316 u96 96) u120 120) u124 124) u126 126) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u48 := (R u112 Z2435 112)
  have good : Claims4 f s2563694 := ⟨⟨⟨⟨⟨(R u1 Z12 1),(R u56 Z1186 56),(R u34 Z2128 34),Z3539⟩,⟨(R u1 Z426 1),(R Z1391 u123 123),(R (R Z2325 u111 111) u125 125),Z3765⟩,⟨Z725,(R u98 Z1735 98),(R (R Z2645 u119 119) u123 123),Z3918⟩,⟨(R u82 Z998 82),(R u34 Z1922 34),(R u62 (R u60 Z2978 60) 62),Z4034⟩⟩,⟨⟨(R u67 Z173 67),Z1235,Z2174,Z3596⟩,⟨(R u67 Z546 67),(R u60 Z1414 60),(R u112 Z2370 112),Z3826⟩,⟨(R u32 Z783 32),Z1778,(R (R Z2722 u55 55) u61 61),Z3941⟩,⟨Z1043,Z1965,(R (R u62 (R Z3199 u61 61) 62) u64 64),Z4059⟩⟩,⟨⟨Z302,(R (R Z1285 u73 73) u81 81),(R Z2220 u123 123),Z3644⟩,⟨Z618,(R (R Z1497 u95 95) u125 125),(R u112 (R Z2483 u111 111) 112),Z3864⟩,⟨(R u82 Z906 82),(R u98 Z1827 98),(R (R Z2800 u120 120) u126 126),(R Z3965 u79 79)⟩,⟨(R u18 Z1087 18),(R u56 Z2017 56),Z3337,Z4109⟩⟩,⟨⟨Z378,(R u82 Z1331 82),Z2277,Z3716⟩,⟨Z675,(R (R Z1548 u96 96) u126 126),(R u98 (R u82 Z2583 82) 98),Z3895⟩,⟨(R u67 Z949 67),Z1877,(R (R Z2935 u59 59) u61 61),Z3997⟩,⟨Z1132,Z2080,Z3473,Z4144⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z116 65) 67),(R u56 (R u32 Z1191 32) 56),(R u98 Z2145 98),Z3553⟩,⟨Z501,(R u32 Z1395 32),(R u62 Z2335 62),Z3784⟩,⟨Z731,(R u98 Z1740 98),(R u56 Z2653 56),Z3923⟩,⟨(R u82 Z1009 82),(R u98 Z1938 98),(R u60 Z3086 60),Z4040⟩⟩,⟨⟨Z185,Z1247,Z2181,Z3616⟩,⟨(R (R Z561 u73 73) u79 79),(R (R Z1446 u96 96) u124 124),(R u63 Z2398 63),Z3830⟩,⟨(R u32 Z791 32),(R u67 Z1782 67),Z2736,Z3947⟩,⟨Z1051,(R Z1981 u55 55),Z3317,Z4081⟩⟩,⟨⟨Z314,(R u18 Z1293 18),(R u60 Z2226 60),Z3665⟩,⟨Z628,(R u32 Z1503 32),Z2512,Z3874⟩,⟨(R u82 Z912 82),(R u98 Z1837 98),(R u56 Z2872 56),(R Z3971 u79 79)⟩,⟨(R u82 Z1107 82),Z2041,Z3395,Z4117⟩⟩,⟨⟨Z395,Z1343,Z2285,Z3724⟩,⟨Z703,(R u32 Z1620 32),Z2597,Z3900⟩,⟨(R u67 Z953 67),Z1892,(R (R Z2959 u123 123) u125 125),Z4011⟩,⟨(R (R Z1153 u31 31) u55 55),Z2089,Z3493,Z4155⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),(R u56 (R u32 Z1200 32) 56),(R u98 Z2154 98),Z3574⟩,⟨Z518,(R u60 (R u32 Z1401 32) 60),(R u62 Z2349 62),Z3791⟩,⟨(R Z748 u31 31),Z1751,(R u60 (R u56 Z2665 56) 60),Z3929⟩,⟨Z1021,(R u98 Z1948 98),(R (R u60 (R Z3093 u59 59) 60) u64 64),Z4045⟩⟩,⟨⟨(R u1 Z211 1),Z1256,(R Z2193 u59 59),Z3620⟩,⟨Z606,(R (R Z1469 u31 31) u61 61),(R u112 Z2472 112),Z3837⟩,⟨(R u112 Z816 112),(R u67 Z1792 67),(R (R Z2750 u119 119) u125 125),Z3953⟩,⟨(R (R Z1070 u69 69) u81 81),Z1985,Z3323,Z4091⟩⟩,⟨⟨(R u67 Z332 67),(R u18 Z1306 18),(R u112 Z2250 112),Z3684⟩,⟨Z633,(R u62 Z1510 62),(R (R Z2538 u81 81) u97 97),Z3879⟩,⟨Z922,Z1852,(R (R u56 (R Z2881 u55 55) 56) u64 64),(R Z3976 u79 79)⟩,⟨(R u82 Z1114 82),(R u112 Z2055 112),Z3445,Z4125⟩⟩,⟨⟨Z403,(R (R Z1364 u31 31) u59 59),(R Z2299 u61 61),Z3735⟩,⟨Z715,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R Z2616 u55 55) u59 59),Z3906⟩,⟨(R u67 Z963 67),(R (R Z1904 u69 69) u97 97),(R Z2963 u125 125),Z4022⟩,⟨Z1158,Z2102,Z3500,Z1158⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),(R (R Z1230 u96 96) u120 120),(R u98 Z2163 98),Z3589⟩,⟨Z525,(R u60 (R u32 Z1407 32) 60),(R u112 Z2359 112),Z3805⟩,⟨Z778,(R Z1768 u3 3),Z2700,Z3934⟩,⟨Z1032,Z1958,(R u62 Z3195 62),Z4054⟩⟩,⟨⟨Z288,Z1265,Z2200,Z3637⟩,⟨Z614,Z1478,(R u128 (R u112 Z2477 112) 128),Z3859⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1802 34),(R u62 (R u56 Z2755 56) 62),Z3958⟩,⟨(R u18 Z1077 18),(R (R Z2009 u111 111) u119 119),Z3328,Z4104⟩⟩,⟨⟨(R (R Z350 u69 69) u79 79),(R u82 Z1323 82),Z2258,Z3694⟩,⟨(R (R (R Z665 u69 69) u73 73) u79 79),(R u62 (R u32 Z1515 32) 62),(R u34 (R u18 Z2557 18) 34),Z3883⟩,⟨(R Z938 u3 3),Z1867,Z2922,Z3985⟩,⟨(R u82 Z1121 82),Z2067,Z3463,Z4130⟩⟩,⟨⟨(R u1 Z420 1),Z1381,Z2309,Z3747⟩,⟨Z720,(R u34 (R u1 Z1668 1) 34),(R (R Z2641 u119 119) u123 123),Z3911⟩,⟨(R u18 Z981 18),(R u34 Z1911 34),(R u60 Z2968 60),Z4027⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2116 u73 73) u97 97),Z3524,(R (R Z1180 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u32 Z1187 32),(R u34 Z2131 34),Z3540⟩,⟨(R Z483 u2 2),(R (R Z1392 u95 95) u123 123),(R (R Z2326 u111 111) u125 125),Z3771⟩,⟨Z726,(R u98 Z1736 98),(R (R Z2646 u119 119) u123 123),(R Z3919 u79 79)⟩,⟨(R u82 Z1000 82),(R u98 Z1932 98),Z3001,Z4036⟩⟩,⟨⟨(R u67 Z174 67),Z1236,Z2175,Z3613⟩,⟨(R u67 Z547 67),Z1423,(R Z2380 u126 126),Z3827⟩,⟨(R u32 Z785 32),(R u67 Z1779 67),(R (R Z2724 u55 55) u61 61),Z3943⟩,⟨Z1044,Z1971,(R (R u62 (R Z3200 u61 61) 62) u64 64),Z4060⟩⟩,⟨⟨Z308,(R (R Z1286 u73 73) u81 81),(R (R Z2221 u111 111) u123 123),Z3649⟩,⟨Z621,(R (R Z1499 u95 95) u125 125),Z2488,Z3866⟩,⟨(R u82 Z907 82),(R u98 Z1828 98),(R (R Z2801 u120 120) u126 126),(R Z3967 u79 79)⟩,⟨(R u18 Z1089 18),(R u56 Z2021 56),Z3339,Z4111⟩⟩,⟨⟨Z379,(R u82 Z1332 82),Z2278,Z3718⟩,⟨Z692,(R (R Z1552 u96 96) u126 126),(R u98 (R u82 Z2586 82) 98),Z3896⟩,⟨Z950,Z1880,(R (R Z2938 u59 59) u61 61),Z4002⟩,⟨Z1135,Z2083,Z3488,Z4147⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z117 65) 67),(R u56 Z1192 56),(R u98 Z2148 98),Z3559⟩,⟨(R (R Z509 u66 66) u73 73),(R u60 Z1398 60),(R u62 Z2337 62),Z3786⟩,⟨Z733,(R u98 Z1742 98),(R u56 Z2654 56),Z3924⟩,⟨(R u82 Z1010 82),(R u98 Z1942 98),(R u60 Z3087 60),Z4042⟩⟩,⟨⟨(R u1 Z205 1),Z1248,Z2183,Z3617⟩,⟨Z565,Z1447,(R u63 Z2399 63),Z3832⟩,⟨(R u32 Z794 32),Z1789,Z2745,Z3949⟩,⟨Z1053,(R Z1982 u55 55),Z3318,Z4083⟩⟩,⟨⟨Z315,(R u18 Z1297 18),(R u60 Z2231 60),Z3668⟩,⟨Z630,(R u62 (R u32 Z1504 32) 62),Z2513,Z3875⟩,⟨(R u82 Z914 82),(R u98 Z1839 98),(R u56 Z2875 56),(R Z3973 u79 79)⟩,⟨(R u82 Z1108 82),(R u112 Z2042 112),Z3397,Z4118⟩⟩,⟨⟨Z400,Z1344,Z2287,Z3725⟩,⟨Z705,(R u32 Z1623 32),Z2604,Z3901⟩,⟨(R u67 Z960 67),(R (R Z1900 u69 69) u97 97),(R (R Z2960 u123 123) u125 125),Z4017⟩,⟨(R (R Z1154 u31 31) u55 55),Z2091,Z3495,Z4159⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),(R u56 (R u32 Z1202 32) 56),(R u98 Z2157 98),Z3575⟩,⟨Z519,(R u60 Z1403 60),(R Z2351 u48 48),Z3792⟩,⟨(R Z749 u31 31),Z1752,(R (R Z2694 u120 120) u124 124),Z3930⟩,⟨Z1023,(R u98 Z1949 98),(R (R u60 (R Z3094 u59 59) 60) u64 64),Z4047⟩⟩,⟨⟨(R u1 Z212 1),Z1259,(R Z2195 u59 59),Z3632⟩,⟨Z607,(R (R Z1470 u31 31) u61 61),(R u128 (R u112 Z2473 112) 128),Z3841⟩,⟨(R u112 Z818 112),Z1799,(R Z2751 u125 125),Z3954⟩,⟨(R (R Z1072 u69 69) u81 81),(R (R Z2005 u111 111) u119 119),Z3324,Z4093⟩⟩,⟨⟨(R u67 Z333 67),(R u82 Z1316 82),Z2253,Z3686⟩,⟨Z634,(R u32 Z1512 32),(R (R Z2539 u81 81) u97 97),Z3880⟩,⟨Z924,Z1854,(R (R u56 (R Z2883 u55 55) 56) u64 64),(R Z3978 u79 79)⟩,⟨(R u82 Z1115 82),(R Z2060 u120 120),Z3451,Z4126⟩⟩,⟨⟨Z404,(R (R Z1366 u31 31) u59 59),(R Z2300 u61 61),Z3738⟩,⟨Z716,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R Z2619 u55 55) u59 59),Z3907⟩,⟨Z970,Z1905,(R (R Z2964 u123 123) u125 125),Z4023⟩,⟨(R Z1176 u95 95),(R (R Z2112 u73 73) u97 97),Z3506,(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),(R (R Z1232 u96 96) u120 120),Z2170,Z3591⟩,⟨Z528,(R u32 Z1411 32),Z2362,Z3806⟩,⟨Z779,(R Z1769 u3 3),Z2706,Z3935⟩,⟨Z1037,Z1959,(R u62 Z3196 62),Z4055⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z1268,Z2211,Z3639⟩,⟨Z615,Z1490,(R u128 (R u112 Z2478 112) 128),Z3860⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1810 34),(R u62 (R u56 Z2767 56) 62),(R Z3961 u79 79)⟩,⟨(R u18 Z1081 18),(R (R Z2010 u111 111) u119 119),Z3331,Z4106⟩⟩,⟨⟨Z353,(R u82 Z1325 82),(R u112 Z2262 112),Z3697⟩,⟨(R (R (R Z666 u69 69) u73 73) u79 79),(R u62 (R u32 Z1516 32) 62),(R u34 (R u18 Z2560 18) 34),Z3884⟩,⟨(R Z940 u3 3),Z1872,Z2932,Z3989⟩,⟨Z1126,Z2070,Z3464,Z4141⟩⟩,⟨⟨(R u1 Z421 1),(R Z1388 u95 95),Z2311,Z3749⟩,⟨Z721,(R u34 (R u1 Z1669 1) 34),(R (R Z2642 u119 119) u123 123),Z3912⟩,⟨(R u18 Z984 18),(R u34 Z1912 34),(R u60 Z2969 60),Z4028⟩,⟨(R (R Z1181 u95 95) u119 119),Z2117,Z3525,(R (R Z1181 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),(R u56 Z1189 56),(R u34 Z2134 34),Z3542⟩,⟨Z497,(R (R Z1393 u95 95) u123 123),(R (R Z2328 u111 111) u125 125),Z3773⟩,⟨Z728,(R u98 Z1737 98),Z2647,Z3920⟩,⟨(R u82 Z1007 82),(R u98 Z1936 98),(R (R Z3017 u124 124) u126 126),Z4038⟩⟩,⟨⟨(R u67 Z175 67),Z1239,Z2177,Z3614⟩,⟨Z548,Z1428,(R u63 Z2394 63),Z3828⟩,⟨Z788,Z1780,(R (R Z2726 u55 55) u61 61),Z3944⟩,⟨Z1046,Z1973,(R (R u62 (R Z3201 u61 61) 62) u64 64),Z4062⟩⟩,⟨⟨Z309,Z1288,(R (R Z2222 u111 111) u123 123),Z3651⟩,⟨Z622,Z1500,Z2499,Z3868⟩,⟨(R u82 Z909 82),(R u98 Z1829 98),(R (R Z2805 u120 120) u126 126),(R Z3969 u79 79)⟩,⟨(R u18 Z1094 18),(R Z2033 u48 48),Z3341,Z4114⟩⟩,⟨⟨Z383,(R u82 Z1334 82),Z2281,Z3719⟩,⟨Z695,(R u32 Z1617 32),(R u98 (R u82 Z2587 82) 98),(R Z3897 u79 79)⟩,⟨(R u67 Z951 67),Z1881,Z2948,Z4005⟩,⟨Z1141,Z2086,Z3489,Z4148⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z118 65) 67),(R u56 (R u32 Z1197 32) 56),(R u98 Z2151 98),Z3560⟩,⟨(R (R Z510 u66 66) u73 73),(R u32 Z1399 32),(R u62 Z2339 62),Z3787⟩,⟨Z735,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u60 Z2656 60),Z3926⟩,⟨(R u82 Z1011 82),(R u98 Z1943 98),(R u60 Z3091 60),Z4043⟩⟩,⟨⟨(R u1 Z206 1),Z1251,Z2185,Z3618⟩,⟨Z572,Z1453,(R u63 Z2401 63),Z3833⟩,⟨(R Z799 u48 48),(R u67 Z1790 67),(R (R Z2747 u119 119) u125 125),Z3950⟩,⟨Z1058,(R Z1983 u55 55),Z3319,Z4087⟩⟩,⟨⟨Z320,(R u18 Z1299 18),(R u60 Z2233 60),Z3670⟩,⟨Z631,(R u62 Z1507 62),Z2525,Z3876⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u98 Z1841 98),(R u56 Z2878 56),(R Z3974 u79 79)⟩,⟨(R u82 Z1109 82),(R u112 Z2046 112),Z3412,Z4119⟩⟩,⟨⟨Z401,Z1349,Z2294,Z3732⟩,⟨Z706,(R (R u32 (R Z1628 u31 31) 32) u64 64),Z2610,Z3902⟩,⟨Z961,(R (R Z1901 u69 69) u97 97),(R (R Z2961 u123 123) u125 125),Z4018⟩,⟨(R (R Z1155 u31 31) u55 55),Z2093,Z3496,(R (R Z1155 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z1211,(R u98 Z2160 98),Z3577⟩,⟨Z522,(R u60 Z1404 60),(R u112 Z2356 112),Z3801⟩,⟨(R Z750 u31 31),Z1754,(R (R Z2695 u120 120) u124 124),Z3932⟩,⟨Z1025,(R u98 Z1950 98),(R (R u60 (R Z3096 u59 59) 60) u64 64),Z4051⟩⟩,⟨⟨(R u1 Z213 1),Z1260,(R Z2196 u59 59),Z3633⟩,⟨Z612,(R (R Z1471 u31 31) u61 61),(R u112 Z2474 112),Z3854⟩,⟨(R u112 Z821 112),(R u34 Z1800 34),(R (R Z2752 u119 119) u125 125),Z3955⟩,⟨(R (R Z1074 u69 69) u81 81),(R Z2006 u111 111),Z3325,Z4097⟩⟩,⟨⟨Z336,(R u82 Z1319 82),(R u112 Z2254 112),Z3688⟩,⟨Z643,(R u62 (R u32 Z1513 32) 62),Z2541,Z3881⟩,⟨Z926,Z1860,(R (R u56 (R Z2884 u55 55) 56) u64 64),Z3981⟩,⟨(R u82 Z1119 82),Z2064,Z3460,Z4127⟩⟩,⟨⟨Z405,(R (R Z1367 u31 31) u59 59),(R Z2302 u61 61),Z3739⟩,⟨Z718,(R u34 (R u1 Z1663 1) 34),(R (R Z2620 u55 55) u59 59),Z3908⟩,⟨(R u18 Z971 18),(R u34 Z1906 34),Z2965,Z4024⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2114 u73 73) u97 97),Z3517,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨Z141,(R (R Z1233 u96 96) u120 120),Z2171,Z3593⟩,⟨Z531,(R u60 (R u32 Z1412 32) 60),Z2364,Z3809⟩,⟨(R u32 Z780 32),(R Z1770 u3 3),Z2719,Z3937⟩,⟨Z1038,Z1960,(R u62 Z3197 62),Z4057⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1274,(R (R Z2217 u111 111) u123 123),Z3641⟩,⟨Z616,(R (R Z1495 u95 95) u125 125),(R u128 (R u112 Z2480 112) 128),Z3861⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1811 34),(R u62 (R u56 Z2768 56) 62),(R Z3963 u79 79)⟩,⟨(R u18 Z1082 18),Z2011,Z3333,Z4107⟩⟩,⟨⟨Z362,(R u82 Z1328 82),(R u112 Z2267 112),Z3703⟩,⟨(R (R (R Z670 u69 69) u73 73) u79 79),Z1532,(R u34 (R u18 Z2561 18) 34),Z3885⟩,⟨(R Z941 u3 3),Z1874,(R (R Z2933 u59 59) u61 61),Z3993⟩,⟨Z1129,Z2076,Z3465,Z4142⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z1389 u95 95) u123 123),Z2320,Z3756⟩,⟨Z722,(R u34 Z1719 34),(R Z2643 u119 119),Z3913⟩,⟨(R u18 Z985 18),(R u34 Z1916 34),(R u62 Z2971 62),Z4029⟩,⟨Z1182,(R u34 Z2119 34),Z3536,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),(R u32 Z1190 32),(R u34 Z2135 34),Z3543⟩,⟨Z498,Z1394,Z2329,Z3774⟩,⟨Z729,(R u98 Z1739 98),(R u60 (R u56 Z2652 56) 60),Z3922⟩,⟨(R u82 Z1008 82),(R u98 Z1937 98),(R u60 Z3085 60),Z4039⟩⟩,⟨⟨(R u67 Z176 67),Z1242,Z2179,Z3615⟩,⟨(R u67 Z558 67),(R (R Z1442 u96 96) u124 124),(R u63 Z2396 63),Z3829⟩,⟨(R u32 Z789 32),(R u67 Z1781 67),Z2732,Z3945⟩,⟨Z1048,(R Z1979 u55 55),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4079⟩⟩,⟨⟨Z310,(R u18 Z1290 18),Z2223,Z3661⟩,⟨Z625,(R u32 Z1502 32),Z2511,Z3873⟩,⟨(R u82 Z910 82),(R u98 Z1836 98),(R u56 Z2871 56),(R Z3970 u79 79)⟩,⟨(R u82 Z1103 82),(R u112 Z2039 112),Z3385,Z4116⟩⟩,⟨⟨Z392,Z1341,Z2283,Z3722⟩,⟨Z700,(R u32 Z1618 32),Z2594,Z3898⟩,⟨Z952,Z1886,Z2958,Z4007⟩,⟨(R (R Z1151 u31 31) u55 55),Z2088,Z3491,Z4153⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z125 65) 67),(R u32 Z1199 32),(R u98 Z2152 98),Z3572⟩,⟨Z512,(R u32 Z1400 32),(R u62 Z2348 62),Z3789⟩,⟨(R Z747 u31 31),Z1746,(R u60 (R u56 Z2664 56) 60),Z3928⟩,⟨(R u82 Z1012 82),(R u98 Z1944 98),(R (R u60 (R Z3092 u59 59) 60) u64 64),Z4044⟩⟩,⟨⟨(R u1 Z207 1),Z1254,(R Z2191 u59 59),Z3619⟩,⟨Z594,Z1455,(R u63 Z2402 63),Z3835⟩,⟨Z814,(R u67 Z1791 67),(R (R Z2748 u119 119) u125 125),Z3951⟩,⟨Z1064,(R Z1984 u55 55),Z3321,Z4088⟩⟩,⟨⟨(R Z323 u3 3),(R u18 Z1303 18),(R Z2245 u48 48),Z3680⟩,⟨Z632,(R u62 Z1509 62),(R (R Z2537 u81 81) u97 97),Z3877⟩,⟨Z917,Z1850,(R (R u56 (R Z2880 u55 55) 56) u64 64),(R Z3975 u79 79)⟩,⟨(R u82 Z1113 82),(R u112 Z2052 112),Z3424,Z4121⟩⟩,⟨⟨Z402,(R (R Z1363 u31 31) u59 59),(R Z2297 u61 61),Z3733⟩,⟨Z707,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R Z2615 u55 55) u59 59),Z3904⟩,⟨(R u67 Z962 67),(R (R Z1903 u69 69) u97 97),(R Z2962 u123 123),Z4020⟩,⟨Z1156,Z2096,Z3498,Z1156⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z1214,(R u98 Z2161 98),Z3579⟩,⟨Z524,(R u32 Z1406 32),(R u112 Z2357 112),Z3803⟩,⟨Z777,Z1763,(R (R Z2699 u120 120) u124 124),Z3933⟩,⟨Z1027,Z1955,(R u62 Z3194 62),Z4053⟩⟩,⟨⟨Z287,Z1262,Z2198,Z3635⟩,⟨Z613,(R (R Z1473 u31 31) u61 61),(R u128 (R u112 Z2475 112) 128),Z3858⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1801 34),Z2753,Z3956⟩,⟨Z1076,(R (R Z2008 u111 111) u119 119),Z3327,Z4103⟩⟩,⟨⟨(R u67 Z345 67),(R u82 Z1322 82),(R u112 Z2256 112),Z3691⟩,⟨Z654,(R u32 Z1514 32),(R u34 (R u18 Z2551 18) 34),Z3882⟩,⟨Z935,Z1866,Z2912,Z3983⟩,⟨(R u82 Z1120 82),Z2065,Z3462,Z4128⟩⟩,⟨⟨(R u1 Z417 1),Z1369,Z2307,Z3745⟩,⟨Z719,(R u34 (R u1 Z1666 1) 34),Z2636,Z3910⟩,⟨(R u18 Z972 18),(R u34 Z1910 34),(R u62 (R u60 Z2966 60) 62),Z4026⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2115 u73 73) u97 97),Z3521,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),(R (R Z1234 u96 96) u120 120),Z2172,Z3594⟩,⟨(R Z536 u3 3),(R u60 (R u32 Z1413 32) 60),(R u112 Z2368 112),Z3823⟩,⟨Z782,Z1777,(R (R Z2721 u55 55) u61 61),(R Z3940 u79 79)⟩,⟨Z1039,Z1963,(R (R u62 (R Z3198 u61 61) 62) u64 64),Z4058⟩⟩,⟨⟨Z300,(R (R Z1282 u73 73) u81 81),(R (R Z2219 u111 111) u123 123),Z3642⟩,⟨Z617,(R (R Z1496 u95 95) u125 125),(R u128 (R u112 Z2481 112) 128),Z3862⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1826 98),Z2789,(R Z3964 u79 79)⟩,⟨(R u18 Z1083 18),(R u56 Z2014 56),Z3335,Z4108⟩⟩,⟨⟨Z363,(R u82 Z1329 82),Z2276,Z3706⟩,⟨Z671,Z1534,(R u98 (R u82 Z2577 82) 98),Z3886⟩,⟨Z948,Z1875,(R (R Z2934 u59 59) u61 61),Z3995⟩,⟨Z1130,Z2077,Z3467,Z4143⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z1390 u95 95) u123 123),(R (R Z2323 u111 111) u125 125),Z3763⟩,⟨Z723,(R u34 (R Z1729 u2 2) 34),(R Z2644 u123 123),Z3915⟩,⟨(R u82 Z997 82),(R u34 Z1917 34),(R u62 (R u60 Z2977 60) 62),Z4031⟩,⟨(R u32 Z1184 32),(R u34 Z2122 34),Z3538,(R u32 Z1184 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
