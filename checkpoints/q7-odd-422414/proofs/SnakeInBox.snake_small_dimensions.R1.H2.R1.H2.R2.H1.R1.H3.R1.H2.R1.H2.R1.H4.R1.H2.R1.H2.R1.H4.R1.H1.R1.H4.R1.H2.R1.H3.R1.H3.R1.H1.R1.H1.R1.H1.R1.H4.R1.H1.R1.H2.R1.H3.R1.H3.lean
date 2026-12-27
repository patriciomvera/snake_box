import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s2523580 : Store4 := (node (node (node (node (node (lf 155655) (lf 96768768688270) (lf 1744981) (lf 3408175)) (node (lf 96216999387271) (lf 101717107859607) (lf 121510733439179) (lf 3539313)) (node (lf 972878684850667668) (lf 1876169) (lf 62129454243913) (lf 13825704014)) (node (lf 127005875314855) (lf 15906513101) (lf 16309182643) (lf 117661569302606))) (node (node (lf 10134610055) (lf 132503030800529) (lf 1761367) (lf 3522881)) (node (lf 936845489248239752) (lf 101717107974297) (lf 123709890863261) (lf 3391869)) (node (lf 981870491076804746) (lf 118210990497927) (lf 9150666052579048063176) (lf 14362632278)) (node (lf 15637749927) (lf 114363102478478) (lf 1117027413064843444) (lf 15369715802))) (node (node (lf 1138699) (lf 100617462112403) (lf 118761685827734) (lf 3293523)) (node (lf 99516339626131) (lf 1414163272303001626) (lf 1859683) (lf 13825605710)) (node (lf 1288081172219478030) (lf 15638012103) (lf 7584194637) (lf 102266258800686)) (node (lf 96218878664843) (lf 132505178595473) (lf 1990843) (lf 16241279077))) (node (node (lf 86321394720907) (lf 16443154611) (lf 123709622493337) (lf 3342691)) (node (lf 118207768879239) (lf 103916399665309) (lf 2007269) (lf 13825671246)) (node (lf 1876141) (lf 113813212455051) (lf 132506990543024) (lf 12214681654)) (node (lf 15906218125) (lf 102157552558725185994768402) (lf 3350935) (lf 15906218125)))) (node (node (node (lf 1335431) (lf 3288719405) (lf 7852499029) (lf 3277107)) (node (lf 113811198697607) (lf 101167352135830) (lf 14698569883) (lf 3506547)) (node (lf 1269787) (lf 125358554317000) (lf 66528037642281) (lf 1278053)) (node (lf 127005875298439) (lf 8707854109071898132620) (lf 66528306159701) (lf 126457662455886))) (node (node (lf 13355901063) (lf 1080961229026295952) (lf 47834326425623) (lf 3293509)) (node (lf 10403094675) (lf 136901614297241) (lf 6376087631) (lf 3383707)) (node (lf 121508719730843) (lf 127008023044231) (lf 9150666052578913616040) (lf 1835171)) (node (lf 12416524425) (lf 62127843434573) (lf 66527500640313) (lf 133055537627226))) (node (node (lf 5033517067) (lf 102816619585683) (lf 66526426882121) (lf 3490135)) (node (lf 954862087519248530) (lf 12685107371) (lf 106994141370980030466244642) (lf 1876112)) (node (lf 811043) (lf 14027399305) (lf 131957302001836) (lf 15033810990)) (node (lf 837764100167843978) (lf 132506252353737) (lf 208914994790492) (lf 15435907174))) (node (node (lf 112710479126669) (lf 12685058197) (lf 136904298930329) (lf 3309929)) (node (lf 819738705199775878) (lf 499769) (lf 1612345848116297798) (lf 1876120)) (node (lf 30239724216359) (lf 119860593516682) (lf 64329148555347) (lf 15033909306)) (node (lf 25841409253391) (lf 133605092925651) (lf 3547567) (lf 25841409253391)))) (node (node (node (lf 89070240874630) (lf 7583703085) (lf 14295916693) (lf 3522871)) (node (lf 97316510998665) (lf 1515577) (lf 6241869901) (lf 3375481)) (node (lf 6107127819) (lf 56630687948871) (lf 132506789404873) (lf 16107405424)) (node (lf 3288670247) (lf 12322848423588720623686) (lf 8121131061) (lf 136353267253326))) (node (node (lf 110510650499207) (lf 63225610018867) (lf 12617996332616565440534) (lf 3162443)) (node (lf 12013723795) (lf 1116994424628740264) (lf 778319) (lf 3506559)) (node (lf 990878240020267148) (lf 1646665) (lf 1630362445917470794) (lf 15436374118)) (node (lf 32438747504683) (lf 123709085573325) (lf 1693419987324829752) (lf 15436873830))) (node (node (lf 13624254603) (lf 8929061900174174208146) (lf 119311441764505) (lf 3440987)) (node (lf 47832446984211) (lf 1548349) (lf 1876069) (lf 16241524850)) (node (lf 1859747) (lf 50033081294923) (lf 62129454063665) (lf 131953073193006)) (node (lf 11879686315) (lf 8855378520966094717072) (lf 3129438) (lf 16643981418))) (node (node (lf 3154239499) (lf 1499191) (lf 9150562459341049888920) (lf 3441003)) (node (lf 119307280507029) (lf 581699) (lf 128108608413863) (lf 16241590386)) (node (lf 56628540203047) (lf 6241787981) (lf 1666395641519816786) (lf 12483117114)) (node (lf 1360112928808026126) (lf 120410953375891) (lf 3522847) (lf 1360112928808026126)))) (node (node (node (lf 2617434119) (lf 97318524493969) (lf 16443482325) (lf 3506491)) (node (lf 792713258540826760) (lf 8120639543) (lf 123709890977949) (lf 3473785)) (node (lf 102814874558603) (lf 118211393167559) (lf 136905372803273) (lf 12482723875)) (node (lf 7046897705) (lf 114912858267791) (lf 136905641074869) (lf 15369683030))) (node (node (lf 110511187435657) (lf 63225610002451) (lf 118211661586583) (lf 3457359)) (node (lf 14161436819) (lf 33539064487963) (lf 15101296856) (lf 1335440)) (node (lf 221207) (lf 7047094345) (lf 1941613) (lf 16107462768)) (node (lf 58827831894059) (lf 132505178595529) (lf 136905573990584) (lf 16644833400))) (node (node (lf 11476885643) (lf 4094107701) (lf 136903762043081) (lf 3342685)) (node (lf 47832446984199) (lf 4094124085) (lf 958565) (lf 11678187566)) (node (lf 1417385) (lf 99739700883462732043010058) (lf 1657386792259289136) (lf 113261912113206)) (node (lf 11879686285) (lf 63227757764691) (lf 3227907) (lf 11879686285))) (node (node (lf 5301985295) (lf 1396146674501730326) (lf 12765570287955625001034) (lf 3375473)) (node (lf 119307280490633) (lf 630857) (lf 127558852591782) (lf 11678220334)) (node (lf 88859811120682653817520134) (lf 14832738507) (lf 16443662547) (lf 1876035)) (node (lf 96218744414351) (lf 981902380739747986) (lf 3309861) (lf 96218744414351))))) (node (node (node (node (lf 9518817198302440800262) (lf 96768768655502) (lf 5973385299) (lf 3457327)) (node (lf 113809185431687) (lf 100617327796375) (lf 14832853203) (lf 3359091)) (node (lf 7969822186296669536392) (lf 1745101) (lf 66527500755017) (lf 14362574934)) (node (lf 100617059360903) (lf 14027432077) (lf 1099011914909499570) (lf 119860592590926))) (node (node (lf 11208351879) (lf 797232803100295312) (lf 48934106587207) (lf 3547567)) (node (lf 1204243) (lf 136901614297269) (lf 1008927827197329612) (lf 3416479)) (node (lf 981886983818403986) (lf 127008023109831) (lf 9150666052579048063144) (lf 14630469667)) (node (lf 12416589993) (lf 114363102445710) (lf 2039929) (lf 126458467762266))) (node (node (lf 1812062219) (lf 133602945179827) (lf 118211594469526) (lf 3342675)) (node (lf 99516339658901) (lf 1414163272302936090) (lf 63229100089443) (lf 14362476630)) (node (lf 319523) (lf 13490512009) (lf 7584194605) (lf 113261375242286)) (node (lf 102815948431499) (lf 132506252353741) (lf 1794235) (lf 16242221170))) (node (node (lf 112709673787531) (lf 12685090997) (lf 136903762026649) (lf 3359079)) (node (lf 118209782161559) (lf 103916399599773) (lf 1892455) (lf 14362542166)) (node (lf 1876149) (lf 120410282221707) (lf 132506722107568) (lf 131953610063926)) (node (lf 1433647) (lf 102158438002440724053245970) (lf 3449251) (lf 1433647)))) (node (node (node (lf 1204363) (lf 3288719401) (lf 14564368595) (lf 3408183)) (node (lf 783705509597364358) (lf 828762948696850582) (lf 990912328639266970) (lf 3309941)) (node (lf 3959644179) (lf 1630279) (lf 108807751456828358694338600) (lf 1876124)) (node (lf 6715398561535624495238) (lf 1695823) (lf 7852679253) (lf 13825294414))) (node (node (lf 13356032135) (lf 1080961228892078224) (lf 12617996333166656897094) (lf 3342661)) (node (lf 12013707411) (lf 136901614280857) (lf 778331) (lf 3408255)) (node (lf 121506572181645) (lf 963883583378350214) (lf 59930565173323) (lf 1876003)) (node (lf 15637881001) (lf 62127843434569) (lf 1693419988130267224) (lf 136354072559706))) (node (node (lf 9597722763) (lf 133603213631667) (lf 1549287205854937160) (lf 3342681)) (node (lf 1237015) (lf 12550824091) (lf 126459139874978) (lf 15436218470)) (node (lf 1368227) (lf 15638143177) (lf 130307430383788) (lf 15369355310)) (node (lf 7315234859) (lf 123709085524113) (lf 208914994790460) (lf 131956831289446))) (node (node (lf 918828891648401546) (lf 16443220149) (lf 136903761928345) (lf 3342697)) (node (lf 963853893275631750) (lf 499761) (lf 1612345848116297766) (lf 15436284006)) (node (lf 56628003282983) (lf 1679437) (lf 64329148555315) (lf 12483076154)) (node (lf 1360113478899417126) (lf 118211795902611) (lf 3383707) (lf 1360113478899417126)))) (node (node (node (lf 1543626759) (lf 7583703081) (lf 14832836821) (lf 3391803)) (node (lf 114908697043081) (lf 3825655861) (lf 1567303803656110156) (lf 3408249)) (node (lf 6107389979) (lf 47834057990151) (lf 132506789404841) (lf 16241623154)) (node (lf 3825541159) (lf 12322848423588720623630) (lf 112434528969722038816768052) (lf 119861129461846))) (node (node (lf 92919001325703) (lf 63225878454323) (lf 119311441748167) (lf 3342667)) (node (lf 14161207443) (lf 1116994424494424216) (lf 123709890961617) (lf 3539327)) (node (lf 990895282651873428) (lf 5973286983) (lf 1630362445917470762) (lf 868387)) (node (lf 58827026571307) (lf 132505178595533) (lf 136904835801273) (lf 1835114))) (node (node (lf 10403045515) (lf 1482805) (lf 123709622509769) (lf 3490139)) (node (lf 3691175943) (lf 4094124085) (lf 827491) (lf 16644178040)) (node (lf 10773348927599370633250) (lf 58829979639883) (lf 1657386792527921232) (lf 133052584837166)) (node (lf 12684992683) (lf 8855446076609772716176) (lf 3162371) (lf 133057014022256))) (node (node (lf 5301723147) (lf 31339772796967) (lf 1794139) (lf 3457387)) (node (lf 101715094462601) (lf 614467) (lf 127558852821190) (lf 16644243576)) (node (lf 56628003266567) (lf 7315529805) (lf 1666395641519816754) (lf 131953878499386)) (node (lf 97318524510375) (lf 133605092909203) (lf 3178789) (lf 97318524510375)))) (node (node (node (lf 10134560903) (lf 132503030849705) (lf 14832803989) (lf 3522875)) (node (lf 936828446616682632) (lf 66524279136297) (lf 121510733455517) (lf 3187075)) (node (lf 120407060603019) (lf 127007486189767) (lf 136905372803241) (lf 12483584058)) (node (lf 11879653543) (lf 113813078204559) (lf 1117027414004498644) (lf 14362165334))) (node (node (lf 110512261177481) (lf 92487031301390908245950482) (lf 118761685926086) (lf 3490127)) (node (lf 7748434236364146507923) (lf 33539064422427) (lf 15101296848) (lf 11678122030)) (node (lf 221199) (lf 7047159881) (lf 7584194667) (lf 16241680498)) (node (lf 58827026554891) (lf 114912858284177) (lf 1121530463204868280) (lf 15436914790))) (node (node (lf 13624369291) (lf 7852204085) (lf 119311441666201) (lf 3318163)) (node (lf 100615582834835) (lf 4094124077) (lf 1876195) (lf 12215058486)) (node (lf 1482921) (lf 99740291179273090748661770) (lf 132506789224625) (lf 119858981978166)) (node (lf 15906250925) (lf 63228026216531) (lf 3285391) (lf 15906250925))) (node (node (lf 9961593105863866925062) (lf 1396146124410372118) (lf 12765570287955625000986) (lf 3441009)) (node (lf 119309428007049) (lf 11953940565911115726914) (lf 127008761233574) (lf 12215091254)) (node (lf 100617059377319) (lf 15906480331) (lf 16443662515) (lf 868419)) (node (lf 792729753094504590) (lf 1089988771796639890) (lf 3326245) (lf 792729753094504590))))) (node (node (node (node (lf 1138823) (lf 96218677297294) (lf 6241820755) (lf 3522863)) (node (lf 113811198713999) (lf 828762948696850582) (lf 14832853195) (lf 3391859)) (node (lf 972878684850667656) (lf 1876173) (lf 66527500754985) (lf 14631010394)) (node (lf 127005875364007) (lf 15906611405) (lf 2007157) (lf 15034073166))) (node (node (lf 13355835527) (lf 1080961229026328744) (lf 48934106587159) (lf 3178821)) (node (lf 5570256915) (lf 101717107875993) (lf 995415378645057692) (lf 3441021)) (node (lf 981886983818403978) (lf 118211393151111) (lf 8855486620552901755048) (lf 14631067738)) (node (lf 11879653513) (lf 113813011087502) (lf 66528306077753) (lf 14630600794))) (node (node (lf 2885804043) (lf 102816485367955) (lf 1777753) (lf 3408215)) (node (lf 117108525703317) (lf 1414162721943142426) (lf 106993846205060452603936802) (lf 14630912090)) (node (lf 352291) (lf 14564335817) (lf 132507057627309) (lf 117659421818926)) (node (lf 102816082649227) (lf 123709085556881) (lf 7852630109) (lf 16643981413))) (node (node (lf 112710479093899) (lf 12416622741) (lf 136904298930377) (lf 3424615)) (node (lf 118209782145171) (lf 103916332548268) (lf 57731273252903) (lf 14630977626)) (node (lf 1026919682631073954) (lf 120410416439435) (lf 1085497268139327664) (lf 113262180548666)) (node (lf 26941189349415) (lf 102158438020455122562727954) (lf 3482023) (lf 26941189349415)))) (node (node (node (lf 1335435) (lf 62125695688745) (lf 14832804051) (lf 3424567)) (node (lf 79724190736521) (lf 101167352037526) (lf 1810525) (lf 3342709)) (node (lf 6107127827) (lf 47834058006599) (lf 108807751488355205353373736) (lf 15436316774)) (node (lf 8486285992611741450374) (lf 52232104534087) (lf 7852679221) (lf 131955220676686))) (node (node (lf 7305658333200028598407) (lf 1466419) (lf 12617996333166656897046) (lf 3162439)) (node (lf 14161191059) (lf 136901614182553) (lf 6376054863) (lf 3441023)) (node (lf 121508719730837) (lf 1035941177416278150) (lf 59930564976683) (lf 1876131)) (node (lf 8560118009301034123400) (lf 1513254010252525640) (lf 1693419988130267192) (lf 1835109))) (node (node (lf 10403029131) (lf 133602945163411) (lf 123709622509781) (lf 3359067)) (node (lf 3691175955) (lf 12550758555) (lf 1089997568963535010) (lf 1179754)) (node (lf 1400995) (lf 8560262142083443769480) (lf 1974385) (lf 126455514972206)) (node (lf 4094042157) (lf 132505178546321) (lf 208914994659388) (lf 136354877866086))) (node (node (lf 918828892453707914) (lf 16443154581) (lf 9150593986187843240136) (lf 3359083)) (node (lf 963870385950048390) (lf 466993) (lf 1612345848116068390) (lf 1245290)) (node (lf 56628540153895) (lf 5436448843) (lf 64329148424243) (lf 15369453626)) (node (lf 1360113478899417102) (lf 120410819158163) (lf 3244303) (lf 1360113478899417102)))) (node (node (node (lf 2617368583) (lf 97318524526737) (lf 16443449557) (lf 3440955)) (node (lf 114910844559501) (lf 66524279136309) (lf 123709890978005) (lf 3424633)) (node (lf 102814874558611) (lf 98530627489893313900199942) (lf 136904835915977) (lf 16644276344)) (node (lf 7046766631) (lf 12322848423588720590862) (lf 136905641320661) (lf 15034138710))) (node (node (lf 110511187370119) (lf 32439284424723) (lf 119311441748119) (lf 3359055)) (node (lf 12013756563) (lf 1531963) (lf 123709823844560) (lf 1245328)) (node (lf 990895282651873420) (lf 7047028807) (lf 1630362445917274154) (lf 1335402)) (node (lf 58827831877675) (lf 114912858316945) (lf 136905574121688) (lf 16107962480))) (node (node (lf 11476787339) (lf 4094074931) (lf 136904298930391) (lf 3539291)) (node (lf 5838659591) (lf 4094124077) (lf 860261) (lf 1278104)) (node (lf 1384611) (lf 50033081278475) (lf 1657386792527921200) (lf 136351119769646)) (node (lf 15906218155) (lf 1728595) (lf 3187075) (lf 136355548954736))) (node (node (lf 3154239495) (lf 1396146674501828646) (lf 51133398278219) (lf 3506539)) (node (lf 119307280507017) (lf 680003) (lf 127558852821158) (lf 1277987)) (node (lf 56628540137479) (lf 7315628109) (lf 1666395641519685682) (lf 136351925076026)) (node (lf 97318524510351) (lf 133605361344659) (lf 3195173) (lf 97318524510351)))) (node (node (node (lf 11208302727) (lf 132503030849681) (lf 16443416725) (lf 3350935)) (node (lf 936845489248256140) (lf 8120639541) (lf 121510733389981) (lf 3219847)) (node (lf 120409073885339) (lf 113812943986823) (lf 132506789159081) (lf 13825064995)) (node (lf 12416524455) (lf 114363102478534) (lf 1117027414004498612) (lf 15034171482))) (node (node (lf 900812294115631238) (lf 92487031319405306755432466) (lf 972895731106496662) (lf 3244369)) (node (lf 86321931657363) (lf 32439015923739) (lf 15101264080) (lf 12214992950)) (node (lf 188431) (lf 14027399367) (lf 62129722712141) (lf 16643981347)) (node (lf 58827831861259) (lf 132506252353743) (lf 136904768684216) (lf 1876074))) (node (node (lf 13624500363) (lf 12416622771) (lf 136903762043033) (lf 3514795)) (node (lf 118207768879251) (lf 499765) (lf 1908965) (lf 12483493946)) (node (lf 1876137) (lf 99740291233316286277107722) (lf 132506990739664) (lf 15033876534)) (node (lf 12684992653) (lf 50033618214931) (lf 3293443) (lf 12684992653))) (node (node (lf 96216999387275) (lf 101717107957927) (lf 12765570287955624935450) (lf 3457393)) (node (lf 828746454143238280) (lf 1679561) (lf 1908841) (lf 12483526714)) (node (lf 127005338443943) (lf 13758980237) (lf 16309313747) (lf 16107044931)) (node (lf 96768768688294) (lf 1089990970819895442) (lf 3211559) (lf 96768768688294))))) (node (node (node (node (lf 1204359) (lf 1450033) (lf 6241853525) (lf 3162419)) (node (lf 113811198697611) (lf 101167352135846) (lf 14698569931) (lf 3424627)) (node (lf 972878684850651272) (lf 1876181) (lf 66528037642313) (lf 1835164)) (node (lf 127005338427527) (lf 14832738445) (lf 8121131123) (lf 15369617486))) (node (node (lf 11208417415) (lf 1080961229026328720) (lf 48934106488855) (lf 3227973)) (node (lf 5570453523) (lf 136901614297257) (lf 6376087639) (lf 3359103)) (node (lf 981886983751221386) (lf 127007486173319) (lf 9150634525732254580904) (lf 1835043)) (node (lf 15637815465) (lf 1712209) (lf 66528305946681) (lf 131956025983066))) (node (node (lf 2885902347) (lf 133602810945683) (lf 66526426882133) (lf 3424599)) (node (lf 954862087250813074) (lf 12685107379) (lf 106994141352965631956762658) (lf 1835152)) (node (lf 417827) (lf 15638077641) (lf 131957302001868) (lf 119858445107246)) (node (lf 783720904639398026) (lf 132505178579089) (lf 7852630077) (lf 16644874360))) (node (node (lf 95118293082253) (lf 16443187381) (lf 123709622395033) (lf 3457383)) (node (lf 118209782145159) (lf 4094107697) (lf 56631493189671) (lf 1835160)) (node (lf 1368103) (lf 119860459298954) (lf 1990771) (lf 119859250413626)) (node (lf 26941189316623) (lf 120410953392339) (lf 3514795) (lf 26941189316623)))) (node (node (node (lf 1335443) (lf 7583703087) (lf 16443416787) (lf 3506487)) (node (lf 97316511015049) (lf 100617260679318) (lf 6241869909) (lf 3252619)) (node (lf 3959644171) (lf 56630687899719) (lf 136905372803303) (lf 1278058)) (node (lf 8486322021408760414342) (lf 43435743043599) (lf 8121131093) (lf 133054732320846))) (node (node (lf 84122371432583) (lf 32439284441139) (lf 12617996333166656798742) (lf 3342663)) (node (lf 10403111059) (lf 833265998702641304) (lf 778327) (lf 3473791)) (node (lf 846763051944411276) (lf 1035945575462789254) (lf 58830516477995) (lf 15435874339)) (node (lf 1400875) (lf 1513271052884082760) (lf 1693419988130136120) (lf 1876192))) (node (node (lf 11476770955) (lf 8929043885775664726162) (lf 136903762043093) (lf 3391835)) (node (lf 5838659603) (lf 846779546229620890) (lf 133056209641634) (lf 16107307120)) (node (lf 1466531) (lf 1663051) (lf 62129722695729) (lf 11677810734)) (node (lf 7315365933) (lf 132506252353681) (lf 208914457788476) (lf 16107044970))) (node (node (lf 1171471) (lf 9002857885867424759956) (lf 8265118743802991411352) (lf 3391851)) (node (lf 84122774184073) (lf 175925887434800) (lf 1612345298024710182) (lf 16107372656)) (node (lf 30239724199943) (lf 6241755211) (lf 63228563054643) (lf 126456320278586)) (node (lf 1360113478899384334) (lf 133605361377491) (lf 3490079) (lf 1360113478899384334)))) (node (node (node (lf 4764852231) (lf 132503030849709) (lf 14564368533) (lf 3473723)) (node (lf 114910844559497) (lf 3825655849) (lf 123709890977997) (lf 3449251)) (node (lf 120407060603027) (lf 98531217785703672605851654) (lf 136904835915945) (lf 12215148598)) (node (lf 3825606697) (lf 12322848423038629232654) (lf 136905641320629) (lf 14362124374))) (node (node (lf 92919001391241) (lf 63225878470707) (lf 119311441649815) (lf 3408207)) (node (lf 14161240211) (lf 33539064487979) (lf 123709823844560) (lf 1278096)) (node (lf 990895282651824268) (lf 5973352521) (lf 1630361895557480490) (lf 16107044899)) (node (lf 32438747488267) (lf 123709085573321) (lf 136905574121656) (lf 16242180210))) (node (node (lf 13624270987) (lf 7852171315) (lf 123709622509721) (lf 3244381)) (node (lf 5838921751) (lf 499771) (lf 893029) (lf 1335448)) (node (lf 1482915) (lf 58829979607051) (lf 1657386792527724592) (lf 102266795671606)) (node (lf 12685025453) (lf 50033618231379) (lf 3195139) (lf 12685025453))) (node (node (lf 5301723143) (lf 1396146674501828630) (lf 50033349713947) (lf 3539307)) (node (lf 101715094446217) (lf 811075) (lf 1044962122311188646) (lf 1335452)) (node (lf 88859811084653856798556166) (lf 14027432139) (lf 1666395090623021106) (lf 1835075)) (node (lf 97318524477583) (lf 1089990970954121427) (lf 3260709) (lf 97318524477583)))) (node (node (node (lf 13355786375) (lf 132503030833297) (lf 9003002018649834406036) (lf 3375425)) (node (lf 936845489248256136) (lf 8120639529) (lf 123709890928797) (lf 3375485)) (node (lf 120409073868939) (lf 127008023060679) (lf 136904835670185) (lf 13825761358)) (node (lf 11342766217) (lf 936862535504150670) (lf 1103514964915290292) (lf 14630559834))) (node (node (lf 900812294652502150) (lf 102816619602099) (lf 118761685926038) (lf 3342673)) (node (lf 117108257235091) (lf 1414163272303001642) (lf 123709823844560) (lf 12483428410)) (node (lf 1812127759) (lf 14564270279) (lf 7315742765) (lf 16644333688)) (node (lf 102816082665643) (lf 123709085573265) (lf 1990875) (lf 16108003440))) (node (node (lf 7453250302387237781643) (lf 12685058227) (lf 136904298930389) (lf 3309923)) (node (lf 100615582834823) (lf 499757) (lf 1941733) (lf 1245251)) (node (lf 1482925) (lf 120410416455883) (lf 132506990739632) (lf 15369420854)) (node (lf 15906349229) (lf 63227757748243) (lf 3326211) (lf 15906349229))) (node (node (lf 113809185431691) (lf 101717107957911) (lf 12765570287405265141786) (lf 3482023)) (node (lf 972861642219094152) (lf 1745097) (lf 66528037642343) (lf 1278019)) (node (lf 100616656707719) (lf 14832771277) (lf 16309313715) (lf 16643981379)) (node (lf 792729753094504590) (lf 1089990970954113170) (lf 3359023) (lf 792729753094504590))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13aa3ebc20f0d75 0xc223ecc1430292 0xcf41d047db868a 0x1aa433147dd874a) (w 0x1ec427f87b88fbf 0x2141da83a08fc3 0x18862f486208fc7 0x19ea3f2c6970d29)) (q (w 0x1da234ac6950d2e 0x116c18447e78226 0x17fe35485fe8fd3 0x1dba3f5c4ff0b55) (w 0x17423f6c7a30226 0x1fc62f387ef8d62 0x17ae2f586a70ba1 0x1f7c34847f38d22))) (q (q (w 0x13fc3f584e90feb 0x18a432d85f88fef 0x16ba3fcc2fb02a6 0x179433347fb8fe6) (w 0x1a643fec4ef0ccf 0x20060ce82888fff 0x14a2401c7f30fd5 0x841d148058342)) (q (w 0x20261bb87da900f 0x1aa433c480b8746 0x1564353c6a7101b 0xd9a407c4ff0ba2) (w 0xeec184481185fa 0x9341444813876a 0x17a42f8481581b6 0x205e0b881ea8be3)))) (q (q (q (w 0x20662e885e90d65 0xa3a40dc30b0745 0x384220481d82ce 0x202e40583a4903f) (w 0x7b2410c4ab0f39 0xefc1d148238372 0x17cc34d8606904b 0x149a11dc1530476)) (q (w 0xe72303c34109e2 0xb5c177482786c2 0x168613385a09053 0x20ae2c882d90b95) (w 0x83610685090aa9 0x20b619e83450881 0x198e2a9880d0cc5 0x195c313c68f0c4d))) (q (q (w 0x13d232bc49305f6 0x11742de480d830a 0x20c623485bc905f 0x3f2419c3bd0979) (w 0x19fc31c4835854a 0x20e61e484bc906f 0x183231dc65d0c75 0x46c00845e38bc6)) (q (w 0x1aa4326460d822e 0x18662f386188c9b 0x194a41dc6a30c25 0x18343b346198c32) (w 0x1c94008460d8e36 0x47408a81190e4b 0x193434f460d8c1a 0x1ca63948010907b))))) (q (q (q (q (w 0xc2238dc71b0021 0xc8c1ce483f876e 0x20fe24b883e9083 0x1842356c6ad0ba1) (w 0x11443f448199032 0x210e2f286028fd3 0x48a422c29104f1 0xc22091c1250016)) (q (w 0x12bc3c041258762 0x1cb400848478962 0x191e34b86468e5b 0x1aba38bc7170021) (w 0x180e2e886030cfe 0x17a4302484983de 0x212e0c2828e8c0b 0x17ba426c6a30d41))) (q (q (w 0x11742dc45e78bce 0x1d7414c87b88bdf 0x8f42ed8608909f 0x1c840b2423d8bee) (w 0x189417d45db8f32 0x54c2f085fa8bef 0x52c0a7828e8bc3 0x182635486348bf7)) (q (w 0x191431ac6a30c9d 0x106c09680c88c8b 0x15c045412d84d2 0x1e62134c3a3073a) (w 0xde4184464f895e 0x1c861d884bb073a 0x1e4a428c4b10e85 0x812429c4af0956)))) (q (q (q (w 0x12ac3d54855830a 0x216627f84ec90af 0x4242dc4b10f21 0x1c7c00845fb8bf6) (w 0x217625787948e3f 0x1edc42fc4c30f65 0x218e24e813090c3 0x10fa432c1c50401)) (q (w 0x632433c45107d6 0xd1c293418d8296 0x942434c5610abe 0x1ac22bdc2610af6) (w 0x13842db46b18cba 0x924144486b89ba 0xd2c2b1486d81b6 0x179433e486f868a))) (q (q (w 0xbfc18183d28bcb 0x19b6354866c8cfb 0xc9c1d148718d22 0x1a1e34b868690e7) (w 0xddc1b346158c2a 0x26243ac3a3074a 0x1a0a43bc04f00aa 0x1aa633c86838d52)) (q (w 0x182e34286a30c15 0x16c243cc1ab0699 0x137c2a5487b8d22 0x21fe34d85d290fb) (w 0x22060a980030be6 0x1a120d9c1b30376 0x1a0c34846858d46 0x22160dc81f09107)))))) (q (q (q (q (q (w 0xa443c2990fa1 0xcba2e9c5d50ba6 0xa41d145d5867a 0x222e2c385749113) (w 0x17561d285d50741 0x1802446c1d10391 0xee4184488f8d46 0x224e0b881f09123)) (q (w 0x17322f4c5e90c35 0x5c4277461b8b0e 0x54426d84cc912b 0x21ee27f887a899b) (w 0x19ca44bc4b10f09 0x185e30b86738cfe 0xb0244cc19b0401 0x6e429a489b846e))) (q (q (w 0x14d430b82c2913b 0x1a8c33746178372 0x22862f482be913f 0x13a2337c88f0cdd) (w 0x1a6c318488f89fa 0x20fe24a883e8c63 0x12d2451c4b9097a 0x83c36748a5877a)) (q (w 0x22a629d85ce914f 0x10fc18c844d0611 0xcfc19648ab8886 0x1102456c443087e) (w 0xe8a457c4530632 0x14ec2ab48b18046 0x199634b86649167 0xe9234bc8010319)))) (q (q (q (w 0x14c1d048018646 0x22de24b8308916b 0x10fc45cc4130611 0xe7245dc37f105a) (w 0x113422048bd8632 0x15840d38526917f 0x114c18448c18aba 0xc9422148c3889a)) (q (w 0x231e2328308918b 0xc22464c22d051d 0x99c2cf48cb881a 0x22da133c5b50b7a) (w 0x56411348cd892a 0x6ac29242278452 0x14d2114c5b50b72 0xedc09248cf8ce6))) (q (q (w 0x23461de839c824b 0x4234bc697051d 0x21fc31246d78dae 0x2202312c2fb0006) (w 0x12e243fc22f046a 0x235621f88d3881a 0xc220aac1550021 0x138413348d78792)) (q (w 0xdfc25c48d98b6a 0xc0c23888db897a 0xd1425c48dd85fa 0x129c3a348df8976) (w 0x136c26548e18e8a 0x57401d83088997 0x238e02d83a48077 0x16e240fc7e9103d))))) (q (q (q (q (w 0x54a472c5b50356 0x904144423d847a 0x23a62c387fa91cf 0x11e4475c6350d55) (w 0xd5431248ed8ba2 0xe142a548ef86a2 0x14dc15e85768a97 0x10e421b841e91e3)) (q (w 0x23d629d853091e7 0x23de00f8343007d 0x18f247cc50f0ac5 0xeb61d682fb0c4e) (w 0xf5e1ee83d70c49 0x189e23384610611 0x235a31ec45f118d 0x76c2a548c78786))) (q (q (w 0x110a2a5c5630aba 0x226410248d78646 0x22d602d88b49133 0x1a2247dc6ab0ba1) (w 0x1a2632985710cba 0xf23f8c7f10ca5 0x187431948fd8352 0x23fe001835b0bbe)) (q (w 0x174240cc81904ed 0x18e433f86af8d5e 0x17a33fc3970c73 0x144c27a490180c2) (w 0x66c0c649038302 0x17443588648920b 0x23ea483c42f0d63 0x242e35089098d46)))) (q (q (q (w 0xa94146490d8b92 0x1a8c355490f82fe 0x18ac17d46a18d42 0x1a8e01780fc8c57) (w 0x1922331c66309d1 0x35c48346498cba 0x174435085ce8d57 0xb142f486b28d43)) (q (w 0x1a542a949078ba2 0x188c30849118fd6 0x10ec014843e8c23 0xe84012839c8c47) (w 0x245601083a49227 0x244a48bc8c5064a 0x184413d4919877a 0x188c196843a9237))) (q (q (w 0x247e222843a923b 0x24861ce8913065d 0x632491c4550451 0x24961438289004e) (w 0x13a2353c6a70ba1 0x68c146492789fe 0x24ae0c084f49253 0x13cc27a802b0655)) (q (w 0x13ea497c4fd125b 0x201427d4931864e 0x2424309480589e6 0x16d2484c2c30c27) (w 0x44c16249338a1e 0x24d6017809a858b 0x149249bc01509dd 0xe9c25d49398342))))))) (q (q (q (q (q (q (w 0x24f6089847c9277 0xbea49fc3a7097d 0x118c2dc42fb8c52 0x194e32e86528c53) (w 0x1d4232ec0d704ed 0x107a4a0c74d1006 0x184c160441f818a 0x18e631c83908c27)) (q (w 0x23ae2e888eb08f5 0x250e25d84130979 0x10ea4a2c3110721 0x143c2ae49478646) (w 0xa2401382869293 0x132e0a884ca9297 0x62a128c14f04a1 0x13842cd418b8296))) (q (q (w 0x167e270859e8b37 0x93a267c151099d 0x5340e4424f829e 0x71e0a681c68393) (w 0x181a0c7c14b031d 0x13842ce460789ba 0x168627085a08b3b 0x1482291c4dd0a45)) (q (w 0x1374292452189ba 0x14a626e85288a4b 0x15222a3c4df0a8d 0x1374293454989be) (w 0x15ee0a7857a8a4f 0xd72446c14d1119 0xbcc1ad435d85e6 0xd66179835886b7)))) (q (q (q (w 0x1432285c4d50a15 0x13642c9450d89aa 0xf9617a83e48b27 0xf8a1f0c2f507c1) (w 0x50c0bc43e385ea 0x5de0a1817682f3 0xc5218bc2f1062d 0x524263431585e2)) (q (w 0x13160a484c4898f 0x219a264c1490991 0x37c487486781ba 0x8ee0a3823a921f) (w 0x6ca47fc2f311fd 0xbcc47741b3828a 0xf5e17a83d691df 0xa390c2fd0e41))) (q (q (w 0x177c00145dd8bba 0x175e2eb80028bbf 0x54a001c5d90005 0x17d40a945d98be6) (w 0x54e2fc81528be7 0x18b22e8c6b30ba1 0x1a742eb45f58d36 0x17ce34e85f28baf)) (q (w 0x1902001c68f0005 0x196c2ee45f98cb6 0xbee32d82fa8bbb 0x422efc61d0bbd) (w 0x55c008414b8296 0x5460a8801082af 0x420a6c14d0021 0x1cc4008414f829e))))) (q (q (q (q (w 0x18b639d80108c3b 0x42320c7390021 0x1cfc008465b8dee 0x1a6e39a80108d1f) (w 0x592008c6b90021 0x340b240098012 0x3e0078164801b 0x13120b2c2f7098d)) (q (w 0xbdc26444c585ee 0x5962698164898f 0x131a262c4d30989 0x136c26744c789a6) (w 0x133e0d086068993 0x1c82303c4af0d55 0x111c17d469d860a 0xc2c1ce46ab8892))) (q (q (w 0x10c409f83968d67 0x18d4323883708fe 0x1ae647d86ad0d5e 0x1d0c37bc3531289) (w 0x13fc29d85528e43 0x18d431b47318e9e 0x1cd624f86f88c6f 0x1c8239cc93b0e61)) (q (w 0x158a39dc3a7077a 0x21f40ed81590a4e 0x1cec49dc8c10e7f 0x20dc2f287390ea2) (w 0xc243aa87350d5e 0x23843a787470e96 0x12d239cc74d0e8a 0x1abc41b873b0e6a)))) (q (q (q (w 0x238439c845f0452 0x1d2c184874d0e8a 0x12e239cc74f0e8e 0xc2439c844d0e6a) (w 0x106425c47398e96 0x1d2c1848739082a 0xb9e17385ac8e73 0x213434885550b96)) (q (w 0x1abc47d85eb0bca 0x1ce62df87388e77 0x53a4a2c01d0319 0x1d424a6c00d0012) (w 0x12ec1d383c30e62 0x1abc2f286f90942 0x115c36c473191c2 0x1ce439888db129f))) (q (q (w 0x128437c47318e9a 0x1cc6398875492a3 0x12ec1d383b10e41 0x1abc41b86f90942) (w 0x236c22a874511c2 0x1d3c3a387390e9a 0x11a436c47218e62 0x1ce619b87f88e63)) (q (w 0xec44a084a90e85 0x14143fc48e18786 0x2cc34b45058a06 0x1a9c2ab4941800e) (w 0xaee15d853492a7 0x1c824aac35f1241 0x184413b47218b7e 0x256602b836692af)))))) (q (q (q (q (q (w 0x21f24adc3a3073a 0x25762ae856303b6 0x1d4447a86730d5d 0xb7c2f0495f8e9e) (w 0x258e2ca893292c3 0x2596189830d0c49 0x1cd425c84610db1 0x259e3a583090e6b)) (q (w 0x1a863a8853b0d41 0x13f44b4c6a70aa5 0xc2c260880492d7 0x182433683910a62) (w 0xf143eb85570cf2 0x13044974609874e 0x24be05983f88cdb 0x25b625083c50975))) (q (q (w 0x1fe24b7c30d07ad 0x1a843a74971836a 0x25464a889668d43 0x1d0c29d83530c11) (w 0x1d2c1e183b10ea2 0x12ec3a789670e42 0x143c2a5460992a2 0x182439888da8e43)) (q (w 0x14ec4a9460992ce 0x18242df874692a3 0x254e1f984428c13 0x110a4b9c4ab0e8d) (w 0x16fc4b949758652 0x117c4b146098c12 0x173c29c856092e7 0x14ec3a74977840e)))) (q (q (q (w 0x25ee48585c912f3 0x17224bec5870ea2 0x213423c85710a56 0x1a4c32686830a57) (w 0xe8a326c5870d22 0xd9c02b8005065e 0x13f4496874c8d27 0x2606011814a92ff)) (q (w 0x260e189830d11dd 0x19b62b8866d0b55 0x130c3f5887111e9 0xf9c48e48718b0e) (w 0x18e61a98638930b 0x1fe62a185410ff1 0x12e24c3c50f1259 0x236c4b3498988be))) (q (q (w 0x250605c89409317 0x11e24c6c6870ca1 0x130c4bf46898d12 0xd4c32686890b56) (w 0x1d141ed874f0992 0x19363a985870e86 0x1572344c0250885 0xf6c336497f89fa)) (q (w 0x1a1c22288e10e8a 0x1d4c4b386ad0fca 0xd4c476466d8c12 0x12ec246864c91c3) (w 0x1d4c2c384450cda 0x1d1c3aa894f0c12 0x59c27a464d9316 0x23b629d85c88cdb))))) (q (q (q (q (w 0x110421d80b307f9 0xd0419e855c9317 0xf8c2fc865e931f 0x4c1cb43e382ca) (w 0x11022fcc313085e 0xdbc1c8499181c6 0xc2c279499386e2 0x265e0708442932b)) (q (w 0x25d24ccc37d0135 0xb5c2e5499b81ce 0x267e1858440933b 0x26861ba836f0a61) (w 0x23b2335c5e10cd5 0xdc0d648ed8b0e 0x13ec1a084f4835b 0x25fe4bf84e89347))) (q (q (w 0xc224d2c3290881 0x2f405d49a78642 0x12d423386d89353 0xbfc3a4874b118e) (w 0x26b646384ba9357 0x15d423d82b90b99 0x23ec3438635109a 0x26b24d7c48d0d5a)) (q (w 0x1d244d8c74b0606 0x1d4429d899c9367 0x26de24c86f8936b 0x12d44dcc34b12b9) (w 0x1d244d989670792 0x1d543a98587136a 0x26dc3a788fb109a 0x26bc46f49b38e92)))) (q (q (q (w 0x26cc3a383db0c9a 0x1d541c587530b0e 0x26be3a087450e92 0x26ce109829f1051) (w 0x12f24dac5bf135d 0x1d2c46382fd1372 0x1d244d7860905fe 0x14ec15d847c9377)) (q (w 0x1d043a786a106a6 0x227c31a89b50e8e 0xaee4dd875111f6 0x182415d848d11bd) (w 0x259a15dc749135e 0xf6c47046a19362 0x1a8424684970e8e 0x1d143a489670e9e))) (q (q (w 0x26dc4d546a18ea6 0x26b23a0c6a10e92 0x1d1c1ed88e1091a 0x1a8417f874f0e82) (w 0x1d4c3a287490e96 0x1d0606a88ee8d43 0xaea4d5c3110855 0x1932350c6a10b82)) (q (w 0xaec3a4838b0b86 0x1234476874e935f 0x21343a489af11be 0x1d4c350875111f6) (w 0x25e42ab46a18eaa 0x18241d383cb0fae 0xa7c10982ee8faf 0x17342c8858f0ff2)))))))) (q (q (q (q (q (q (q (w 0x170435049798b9e 0x15042a942bb8576 0x113425c46a18752 0xf0c4b349af935a) (w 0x12e24d8c4b50792 0x253e3a482bb129e 0x262a4dac749136e 0x20e24ddc2ff067a)) (q (w 0x262a326c64d08a6 0x19324dec2ff063e 0x25f43a482bb0716 0x1d4c4da894f091a) (w 0x1a9c3eb464d8eaa 0x114c41c8751097a 0x1d2415d864d0c12 0xbf4288895c8577))) (q (q (w 0x193612582868a23 0x1a9e24e849b0611 0x13d4279802b0315 0xa3412e82508eab) (w 0x33c21847d7851e 0x1464184494f87be 0x1164227830892fb 0x26d628a84f2889f)) (q (w 0x24b24d2c0e71349 0xc224dfc4f3067e 0x99a4e0c46b08c6 0x270e28789330832) (w 0x1f6e209837f0fb5 0x271617f851904cd 0x99a0bbc5fd02ed 0x99a4e3c2ff068e)))) (q (q (q (w 0x271c4b3830312d6 0xaec25a83a70e96 0x26c43a8874f0a76 0x1d243a389b70e92) (w 0x1ab434385708e8f 0xaec398874692d7 0x13f427647478e92 0x16e24dbc5b51363)) (q (w 0x9ac2cf49c98546 0x273601b81049397 0x273e292815b0b3d 0x17224e8c48d127d) (w 0x154c4e888e10ad2 0x17ac4af86790d3e 0x1d243a383530ea6 0x143c3a787510a76))) (q (q (w 0xaec3a5826709fa 0x1d124e8c7490e6a 0x25fc18583111316 0x227c46385310a72) (w 0x1ab447d895f0cca 0x1d2c4e8874d0986 0x1d3c1a9875308e6 0x1d163a487350e8e)) (q (w 0x1d223a3c3db1355 0x1cc63a282bb0e62 0x2722358c6b10e8d 0xd1428847458b2e) (w 0x1d3603380988e8f 0x182423283470979 0x1d3e15d87310e92 0x1d3c2da858512f5))))) (q (q (q (q (w 0x1d24398860908ca 0x14644ae474f8576 0x1d3c3a888c70ea7 0x182417e87350e96) (w 0x1d3e15d87490e62 0x11943a7848d0971 0xaec39887490c12 0x18261a786b28577)) (q (w 0x13ca398c13908f5 0xcfc490474f8646 0x201c2204751873a 0x18c41ad4807864a) (w 0x143c0c6435b8bee 0x84c2f046318a36 0x161c16b85cc92bf 0xbfc18c898a92f7))) (q (q (w 0x26ae02a83a092ff 0x257a05fc0bf0175 0x1a2c2c9495f8422 0xde445c42fb85f6) (w 0x27261a0839c8d17 0x27461f980e5087d 0x22424e9c37b0ab9 0xee43a943b38766)) (q (w 0xee445e47538612 0x21044ac83a29123 0xc0c23648bd8646 0x6440bb495985fa) (w 0x6461bd873e82ef 0x230239fc9d312b9 0xde446541918322 0x1fce3f985b09197)))) (q (q (q (w 0xe6e221839b0915 0xff24e9c1891261 0x2cc4a349d58816 0x235a4ebc3230882) (w 0x201246bc0b7015e 0x16f24ecc4f30696 0x26d24edc517055a 0xf6c21649b58636)) (q (w 0x277e1ed842a93bb 0x12f44b686270db1 0xaec3a18735024a 0x21ea15dc7490e96) (w 0xaec35d46d98bd6 0x1aee26488048577 0x1be230cc6190585 0xc6421d42bb8576))) (q (q (w 0x1cd619f895a8df3 0x157233ac63b0ce9 0x18f23a1c309070a 0x10542cf474b8762) (w 0xdf4035487b8b6e 0x278642785ac86fb 0x278e01380b30295 0x11024f2c3250881)) (q (w 0xed41b349e788ae 0x102c40549e9874a 0x27ae46283250882 0x27b628385090ff1) (w 0x17624f7c0870741 0xc22104c2090416 0x1c5a105c4a1093e 0x243af800f001a)))))) (q (q (q (q (q (w 0x27ce040820293e3 0xe924fac2170401 0x102c1fc49f7810e 0x22640c7820493f3) (w 0x22de20988b693f7 0x27f6101888d0409 0x13d2123c2470b05 0x102c49749ff82fa)) (q (w 0x11fc322842a925f 0x27c63af89f08c8b 0x189a500c3bf0975 0x4540994a0392da) (w 0x2740d288f6940b 0x30450248f78136 0x16c43fa84ec940b 0x4d405481368b63))) (q (q (w 0x63e0d0818e8153 0x1aa3fac17d03f9 0x281e098813303ba 0x1ca2464c8c90eb9) (w 0xe7a504c48b015e 0xe8a505c3250106 0x2822506c3250106 0x208444b885d122e)) (q (w 0x1f6c029848a922f 0x28261b2839d074a 0x8a248bc7db122d 0x154a4e7c267139e) (w 0x16142dd46a98d52 0x10ec4f18440941f 0x284e26484fa9423 0x282422189170739)))) (q (q (q (w 0x225c410885d0876 0x1fa437349178f5e 0x208421d891706be 0x245e3d7885d112e) (w 0xc9439488670dcd 0x282644b885d122e 0x80250ac49b0e0d 0x46c383455b8ab6)) (q (w 0x28544104a178916 0x20845048365142e 0x45c3944a09912e 0x1a9c2458a158236) (w 0x2824184835f064a 0x1ebc42e89170632 0x245e3838821112e 0x155427581e50a65))) (q (q (w 0x28262f286670ce6 0x1b1a50bc3b50d8d 0x286e44b8a1980fe 0x286c39480830d8d) (w 0x208448b83f1112e 0x225c3d7880b10ba 0x2174219882107ce 0x285c44b4a1b922e)) (q (w 0x217448b83e70612 0x232250bc7af1042 0x7c4449857702ce 0x19dc33886050d0e) (w 0x14e43b481b90a66 0xe243d988610b86 0x1bc043804b0e92 0xe8439484390f62))))) (q (q (q (q (w 0x285c403839d1082 0xf5444b87af0612 0xfbc3db83e707e2 0x286c42e8821122e) (w 0xe741dd86c68ce3 0x217444b86710632 0xeec24389168777 0x208448b84831042)) (q (w 0x19c64ea84408777 0x172a33bc0b1029d 0x61414647498a7e 0x5340a58204900f) (w 0x13ec0d0818a9043 0x102c220418b89e6 0x14d242ec325118a 0xc8c27d466f8cde))) (q (q (w 0x224e191818a90c3 0x56c0ce82510511 0x110a44bc7d7031a 0x5ac44046718ce2) (w 0x130c2b8416b82e6 0x220611b857482e7 0x15d2464c37f07a5 0x18140f545758d0a)) (q (w 0x285e11b8274922f 0x136c26e874f0f75 0x102c219880a9437 0x225c01187d6943b) (w 0x267e222899e943f 0x2886011802509f5 0x1ec2511c5870b59 0x143c27a4a2582e2)))) (q (q (q (w 0x8bc16c82be944f 0x12f424f812485b3 0x49425e4a298972 0x28b634584ba9457) (w 0xeec25c874b0975 0x223e44785b4945f 0xcba518c341065d 0x130c2b94a33867e)) (q (w 0x28de28c855c946b 0x211a51cc8510575 0xe5251dc3bb08aa 0x180c0f84a3d8622) (w 0x2896512875c947f 0x1552520c0d70859 0x22842e84a43841e 0x18b2522c2d71143))) (q (q (w 0x18b63e1800d0012 0x240a6814b03f9 0x14c4c04a47801a 0x93a4c0c20103fa) (w 0x291a524c2cf0b82 0xe0443e4a47801e 0x29362af85631497 0xb2527c2cd0409)) (q (w 0x268c1954a51864e 0x68c0ce81fc8657 0x294e20683f8833b 0x81201ac03501fd) (w 0x123425a4a558306 0x1784330816494af 0x17861a9839082cb 0xa3a52cc3f31159))))))) (q (q (q (q (q (q (w 0x161c3c74a5b8306 0x19c62e0867094bb 0x129625c88db0949 0x297e16780b11491) (w 0x29861aa835107ad 0x1aa164c2c90339 0x13744964a63870e 0x61c1014a658602)) (q (w 0x132427a4a679442 0xf2c1844a698b82 0x9c1014a6b878a 0xd2c49c40278042) (w 0x16f2536c5b70b72 0x167c20a82ff1272 0xdc439c441594da 0x154c0e6819704b2))) (q (q (w 0x65e2aa85cb0b92 0x83c0e6c4ff0aa9 0x1ce601c80fe84b3 0x144617f88c70a21) (w 0x15da537c50f0abd 0x231c25a4a718d0e 0x23ec44f853294e7 0x29de1a9847c94eb)) (q (w 0x129253cc3cd0611 0x198a53dc4b90832 0x1c1964a7d8a76 0x25a253fc3fd1316) (w 0xd2c29449698a76 0x14ca540c5b30356 0x145c27a4a838372 0x2a1e02d8126950b)))) (q (q (q (w 0x2a261df80850741 0x1ff626187fd0d5d 0x1492545c3470a51 0x24722adc3470ab6) (w 0x7f2546c43b0682 0x2c41284a8f80aa 0x80a548c28d050e 0x189c41c4a8f951e)) (q (w 0xb1c1434a9385fa 0x6841014a959522 0x156c1d14a97834e 0xd9c3ee455b9462) (w 0x146c5264a3185fa 0x137423785b49533 0x11be18084e1060e 0x41a54dc8c30979))) (q (q (w 0x114c45b4a9d8186 0x24be21a892e953f 0xdf2550c4191395 0x137449c437d80a2) (w 0x24f6255893c9273 0x2532502c2e11409 0xee451b494d801e 0x28de2578a408773)) (q (w 0x296a4eec4a713b9 0x12a437b4a4181ce 0x26ee1a289ba8def 0x253a4e2c3011389) (w 0xc0c34e494f895e 0xbee26c82fa8d3b 0x1ac21adc2f306b5 0x21ac53646b18952))))) (q (q (q (q (w 0x29b60ac8a9894b7 0x25522fcc4ad0bf1 0x135c3fc495585fa 0x191625386448ff3) (w 0x5aa4f6c4d513d9 0x1354282416b8286 0x1ae625886b88a0b 0x25fa4efc4a713bd)) (q (w 0x170c338445988b2 0x238625488e08ce3 0x1ea2adc8990ab5 0x1a22001c0030bda) (w 0x60c3eb407b8042 0x1a2626184ea8bdb 0x63e01584f1031d 0x2a6602e81d50391))) (q (q (w 0x131a551c2fd10f9 0x1c0c64aa58cc2 0x137c2af4aa784a2 0xcb4220455f89ba) (w 0x2a8e55185269553 0x1912555ca31065d 0x19161d0830b069e 0x268e27a89a30a51)) (q (w 0x16da285c66b0a15 0x224444466b84d6 0x2ab612184c89113 0x2abe3e484ff0fa1) (w 0x1a3a410c00f1041 0x1f1c004800d001e 0xcae19584fa9563 0x160a559c3530a6d)))) (q (q (q (w 0x2bc0904ab58b0a 0x2ade07182888243 0x10ea2b8c3db0ae1 0x161c3e14ab98902) (w 0x161c3164abb8f8e 0x24006800f0d1e 0x3c0a8462d9576 0x1a3e26d8009001a)) (q (w 0x52a4a6c23f1299 0x103c2cf4abd801e 0x2b062c387d2957f 0x2722561c419139d) (w 0x16b24e4c525068e 0xfbc3114ac589fe 0x2b2610e8200958f 0x22e2565c0290519))) (q (q (w 0x22e621f8443067e 0x2b3601180210519 0x2b3e1a383450b79 0x2b4622a846901d5) (w 0x2b4e125823f0b3d 0x92416780af0511 0x2a8e5518a4c95ab 0xa1a56bc0e50511)) (q (w 0x242c30d4ad9830a 0x27b422485aa9217 0x8dc13b4adb8ff2 0x10ec240839c95bb) (w 0x2b7e25586e48903 0x1a6a570c4b10dc1 0x1ef4007800d0012 0x3c004814c95c7)))))) (q (q (q (q (q (w 0x34004871e95cb 0xa1a573c787001e 0x19bc41142418482 0x143c3aa466f8372) (w 0x1e141a9879c8eab 0x2bae089870495d3 0x1ca2576c0d70dc5 0x2bbe006800f0012)) (q (w 0x42576caed0db5 0x1ebc5774af1801a 0x3c004861c95df 0x14d2579c7bb001a) (w 0x245c2e84af5869e 0x2bde1e08562922f 0x2be61888079072d 0x9ea57dc0d704f1))) (q (q (w 0x96c0a94afd846a 0x3a257fc4d90326 0x2c00282ab0546 0x2c0e03c87849603) (w 0x4cc09780690945 0x22061ed8880960b 0x2c1e27084dd0b69 0xe4c18883530f91)) (q (w 0x5c43e44b09872a 0x2c2e0f788230ec2 0x27404d81a50449 0x186630c847c961b) (w 0x7860f081db0139 0x2582587c48d0269 0x37c14642dd85ba 0x2a42588c18912c3)))) (q (q (q (w 0x16440b24b138ace 0x61c49841658b0e 0x13d454b89a29263 0x15542d285ca962b) (w 0x16b42e385548b4b 0x2c660418872962f 0x14ca432c07d10c9 0x21c1004b1b8ce6)) (q (w 0x2c7e510832a963b 0xe824f1c36513c5 0x174a590c07f06ca 0x143c2db4b23821e) (w 0x2c9623485b88b6f 0x13d2542c17d1509 0x7545264b2789fa 0x14ec53a41d594de))) (q (q (w 0x2ca61df84bc94eb 0x127c5354a039406 0x2cb625e8b2b8972 0x1c0c597c96d0c4e) (w 0x1e643ca86e30d86 0x2cce53584bc9663 0x7fa59ac0d30ba5 0xec431341ff835e)) (q (w 0x2ce609284b4966f 0x26b259dc6610989 0x105c09b49899312 0x12ec2308a6a967b) (w 0x8dc3094b3f8972 0x1f7446483a09683 0x2d0e2df88529193 0x13ac27783350a19))))) (q (q (q (q (w 0x21bc1c283088a1b 0x42c591486f8ac2 0x2cd60668b349647 0x20e2450c1b91141) (w 0x18f425e48398c7a 0x2d1624f84a1024a 0x12ec25e84a10c79 0x1d403885dc8943)) (q (w 0x2d260d881ea968f 0x21ba5a5c3cf0975 0x15144be486f8826 0x29e24bec5610ac6) (w 0x25f64be8a79878e 0x2725a6c1b9057d 0x9c33b4b4f80ce 0x6144038287151e))) (q (q (w 0x296c1308414804f 0x2d462618576882b 0x72654781c903f9 0xa2a495c1ab1255) (w 0x11ac2de428b82ce 0x14da235c2a90a2a 0x145626188fb113e 0x2d4e12f8263050d)) (q (w 0x2d5627483330b55 0x7325abc4990975 0x2272173c4ff05ce 0x18f425c489d86a6) (w 0x127c46384a096b3 0x2d7614c86fa96b7 0x13e25afc3db1115 0x80c15d4b618616)))) (q (q (q (w 0x81c037816703ce 0x77c0eb8a6e83cf 0x2d96044820496c7 0x2b4a43dc87b0b79) (w 0x8842b14b678832 0x8025b4c3c10a36 0x2d825b5c1bf042a 0x5ec1014b6182ce)) (q (w 0x345724b6d8432 0x21260b8884895cb 0x2dbe0b883110ff9 0x2dc636982990d79) (w 0x22025b9c14b050d 0x2a4230ac89b0c2a 0x13542d54b758302 0xa441464b7789b2))) (q (q (w 0x143c2de4b7982ce 0x1e4c06b875a96f7 0x2dfe086862496fb 0x29425a7c21f169d) (w 0xbc06f80830312 0x2e061d380a094a3 0x2bc6004800f15e1 0x4c25c1c3c1169d)) (q (w 0x2a45434b8580d2 0x3140984b878712 0x30c07e449b8936 0x46c08b871e9713) (w 0x2dce0a78b729717 0xbea4e6c2a51399 0x18404d42fb8672 0x2b4e56985b8971b))))))))) (q (q (q (q (q (q (q (q (w 0x16e25c3cb870269 0x13ba5c7c2ab0b2e 0x14ec3c644ef8622 0x2d7438a4b918f16) (w 0x27c414c8ab096bb 0x118c062810093e3 0x2400786409563 0x1bc04e4b93801a)) (q (w 0x67c4a24b95840e 0xb940ee8130928b 0x2e661ec8624972f 0x2772162c1b90589) (w 0x11fa398c3db0e62 0x2b921abc11106ae 0x5c43444b9b83a2 0x1dcc5628774973b))) (q (q (w 0x2441c44b9f8ede 0x6e43e74091812e 0x1e43b24ba18ee6 0x3400487249747) (w 0x1efc5c94ba5801e 0x1eac08987749727 0x2e963d08ba4974f 0x2a42578c6c915e1)) (q (w 0x106c0634ba996a6 0x17a063c12f026a 0x10e427d441b86f2 0x27642204bab8502) (w 0x3940738150975b 0x2ec608d848a975f 0x2eb61918a1b1759 0x251c4de89e31081)))) (q (q (q (w 0x1d3c4ec88051516 0x268c27183231436 0x2eb62718bac93c7 0x13ca5bac15b16e9) (w 0x103c4c54bb389ba 0x11025dac323128e 0x2455e4bb78646 0x9841284abd801a)) (q (w 0x239e06d88e684c3 0x38c55b8581087d 0x2eee015818c9773 0x24964928aa71521) (w 0x28d2548c4ff12d1 0x28d63e987cf1582 0x13d2553c53b1219 0x2dca5dec181034e))) (q (q (w 0xe040f04bbf86ca 0xfa2a3c5490a8e 0x2f0604c809d0692 0x144257fc14315fd) (w 0x12b451e45118602 0x178625485e0947b 0x2be21abc4ab06ad 0x157c4344af9895a)) (q (w 0x271e18089c690d3 0x592285c4d50a15 0x129c58441658292 0x21fe0a3887e9613) (w 0x2dba4bec16112f9 0x12a433f44ad895a 0x105643584148cff 0x2a4a253c4a70e61))))) (q (q (q (q (w 0x12a453b47318602 0x271e1a289c68953 0x21ba0b2c4d902c9 0x87c4be486f8abe) (w 0x1f5451a87ca92fb 0x29de29d86cc946b 0x14aa549c53b0f65 0x1b32295c6350d0a)) (q (w 0x250c2384b6f8372 0x102c2454471897a 0x26b25e1c4b91287 0x1e8a4d6c4b908c2) (w 0x10bc4ee8bc58622 0x12f439a8470978f 0x1a543f5473591ba 0x9240a74695839a))) (q (q (w 0x23760c289a2829f 0x722434caa310d1 0x72652688690342 0xe82434c62f0629) (w 0x1fe40cb4aa383ea 0x2eb40d089e2832f 0x23520d0c74f10c2 0x23561e28a6b1186)) (q (w 0x8ec2fe800102f1 0xb12000c1470be6 0x6fc5724179845a 0x17ce1268ad6858b) (w 0x1f5a0f5c20f03d5 0xa3a2fec28f0172 0x2f407e49e38b02 0x2eb601c809a95af)))) (q (q (q (w 0x2aa231bc6370bc1 0x2aa61fe82ff0816 0x2f260a381490aed 0x2d424d5c05d1355) (w 0x2aa44564b5187b6 0xc141bd88c09553 0x2f2e4ad839d05fa 0x157a44bc941112d)) (q (w 0x25060ae81610446 0xee28e803b0699 0x17521a6c3b30739 0x206a28ec05b00a6) (w 0x214564481b8782 0x2e661ef8b98979b 0x27f2590c3c11641 0x16fc2e187d70042))) (q (q (w 0x26925e7c007000a 0x2f3a4d2c3bb08aa 0x228c1dd4bcf8306 0xe8c1d883669147) (w 0x12bc5984bd1874a 0x125c53989ce97a7 0x2c1c1f383210612 0x269421f8ac70882)) (q (w 0xeec5e980e708aa 0x1e0a563c853134b 0xc945eac4ab0962 0x2b1c07384550882) (w 0x8aa4d2c3bb134a 0x287c1cf4ac78346 0x282434c4bd786be 0x13fc3f584c30a76)))))) (q (q (q (q (q (w 0x1ef43e187bf1576 0x230c4b387c70f76 0x2f5a34cc4450776 0x269400386990762) (w 0x11041dd88af0b7e 0x1a665e980e7064a 0x1a640c1808913f9 0x12c43c34699800a)) (q (w 0x11041f389a692cf 0x269e1dd88c30c46 0x297429d820f0d29 0x1a56258878b0f1a) (w 0x1a52504c4b10f11 0x1f5c0158441088a 0x216c073800710a2 0x1a642f68a09134a))) (q (q (w 0x16fc5e980e7000e 0x1a56258878c8bdb 0x80c10281a30589 0x17b62e185ec858b) (w 0xd7c5068941134d 0x39c48c83bd179e 0x2b8234cc3bb17a6 0xc0c539885188ae)) (q (w 0x259c07389a7092e 0x17b434c8bd30776 0xca41f78a128bdb 0x2f4c2f681891336) (w 0x1e8a34cc8530bdb 0x278c46249418956 0x28724cdc69901ce 0x1104462899b0046)))) (q (q (q (w 0xff434c80e7064a 0x2f5442e8007118a 0x1a6634c80e70bda 0x1a64462c4ab0f41) (w 0x12ac39245ed8bda 0x266e25587a68d33 0x113421b81250739 0x165449144378776)) (q (w 0x214c0718ade934b 0xfa445549a78b7e 0x1682455c3b1024a 0x17cc2c18455089a) (w 0xeec12683f313a2 0x1a5c1b089ee8b43 0x17ce1f485810612 0x10fc4e8c45715bd))) (q (q (w 0x132c2d086990be6 0x22bc2f688c51156 0x16fc42983bb134e 0x247a2d0c5bf17aa) (w 0x5cc2d5830b07aa 0x1f7c34187e5124e 0x13fc261869f0d4a 0x1a9625587a88be7)) (q (w 0x23b23d4c4ab0f49 0x2aec3e387df8be6 0x247e3df87c30f7a 0x17cc2e449a78f76) (w 0x14ec3e18abb0f8e 0x278e22a8b068be7 0x1e2a4f7c4b10f1d 0xf540b94a0d8962))))) (q (q (q (q (w 0x29ce4c289ce943b 0x161c0b988830fd5 0xeec222845510b6 0x1f7e2c387de9107) (w 0x10ea4bfc45312fd 0x104407f4a1d943a 0xa440b385b095bf 0x17ec05a8289051e)) (q (w 0xc2c219848b00a6 0xd7c1d08437073a 0x11142f683bb1186 0x21c430487f68b63) (w 0x1f0c3de8abb0986 0x13fc22285b10c13 0x2aec29d89108b63 0x494488c4ff0f7a))) (q (q (w 0x113422285b1074e 0xeec22b86f30776 0x22dc30487c68b63 0x114c22285b10966) (w 0x1ffc2d745b18776 0xa24147829102ce 0xe6c02985fb016a 0xe7421b830b0866)) (q (w 0xeec461835f0742 0x22dc09284450bda 0x1f3c56087d30986 0x11342d887bf0faa) (w 0x1c322d8c3bb08a6 0xe6c02985fb022e 0xe841ce84370866 0x17b41dd88c306be)))) (q (q (q (w 0x1eec45b81250f76 0xeec22684530b62 0xeea1afcbd30b42 0xc222d8c35f0972) (w 0x120c21d8319123e 0xeec2468497092a 0x2f4c1af85a10b62 0x12d41df86ca8b63)) (q (w 0x1be418446098776 0x182424b84950906 0xeec1af85b10f76 0x2e2c380435f97a6) (w 0xf541c6834f0916 0x111444187f710e2 0x28721c6c5870986 0x198c33c830b0d06))) (q (q (w 0xe3425a83a70aa6 0x161c3ef853b091a 0x27bc42d84ff0986 0xd7c5048695141a) (w 0x16842f683bb17a6 0x115458388a286bf 0xe361af83bb17a6 0x99c25a84831519)) (q (w 0x28ec53982ff138e 0xd7c1c6884712ce 0x1a62133c5a10776 0x17b4413844301ca) (w 0x1ea21afcbd510a6 0x1ea21c6c3d502e6 0xd7c18587f70986 0x16ac3488683071a))))))) (q (q (q (q (q (q (w 0x113446181250b0e 0x2f5442983bb088a 0x250427f86a5118a 0x14ec354817286bf) (w 0x250427f83d50f52 0x266c1af84b5074e 0x99c35285870776 0x130c53e41738b42)) (q (w 0x5cc21d830b0f52 0xeec1af84b5074e 0x13fc2d086a510a6 0x5ce13389411336) (w 0x5cc24687df0f51 0x214c352899b1282 0x28ba0b9c2670b42 0x115449189cf0832))) (q (q (w 0x23144bf817310ae 0xeec133885317aa 0x26e445b41738b42 0x255432788330976) (w 0x5cc42983bb077a 0x64426e873e84cf 0x257426e893a8323 0xc64460838506bf)) (q (w 0x7dc0e4438d9796 0x17ec05a8697051e 0x10cc2a2839b00a6 0x23441d084371182) (w 0xd7c0c88305092e 0xef42f6845508a6 0x170c13381730776 0x224426e83088323)))) (q (q (q (w 0x125c24a848512ba 0xef40c888a50393 0x64613381730776 0x99c0fbc9d10775) (w 0xeec0b988330322 0x137426f855c8323 0xd7e0c8884684cf 0x152a1cdc4bb0775)) (q (w 0x125c4618483151a 0x5cc4b38bd50736 0x10de1af81910776 0x2612242c3410659) (w 0x259c5ea88c71186 0xf0c1e4835f0322 0x5ce1dd8173086e 0x21820c8cbb313b1))) (q (q (w 0xc8c4eb8a1102a2 0x5445d7895286bf 0x26bc40243c98992 0x1154229868b0792) (w 0xc8c1d1805706be 0x17b41dd8a1b1082 0xd7e5e9817309c6 0x1aea1e4c4b10e01)) (q (w 0x12d221bc3ef0866 0xd7c5e983bb10a2 0x1686241843a8a8b 0x230c2d8c309063e) (w 0x259c2a28497092a 0xd7c5e981730776 0x1b021afc35f17aa 0xeec1de83cf0962))))) (q (q (q (q (w 0x12c45c5454586be 0x20242458bd50792 0x12e422a844d086e 0xd7c0b983bb11be) (w 0x2f544b388470a8a 0x12542d843c98bda 0x2f541e484b3092e 0x5cc1dd884712ce)) (q (w 0xf9c09243c986be 0x68422a8947086f 0x15141af83bb0992 0xf240b984e31436) (w 0x6845d585b88963 0x2ed422084c9128e 0x286c19184b11186 0xec40b9854509c6))) (q (q (w 0x2f4c1dd835f0792 0x230c1f489468963 0x5cc2718a1b024a 0xeec1af83c90762) (w 0x5ce2588b430962 0x12e21afc92b16e9 0xf2642383bb10a2 0x1f1a258c1250775)) (q (w 0x12c43dd87bf1222 0x132422a844d0342 0xeec1de83a7088a 0x12e41e4839b17a6) (w 0x12ac3ad43c98776 0x113614c817382e6 0x214a255c5bf0791 0x8b455a41f783ee)))) (q (q (q (w 0x1f9414c82770b5a 0x154c340867b0c22 0x269429d885709fe 0x32c4a389410996) (w 0x22ac4cd88c307d2 0xef41db83b1024a 0xeec3d4839b074e 0x214c0b988c517aa)) (q (w 0x2a6a1cdc3c90956 0xe6c1dd849712ce 0xf261338a9e8763 0x1eea0e4c1c90775) (w 0x1202255c7bd0be6 0x682258c3090632 0x269c46145458992 0x11541cd8497091a))) (q (q (w 0x11541e485450776 0xf261cd83b10776 0x12aa240c3230901 0x120425887bf160e) (w 0x125424b848d0392 0xeec1cd83b10792 0x12cc2d041c98b7e 0x125424b8309067a)) (q (w 0x7244b383bb0736 0x286c2f98ae28763 0x5740b087bf160e 0x12cc246883f02c6) (w 0xe6c1d883bb077a 0x1c0a0e4c5bf0392 0xe6c1dd8499095e 0xde445e41c98392)))))) (q (q (q (q (q (w 0xeec1de838d1082 0x23145ea88530736 0x1f7c4a0438d8392 0x13241c6899b0342) (w 0x1a9442b848d0f52 0x7241cd885317aa 0xec60e4844c871b 0xeec25e81c903ed)) (q (w 0x1a041d8895683ef 0x13fc2c18553045a 0x251c29d89410996 0x266c1f484190196) (w 0x12cc1de81251156 0xeec3d481f7074e 0x5cc4628bd50736 0x724429838d10ae))) (q (q (w 0xe36561822882e7 0x12f21d8c20f03dd 0x251c11443c988aa 0xedc092840d0832) (w 0x5cc22a81f7077a 0x7244298bd5118a 0x268a0b9c3bb0736 0x10f20aac14b02aa)) (q (w 0x76403641c98642 0x21aa036c09b013e 0x7de0b1815d055e 0x14d21cdc50f137d) (w 0x66c53643bb8a76 0x1d5428784f5087b 0x120622b84b8889b 0xe92255c1c513f5)))) (q (q (q (w 0x170c3b644af86ce 0x41413280c88963 0x5cc2f540c981fe 0x151631b84a88a6b) (w 0xcf42da85790875 0x1fc425445a1868e 0x9401084408b63 0x1604267828e8b6b)) (q (w 0x1ada267c43f0882 0x1c3a2c0c4bd079e 0x5cc38087050c72 0x10ec25e83a70616) (w 0x16c2252c4a5081a 0x1e843c387bd0226 0x123425e88c70b63 0x127e0b984a5093e))) (q (q (w 0x17b60b9811308f5 0x1e9c3d58a910f45 0x1fbc32985ed0f4a 0x10ec1ea857d09e6) (w 0xe9c1a3833d0b42 0x16c4105457d82e6 0x129424684bd0afa 0x238224fc173093e)) (q (w 0x12f419e843b07aa 0x1d9c3b287710416 0x1704246849f0eda 0x25dc414449f894a) (w 0x129616b861f0d3e 0xaa4267457d8bd6 0x15f2267c0e31772 0x1b1a2bec173109e))))) (q (q (q (q (w 0x17fc25245a1893e 0x87451c80791616 0xe141488561040e 0x10342bc84a30b72) (w 0x152c2be8721151a 0x1e142d0848d04ce 0x44c2a244a5893e 0xc2c3d9879d0a8b)) (q (w 0xdfc251840d0876 0x12343c284a5074e 0x133c37344a5893e 0x129424f82670a96) (w 0x1e742a28784894b 0x103421d830b0f66 0x12941d3837f0946 0x22a2252c49f091a))) (q (q (w 0x2ba416b893d107a 0x133e3da879d0f66 0x129624f84a5091a 0x1704252849f0ed1) (w 0x1e1422b86e0893f 0x15160b987f0894b 0x44c30c454b8952 0xb5c382817306a6)) (q (w 0x87451c870f0372 0x99c437820b0d6a 0x1234259845708a6 0x8740dc8a388af3) (w 0xb5c089886f0c32 0x1ecc57486c706fe 0x12342bc84a30f3a 0x12960b984a50826)))) (q (q (q (w 0x114c36a86e90415 0x123425284cf08ae 0x115c36e4453893e 0x1704229849f0ed2) (w 0x5cc0b88a3e88a7 0xa6c0b68278893f 0x8a65838228894b 0x1ed2267c5b51269)) (q (w 0x14ec44e45799526 0x16861a988f48afb 0x207a2d8c3cb0979 0x87410145eb8642) (w 0x2f406e80fe8be7 0x17fe10782ee8bf7 0x1c04304c3530e1d 0x1af230cc17308f2))) (q (q (w 0x180a31bc6cb02e2 0x61c4f9460382e6 0x193e22b84bc8c73 0x198e194818709f5) (w 0x19ee08c81150e3d 0x2472340c1c50299 0x1d8a341c40d0826 0x1ab234ac7cb02e2)) (q (w 0x5cc475469982e6 0x1aa649782888d4b 0x114c48e868314fd 0x1aee52e87908d5b) (w 0xa3c52080e50299 0x5360b9842a81cb 0x11f20a0c1730281 0x5cc23d442b82e6)))))))) (q (q (q (q (q (q (q (w 0x11e60b9847888f7 0x10c2217c173085d 0x5cc216443182e6 0x11f60b9847e885b) (w 0xe521c9c1730725 0x5cc1c8439582e6 0xe5e0b983968723 0x206223fc17311d1)) (q (w 0x5cc3fd46f982e6 0x1c7e0b9873a8e07 0x23ea2e8c1730ba1 0x5cc3f7473b82e6) (w 0x1abe0b986ae8eab 0x264a3d4c173120d 0x5cc15d47d382e6 0x1f7e0b98a448577))) (q (q (w 0x1ff23f7c17312d1 0x5cc4b547f182e6 0x1fee0b988028fef 0x242a3fec1731219) (w 0x5cc30947ff82e6 0x200e0b98a748c27 0x2542404c1731141 0x5cc28a481982e6)) (q (w 0x209e0b989168a2b 0x79a41ec1731091 0x5cc48441e782e6 0x211e0b98b40907f) (w 0x2a9a36cc1730db1 0x5cc5e3484982e6 0x1fce0b987f290a3 0x203a295c1730a55)))) (q (q (q (w 0x8452a417382e6 0x24841bd8692901f 0xaea349c3bd0ac2 0x192421748538402) (w 0x1aa6354858290af 0x2b2a42dc4db118d 0x6e440b48838056 0x19be1a9866e902f)) (q (w 0x1e6e1a98b090f35 0x29a2448c0610261 0xaea21ec50f087a 0x1324195489d804e) (w 0x284a31cc2150c72 0xe8a450c189064e 0x21bc25e48a380fe 0x22ae07389e4914b))) (q (q (w 0x8aa45ec0790729 0x2c07548c5812a 0xa940d648c7800a 0x23e20d6c1810a26) (w 0x282289c94903b6 0x4da46fc0ff0fb6 0x4240a04095812a 0x5042f885d091d3)) (q (w 0x188434f897891d7 0x23ee16b85d10a6a 0x1c4a483c07f1719 0x1b443db87c3165e) (w 0xbbc29a861e8da3 0x1f0e426873a8e27 0x1a409880f90141 0x242e0d7883e9213))))) (q (q (q (q (w 0x1ea2378c6d10de1 0x189c25f490d8372 0x244631a847c897f 0x1a9248bc18509f5) (w 0xf6c23e491f87b6 0x3400488209247 0xd9c55181c69043 0x2b920e3c1d11356)) (q (w 0x16e413188e503a6 0x74e0fe82ba83a3 0x72e0e781cb0585 0x11ea0e7ca7f07ed) (w 0xf6c21842c3931a 0x12be00284ae88f7 0x1a62318c6310056 0x14d433c492f8d0e))) (q (q (w 0xcf427949358ab2 0xa6457d492d925a 0x24f618784e89277 0x1be24a0c6490ea9) (w 0x19242184951846e 0x25563e185ca92a7 0x18ec0a08429072d 0x1e6e3cd83928853)) (q (w 0x2dfa2bac5750e75 0x1244247847d06ae 0x2384189830d0c6a 0xc361a986b90e76) (w 0x255e26c84d30fed 0x14de0a281490a6d 0x1ae44ab82f10619 0x1cec44f853707b6)))) (q (q (q (w 0x1e40a042f186a6 0x5041c78430861b 0x20dc357438f88fa 0x255e1e085608a6f) (w 0x26b2467c8cf0d5d 0x20d24aec7310416 0x282019c03301be 0x4ca41ac069078e)) (q (w 0x4c24b3c2d1091a 0x98c3354969817a 0x25ae33986ae8cd7 0x16c24aac53b12a9) (w 0x61c5b245b188ce 0x233e1a988ce92ef 0x25fe17182e1148d 0x11f24c2cb7d0281))) (q (q (w 0x264e1ed898d86a6 0x28dc56e85a71101 0x191c32a861101ae 0x169e1ed86510d0e) (w 0x12e2328c7c30b9d 0x2dbc35f4655919a 0x14dc37b488183e2 0x215e42b87548def)) (q (w 0xb5c328499b8622 0x26962c387fc8ca3 0x1a2a4d3c3d70299 0x26be1d083a3067e) (w 0x25345c982630511 0x1c424dcc17b0f7e 0x1bba4dcc9b905c6 0x25345c982890542)))))) (q (q (q (q (q (w 0x24bc51a49bf8f7e 0xb3c116827d082a 0x5ec2e089bf037e 0x190213ec9b9030a) (w 0x1c4420ac1150232 0x9f60c1827d125f 0x75c5c949b9851a 0x26fe13181fd033a)) (q (w 0x8144e7c07d0d9d 0x1b3a4e8c27d038a 0x8fc13e82c50102 0x92432087bf1372) (w 0xa945c949b993a2 0x26e414742a58542 0xa94377427d84fa 0x10540298120854b))) (q (q (w 0xb144df880f059e 0x9fc14087bf0b86 0xa940df815f04fa 0xa0c49782ce8243) (w 0x273c13e880f040a 0x203c0908ad50c82 0x25fc388428184fa 0xb8438842a58f7e)) (q (w 0x5ec15281d71726 0x48414082c7050e 0x19dc06f86ee8503 0x9f409081c5050e) (w 0x36c37741218502 0x71409081830c82 0x2ca2090c28104fa 0x12ec1df8085135e)))) (q (q (q (w 0xa643ba427d877e 0xa964d784ba8503 0x2ca41df84671459 0x2cfc2d888b6858b) (w 0x129c59844159652 0x18d432487050da2 0x19de246873b0eaa 0x28dc0b7833507ad)) (q (w 0x2d7437d87f30c0e 0x1d5432486fd0c9a 0x1f945bb814302ce 0x208c0dd87150d32) (w 0x174430281ef03da 0x19363828b310e1e 0xaec2348457088a 0x280c20a82070cee))) (q (q (w 0x189c1b58457088a 0x9f40378b3f1652 0x141c2e08ba08da3 0x50c00c81bb134e) (w 0x7bc0f6842f0aba 0x181432484d909fa 0x17443aa87030fe6 0xc2c3828b310e2a)) (q (w 0x11a422b8445073a 0x111433b870f0576 0xa441c2836b08ae 0x9f4103806f0da2) (w 0xefc5018415058a 0xe8459f8b290c4e 0x174200cc2c5077e 0x109c42c41bb9236))))) (q (q (q (q (w 0x105611b87a884fb 0xf921e9c34507a5 0xf9621784310806 0x19442e584090b25) (w 0x100e29a869f05ae 0x2662213c53b15e9 0x454097459386ee 0x1b4603c83968cef)) (q (w 0x3aa3d4c7db10dd 0x2b4a075c455164a 0x21ec29282ff0696 0x1e02292c23f0496) (w 0x1e3c3c5878916a2 0x217c3d847818f06 0x203e10788b28f1f 0x217e0a780df0dcd))) (q (q (w 0x21be105896d16b1 0x1aa23dc31108f5 0x31c250886f0706 0x14940ac851f0daa) (w 0x21ec27d82cb152a 0x37c141823f0492 0x9fc42f886b0052 0x1ae12584c9029e)) (q (w 0x128410583c316b1 0x92c43d85190daa 0x9fc43580df047e 0x1ae42f806b029e) (w 0xff2063c8510f05 0x2d9c25c423f881e 0x3140788ad28497 0x1b1c08c8061025e)))) (q (q (q (w 0x16e2141c6e70e0e 0x16e2165c9d5047e 0x46444840eb81d6 0x1b1a1e1c7070d8e) (w 0x1f0c454440f8132 0x3ac568824a8a4b 0x1ac002827f0492 0xb1c13f806b0506)) (q (w 0x21ac154846e80d7 0xefc3c3830881d7 0x2c1c599424b8796 0x16dc23182ae84ff) (w 0x57c4be859512c6 0x165c2db428382b2 0x1aa43a242af8546 0xa8e15182430b2e))) (q (q (w 0x1472163c2a91061 0x215428e446f800a 0xddc1d1451d80b2 0x4240984377874a) (w 0x24e440889c88b2f 0x6345dd88b08d53 0x13c62788938831b 0x1ae143806b0519)) (q (w 0x1aa28dc51b0ac5 0x9a23a2c17f054e 0x83c5d042699146 0x20461d383948f87) (w 0x239a125c3c50495 0x8840d643c58542 0x17ae17e85ea835b 0x23023d4c55f0f51))))))) (q (q (q (q (q (q (w 0xbfc341483184ce 0x2e605c843e8d07 0x9a228ec0530a39 0xbfc01d4269800a) (w 0xbd617a8b988077 0x17aa1c6cb070719 0x2c1c0e845eb8602 0x2e605880b883a3)) (q (w 0xea28ec0050a39 0xc74184403b879a 0x23e41418a4a879b 0xdec1b3428394de) (w 0x1d2616d874890bf 0x1e6c1ca8bc50f25 0x11e40848b0e8f37 0xd04278487b88fa))) (q (q (w 0x48c02681368683 0x2e5c099404d824e 0x27fc0d387f489e3 0x1e0c08987649147) (w 0x22ce089898c9163 0x49a45bc19b1251 0x15e446748c180a6 0x233e3ce87850f66)) (q (w 0x1c1a473c13b0725 0x1f844f0491b826a 0x1d5a494c7b50f72 0xa643ea42818502) (w 0x19d41c947638ec6 0x37456b46758a62 0x24be3f485fa8fab 0x1bf249cc0dd0175)))) (q (q (q (w 0x134099497f85ae 0x2636188814c809b 0x13342bb822d1095 0x2572266c5670982) (w 0x1f6c3a1499984ce 0x86c28d47438826 0x146e10a86c68437 0x21ba4d3c3750cad)) (q (w 0x2a221e5c4a10796 0x233425d42c5858a 0x2f433b49b98b62 0x26fe2c288488cef) (w 0x25b454d88c31655 0x25064a089dc92db 0x270e28787431385 0x1adc36a84691651))) (q (q (w 0x273e1548b249393 0xe4a2a2c54508f1 0x130c49349d186a6 0x99407f49d78622) (w 0x2bac37e49d9820a 0x27960dc878a93c3 0x20fa214c5e70851 0x1dc1eb49ef8372)) (q (w 0x13143fb49f380e6 0x1e6e29b879a93ff 0x2442504c0570711 0xd4c39d87550852) (w 0x83c2ab491180f2 0x1e4c4eb87a28aaf 0x89a3c9c7ab0f4a 0x2c42113c1d90136))))) (q (q (q (q (w 0x16fc2294a0d8552 0x28760038a589427 0x17624e2c5671389 0xa4c14b82091692) (w 0x3460688afc8413 0x64e0cc819309d5 0xe06537838111f1 0x20a2495c92b1345)) (q (w 0x2024413861f04e6 0x9ce16b81b90a6a 0x2332516c63b072d 0x25341474a2f8b62) (w 0x25861548960946b 0x28e635a86c912b9 0x17b61ed85a70bd9 0x28ee218830b0749))) (q (q (w 0x228251fc40b01fd 0xd2c41948a18b82 0x12e21a5c5230a4e 0x1adc1a585b3168a) (w 0xd2e0d584dd0d8e 0xbf418e834712b5 0xd2e450834a868f 0x143a286a900d5)) (q (w 0x148c1a385208a47 0xac1bb8630868f 0x14860358acd0306 0x1e5a291c90f0dcd) (w 0x134c3cf87c10ae2 0x1a4c291457189b2 0x14845188527034e 0xd2c00288a1068e)))) (q (q (q (w 0x69e1a58acd0b86 0xd1e3628b5f0da5 0x1b4c36584ff162d 0x2d143a584b88697) (w 0xaa437485218942 0xbbc36786b70696 0x188433c86910d8e 0x228445385d10a6a)) (q (w 0x6fc563434b8522 0x2240c18b650406 0x1b321a5c34b0576 0x1b0c36286cb16a2) (w 0x170c450873b0d0a 0x252a291c5c10de2 0xd2e1a58523045a 0x148e1a583bd0d8d))) (q (q (w 0x148c489885f0ab9 0xd2c0d385c3000a 0xa3c0d5894c834f 0x1b9a1a5c4dd051a) (w 0x16ce0d38523877e 0xc3c1b985890759 0x83c0b982590fd6 0xdcc1d6458993be)) (q (w 0x111c107817304b2 0x1b8c36f86ef0892 0x1b9436f86ef0b12 0x2cc437886eb0de6) (w 0x19e434886850ae2 0x1d5429a873b0c92 0x170c2e0838b0576 0x1b9c152883286e7)))))) (q (q (q (q (q (w 0xdcc0d380830dd2 0x4e421842a58b66 0x194c3db83db1246 0xc2c1a787550c92) (w 0xf0448983c10746 0x170c3ce81a70106 0x1b21b9c5c10f2a 0xdcc48c89990b26)) (q (w 0xbc04180050782 0x892036c1a7054a 0x27c00c822702ba 0x105c1e64373877e) (w 0xcc4e6802d12b2 0x89c112815d0336 0xbc1b980df013e 0xa940d3806d0106))) (q (q (w 0x83c3f089348337 0x66c1d382258f6a 0xa94017806d06e6 0x1b615d81a70106) (w 0x69c0368a510a45 0x69c041806d10e6 0x22241828a3480db 0x2db45b283bf038e)) (q (w 0x20c5b581830406 0x1b40d385c30dce 0x2a242c981c68337 0xa8414241c7877e) (w 0x2bba113cb9b129a 0xbc0e3822702c6 0x80c5b5819b01be 0x1b40c18b6516da)))) (q (q (q (w 0x1b60d380830b86 0x20c08284631015 0x220c06f81a7005e 0xaa4435806d0552) (w 0xf2c36a419b80da 0x69c036819b0dce 0x69e2e084c880db 0x1b60cd86e900d9)) (q (w 0x224002818313fa 0x16e420e83088337 0x3ac4e08103159e 0xaa406f818d06ee) (w 0x5fc0c480230336 0x764b0801d0056 0x15ec15480df0511 0x3ae00382a9164a))) (q (q (w 0x3ac37485210da9 0x40e22a88aa81d7 0x3ae081806d01d5 0x40e23486e90c79) (w 0x1b9c00e845d1155 0x164c505401d81d6 0x20c192881f1026 0x37c42e87af005e)) (q (w 0x66e1508b8881d7 0x31407f84130129 0x19c0eb809b1026 0xc7423640958e9a) (w 0xcc4e6802d018a 0x66c04a800902fe 0xbc07587070f5e 0x37c00e86c70106))))) (q (q (q (q (w 0xce2088a3e805b 0x12aa016c02d0dcd 0x235204ac005010e 0x115c35b84bd0e16) (w 0x38c075c7070daa 0x16c4383417f8daa 0xb0a0e3c6b70daa 0x8b4124888b13c2)) (q (w 0x92625e8706844f 0xe1c05080fb0511 0xefc12682490c4e 0x1c1c35b801901b6) (w 0x48a142c70b0daa 0x3ec11380bb10da 0x1c1405083db01f2 0x23341c383f70e2a))) (q (q (w 0x71c313846108d2 0xefc0bf8b310492 0x1c2c383801901b6 0x1bc424686b70daa) (w 0x1c2c36a8b3f050a 0x17a091c6b70e0e 0x22d41b080631356 0x6404f406380fe)) (q (w 0x71e1df8083005e 0x6404e80510741 0x48c0e3865b00fe 0x1adc36a8707077e) (w 0xe1c31341238e16 0x25ba113c4bd167e 0xd4c08886d10bf2 0x194c38786190952)))) (q (q (q (w 0x1c243aa863b0c92 0x12f422287010dea 0x16c432a42498e0e 0x1824473842a850b) (w 0x1cec3578635106e 0x1c041d3848d054b 0x1c2c5948b3f097a 0x1c1c38286b70daa)) (q (w 0x11144a087048587 0xefc3858b291372 0x193218ec6f10e02 0xdac10780fb00de) (w 0x189c15d80a1013a 0xb14113844508d2 0xefc2108b291372 0x1b5438586b70032))) (q (q (w 0x35c18e87010e0e 0x1b5438381230df6 0x2c5207dc7010d6e 0xa32113ca21030e) (w 0x268a18ec1891256 0x17220d5c4f50356 0x18ac2c78703080e 0x1a7c30f82ef05ba)) (q (w 0x19e42aa85070a6a 0x153c2e542dd8a6a 0x16a40cb432585de 0x1c3a1b9c29d053e) (w 0xe1e38a85871092 0x12343858b3f0d6d 0xe1e36a8707070e 0x12940b6827d0fe5)))))))))) (q (q (q (q (q (q (w 0x174430884ff0536 0x12ec59b84b882db 0xa6e4b9885a84fb 0xf3655e868f144d) (w 0x91a1fbc3770611 0x286c1fb424787e6 0x162c4ff43238646 0xd4c2ee88ef0cbe)) (q (w 0x2acc39943f786aa 0x1e1220bc1450292 0x100a22ac7b30a96 0x257c2b584038d1a) (w 0x14ec16c85330fbe 0x17442f486af0ce6 0x100a231c2d712aa 0x4e413b440392be))) (q (q (w 0x1844149822f0c26 0x124a236c2d70ba2 0x100c32c889b0226 0xb5c2e885e912be) (w 0x124e236865106e2 0x118c2b582fb0aa9 0x179416c85330fbe 0x17442f486af0ce6)) (q (w 0xdc416b89550812 0x25c216cc53b0ca2 0xa5c1b882d90672 0x179441488190aaa) (w 0x10242e886210d5e 0x14ec32882d712aa 0x1e440d08b3085b3 0x14bc2b48391029a)))) (q (q (q (w 0xbee2b386490c76 0x17741ca8013085d 0x11d4052835907c2 0x1f3417d857711ea) (w 0x18ac19a833b0a02 0x18ec3e2877f0e7a 0x1abc33987550c92 0x10242a6873b0d0a)) (q (w 0x14ec32882d712aa 0x190c3198775037a 0x2684261850a8027 0x19cc2a8801305f2) (w 0x100c4af86510d5e 0x8440a987750a76 0x4e3e282130e7a 0x132400984930fdd))) (q (q (w 0x100c2b382371136 0x1dfc39e82d908c6 0x10242e885e90f8a 0x14ec32882d712aa) (w 0x1dd423687750fa2 0x5140a485328027 0x54e0da8164814b 0x59639888cd1359)) (q (w 0x262424b88391199 0x84645284ba837b 0x2cfc59480190f51 0xbe603083668427) (w 0x12f2137c2ab04dd 0x33c1c742fb935e 0x974425433b87ba 0xe9402e887484bb))))) (q (q (q (q (w 0x175402e8a3086b3 0x143c0ea405d865e 0x80c0c783a283ab 0xe64279432f8ac6) (w 0x17821c7c8f90a1e 0x190c1f243918a6e 0xf8608981408733 0x1bc20c8c4c10321)) (q (w 0x25b435a43e58b7e 0x2552217c6e90daa 0x170437844638b0e 0x16b4176855888db) (w 0x1ad4374896c8927 0x129626185a0892f 0x209a255c21d15ed 0x23da285c83f05d6))) (q (q (w 0xdde1da837700d2 0x8dc50b81e5057d 0x14861de83a083cb 0x17421f0c07907c1) (w 0x2cbc369454b8c22 0x1f1c38a87b90de6 0xace07182b28aa3 0x1bca1cbc353072d)) (q (w 0x15a63e38715165e 0x28122b5ca1d0de1 0xb84060812f14c6 0x15ee35b815f022a) (w 0x2ca41428453167d 0x11a4142458988ae 0x1b54234870b0586 0xb0a2c5c7070d6e)))) (q (q (q (w 0x1adc36a8707050a 0xbb43f942858e16 0x19e428383ab0ab2 0x171c16e42c38a6a) (w 0xba458b87030a12 0x19e434c87e505d6 0x1fe42d245078a6a 0xa7e177829d053e)) (q (w 0xbb44af85910e05 0x25e4247862b053e 0x19e434f82c30a0e 0x1c2407d85350c3e) (w 0x1c1438886f50dfe 0x189c535836b1372 0x118422b8b310e2a 0x1adc3858285088a))) (q (q (w 0x162c142c7070daa 0x18ac4af829e88c3 0x87412482ba853f 0xdac1c285610032) (w 0x2cfc2c0848d0c4e 0x5942c487051662 0x11841e786d50e16 0x1f3a0b2c6b70e0e)) (q (w 0x161c3fb4249955e 0xb5c160446187b6 0x15043fe45078226 0xd5423e45818922) (w 0x43419d45898222 0xe4e4c183928677 0x2ec22c5c07d1201 0x6ea2c9c3650d4e)))))) (q (q (q (q (w 0x6ee20a823703d2 0x9420f4c3ef0de1 0x90c37842518ace 0xfbe2c186f08487) (w 0x167a20ac5670b35 0x159c26445838ace 0x15fe2bf86f08993 0xff2127c567049d)) (q (w 0xfa437843fd8ace 0xfee2b383fa87d3 0x1bc21ffc56707fd 0xfcc37843f587ea) (w 0x166e2b3859c87e7 0x1bc22cac5950de1 0x159c46c424d849a 0x167e2b3898a8b3b))) (q (q (w 0x26f22d2c9630de1 0x159c4e345a98ace 0x16ce2b389ba8b63 0x1f5a22cc56708b1) (w 0x159c4e545bf8ace 0x171e2b38a1e8b83 0x2aea2e4c5671541 0x159c31645f98ace)) (q (w 0x18ae40a86f08c33 0x24920d0c5670341 0x159c5d4462d8ace 0x18f62b388968c63) (w 0x2aa22fec5670bf9 0x159c1af46438ace 0x114e22986f086bf 0x1aea1c6c5670719)))) (q (q (q (w 0x159c0e7464d8ace 0x18e62b38638839f 0x1bc2328c567157d 0xa0c37842af855e) (w 0xb2e2b382ca8507 0x275232ac5670f01 0x159c11f46598ace 0xa8e15186f0847f)) (q (w 0x270a346ca130de1 0x91c37846938ace 0x15c62b38570848f 0x98214dc29b0de1) (w 0x2e3c37842618ace 0x5960b286f08acf 0x16ea354ca2f167d 0x85400646bb888a))) (q (q (w 0x130c58d46d18432 0x1e243c586e38d5e 0x1bd62c3899c8de3 0x1c2629a869f0a72) (w 0x75651381f303a9 0xa8a25ac4570969 0x1d1615787318996 0x2a605481270269)) (q (w 0x1d2e11b82990df1 0x1d5a344c4ff0d11 0x1d363b8876f173a 0x5023abc2371219) (w 0x77f80ee 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2312447264809442618846977190068263),(1,193138595101796551330866741254),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,80274013634694),(9,1116994970223255607),(12,8412728721339046895761),(14,136903090692231),(19,1040432681274704047),(22,123159195345031),(25,959382729375531144),(26,7969898747490334834823),(29,72845750544066088493457553),(38,66498963705999737037684882),(46,569518312424582741827056156806),(49,936862535705043083),(53,1121499123901980838),(54,963884132261617799),(61,118211594018951),(72,71334740848004539675189385),(74,8486434621845811880075),(82,199018853261347),(84,66498963705999737037619338),(92,118761685672083),(95,64383048328715367900954771),(99,6937153602761000305435512970862614),(100,65289816381322892860866696),(104,11437373171306787553299),(114,64986515114354248252702858),(117,14429683862),(125,85769490980942),(129,136904298930380),(144,1080966727188471920),(145,13893034140),(146,1026944424327389391),(150,121508719665298),(160,157231907782670),(165,91819019944070),(166,1540279456911474758),(167,842273747645841542),(168,124804368777350),(169,299616854535348407794569404456),(170,74962256293718157952106630),(171,99515601338502),(178,1278066),(181,2089335797133173826439968242941962),(182,108203325476538537428312105),(185,544997684231667760),(187,14462706747891402465286),(188,11585361481452877209647),(191,14429905052),(197,8523413684433464967302),(198,8486439136440018600103),(199,128106460790951),(200,9150666051478663774307),(201,1612345298024603689),(203,284383374390356128959444418741978210379772631227629602),(205,6752323568832181616776),(206,101716571013289),(208,74962256293718162583183475),(211,1859771),(213,9150666051479267647654),(214,8892371075658583056529),(217,2170465435547780508135207559380998),(221,34758794277445106273533967),(222,1121528813669064923),(227,8412728721337436217479),(228,7969961829224621981831),(229,1414190210337841178),(230,13577348635934797389872),(231,569518312498392242719450267763),(232,1121530462130905259),(233,96768433111086),(234,9187564043226314039467),(240,1067467472507117710),(242,6369444173129812637842476311650351),(243,3288653839),(244,120410953375858),(245,1360149213027319846),(251,136904567079064),(255,792729752825872427),(260,7870322672225898957079418149060642),(261,1026944424931295389),(262,13577348635934796931113),(264,132506252345520),(265,8892357587951995265169),(269,1121528812326477993),(274,9150666050929376755759),(275,9150666051479267565703),(276,9187577558973267247304),(285,282280554095039643588122443794),(286,2312442300355490579888528234397714),(287,1103501769634365555),(288,828762948898177171),(289,100617462112370),(291,9003029039695694815346),(292,1117024664419123305),(293,1013426478417846350),(294,100617327632498),(295,819754100241612915),(296,837768498751094899),(300,13577348635934797389871),(302,8523229028602338467990),(304,1103484175300837491),(307,16175112400),(308,936862535235518603),(311,75264635128894884081246356),(313,481917599413043247),(318,1026944424864243865),(319,1121520016770629777),(320,1116994974383554617),(321,75264524642085775422398578),(322,16644964508),(325,828762948696719399),(333,75264524642110517722882162),(335,34714767659307010466392936045613331872692371357730),(337,9187496482082192269426),(338,702612125512237135),(343,9187564043223428407410),(345,74961333749325252397432983),(349,1425454),(353,544997683225026633),(354,8412728721338912678033),(355,1121523865665069209),(356,851283146326794409),(357,9187460449436949430387),(364,19940712114008344720112716849116217378),(366,20106865615957339651762860502519447586),(371,931042135182645058132356423741),(376,517972787127312463),(378,2332724718724998253256490438705158),(380,8043699262072315584653),(381,8412728729037709107342),(390,1288072927291588630),(394,12027664488512367419398),(395,12027736546106405347334),(398,74962256293718160435232903),(401,69823399137573463825432678),(402,114859759302076631938990136),(405,8523413693231168536710),(407,72845455409661261185933454),(413,104584702257691367991533587),(416,131957033328807),(419,111834788881277649920122930),(421,8597025012095827361942),(422,8892357580805170086086),(427,1558304301049856011),(428,981898531509198990),(429,262473514573395310948597170186),(430,12175328519691929477130),(431,8523413677836462268531),(441,4237642503471852493875556038549682849250222114),(443,7637875370761229836430),(446,111611974123661),(448,1121528813870227632),(451,136349911769201),(454,75264487744115471537471603),(455,75264524642109966758838415),(456,481935193277063238),(457,454633859402235799525011484646539853447182),(458,1504246261309030414),(459,12322906976431190360078),(460,1010262439420710375717817466898),(461,75264524642109967430238414),(470,30226244908204568443682882),(472,1360149213027287054),(473,1085492868750647503),(476,1121528814205788361),(477,1630365194696343594),(481,1008927275360616587),(482,100617461899411),(484,136904298914000),(485,1121521666641600657),(486,75264524642111064458494120),(489,8855446081008154804368),(491,2028466291749516060052333485178886),(496,10551947481162623344662),(497,34458149440711615975153682),(498,1794162),(500,118211795902578),(503,1099002567986659442),(505,118211661160562),(506,120410684416114),(507,1282431700738410423162823065898940926821285894),(509,963886882650996851),(510,981901281160478835),(511,981902380672106611),(513,2434171436923296868801944423374882),(519,1008903083084841096),(522,136355885252723),(523,199017712181283),(525,66800715464475091397607563),(527,73752592536779443454320793),(531,1630414673122517034),(532,129660504260980009196535822),(533,1558296054712582170),(534,1540279456911474710),(535,15101255832),(536,1540278906820018198),(539,68917073739273562312286415),(542,1121528813870080169),(550,9187564043226314096814),(551,1121521666105204940),(553,995415378846400626),(554,1008919572403413018),(556,9187460451637516640371),(560,544998783407841367),(561,544998784414605372),(565,1121523314298642585),(566,1532018),(567,1035945575932190859),(568,9150598488137800417432),(572,1558296054712647754),(573,103367400792108542871592982),(574,1558295504352788506),(575,66528171720760),(576,123709823836313),(578,1049465170840576134),(585,113652604392412726822764624),(587,123709487816856),(589,8080633257327412322444),(591,463901001343385614),(592,1121521666642018461),(594,109412029935226482185691215),(595,104584701487576381735501911),(596,12765628834750780792858),(597,1085495067438080145),(598,34760565381070958293868591),(599,8043712773423704948871),(600,15369723962),(602,1013430876867526809),(607,8412728728487953268889),(610,194620672491619),(611,194621209395299),(612,1859699),(613,1884387),(614,111834013960417611940257874),(615,65289927295974515405848711),(631,13208332681419566997542),(632,8117405160929477476500),(642,2454431560583041301546289728946210),(643,172629432950834),(645,265738219356995610),(646,891425031574052344718489354278),(648,132506655137993),(649,1121528813870252205),(650,517972787932512298),(653,123157182013613),(654,7896138809287613046923),(656,1085491219147604110),(657,114912857882769),(658,62129588371516),(659,1117020816129196200),(660,1117024664621220008),(661,126034796857422979273547858),(666,413),(667,335),(674,50583642456138),(675,131957301321870),(676,16108069036),(677,311),(680,2031736),(683,1657386792527724591),(685,576949579437753854169768378502),(687,16175112368),(691,1121515066619011186),(692,136354542526584),(693,8486470661086043594866),(696,1666451723256750181),(698,63779392602162),(700,16107962477),(701,842272645986779274),(702,109411956121219791879364655),(703,15235178610),(704,63779258458189),(705,134704402956403),(708,1558295504352829451),(709,61057211016662830317445259),(713,68916852337807882366197899),(714,136905641074802),(715,990878239617548315),(717,136355884990579),(718,1121523865061326963),(719,8043753311868605218931),(720,13355951674954057736271),(722,9187564043225643262066),(723,104878779481598909382877239),(724,8523377665534265466995),(728,136903225057395),(729,981902930294153331),(730,118761685377159),(731,1121530463808970936),(735,6863013045421294633075),(736,134704403030131),(739,569508639874179046496250486899),(740,134705007009907),(744,432),(745,14351864145614343323654),(746,8486466158039661658246),(747,14499438098204019736582),(748,14315123789751604543522),(749,963869287847886934),(750,14942159955973048975366),(751,15089733908562725388294),(752,12322906976431257542726),(753,3449143),(754,3481969),(755,3514655),(756,3547451),(757,118210990121095),(758,36574249208860685067837495),(759,1121530462063755417),(760,3547423),(761,1085463728604979342),(762,3187015),(763,14315123807345938333762),(764,136354810732659),(765,7969961800084342595720),(766,7785363769252576936051),(767,1441214007192518703),(769,303),(770,3547439),(771,48384350666807),(772,85768014520395),(773,3039543),(774,707150362641645626),(776,3547447),(777,32989308665882),(778,287236849089221411937397956634),(779,32644945066126123295170586),(780,9150395803062139527283),(781,1711434386572542012),(782,1035908187906162790),(784,3547457),(785,118761685926023),(786,2028448957264014187361744988487686),(787,1026944424662892697),(788,1121530461929537689),(789,828762947018973298),(790,569508639911113083534869594227),(792,6973707030560253460595),(794,3416411),(795,1035927979517403175),(796,571992983282041853086264336499),(797,3514703),(798,569516195771272647961903939699),(800,1080944184179867760),(801,569518312461471699435135221875),(802,4219253764885110406635521900691482),(803,3449175),(804,3514711),(806,1117005965138223182),(807,123709488234649),(808,134704335847539),(809,3514715),(810,916145150349553544317935140914),(811,30226576990133590396829762),(812,981904029939548275),(813,85771705991302),(814,1396163716999209010),(817,1040455773166362759),(818,3449191),(819,3481959),(821,136904768463029),(822,127558852821031),(823,267427390608980068933149515790),(824,968382784086392978),(825,3481963),(826,32644945174223510810738702),(827,6936818031167041331340),(829,7600900817820719300686),(830,1080987070167130256),(831,409871001766641678),(832,842269349062525062),(833,1035949424760234190),(834,3416435),(835,3449203),(836,108203325485551235583762470),(837,1026942225639629000),(838,121510464962674),(839,124806650757288),(841,75264524642111067210186867),(842,8855473083357954695207),(843,8486326530506415587462),(844,420),(845,80273610948714),(846,123708951339206),(848,1657386792259280973),(849,6789090952341408063623),(850,50583642456090),(851,1026942225773822109),(852,1026944424796692625),(853,122408203798455938494070850),(854,69521389070625237620080840),(855,424),(856,4243215057748501389391),(857,114363102478407),(860,3357699279667998572614),(861,1121530463204606041),(872,8412526042863006523531),(875,83572682735750),(876,544997684231733304),(881,517973337956999210),(888,8486430078658799058986),(890,1711434386572673083),(891,3948067152569081397327),(892,30790016974870),(897,66528238829624),(900,130300249006139),(905,4026990640),(907,819735405792378934),(909,837749804301860922),(911,544999334170427496),(912,9187564043226448634064),(914,981864992377716826),(916,123155101335686),(918,125903880405126),(920,9187514496480701751410),(922,74961702832842558601289880),(924,7969898747490334834833),(925,416),(927,132506722107595),(928,16617195862012337906097615701350211602),(929,8892375604000712237256),(930,9187564036076602826866),(931,132506655072457),(932,1711431637256331309),(933,544998780790300694),(934,886434588225968631786351575087),(935,1044962122311327951),(936,8486479672687237652682),(937,9187564041576107335884),(938,428),(939,4243233054552609906714),(945,1117024661197946937),(959,1288072925882269703),(967,126458870521955),(969,7261716725888061932480330596040783),(973,8486484176278274039822),(993,1080966168439021611),(1001,1504253408134668358),(1002,7932928700348475007112),(1004,196819561537571),(1005,125359158403281),(1006,113813011112078),(1007,3959832618),(1008,1117019166458388585),(1009,932357836364963985),(1010,3449209),(1011,123157785305115),(1012,1026940026482163865),(1013,13872496542763753201752),(1014,1035947773545725979),(1015,62129588469840),(1016,517972787932479526),(1017,66527433523256),(1018,1040428282691272873),(1019,63779392733266),(1020,279807395206457740615961870370),(1021,544999334170386520),(1023,66528171753532),(1024,1040449725315760270),(1025,62129588420650),(1026,74962256293719262832951494),(1027,1040432681274695830),(1028,481918149437308975),(1030,1044962122311065775),(1031,1657386792460615727),(1032,1504317179809021966),(1033,1026937277300465809),(1035,91277847448039477437923375),(1036,62129588273200),(1037,1085481319381712967),(1038,100617260548135),(1040,8412526041763293757582),(1041,11142315338119512449038),(1042,1013423728900579470),(1043,26391433527334),(1044,175925820325936),(1045,1711434386102509621),(1046,118211527385238),(1047,1121523864993988761),(1048,9150670557827942711496),(1049,132506252411087),(1050,8892253978219175354504),(1051,3481935),(1053,3416379),(1054,463901001410535438),(1055,32989308600346),(1056,1040449725382910154),(1057,3481903),(1058,1396217593001721878),(1059,517946946456313882),(1061,1040432131183337622),(1062,3416445),(1063,136354475720761),(1064,846820508149126327687409426454),(1065,96768432914478),(1066,1040432130981970062),(1067,48384350666774),(1068,13208413754460270542886),(1072,1040455773166624934),(1073,8080597228530393317516),(1074,842269899086766219),(1075,118211795427475),(1076,15052930516600733884422),(1077,16711983288),(1078,842274297670213779),(1079,9187505493130878361745),(1080,36574249303445074409619530),(1082,981898531508961418),(1083,792727552393306248),(1084,65289669010057027776749704),(1085,104579020079579251822182474),(1086,15906472108),(1087,2028404386284037923462673126735878),(1088,11142671169219251716110),(1090,11142315338119445266446),(1091,136346555850807),(1093,1666398390298755122),(1094,102266461053066),(1095,108208048433055081740124230),(1096,8117274542246028517515),(1097,69823804979453883109982342),(1098,13208332681418425950255),(1100,96218677321870),(1102,1040432681274703918),(1103,3416427),(1105,1040455770481967273),(1108,1711429987989159996),(1109,972895730905047175),(1110,8486470663288824971398),(1111,1013428127551529110),(1112,981897980947316763),(1113,12765628834200420999227),(1115,100617193595030),(1116,8412710711340798935190),(1117,8412710711340798976150),(1118,1504246261309030447),(1119,1013428127954157718),(1120,981886983751221391),(1121,1026944424662982860),(1122,8855378505021028368525),(1123,117657945956491),(1124,72543814313632103021019278),(1125,1026942225236975816),(1126,1026944424931451080),(1127,1080987070502649898),(1128,1085491219147604166),(1129,123709555384531),(1131,1040449725315375251),(1133,15101264077),(1134,74962256293718160435437736),(1135,4624936612328326437093035213947016),(1136,481935743771099215),(1137,932353984919879819),(1138,136905573990569),(1140,157240564826126),(1141,1745010702),(1142,14020070494803673833564),(1143,2028466290842674116885172300431366),(1144,7505387856700126030729720984199195),(1145,73752592532275843088703636),(1146,1630365194696540234),(1149,299615645351229325294250188834),(1150,900821639964467334),(1151,262466865186225991416331452422),(1153,1085494518957400233),(1154,1035925232752582790),(1155,7674777866107433869448),(1156,4462667441652123926058495919726737),(1157,94012271190042),(1158,481917599077490714),(1160,3948013107173992554522),(1162,932356186828890247),(1163,1040455772025577647),(1165,1008927275427774604),(1166,8486475169637500305608),(1167,517964540790104090),(1168,8486466158589753508040),(1169,12765664862997775466522),(1171,13208413754460270772294),(1172,113648177709826071799971956),(1174,8560329705974331482318),(1175,68916704736806203980669064),(1176,1040455772629491847),(1177,1121530463808970968),(1178,62129386946608),(1179,13208332681418425622535),(1180,64987511238522682488291475),(1181,1396182410777255974),(1182,13208337187768711700553),(1183,123709823844433),(1184,517963990832963606),(1185,8117553800061904306330),(1186,126455515504777),(1187,1040450275608510671),(1188,1121528814205984976),(1190,8412557571359201657000),(1191,1540294300318351379),(1192,517946396499173398),(1193,1932092074401251350),(1194,63779258589244),(1195,1085497266461343889),(1197,981899081869263046),(1198,1085492869622636697),(1199,15089945614031377539106),(1202,16617114724944771795730637837180223498),(1203,707149813825380413),(1204,8117274542246364078220),(1205,363),(1206,1026944424528289937),(1210,1040449725516660871),(1211,1040445325121503367),(1213,1711434386572542011),(1214,1121528812594897041),(1215,12483526717),(1216,792729753094414482),(1218,86446239846732505211420686),(1219,75264524642109967228846280),(1220,1121528813669064924),(1222,12618036865563303231567),(1223,132506990485703),(1224,972895730301067417),(1225,104576326629737570555781146),(1226,127558852821063),(1227,968389381894381703),(1229,463919145969901590),(1231,118207567044679),(1232,1630361895557636173),(1233,9150666051479267508390),(1234,66528171884636),(1235,32946918352197635927507010),(1236,63475173277808086433841299),(1237,114363102224523),(1239,8412710712440176369806),(1240,1612416766616059942),(1241,1441218408795824169),(1242,1121523315976560841),(1243,108208048433055081739894822),(1247,134697758580828),(1248,1121521666105114777),(1250,1121528812863561843),(1252,136904298848412),(1254,7969817691493336531089),(1255,1121530462734835865),(1256,12322906976431257542670),(1257,1040455772629557383),(1259,886401642377635721902182555727),(1260,972877035583225992),(1261,1121523315305160857),(1262,12618090910408166268950),(1263,12618090910408166268998),(1264,119859250954267),(1265,136904567431383),(1266,927784408151613483),(1267,1013428126947156118),(1268,65894168840374084862853258),(1269,8412683685340961161351),(1270,299615645683329272013247643682),(1271,481918149437284378),(1272,9150404814659709632569),(1273,2028466291749516073565333940879375),(1274,1085463729074946190),(1275,932356186829086859),(1276,981904030141407378),(1277,8486322025257252274310),(1278,837765749099577482),(1280,123709823770769),(1281,8412728721337704718481),(1282,990894734506696851),(1283,66498447057536491931697290),(1284,71334740861516985543000203),(1286,1121523313090437255),(1287,1121523865061097589),(1288,972895730300936330),(1290,1008926723591594118),(1291,11437499272096421175334),(1292,123159195017355),(1293,125908511481958),(1296,127008760782983),(1297,1693419988063158328),(1298,1035951071811723303),(1300,1026944424595808413),(1301,1026944424595849423),(1302,1932087675817869326),(1305,1035947225669755014),(1307,1540279456911474743),(1308,132506251927696),(1309,103370795438902506085302294),(1310,12322888959833724805134),(1312,968374537145409671),(1313,1657386792527921199),(1315,8412526042313250930856),(1316,56826413423925238221193362),(1318,132506721845420),(1319,842269348727054478),(1320,8523328107792261324935),(1321,995415378779332754),(1323,123709555343453),(1325,9187577558973266985127),(1327,56826413423925238221193367),(1328,2028466291749516073564784185065478),(1330,1040457423172321486),(1331,1040455770549117063),(1333,1026944424327389329),(1335,1121528814205984944),(1336,1896078671618916402),(1339,9664602221),(1340,1085492868750647441),(1341,1103505618395398300),(1344,131957033476281),(1345,13355929156955920621615),(1346,1121523315976298665),(1347,981896331680506002),(1348,1013423729169260689),(1349,1117024664621293736),(1350,8597218685024632193230),(1351,96768768655499),(1355,128104850071694),(1356,130305752514731),(1357,1026944424528707788),(1358,7969822201690302128264),(1359,8412728729038447386839),(1362,224308023345251),(1365,569518312424582741825109966982),(1366,124806852157619),(1368,9187437916593593720982),(1371,968375087236792473),(1372,8154447287659701821638),(1374,1026919682631073959),(1378,13872496542763753201720),(1380,1085463728873414798),(1383,136903225057464),(1387,6789108968389319221384),(1388,1040432681274720431),(1389,511804786775567017320404041085301027045410),(1390,11437499272096421175318),(1391,7969952822571901829256),(1393,98967590600810),(1394,1026919682631098536),(1395,927840490828922958),(1396,1008926177123721291),(1397,119857236893723),(1398,117659959230487),(1400,98967590600848),(1401,1035926881885814886),(1403,1085495067438088337),(1404,12322888959833657655343),(1405,1396163716999208998),(1407,1819518574713471015),(1408,1121498024188764299),(1409,123159127121935),(1410,554663031879285610749623435409),(1411,16711983320),(1414,72543223806133316550246540),(1417,6863017558368784269427),(1418,74962256293718159898493070),(1419,931042135182631542382517485616),(1420,1040445877024596103),(1422,932341891634380939),(1423,8523413693231168536719),(1424,1085487920612253835),(1425,14351864159359312551942),(1426,1121530462734844057),(1427,127008760971369),(1428,123709555335313),(1430,1026944424595398801),(1431,1026944420635943057),(1432,1753174),(1434,14351864157160289263626),(1436,8412728728488490205391),(1437,224307486441571),(1438,8117544790661948219532),(1439,1026944424863801489),(1442,9187505493132288057501),(1443,14942159963120948363279),(1445,132506252443793),(1446,11585037196439035723823),(1447,8892267487368790024334),(1449,103916131229862),(1450,931039112868096016611281748041),(1451,123709756670109),(1453,9187564041576979865757),(1456,127558851551271),(1457,1121528813870096557),(1460,1121528812259319953),(1461,842269349196734606),(1462,824254950418817166),(1464,136351656837177),(1465,828762946549137542),(1467,206716307021912),(1468,100615380738087),(1469,1121528813870317752),(1472,792713258406576209),(1473,8892262983769162653838),(1474,8117490716677812420753),(1475,4787193425973211725245750300614796),(1480,131955220652110),(1481,1080962878159519856),(1482,936828446481719311),(1485,1026919682966642856),(1486,108203104088588605979025455),(1487,931005871798895159290219675704),(1489,927843781712404495),(1490,981883686357368922),(1491,1117012566838542363),(1494,7674750842310646415500),(1499,1040450275608486038),(1502,1040455771018895529),(1503,66196326490279354777616518),(1504,53198934853679317580349574),(1505,8302025745498138820762),(1508,203417369329699),(1510,1085481321395208337),(1512,8302016731700807188618)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2523580,get4 s2523580 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2523580 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x172a3c0c46915d9 0x1e562c3861b134e 0x1d723cbc0f90135 0x1bee37d875f165e) (w 0x3140958a6b096d 0x1ede0eb82e48f53 0x12fa3e0c2630561 0xe410580690126)) (q (w 0x12fe37d86bc8127 0x1a431387a901fd 0x1b6e25f86da8c4f 0x63c43e837b073d) (w 0x80c1e08af712ae 0x8dc2ba418f810a 0x1bee4c7859e86f7 0x209a3d4c1c11639))) (q (q (w 0x19c05047cf82e2 0x6ec475421f843e 0xf6420487f68faf 0xce619c893c87b3) (w 0x2992204ca971041 0x254c3aa47fd89b6 0x20561a987aa9017 0xe6e4c3839b1389)) (q (w 0x207e1e78a390e15 0x111c2248295032d 0x1cac26887fb158a 0x21343f284ff0ef2) (w 0x5b435785e50e76 0x1b8a0b6c6990cca 0xa4438941978a76 0x13461e78af0852b)))) (q (q (q (w 0x5740b182070aca 0x1efc26f84dd02c2 0x273c3744565841e 0x130c230482789c2) (w 0x1e8423688398f7a 0x176c57988270f8e 0x21260ae816302c2 0x5842ed883915e5)) (q (w 0x13c241cc15d02c6 0x1a9405b870b091a 0xfbc1ea83f9015a 0x44c3098839045a) (w 0x136c424876d05ae 0x1f1c3d0830709c2 0x27da41cc163104e 0x2904274872d0616))) (q (q (w 0xaec3c3882b0a0a 0x14b4248848f069e 0x6e445981b50a5e 0xfcc3de86a508fa) (w 0x213411683ef07aa 0x184c41f86650c6a 0x138426d86990e76 0x20ae08987790e56)) (q (w 0x57457883cf04cd 0xa3a133c16102c6 0x1a240b38b130566 0x199413387bf0f7a) (w 0x20ac309822d0d32 0x57416b8af30f8e 0x1db4089816102c6 0x99e41c88270f42))))) (q (q (q (q (w 0xc2c2cf84570dd1 0xc1c3de84c3124e 0x199441c88270f8e 0x2bcc133846d0d32) (w 0x99e0b1815d02c2 0x28e437483cf0c9d 0x99c3df82b38e16 0xf3c11142679072)) (q (w 0x5840ae855d0abe 0x22f2111c4df09ba 0x92c03c81ef16c2 0x159418383a70d92) (w 0x136c26e880d0576 0x1e433681ee8497 0x2c322afc4dd09b6 0x1441b3466d82c2))) (q (q (w 0xe84578866d0d93 0x13d40b381ef00de 0x20dc125855f0f0e 0x159411186af1086) (w 0x136c133880d0576 0x58c0ae84dd060a 0x16ec4f8424b82c2 0x178c2228afb0522)) (q (w 0x137427086990c0e 0x1d7c0b0816302ba 0x58c0ae874f0bb6 0x13d40b3824b02c2) (w 0x12a2133c4db09ba 0x1ba409f845714ae 0xe9c2f1863504f2 0x1ef42f086990e76)))) (q (q (q (w 0x27c429b875f0f42 0x99c3c387fd13c6 0x59c0b0816302ba 0x136c26e824b09ea) (w 0x4fe26e84db132a 0x9e406589e70dd1 0x58c0ae89e313e2 0x27c2133c75f02c2)) (q (w 0x5740b1829110d6 0x11a4583430582c2 0xe5c3c341f783ee 0x1e843dd8a1b027e) (w 0xacc3df88590f7a 0x1a643578665106e 0x2bec3cc82670616 0x7dc3e383050a96))) (q (q (w 0x16b209fc24b0ebe 0x13dc57984e50bf2 0x58c1ed84310616 0x13740b0815d09b6) (w 0x191c3f281670f8e 0x1ba4222810084cf 0xfe40598a37015a 0x191c13383ef07aa)) (q (w 0x1e8418384e109b6 0x58c0b085db01ae 0x9dc34c822d02ba 0x176c2e880d70c22) (w 0x5741588161060a 0x92c3af81f702c6 0xefc22940ad827e 0x12f425c801f007a)))))) (q (q (q (q (q (w 0x1ba44f38457020a 0x2b415883010196 0x92c0b1815d03ee 0x20a40f388ea84cf) (w 0x11b43b6811303cf 0x4fc18287a104ce 0x99e12585350c3e 0x186456284f50f75)) (q (w 0xc1426e84db04ce 0x59c0b0816302ba 0x1f1c34c87e5027e 0x2b415987bf03ee) (w 0x11142d540ad8496 0xf6411984b90a0a 0x1d242b9848d1342 0xb1c3e386190c36))) (q (q (w 0x1db426182d70dd2 0x13742e183e50f7a 0x1f9405687790e56 0x213444f86990d0e) (w 0x58c0b085db0e76 0x134425e413f82ba 0x11fc0b684450f7e 0x5840ae81630b0e)) (q (w 0xc140fb87c707ca 0x176c056813f0ebe 0x4fe0ae816302c2 0xc1427a816715f5) (w 0x4fc3dd880d0ebe 0x57426e84db0bb6 0x1a642f1816102c6 0x12dc09e8810827f)))) (q (q (q (w 0x59c185849904f2 0x1e1c27a84f30e16 0x1d7c26e87bb1436 0xf94182847f088a) (w 0x2b44f187c709b6 0x1efc40f855c82db 0x1374182816d158a 0x1a642f187e509be)) (q (w 0xf9430c86af106e 0x574056816102c6 0x5b609f89e30f8e 0x13fc22b893f0925) (w 0xacc24c87bf0dd2 0x5b44068af30e16 0xf944f186190f8e 0x1abc3f285e5027e))) (q (q (w 0x57426e84db0d32 0x4fe056816102c6 0xc1438982d70961 0x4fc15d8565015a) (w 0x18b4148882882db 0x58c2e183e50eda 0x159429a861f02ba 0x2b40b6813f0576)) (q (w 0x136c06f831c83ef 0x21b2125c4dd058e 0x4cc27882d1052a 0x92c3968117017a) (w 0x58c15d85650dd2 0x2b40b6870b0932 0x7de09f81f70446 0xb44172846308d9))))) (q (q (q (q (w 0x1f1c5788061026a 0x46c37487bd058e 0x58c0b0815d09ba 0x7dc056870b0932) (w 0x4fc0b682230f7e 0x32c47440ad8f5e 0x1fc394413f80de 0x204c1cf415d8d8e)) (q (w 0x28ac363416180fe 0x4c435b4163815a 0x1ad20b6c0530096 0x2cc36b41f781c6) (w 0x88e07184351156 0x1fc07185230745 0x27e20fbc22303ee 0x1ad459683bf16ae))) (q (q (w 0x2b405986e70daa 0x1ca459780108447 0x2cc11180df0cb6 0x9f2111c0ad03ee) (w 0xe92125c0ad0932 0xd94091824b02ba 0x238c0984267800a 0x140ae86c700c2)) (q (w 0x16c098429582ca 0x12e414a42b180a2 0x294c1fc83ff0822 0x88c463826713f2) (w 0x5820fbc0b303ee 0xf544054161815a 0x10e40658b310616 0x121c1d241f783ee)))) (q (q (q (w 0x2cc07680210052 0x2e74366422383ee 0x12ba133c6bd0d96 0x7dc07680210052) (w 0x2cc11183f90606 0x1b9c07087288447 0x2cc0108728852b 0xace1118439074a)) (q (w 0x13f43fb8a0f0da5 0x1b3413384c30d12 0x21140b886990cca 0x1b6c2e8861102e2) (w 0xaec44986cf0d96 0xacc002816113ee 0x7dc1ea80cb069a 0x13241f38439086a))) (q (q (w 0x121c056822303d2 0x256c1e086c683d3 0x1c1a133c59f0606 0xe9402d82b39122) (w 0x256c133867d00fe 0x103420883031422 0x88c21a84390b3e 0xac4383405b83d2)) (q (w 0x21c1ac820484cf 0xac402583a4858f 0x6ec3b443018262 0x1b6c18089e10282) (w 0xc0402988e28603 0xb1c15d87550bce 0x167c20684110196 0x16c0f484350872))))))) (q (q (q (q (q (q (w 0x29c2163c1f70446 0x1c6c2618699046e 0x245438b869b0c3a 0x2cc1ea82c706ce) (w 0x10d421c859f0606 0x88c02d886103d2 0xa5202dc1f70992 0xf0c11182958166)) (q (w 0x167c208840d00b6 0x88c0f48439086a 0x1445d6830880b7 0x204c03f816106c2) (w 0x1407486c7015a 0xfa421c81f70166 0x88c14a822300b6 0x84042801080a3))) (q (q (w 0x10dc1d140118166 0x10e4008887500b7 0x4605680510446 0x16e5e880ad00b5) (w 0x16c0108b290115 0x88c21c84350022 0x234c092401180a2 0x4421c8269015a)) (q (w 0x86111843500a2 0x5b435b82b10749 0xefc09288cb0822 0x21c4fb83a3076e) (w 0x10e402880110042 0xf92008c0ad0446 0x222a010c3f907f6 0x132c1f74051846e)))) (q (q (q (w 0x22e1fe845280b7 0x196032841b0269 0x3a6181849d0115 0x1fa20b0c0ad0611) (w 0x2b445d416d815a 0x496056812483d3 0x20120fbc0ad1185 0x2b43904223815a)) (q (w 0x3e056800e84d3 0x22006c0ad0019 0x2b43a94009815a 0xac6056844e852b) (w 0x1a9a163c0ad0fb5 0x2b44e04301815a 0xc1e05689ea860b 0xeca184c0ad14d5))) (q (q (w 0x2b4345431d815a 0xd860568a46869b 0x22e21b3c0ad1299 0x2b45014397815a) (w 0xece0568b44873f 0x12821f7c0ad167d 0x2b459743f9815a 0x106e0568ae487ff)) (q (w 0x82a21ac0ad1199 0x2b453c420b815a 0x10e605688de886f 0x2572227c0ad1041) (w 0x2b44d74487815a 0x12be0568a9a8943 0x2e6a00cc0ad0031 0x2b440944b1815a))))) (q (q (q (q (w 0x136e056886e89a3 0x1d0a26ec0ad1579 0x2b41e544df815a 0xb1605682c48797) (w 0xbea270c0ad12d9 0x2b434942fb815a 0xf3605683cc89cb 0x84a282c0ad1671)) (q (w 0x2b413e4213815a 0x71e05681c684fb 0x26220dec0ad0379 0x2b43544523815a) (w 0x152e0568b5a8a6f 0x1b422aec0ad0b25 0x2b4049455f815a 0x159605686268127))) (q (q (w 0x24ba2c9c0ad1451 0x2b454f45db815a 0x2b605684088bc3 0xe52204c0c3025d) (w 0x10cc51943938726 0x10ce4b588f4872b 0x17964a38011176d 0x1bfc3bb84870dbd)) (q (w 0xc0408b81328bf3 0xbcc219877a8c33 0xbce2fc877d05ee 0xbde2f282c71081) (w 0x106a219c4370ac1 0xac42de42a18542 0x110c18c856a8bf3 0x10bc373461d87e6)))) (q (q (q (w 0x2fe1f580be8c4f 0x18921f5c50316a9 0x11e423e80430fa6 0x112422388ef0cfe) (w 0x1cba021c2f307b6 0x11e60a1814909de 0x2c4a277c2f312c9 0x7dc1e942418482)) (q (w 0xe941ce843b00fe 0x1b3c1ff87b4874b 0x17ec0d4810087a7 0x1c420d4c0bd08ae) (w 0x5d42ee4503822e 0x35c32e827b15fe 0x180c411417585e6 0x18961e986ee8c07))) (q (q (w 0x24c2b2462d8e22 0x281c1c184ba8acb 0x2f424c81310aca 0xffc1be465b8016) (w 0x4c405981dd0916 0x2f424c865b0266 0x1ed437785030e22 0x776233820a8167)) (q (w 0xdf618584c10315 0xe9c3aa863b0725 0x1bbc1ff86ce8727 0x27c049809c88cf) (w 0x9f2049c3bf0032 0x12ba0eec59303ba 0x6a401e82fd0692 0x119c388403d8bf6)))))) (q (q (q (q (q (w 0x119e185869c8353 0x1aaa0d9c2f30365 0xbcc2ee44af85e6 0x177617985de8a07) (w 0x174a2efc2f30bed 0xbcc2eb45d385e6 0x17de17986568baf 0x27b232bc2f30ff1)) (q (w 0xbcc0b5465b85e6 0x19b61798ada82d7 0x2cd2344c2f3168d 0xbcc43f468b85e6) (w 0x1a761798b228d27 0xeb2353c2f311f5 0xbcc00143ad85e6 0xb6617982d88007))) (q (q (w 0xb721b9c2f306e5 0xbcc1fb42dd85e6 0xa7e179829e87ef 0x294a179c2f30f29) (w 0x152c291408b8116 0x15ee005857a8a97 0x1ada290c5210d8d 0x2c84354c6c71472)) (q (w 0xd9459085208d57 0xd9400285d48a43 0x141426886c68d7b 0x61435e839507ce) (w 0x157418080110bfa 0x21c4fb87dd0742 0x48c1f28365000a 0xbf418c83a48a0b)))) (q (q (q (w 0x18f21d2c3650aba 0xf9400283a50022 0x231c0ee815c8c7b 0x1431e86bd0b8e) (w 0x13ca2e3c3e50016 0xc6c4da839d1516 0x1bc03f8880873b 0x18f60ee86b489e7)) (q (w 0x13cc1d088910cfa 0xfec2fe841102ce 0xe742ae83010022 0x13241af85d10c0a) (w 0x46c1f283650016 0x48c28285c70576 0x97c128439d8d56 0x1d3c5408289026a))) (q (q (w 0xe9402580110992 0xe7440085e505ee 0x48c08d85050b8e 0x1aac1f283650016) (w 0xb1436a404b8b86 0x27ea144c7070d6e 0xd94400800500b2 0xa22162c04b010e)) (q (w 0x21c1b287dd0602 0xe542688162873b 0x141ce848b07ce 0xb1440083a113ee) (w 0x4020b1c08706ca 0x102c208803311fa 0xb1606b880a8067 0x4921cac11b0511))))) (q (q (q (q (w 0xe843ee84351786 0xe760438365072a 0x19f446480210915 0xd9404383a10016) (w 0x1482010c39502c6 0x76402f43a5810e 0x226446241c18382 0x17e04381c100be)) (q (w 0x1b520ecc2c71285 0x16e44ec8265025e 0x166407681d903a2 0x2b411584d1012e) (w 0x7cc27a8b150a2e 0x2c0e0805f009e 0x58c00285d50742 0xd941f284c90096))) (q (q (w 0x17e1d28087072a 0x13445e0849b0e0d 0x2a3c0be83a11512 0x13c00281630baa) (w 0xd941ca805f0402 0xe74010404f810e 0x2f0a010c3a5009e 0xe82027c365092a)) (q (w 0x13e1b2804f024a 0x10d4383405f8d8e 0x21e1b2848b0aba 0x104415940ad8906) (w 0xd9405683a109a2 0x1f74027808700be 0x17e50c804f86ca 0x13c03f824b0d69)))) (q (q (q (w 0x13c03f86b700be 0x140443487f0809f 0x1c643a681710bba 0x17e3ab87730ede) (w 0x21e027811b02c9 0x9ea056c46f009d 0x5c402f80ed8472 0x23ac3b7877100ea)) (q (w 0x19942e886110fae 0x17c38741638d32 0x10840b180cd01a6 0x21c34c8665015a) (w 0x1041c586ab0db6 0x42401082bb0096 0x17e027811f0236 0x42447581bb0df9))) (q (q (w 0x8415d811b023e 0x200459886db01ae 0x13c029836500be 0x177a010c0870096) (w 0x8b405d404b8ba6 0x1b644cf8858809f 0x16bc2b6827680a7 0xbec25d405f8532)) (q (w 0x61404285f2810f 0xb5c58b8774815b 0x14d438986790d22 0x34e11685068177) (w 0xb02073c0e7060d 0x173a023c2bf008e 0x1b6a08fc2db0396 0xc140834163908e)))))))) (q (q (q (q (q (q (q (w 0xaa40804107855a 0x6ee24689a482fb 0x1d520e0c48d123d 0x24ca0e5c311145a) (w 0x201a0e8c3810562 0xbc4ec41d984ba 0x1ffc3dc41f381c2 0x8ae1c387108403)) (q (w 0x1a8a125c68b11d5 0x2b7c21f425d81c2 0x32c13c40c98192 0x92a029c17100a6) (w 0x5a40b785d90d3a 0x7b40f781b70362 0xd20d8c5d10c0a 0x1da201ac45b01c2))) (q (q (w 0x2620dbc7b30c06 0xc0204fc09f0706 0x92e37387070bd6 0x92e12585e10979) (w 0x122403d42658976 0x1c1c0b680690136 0x99436386e7005e 0x30c2e187b684ef)) (q (w 0x28413b8863026a 0x1c1c125816d00d2 0x99437386c7005e 0x2419088788497) (w 0x9de034806702c2 0x9dc159c5b50135 0x7cc07f8105018a 0x1b1c070802f0496)))) (q (q (q (w 0x92e13286e70e0e 0x1b1c25b85eb0415 0xc41594265899e 0x1b9c35a84b70416) (w 0x12f4373403184ca 0x82c095803484cb 0x31413b4035896e 0xbc0f9810501fe)) (q (w 0x99407080350d8e 0xbc06440318062 0xc436a86b701c2 0x1f0409b4031800e) (w 0x24061819b04ba 0x1174070821f0442 0x5b4034802f0142 0xc422b86c70e0e))) (q (q (w 0xe240ed8548806b 0x1ec074803506d2 0x2841258007000a 0x1a4017809b0106) (w 0x115c363870702da 0x12e2018c6270062 0x1b1c35b84570416 0xd601883490d6a)) (q (w 0xbc37388bf0611 0xc400f801b006a 0x8140d184b08037 0x22c0e4401f8406) (w 0x49425c84990416 0x3fc0188007018a 0x6c217845701c2 0x10bc07084570192))))) (q (q (q (q (w 0x2a2017c01b000e 0x246c24483fd08da 0xe0c3118007000a 0x4140d1800903ae) (w 0x17ac0b0809f03e6 0x38407f80c50b6a 0xc438386e70036 0x584074802f0d8e)) (q (w 0x134400385eb0c46 0x6c07080ff018a 0xbc36387070dce 0x81c0b940358062) (w 0x94194809f0f62 0x11743dc801b074e 0x114421b862d02da 0xbc36386e7006a))) (q (q (w 0x265c37340258062 0xbb449a407b805e 0xe9c064c4ff0db2 0x18b422e87b9088a) (w 0x1b9c01a8451086e 0x3a6018802f0d8e 0x13dc2608ae90ce9 0x56403780230a52)) (q (w 0x14ec3db82e5013e 0x49c09887b30186 0xd14383801b074e 0x13443c2838308ba) (w 0x1b1c22884370c5a 0xb1c07487b1000a 0x5b401280070062 0x6e01786e7006a)))) (q (q (q (w 0xf942c381910fed 0xf5407487b10036 0x11743dc802500f6 0x1b9c01a8451086e) (w 0x6e01780310d8e 0x19644ba402388da 0x170c06480230f62 0x3841d380070036)) (q (w 0x18b422e87b9088a 0x1b9c01a8451086e 0x6e018802f0d8e 0xd4c3aa865310f5) (w 0xca422183d50f66 0x170c3ce80c90f62 0x1ee422280e1074e 0x1e1421b862d08ba))) (q (q (w 0x6c363845109a2 0x1c1c018816d0706 0x8e01786e7006a 0xf5436d837b0501) (w 0xca427c807b0312 0x3242d587b109fa 0x14d4348847f0b0e 0x6c01180a907ca)) (q (w 0x1ee421b83830c5a 0xb1c22e845102da 0x1c1c3638035088a 0xc41d3802f0dce) (w 0xb44231401b800a 0x18408d87b3026a 0x122a011c6c70e0e 0x1fba012c3f1022e)))))) (q (q (q (q (q (w 0x17bc27e80f71702 0x8c3dc845d0b3a 0xb940ef84330c5a 0x4d406185c10f6e) (w 0x46c3d988910936 0xf94012872900c2 0x1b1c38386e70036 0xbb40d882ba804b)) (q (w 0x17344a8858b04b6 0x1a7c09d8139035e 0x8dc29a86130fbe 0x1c1c39387ad05ae) (w 0x6c39486c70ed2 0x38c2418396805f 0x1274246802f0db6 0x94010868d0dce))) (q (q (w 0x1c1c00d87290236 0xc040b68738805f 0xbc018c0dd017a 0x1c1c3738025093a) (w 0x30c3db40258d8e 0xbe0308891026a 0x26c04c833d1572 0x126c0b681610072)) (q (w 0x1b9c030805706c6 0xc201ac6c70e0e 0x97c2784031893a 0xfc449c80310266) (w 0x6c01a8729017a 0x285436387070dce 0x9600d8707004a 0x125c01284990901)))) (q (q (q (w 0x14dc35b4031804a 0x9401880358daa 0xc626883a0804b 0x26c04e81a5007d) (w 0x114c2d9820a807f 0x1ee0fb85930972 0x1b5204fc2d70ffd 0x2bac42340e189c2)) (q (w 0x25fc0bf86db0dfa 0x3a601284e102ca 0x115c07bc8db07a1 0xba44a840ff905a) (w 0x114c25c4127908e 0x44c07f80cb024e 0x115c01286c50d7e 0x3a435a86b7090e))) (q (q (w 0x38c41680f681ff 0x115c24380ff0db6 0x3a607486b50d6e 0xdfc1c1896907f9) (w 0x2dc1fe40ff8606 0xe443d940ff81fe 0x1e14012879d074e 0xa7a095c30b01d2)) (q (w 0x1a7c33987b3014a 0x163c2a7861f0cf2 0x1abc16184d90b22 0x1c0c3f987130a6a) (w 0x11743dc84450532 0x2a3a052c2d70dce 0xaec0ec81850abe 0xd4c29d81130c2e))))) (q (q (q (q (w 0x6c1f987b30e52 0x29436d879d0d8e 0xb5c31680c90f62 0x1b9c22e87b9088a) (w 0x1c1c1d3844301fe 0xdac22886c7086e 0x103a052c6e702da 0xb444608713040e)) (q (w 0x1b6c02681310532 0x3d407180dd01e2 0x1da43838025014a 0x11743dc812b0f0a) (w 0x1b9c0b68383058e 0xfa421d40a581d2 0x10342cb81268193 0x324220843b0196))) (q (q (w 0x1b6c21b80f1818a 0x1c1c03086e71322 0x7ec15d40ff8d8e 0x16438985ff040e) (w 0x13409882d11182 0x1a4a0acc5350c3e 0x13540ca82d502de 0x157c49a82ef0576)) (q (w 0x1eca0b7c041040e 0x5bc04c806f13a2 0x18b40ac80c301de 0x1843ce87690dce) (w 0x14d430f86c70e0e 0x59c37c87550c76 0x32c3dc829904f2 0xe9c2e886110db6)))) (q (q (q (w 0x2c0454e41598f0a 0x1eca04bc55f012e 0x4240b7c47d06a6 0x25c04c80ef0262) (w 0x1843c286e700fa 0xaea04bc6c70e0e 0x194c0ac809707c2 0x1e143ce87550bce)) (q (w 0x1ca407f86e71322 0x110406587690036 0x29421d808b07aa 0x3c4012812b01d2) (w 0x1c1c00d872900c2 0x264436d87690d8e 0x3a4373812b014a 0x22c06e84408117))) (q (q (w 0x3a4373812b014a 0xfa42ca805a8117 0x12fc071817c80b7 0x141c116805b108e) (w 0x44c38380c505ae 0x1b9c2f2873b1076 0x112c199885880b7 0x257c0fd864b02ce)) (q (w 0x20fc3f98257035e 0x81c17582ed0c26 0xaec2ac8493010a 0x16c3dc82250fc2) (w 0x1a6433c86910cca 0x1eb43da81130a6a 0x10042f287b10e4e 0xed41e084d102da))))))) (q (q (q (q (q (q (w 0x1b9c36387690f3a 0x22c1d380250842 0x1ad40ee86b680b7 0x22c02d83bf012f) (w 0xc64008843a80b7 0x12dc1058011915e 0x1ad436386b708ae 0x4410582848117)) (q (w 0x4602d84b71066 0x2661488ab7109d 0x2b22052c0850575 0x3a604288311532) (w 0x80c10289ab1119 0x59c02d808b010a 0xc2c074862d10b2 0x199404283a10746))) (q (q (w 0x1ee402d808b0d32 0x1a5a074c0110f62 0x14c36d40b98172 0x149c2b1862d0172) (w 0x40401b808f0522 0x57406e80bd0bf6 0x174430887070036 0x1ee404586990cca)) (q (w 0x10fa029c2bb0f62 0x5c450b808f87e6 0x2e408086db0522 0xaec00d80dd017a) (w 0x38c0bc86968173 0x1ecc1038817097e 0x2e43948061013a 0x184407482bb00a6)))) (q (q (q (w 0x1cec2e8883b0c0a 0x1c1c02d808b0036 0x1ec4012879d0ed2 0x176c39440538022) (w 0x14c17e8039120e 0x22c00d80110e0e 0x34c34b401180b6 0x943ce87690036)) (q (w 0x22c031872901ba 0x116c228816100b6 0x115c39d883b0036 0x2e5444240538022) (w 0x1b6c0b887b3102e 0xaec2e8860500a6 0x58403487b10ed2 0x16c045845b08a2))) (q (q (w 0x14e00884570e0e 0x9ac12388710c59 0x87428d80a9001e 0x1ecc265834f006e) (w 0x1f8c04d809d0942 0x18c3948053010a 0x1ec422280250036 0x11440b080690f72)) (q (w 0x1c1c02d808b08b6 0x1b9a008c01108ae 0x16c045801101c2 0x189c02d864e8023) (w 0x20c417f86fa80a7 0x2a7412880988117 0x1c1c17e80390bb6 0x1b6a04cc2910d8e))))) (q (q (q (q (w 0x24744c883d500a2 0x18b45628099065a 0x189c02d801b0116 0x161c39d86850d22) (w 0x14d434f86f50a72 0x943dc80110f62 0xf4a028c0530ed2 0x111422d87fb1062)) (q (w 0x161c37a853900a2 0x1da4383862700b6 0x1ec429a869f0f72 0x3742b5405180a6) (w 0x22e17681cc80a7 0x1d5432988b30f65 0x26c460802e8133 0xcb41a180a98142))) (q (q (w 0xf5404c40b98882 0x943ce8769115a 0x26600d80110f0a 0x157c037883d0575) (w 0x3bc050809b040e 0x5ba069c0610186 0x1d54329879d07aa 0x38407a891c81c3)) (q (w 0x424460809b0072 0x38c36d80d30262 0x1ec439480610132 0x16c00d86c70f0a) (w 0x14c012845302ca 0x12d4008862700a2 0x44313805108a6 0x18b2008c05b004a)))) (q (q (q (w 0x345c18229137e 0x241c3d980370072 0x1b1c38386e700fe 0x3740474051891a) (w 0x114c2b380510e52 0xf24373845d0036 0x25f4155800e80a7 0x37405e88670202)) (q (w 0xaac2f7408f88ba 0x14403182950b32 0xe345b4808f0e52 0x1b1c383801b08b2) (w 0x14c1e486e708ba 0xa444a886da80a3 0x190c2de80cb01c6 0xe42cf85db090a))) (q (q (w 0x144356868305fa 0x1b1c383801b00a6 0x1461e486e708ba 0xa441658a8d105d) (w 0x32c07186db12a2 0x14e22e801b0c86 0x219c4568739039d 0x6c02980dd017a)) (q (w 0x1b9c22e86c70e0e 0x58405b8b8480a7 0x37405e8867087e 0x8fc185888e811f) (w 0x1eda04cc43f0882 0x3bc2f7804d04d6 0x1a64332809901e6 0x241c04e87b30986)))))) (q (q (q (q (q (w 0x23c394815d00c2 0x1c1c00d805308b2 0x1b9c22e87b10d8e 0x441e4876900a2) (w 0x582029c02500b6 0x2a1c0ed80c50122 0x1edc017800d026e 0x241c04e80370072)) (q (w 0x1b9c394815d00c2 0x23a048c6c70e0e 0x27204cc0dd0c3a 0x13444887b71182) (w 0x34c36d40e180c2 0x18407080b901c6 0x159c04c87290122 0x9400d805100a6))) (q (q (w 0x1ec43b486c70e0e 0x16c1e486e708ba 0x18405440118022 0xf5447087b280a3) (w 0x943ce80dd087e 0x27c3dc40538f0a 0xbdc229805308ba 0x82c0b0876906f2)) (q (w 0x12340088867004a 0x24622d873880a7 0x11f4298840507c5 0x1cec329889f0856) (w 0xd4c1c485390eaa 0x2c27187b306d2 0x1e143ce81090146 0x28e581867e8133)))) (q (q (q (w 0x28c15d884b02c5 0x2643848389069e 0x1ee422187850616 0x235c16887690f3a) (w 0x117408480b7016a 0x23c098813708ae 0x2440b0805300d2 0x37402d80250842)) (q (w 0x14e05e801110ce 0x14c36384570079 0x37407580dd0036 0x14e02d84bc807b) (w 0xaa42de83410b7d 0x211c36d80e31322 0xf43b4820109ca 0x179422985a9091a))) (q (q (w 0x44c0298011004a 0x943b482d70f3a 0x3141fe408f80a6 0xb440658137087e) (w 0x1b6c0898847024e 0xf439480610ed2 0x23c36387070036 0x24602980250f3a)) (q (w 0x404026826301c1 0x38c21f83fd018a 0x1b1c383805b004a 0x6c01e80530e52) (w 0x322048c091011e 0x87415d409991e6 0x151c054c6170147 0x2640b083890a72))))) (q (q (q (q (w 0xd4c13582630202 0xe40eb87b3001a 0xb4404d809d006e 0x99c02681091182) (w 0x1e743b4805b0262 0x442f28785004a 0x6c01e872900c2 0x23c02986c70e0e)) (q (w 0x3bc028404d8122 0xf4394802500b6 0x13404786c70036 0x412028c0530e0e) (w 0x24601b80a10346 0x1edc0ef8a090139 0xc7c0b08091001a 0x4402d80510882))) (q (q (w 0x6c01e872900c2 0x314061808f0d8e 0x1460298707009a 0x340b081db170d) (w 0x26c04e80370072 0x314028891b1182 0x184047804d0186 0x14c38386c70e52)) (q (w 0xf402d80250036 0x4dc4608796809b 0x14636387071236 0xd3417b809f08a5) (w 0x4402d8051091a 0x1ee4012876908b6 0xf4394806108ba 0x115c36387070036)))) (q (q (q (w 0x123430d4051809a 0x14c017890880a7 0x1b1c383873b109a 0x14e4103866e805f) (w 0x114c1c489090f66 0x23043c282bb005e 0x1bc0ae805700fa 0x943ce876900b6)) (q (w 0x1ee4228845b02c2 0xf4394806108ba 0x115c36387070036 0x14e02882d1009a) (w 0xd4c29c80a90a91 0x99c3d981090712 0x1843ce84531122 0x15e3c286c70e0e))) (q (q (w 0x1c1c03082670711 0x4a4017408f8d8e 0x75c02b8709011e 0xc8c04d809d01f2) (w 0x18402882d100a6 0x1da439481610f72 0x116c22e87070d8e 0xf4026845708a2)) (q (w 0x138c02d80250036 0x11b4008c6270022 0x30c170812e804b 0x1bc1a9867e805f) (w 0x18c032830b0f0a 0x128c33887b303d2 0x170c071879d07fa 0x4d409780c51492))))))))) (q (q (q (q (q (q (q (q (w 0x19dc39481190386 0x6c0af806705c6 0x1b1c38386e70022 0xb1c050403d804a) (w 0x292407189cd116e 0xdc008802f026a 0x1461108834809b 0x1ed4029c4630f65)) (q (w 0x11740b687b900a2 0xf40068037004a 0x1c1c16886c70dce 0x14c47287b880af) (w 0xdc02887b5004a 0x1b1c01e800d0dce 0x38c4e640518e0e 0xc0c2c1805080a7))) (q (q (w 0x3141e14051804a 0x1c1c37385c90b06 0x41c246820080b7 0x1b1c37380370786) (w 0x24406987b080cb 0x58436d833d063e 0x1440298065018a 0x3402682d100ae)) (q (w 0x1b1c012800b007a 0x1b9c3838119005e 0x16a4494408f8022 0x942d185870046) (w 0x147c2dd40238f6a 0x1a4401187b9055a 0x584047803b0a6a 0x16c03280c5025a)))) (q (q (q (w 0xb4402b805300a2 0x2c01286c7009a 0x1c1c08c802f001a 0x2e01e80110dce) (w 0x8841d388190f69 0x21dc3d9809b040e 0x3401b800b00aa 0x1b9c0088119005e)) (q (w 0x2e01e86c70e0e 0xdc3ea81a30871 0x2f40178131001e 0x2c394811501ba) (w 0x1c1c37380110036 0x2fa005c03d0d8e 0xdc0b0800f048a 0x45406e80bd0e72))) (q (q (w 0x1a4394816d0bb6 0x1b1c01e800b00c2 0x4400d86e70e0e 0x3619285ac8017) (w 0x1ada00dc5c300f5 0x189c0ee84571652 0xa9438040238016 0x123435b85370e0a)) (q (w 0x115c25e84b9074e 0x6c011800b0c4e 0x189c22b84bd11b6 0x27a2005c00b0022) (w 0x160028b19064e 0x462ef85f5062d 0x9ea00dc0d704f5 0x85c15d4023846e))))) (q (q (q (q (w 0xde0df82ba804b 0xaea01dc9dd0f55 0x2a9419c403d844e 0x10b2026ca610bba) (w 0x1f942f1864700be 0x16942098b3c80a3 0x14e033897d16c6 0xaea02ac941018d)) (q (w 0x1f9c3ce405793ea 0x191c028803a80b7 0x1461af88dc8077 0x8a02fc50f0955) (w 0x2cc320402381ae 0x1d84178875a80cb 0x4e40e084b680cf 0x19244ef880b088a))) (q (q (w 0x12da03dc3db0eaa 0x196c0dd408f8416 0x19742d684b70462 0xa642c38447088a) (w 0x1a4434c87ab0076 0x35c2e886110a6a 0x161c30a40918e46 0x26004832a8133)) (q (w 0x9a00fc01f100d 0x100c16c409b8552 0x36c08b89a8813f 0x7ba054c3f5049a) (w 0x27ba059c1f10f86 0x2ddc3e240b585ae 0x6140ec801e816f 0x19842628460803f)))) (q (q (q (w 0x2fe06a80b98bba 0xb5c389817704f1 0x1cc393884f0bae 0x1b6c06b88eb0efe) (w 0xcec2e886110226 0x19242f3873b0c6a 0x31e0058b310eaa 0x6140fe82d71215)) (q (w 0x138c0f1821d018e 0x1eca064c1130d52 0x44c06482bb1222 0x1e740058b310ed2) (w 0x123422284a68193 0x12f431a864901a7 0xf3c39d87550976 0x3240058b310d52))) (q (q (w 0x12f43a3820a81bb 0x1aa40b283cf0976 0x1b9206ec0c901ba 0x374070c705090e) (w 0x18e415040c98192 0x6140d6802703fa 0x3843ce4027843a 0x38e32283a281bb)) (q (w 0xe8c0b3806f1109 0x121c38040e989f6 0x1b72075c6e10f0a 0x1eca077c769090e) (w 0x3c615d82d713de 0x121c39a40f3815a 0x2c077811301e6 0x48c35483c101ba)))))) (q (q (q (q (q (w 0x262079c0c901d6 0x1da43dc805b05ae 0x17b204cc00b1662 0x12ec37986dd091a) (w 0x2c59880990426 0x3ac35483c101ba 0x26607986db0192 0x21410e8b4f031d)) (q (w 0x5941e080f101eb 0xf04109873481f3 0x44c07980f881ff 0x3ac04c80ff0ed2) (w 0x37400586a90192 0x3261e080f48133 0xa2a079c0990c59 0x2c0c18681ef0196))) (q (q (w 0x184c1168ad90576 0x181414882e905da 0x202a07ac5d10be2 0x13341ec80cb09de) (w 0x2c59880510982 0x177459d857681f3 0x17fc0f680d5056e 0xaec581820f061a)) (q (w 0x2cc427180f501f2 0x181431087ad0e4e 0x3d600585d10be2 0x3d436d80d7024d) (w 0x11f4459858906a2 0x192432986850676 0x1d5439d891f0be2 0x1e7402d83db0ba2)))) (q (q (q (w 0x2cc404c87850ed2 0x277a07ac0f30016 0x197c25785030626 0x160419d8589098a) (w 0x194c2c382f108c2 0x17443aa85f10c92 0x1dac38c87650eea 0x2fc1f040ff87b6)) (q (w 0x22cc2c480f90576 0x138c36086d30676 0x2f2432485d10be2 0x11f41b7873b0d0a) (w 0x247c1ed87550ca6 0x2fe089800b1662 0x3e602884c108c1 0xccc00b84470021))) (q (q (w 0xc3440589410282 0x11f41b785d10be2 0x247c1ed87550ca6 0x208c02480b88023) (w 0x4f406a80cf03da 0x3e415d820f0022 0x15c45e480bf0ad2 0x1814329868508fa)) (q (w 0x2642e887550e76 0x3d407f811307b6 0x138c0058b3101e6 0x1b141ff86e4802f) (w 0x3d400b87050173 0x3fc0898126802f 0x2fe0058b3101ae 0x2fc3b3874b0f55))))) (q (q (q (q (w 0x3cc00b86db01ae 0x5e0058b3109c6 0x208c0f6804911fd 0x4409e80d5019e) (w 0x3e41b782bb041e 0x247c302865308fa 0xf6c27185d10eaa 0xe2c008c00b1662)) (q (w 0x1eb439387b90ed2 0x21451d40bf8f6a 0x183c15d834f0c92 0x169c56e87d708fa) (w 0x2fc36d884f01ae 0x1e74363805b07b6 0x2cc404c87690f72 0x88a05fc0170016))) (q (q (w 0x159418580a10072 0x118406d807b0982 0x294400c807f0e36 0x1afc36e83bf0126) (w 0x48c0058b310eea 0xefc359807a8073 0x2f241a780110da6 0x194c342847d0ae2)) (q (w 0xf6c1c587550e76 0xe4089800b1662 0x26400b80bf0352 0x1fdc1be880a8023) (w 0x24c0e380850b0e 0xe63ba86bf0dba 0x2dc456e860b068d 0x1b6c11b800b1662)))) (q (q (q (w 0x111418d808e8143 0xefc04280e30746 0x44c3eb82bb0142 0x35c0d480fb0072) (w 0x2641ed80110db6 0x5c1c5800b1662 0x59c1204011817e 0x181436d829103de)) (q (w 0x83c2e880910e26 0x1fc16b82bb0e4a 0x71c049806f010a 0x1c1436286e5077e) (w 0x2fc00887670f4e 0x2640058b31002e 0x135426b85548023 0x1afc1ff86dc802f))) (q (q (w 0x440b287690073 0x1640618890811f 0x80c4fe88550abe 0xaec214818500de) (w 0xd4c48888b3091a 0x1b9c36387b308aa 0x44c0058b310f0a 0x1b4a048c7550ca6)) (q (w 0x1bb2050c6f307fe 0x255205fc6cd07fe 0x16844d9883f02a6 0x188408986c105ae) (w 0x38e39d889f0ba2 0x1844638b530811 0x215400f855f00b2 0x7e0c2820313fa))))))) (q (q (q (q (q (q (w 0x544065824d051d 0x2c7c03e80810282 0x2fc071801f00de 0x17c400584e3030a) (w 0x18b404880a10ba2 0x440b2808f0226 0x2de441440598132 0x1e418681ef0196)) (q (w 0xaec10780b50f16 0x18142f8862d00b2 0x23c08985d10c42 0x2e43ce40598132) (w 0x440b280590103 0x1da41f080c680b3 0x2cc436d80d70f0a 0x23e00585d10be2))) (q (q (w 0x164047803902c9 0x592048c4e30022 0x81c0ff40b9817e 0x188416b8829107e) (w 0x2fe03781130ba2 0x2fc15d820f04e5 0x4c14c8afb02ce 0x44c475862d0172)) (q (w 0x44271808f0122 0x184459886db01ae 0x26402c800b0ba2 0x16600881650102) (w 0xeb200fc085003d 0x14f4040c449088e 0x142410687f3126a 0xba416a82d30002)))) (q (q (q (w 0x6e448689ef0a16 0x19e400f82bb041e 0x16c3d687b30a6a 0x1da43dc86c70f6a) (w 0x2c598809909c6 0x9c41c5801102ca 0x20740f7400180b2 0x1c6c107824d01b6)) (q (w 0x1bc03f82bb0c0a 0x24c00f8a510ba2 0x592047c6bf0dba 0x18ac34d40918c7a) (w 0x20a4049829100fe 0x1b2401f407f8dda 0x24c1bb83a10636 0x1fc411806f104a))) (q (q (w 0x83c2e886210c0a 0x7c1df82bb1632 0x40d4808f0122 0x440b2800b0132) (w 0x1044fe400180b2 0xe03781e30006 0x1c40b482d50d25 0x5400182bb0bfe)) (q (w 0x184411a8afb02ce 0x23ac2e886f90c42 0x16c39387ad109e 0x1b6c06b87690f6a) (w 0x24a001c00b1662 0x10635f86dd010a 0x2dc408981e715f5 0x2cc436d80d70d8a))))) (q (q (q (q (w 0x2c2e886110c42 0xc6c17c803e80ff 0x2c641d1809306ee 0x1fc1df8a89010a) (w 0x400181650082 0x26400880590716 0x23ac086823c807f 0x5a412a806f05be)) (q (w 0x1be457d85ff0126 0x1c6414086bf0dba 0x188406b87670ed6 0x20a203fc5d10c22) (w 0x83c03f80130532 0x1744310803f0576 0x2c59886db02ca 0x41c580030c5a))) (q (q (w 0x604c801100b2 0x1a9a001c48d12f5 0x1c1c24683010662 0x213c06b89508023) (w 0x2d2c354403f8db6 0x1fe119866c80b3 0x1b6c5b889510d7d 0x24648b82ba811f)) (q (w 0xbb40b38b271445 0xaec03c81b7110a 0x14d434884c9004e 0x9e00585d10c0a) (w 0x2c3b4803f1661 0x1e410781b6807f 0x9c3da80510576 0x1b1c3d98785007e)))) (q (q (q (w 0x132437387690f72 0x20241f6804e804f 0xc6c168806902c2 0xc07481330262) (w 0x14d42e8869f0c0a 0x132400f80db0576 0x2f43d987690016 0x2c6439481170dce)) (q (w 0x1c1c01086c70782 0x1ee40138001007e 0xb4409d89ee8007 0x45c10781331046) (w 0x7c39482bb017a 0xfc0088605005a 0x1eb400187b50ba2 0x1c1c36387b30e4e))) (q (q (w 0x2c37387690f72 0xf9400080270042 0x7ac39b40038002 0x2a439440118286) (w 0xfe15e827a804f 0x13e02c85110869 0x2663b98ba30761 0x4ec03c89e50a15)) (q (w 0x174430280990166 0xea410682dc8133 0x59c1af89a28153 0x132402882bb0132) (w 0xf940018001009e 0x29dc2ab40998002 0x126425d83a7077e 0x274c02780650246)))))) (q (q (q (q (q (w 0x14d433c80210992 0x132402780510576 0xf9404c80010006 0xa6400940518002) (w 0x14dc36e40998ec6 0x1b6c04c808f12a2 0x1b6c0058b3101ae 0x4001804f00a2)) (q (w 0x13e50086b48007 0xc1f2405183ba 0x11543ce40018002 0x23e0ff82ba8007) (w 0x2660da853f0a65 0x2ce38684870dd5 0xbca05cc2050575 0x44c15c87ff080a))) (q (q (w 0x31e18e83a2817f 0x172a059c0b30f61 0x10a071c4d909ae 0xc4419d847b01aa) (w 0x192431d85e70d62 0x1182021c7550ca6 0x1ee400080e98f1e 0x3ce3ce800b1662)) (q (w 0x3d63e6847b0f55 0x11ec3b382d705e5 0x3d422484470fda 0x2cc409c88b110a2) (w 0x1d5432485350d3e 0x2c34c86870ae2 0x101c09e839281eb 0x11ec19d86b100f6)))) (q (q (q (w 0x1eac3c88311123e 0x179c598873d0f9a 0x15c43aa86530c92 0x3e600586990d0e) (w 0x1c3407fc3ff0dd5 0x407981018d96 0x41e2238372820b 0x161c3fd8ac50892)) (q (w 0x10c07087a70253 0x19e45988479020a 0x199429a869f0d22 0x2c34c86870ae2) (w 0x407980f501f2 0x1c7c4d9807e820b 0x161c445848f09fe 0x3ac1ed891f0f1a))) (q (q (w 0x1d943c187890e3a 0x2cc407a80f9020a 0x14d4348861f01e6 0x400586990d0e) (w 0x7bc273846080ff 0xaec1df820f00f6 0x10435f87670ee6 0x4ec0058b3101de)) (q (w 0x150404040f593c2 0x161c2e587fb0926 0x3843d384ff05ae 0x2e9c07a81130103) (w 0x19e40798b310fda 0x181429a869f0d22 0x1a6434385710ba2 0x1fc1c5800b0002))))) (q (q (q (q (w 0x1c540ee86f281eb 0x123413e804e820b 0x13e0058b31123e 0x40402780810ecd) (w 0x1fc1c580f5020a 0x1a4434f86870ae2 0x2cc429a86990cf2 0x13e07980010016)) (q (w 0xf5a03fc2130d51 0x1dc039899b0892 0x2cc423e81cb027a 0x11243a040778016) (w 0x1dc23a898d1016 0x192419d8491091e 0xc443aa86530bce 0xc040c00b1662))) (q (q (w 0x1e143d687270f3a 0xd4c3e980768007 0x2c59883110952 0x174c263893680ef) (w 0x5042ef865f008a 0x109422484af0846 0x6bc5e680f0808b 0xc36382d7107e)) (q (w 0x2162079c7b10f72 0x108c0a083d7002a 0x22a00ac4250892 0x22e3f586d90b8a) (w 0x112402283ad0fdd 0x10141ee84910116 0x2c598847d0856 0x179c29a86910cf2)))) (q (q (q (w 0x1a6433287550ca6 0x14943d9404589fe 0xeb43f7835a81eb 0x1244247808b0892) (w 0x20fc022804901ea 0x3cc3da84ff05ae 0x19e434880030716 0x13c0058b310a6a)) (q (w 0x1da400087b10f3a 0x16c3d687270f72 0x2cc422482c28007 0x164400640458016) (w 0x3fc365400d853a 0x13c0b2800100b7 0x2840b240f38006 0x10c207ac003009e))) (q (q (w 0x3fe18881cb08ee 0x2ec2a1829d02d5 0xaec107825903de 0x13fc07f88b10082) (w 0x4343b580ef0ee6 0x4e409d81130222 0xc02781651662 0x192429a867901e6)) (q (w 0x2c2e886050eaa 0x13451e404181ea 0x266c1aa813d01aa 0x194c31d847900ee) (w 0xf7434c86650eaa 0x3aa026c00b1662 0x2dc1a7804d0ea2 0x123422286a50856)))))))) (q (q (q (q (q (w 0x1aa41e78b4b097a 0x1d5432985350d22 0x18940b240778016 0x3cc07a804100ee) (w 0x2de000804f0006 0x1a841aa80150099 0x14d433c800b1662 0x199427f87d90bce)) (q (w 0x194c21586a50d32 0xffc37040158eaa 0x59400a804d8d82 0xc07980f50082) (w 0x5605b8001009e 0x112416b800d053d 0x123c040808b0eca 0x187c59880150922))) (q (q (w 0x14d434f86910cf2 0x2dc27f87d90082 0x1a6433280f301ea 0xb9c07140158016) (w 0x54040c4d909ae 0x1a7c3488679016e 0x5607980f50a6a 0xc3c22486070475)) (q (w 0x141c353811f001a 0xf7401c82d71366 0x1a7c348861f0d4a 0x1f642e885e90a6a) (w 0xe634c866509fe 0xeb42a985c50925 0x1244247808b0892 0x1a4433c8b310072)))) (q (q (q (w 0x13fc1c5800b0a6a 0x1dc00a862d0102 0x13c0b280f50082 0x1a4433c80f30006) (w 0x5600085350d3e 0x266c35384470bed 0x2c59880450d42 0xe627f85350cf2)) (q (w 0x9640f7854302d5 0x24c04282bb041e 0x43c08580391162 0x181433c81390276) (w 0x343cf87230ba2 0x1a4434f876705ae 0x3637285350c3e 0x1a9c2fb84070115))) (q (q (w 0x1a4433c80450d42 0x1a5a01cc4ff0a6a 0x2140a089850196 0x1e0c0e3809300de) (w 0x34309822d0072 0x1b1437287a705ae 0x1eac391879f01c2 0x1d542f380150ece)) (q (w 0x13c0b280010016 0x2fa001c0f30006 0x1e3c3fb857307d6 0x14d434f86910b0e) (w 0x1eb434c86870cca 0x363dc83e50f62 0x10c4039844905e9 0xc440a0899b0efe))))) (q (q (w 0x72c29687b2802b 0x172c1ba8015027a 0x2c59885870ffe 0x19242f385350d3e) (w 0xe6200ac7b10eaa 0x10c403980a70bba 0x19242f381410efe 0xebc29783388083)) (q (w 0x1774319863f06ba 0x28f40e5836d0092 0x10409e80d5019e 0x2cc41888039002a) (w 0x19943aa863b0016 0x1eb439387b10d32 0x5616b883f0c26 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16644890810),(1,16644784314),(2,8523377660581765038215),(4,571996610354788217590283305126),(5,215),(6,9150621011634232451099),(7,98967590600851),(8,1360219032015683619),(9,1116994970223255607),(10,69521499314171237661892634),(11,202317723639856),(12,1013423727491358865),(13,1396163716932059174),(14,136903090692231),(15,571992983318984886327746732177),(16,14698537099),(17,11437499287489785290790),(18,132503030833198),(19,554663333040689744343217520754),(22,123159195345031),(23,6899897521421925163148),(24,954876934013198478),(25,64383085321282157165019270),(26,15101288604),(27,102815948431406),(28,299615645461945828430003527714),(29,1042420474522404676952757035030),(30,9150666051479267237934),(31,93693927983656080322551830),(33,299616249924855636294883729442),(34,66528037429321),(35,1414163272303001611),(37,247613398103517339262421909510),(38,123708883837006),(40,123709823770781),(41,75264524642080826345005170),(42,846820508149536170096974290966),(43,1085462629361762350),(44,16175079644),(45,126458937974886),(46,569518312424582741827056156806),(47,9187564043225038971025),(49,936862535705043083),(50,1080984316354281584),(51,8043600134497303650358),(53,1121499123901980838),(54,963884132261617799),(61,8301971645119817506886),(63,132506252337305),(67,123709018464398),(71,792724803412148267),(72,1040455772025577518),(73,8301967164614095544462),(74,8486434621845811880075),(75,15101190288),(76,1630361895557357613),(77,9187518980838405824665),(79,19940732411275648207664597181636444194),(80,136354542624888),(81,132503030603822),(82,113809185431598),(84,500915750973237375557923710987597578100770),(86,8892371088853662294161),(89,16175120486),(90,58827831894042),(92,93469629595694),(99,1085484072321990798),(100,8892262988718173036689),(104,11437373171306787553299),(105,104584701965026663324147799),(110,16175022170),(112,132506252427354),(113,25502195772),(114,64986515114354248252702858),(115,968387731620216967),(116,8486511146751096479831),(117,16174923854),(118,11437499269896189689875),(120,123156979736602),(123,72543851184603352083792016),(124,614087781022193188673327882266),(125,85769490980942),(129,136904298930380),(131,517290344662091368881293461738671099551778),(144,1080966727188471920),(145,13893034140),(146,123709286916303),(147,517946396431826966),(148,63145956896954920154353564730740367394),(159,157240565883023),(165,91819019944070),(166,1540279456911474758),(167,842273747645841542),(168,124804368777350),(170,74962256293718157952106630),(171,99515601338502),(174,1008920125783531654),(176,14228750536),(178,1278066),(186,51509958133631061579194132508990128138),(197,8523413684433464967302),(198,8486439136440018600103),(201,1612345298024603689),(203,517976086736068650),(206,101716571013289),(208,74962256293718162583183475),(211,1859771),(212,16107970672),(213,9150666051479267647654),(214,8892371075658583056529),(217,264949393471234821048244518918),(222,136905372737755),(229,463918595677175822),(230,13577348635934797389872),(232,9187577559523090161840),(233,96768433111086),(234,9187564043226314039467),(238,123708950945945),(240,1067467472507117710),(242,6369444173129812637842476311650351),(245,1360149213027319846),(260,7870322672225898957079418149060642),(261,123709890822301),(262,13577348635934796931113),(264,132506252345520),(269,1121528812326477993),(273,9150666051479267770566),(277,136355549249651),(288,6863017558367844589683),(289,100617462112370),(292,1117024664419123305),(295,819754100241612915),(304,1103484175300837491),(308,1121528813870358736),(311,75264635128894884081246356),(313,481917599413043247),(319,1121520016770629777),(320,1116994974383554617),(321,75264524642085775422398578),(324,13892968604),(333,75264524642110517722882162),(337,9187496482082192269426),(343,9187564043223428407410),(344,136903762043084),(349,1425454),(354,47834259308599),(356,851283146326794409),(364,2434168959229534236064487764787234),(366,2454451369135417437953835462361122),(376,517972787127312463),(384,121510733349021),(386,136903761952921),(388,123709286916241),(394,12027664488512367419398),(398,132505379938511),(405,8523413693231168536710),(407,72845455409661261185933454),(413,104584702257691367991533587),(419,111834788881277649920122930),(421,8597025012095827361942),(427,1558304301049856011),(428,981898531509198990),(432,810744701695393960),(435,842273747646120104),(448,1121528813870227632),(451,136349911769201),(455,75264524642109966758838415),(461,75264524642109967228846195),(463,1013423726149181585),(473,1121520017106133149),(476,1121528814205788361),(477,1630365194696343594),(482,100617461899411),(485,136904298438801),(486,9187564043223227007144),(498,1794162),(503,123709823328401),(507,156546838469044241108743050036489664741382),(508,136904298856605),(511,123705595469969),(519,1008903083084841096),(522,136355885252723),(523,199017712181283),(525,98967590625448),(527,73752592536779443454320793),(531,1630414673122517034),(536,1540278906820018198),(542,1121528813870080169),(550,9187564043226314096814),(551,810744151738220686),(560,544998783407841367),(561,544998784414605372),(563,123708951339079),(565,1121523314298642585),(566,1532018),(568,9150598488137800417432),(572,1612415116274950179),(573,103367400792108542871592982),(574,1558295504352788506),(591,463901001343385614),(594,109412029935226482185691215),(595,104584701487576381735501911),(598,34760565381070958293868591),(612,1859699),(613,1884387),(616,116562259992721),(621,1121520015696437393),(622,98967590600871),(623,1085495068377948360),(626,9187564043225978699891),(643,172629432950834),(646,891425031574052344718489354278),(648,132506655137993),(649,1121528813870252205),(650,517972787932512298),(653,123157182013613),(654,7896138809287613046923),(657,136905372737756),(658,62129588371516),(661,126034796857422979273547858),(666,413),(674,50583642456138),(677,136905372737693),(680,2031736),(685,576949579437753854169768378502),(687,810745251450986635),(696,1666451723256750181),(698,63779392602162),(700,16107962477),(701,102816485105808),(702,109411956121219791879364655),(703,15235178610),(704,63779258458189),(713,123709555335325),(714,136905641074802),(717,136355884990579),(728,136903225057395),(731,1121530463808970936),(744,432),(745,1751918947952836614),(746,8486466158039661658246),(750,1841990940500246534),(753,3449143),(755,3514655),(756,3547451),(764,1121523864994152632),(770,3547439),(772,85768014520395),(774,707150362641645626),(776,3547447),(780,8080574727574888022163),(784,3547457),(788,1121530461929537689),(789,828762947018973298),(790,1966192),(792,6973707030560253460595),(795,1035927979517403175),(798,123708950945936),(804,3514711),(806,1117005965138223182),(808,134704335847539),(809,3514715),(810,916145150349553544317935140914),(811,34156176172663297475412002),(814,1396163716999209010),(817,1040455773166362759),(818,3449191),(819,3481959),(821,136904768463029),(825,3481963),(827,6936818031167041331340),(829,7600900817820719300686),(832,842269349062525062),(835,3449203),(836,1823983689890152463),(839,124806650757288),(842,8855473083357954695207),(844,420),(845,80273610948714),(852,1974416),(855,424),(860,3357699279667998572614),(861,1121530463204606041),(877,1490998),(881,517973337956999210),(888,8486430078658799058986),(891,3948067152569081397327),(892,30790016974870),(911,544999334170427496),(916,123155101335686),(920,9187514496480701751410),(922,74961702832842558601289880),(925,416),(927,132506722107595),(930,9187564036076602826866),(938,428),(945,1117024661197946937),(960,9187491977934889467927),(967,126458870521955),(969,7261716725888061932480330596040783),(973,8486484176278274039822),(980,932341891634405515),(999,463901001410535466),(1007,3959832618),(1008,1117019166458388585),(1016,517972787932479526),(1018,1040428282691272873),(1021,544999334170386520),(1025,62129588420650),(1029,47834259308566),(1031,1657386792460615727),(1034,9150566911256583331915),(1036,62129588273200),(1037,1085481319381712967),(1044,175925820325936),(1049,132506252411087),(1051,3481935),(1053,3416379),(1054,463901001410535438),(1055,32989308600346),(1057,3481903),(1062,3416445),(1065,96768432914478),(1067,48384350666774),(1074,842269899086766219),(1078,842274297670213779),(1082,981898531508961418),(1086,15906472108),(1091,136346555850807),(1093,1666398390298755122),(1098,13208332681418425950255),(1100,96218677321870),(1102,1040432681274703918),(1103,3416427),(1105,1040455770481967273),(1108,1711429987989159996),(1127,1080987070502649898),(1128,1085491219147604166),(1134,74962256293718160435437736),(1142,14020070494803673833564),(1144,7505387856700126030729720984199195),(1153,1085494518957400233),(1154,1035925232752582790),(1167,517964540790104090),(1168,8486466158589753508040),(1169,12765664862997775466522),(1174,8560329705974331482318),(1176,1040455772629491847),(1181,1396182410777255974),(1186,126455515504777),(1188,1121528814205984976),(1191,1540294300318351379),(1194,63779258589244),(1197,981899081869263046),(1203,707149813825380413),(1211,1040445325121503367),(1214,1121528812594897041),(1216,792729753094414482),(1219,75264524642109967228846280),(1225,104576326629737570555781146),(1229,463919145969901590),(1233,9150666051479267508390),(1240,1612416766616059942),(1241,1441218408795824169),(1242,1121523315976560841),(1243,108208048433055081739894822),(1252,136904298848412),(1255,1121530462734835865),(1259,886401642377635721902182555727),(1261,1121523315305160857),(1264,119859250954267),(1271,481918149437284378),(1273,2028466291749516073565333940879375),(1277,8486322025257252274310),(1280,123709823770769),(1282,990894734506696851),(1286,1121523313090437255),(1287,1121523865061097589),(1296,127008760782983),(1297,1693419988063158328),(1298,1035951071811723303),(1313,1657386792527921199),(1318,132506721845420),(1319,842269348727054478),(1325,9187577558973266985127),(1327,56826413423925238221193367),(1331,1040455770549117063),(1335,1121528814205984944),(1341,1103505618395398300),(1345,13355929156955920621615),(1346,1121523315976298665),(1365,569518312424582741825109966982),(1366,124806852157619),(1368,9187437916593593720982),(1378,13872496542763753201720),(1383,136903225057464),(1387,6789108968389319221384),(1388,1040432681274720431),(1393,98967590600810),(1395,927840490828922958),(1396,1008926177123721291),(1398,117659959230487),(1401,1035926881885814886),(1404,12322888959833657655343),(1405,1396163716999208998),(1410,554663031879285610749623435409),(1417,6863017558368784269427),(1420,1040445877024596103),(1426,1121530462734844057),(1432,1753174),(1446,11585037196439035723823),(1457,1121528813870096557),(1460,1121528812259319953),(1461,842269349196734606),(1462,824254950418817166),(1465,828762946549137542),(1469,1121528813870317752),(1480,131955220652110),(1481,1080962878159519856),(1487,931005871798895159290219675704),(1490,981883686357368922),(1502,1040455771018895529),(1503,66196326490279354777616518),(1510,1085481321395208337)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2523580 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x172c0788bcd0af1 0x1b1c29a869f0b0e 0x1e1416b883f035e 0x1da43dc800d002a) (w 0xf94001800108e6 0x28438a400d8006 0x16c01a4015801a 0x4001800d0083)) (q (w 0x11408387fa8093 0x19e43b58773173e 0x11e429a869f0d22 0x2c59886990cca) (w 0x38c01c862c808b 0x2cc423c804505ae 0x199429a869f08e6 0x126402c800b0d32))) (q (q (w 0x4001800d006a 0xe602480150b0e 0xa7422484470cad 0x13fc56287fb0e3e) (w 0x1e343b2871d1366 0x2cc42c380490072 0x2c29a86910c3e 0x3401a849900b2)) (q (w 0xc1f280150006 0x1b2c1cf86ea802b 0x14400a4039806a 0xc00680350932) (w 0x86c4be83608007 0xac4328843e801b 0xe6a00ac38103a2 0x6e43ef40458992)))) (q (q (q (w 0x52440187328093 0x874141404f828a 0x1da42bc8a8280b3 0x1ce2ca862880b7) (w 0x4ec0b8803f093d 0xfe0058b3101ae 0x1de1e08085065d 0xaea040c15102a9)) (q (w 0x60c15d408582f6 0x22604482ba8117 0xaea050c1870575 0x61415d40a7838a) (w 0x2ee0fc82ba816f 0xaea05fc1f50575 0x86415d407d80fa 0x3be10a82ba819f))) (q (q (w 0xaea078c8990575 0x78c0c540f393f6 0x3fe3fa82ba81eb 0xaea080ca4f0575) (w 0x67415d41059302 0x42e16482ba820f 0xaea086c55b0575 0x2dac15d411196da)) (q (w 0x4ae46e82ba823f 0x2512096c1e31209 0x78c226413583c6 0x50654282ba8277) (w 0xaea0a9c6630575 0x113c15d40e581ca 0x48609082ba82ab 0xaea0acc9770575))))) (q (q (q (q (w 0x2b6415d41638a3a 0x5ae0f1818c82d3 0xaea0b6c8650575 0x299c15d416f9146) (w 0x25604a82ba82e7 0xaea0bbc6810575 0x157c15d41799262 0x5f63d482ba82f7)) (q (w 0xaea0bfc1d50575 0x2b415d41838512 0x17e02f82ba815b 0xaea0c2c51b0575) (w 0x1dc15d409b8136 0x3600682ba80ef 0xaea02cc0590575 0x7c15d40c98192))) (q (q (w 0x61e0058b30803f 0x220c4c51902c1 0x112402540098d1e 0x62e2c38b9e8097) (w 0x63626c84d30ae5 0x13b42ba84fd141d 0x110421f830b07aa 0x1744308827b0196)) (q (w 0x1afa0c7c6990cca 0x1420c8c6fd0796 0x11c2e941958766 0x82413d80d101b2) (w 0x1cc0c485bc808f 0x28c03b40d1860a 0x3660c8800280ef 0x18442f481e51051)))) (q (q (q (w 0xf320c4c2d70c42 0xc145bd89db0556 0x67605288528337 0x49a0d1c1950305) (w 0x8c0a18175021e 0x61c2e8861101ae 0x1cec44f8099046e 0x130c2bb83df0ae6)) (q (w 0x61c11b86990d0e 0x1ecc3d887690047 0x1dd4140818a8133 0x14d434882710322) (w 0x68c001410f8132 0x1c3c1e586cc824f 0x50c01180408287 0x10608780990006))) (q (q (w 0x50c17880230f45 0x8dc32a8003030e 0x1a643438099024e 0x8e020800b021e) (w 0x61a020c2370091 0x62416b8171008e 0x63402087330f92 0x1a1c011810f046e)) (q (w 0x1a6430286110bd2 0x3643b440238ba2 0x18b423180128083 0x4e02082d70f66) (w 0x163416c82ed0cb9 0x1744308818712aa 0xb5c34c8687031a 0x1ed411b87df028a)))))) (q (q (q (q (q (w 0x1043d980130b46 0x600080228027 0x11a422f83090d69 0x22a424684b90976) (w 0x40a1862d05ae 0x14d434f80410026 0x460a280108003 0x27c149822f0cb9)) (q (w 0x1c9c3d687b50af2 0x61c3d985d10c22 0x402080030b46 0x8e56780f68027) (w 0x8bc25c87810df1 0x255404f848d04b6 0xb5c29d80e30b9e 0x168c316804f0286))) (q (q (w 0x9c439d884d0006 0x2c00980410002 0x4e18d81608003 0x1c12020c0d90131) (w 0x1aa428383cb037a 0x17a404c80010006 0x10602082370ba2 0xe8418589b10e7d)) (q (w 0x1e72023c31d018e 0x1a443e404987ca 0x158403781e1013a 0x1bdc1a983a70396) (w 0x28c3c283e50f3a 0x59436387b10192 0x413887b3030e 0xfc4f7404f8082)))) (q (q (q (w 0x174430887b105ae 0xfe3d98769009e 0x1040b2854b0005 0x84201fc001007e) (w 0x1b1a020c3cf0146 0x1324005839b00be 0x13e0008003007e 0x9c402780590d8d)) (q (w 0x13e0018001007e 0x14e4537820704e5 0x1cec44f87691506 0x13c09d84c10f66) (w 0xc01f800104e2 0xa6c1de892c809f 0x2c291826909ca 0xc287804f0a22))) (q (q (w 0x148a000c001007e 0x248a01fc51109ca 0x1a1c3aa865311e2 0xf6c39d889f0d32) (w 0xf140c284dc809f 0x6bc5df88530172 0xd3c02785150f3a 0x29415484c30baa)) (q (w 0x2c36386e70f62 0x21d2027c187005a 0x6140be885300ba 0x13c1f282a302aa) (w 0x132c36380a50222 0x1da400587b30006 0x13e00086db005a 0x2c363801f0e0d))))) (q (q (q (q (w 0x7e02780010db6 0x7a027caab10e9 0xef4043401f824e 0x17600086da80b3) (w 0x4a02fc1951391 0x4e26883a300c6 0x227c3d984c300b5 0xc202dc01f0e76)) (q (w 0x2ac456b8131011a 0x1ca406d80bd022e 0x1b1c00e80210602 0x2d2018c6e70552) (w 0x7c043c79d0226 0x192046c7b30ed2 0x2340108031084e 0x227c02d87b1136a))) (q (q (w 0xc00e84c90e76 0x1ecc0dc805d0246 0x21a018c769003e 0x9a02dc7b307ca) (w 0x16a010c6e70042 0x65400f87690062 0x9e001805d0246 0x14e41a783b91241)) (q (w 0x1ca2018c6e30a2a 0x1d14031897d001e 0xc401080d100e6 0x743d887b30372) (w 0x1b9c15487070016 0x3e3638b690782 0x9b4034866b026d 0x16dc26f819b079a)))) (q (q (q (w 0x143c289846b16f6 0xaa41e08b69001e 0x1b9c38386c70ed2 0xc013801f00ba) (w 0x1c7a007c00300be 0x13fc4eb864d1722 0x266a00fc6af0cce 0x13f406582610d76)) (q (w 0x13a414682870482 0x1ecc3f884c302ce 0x1e1418886e70552 0x61c3d886af0cce) (w 0x436d8003001e 0x37c045828c8043 0x1f7c0bd808e804f 0x1f4143822d0486))) (q (q (w 0xb5c4aa858514b6 0xaa401387690e52 0x436d87b30dce 0x1b9c15480210c56) (w 0xc600180010db6 0x8b416b8b4d0f65 0x20ec37382a9050e 0x6e43d9405b8e76)) (q (w 0x16a02ec76903d6 0x210c018805d02ce 0x436d87690d5e 0x106413f40318006) (w 0x1b5423489cf07de 0xc018805b8796 0x8a018c0010db6 0x1ad41fc84690552))))))) (q (q (q (q (q (q (w 0xc00786c70d6e 0x22011c0010db6 0xcac0c280cf155a 0x2dc04d8169004e) (w 0x18b4018800b001e 0x1b6c37382a90046 0x1e72004c0030002 0x18409783db0236)) (q (w 0x544061822d0aee 0x2c4c14382410982 0x2c007832b0c62 0x28340c382a90e0e) (w 0x9e00086db0dce 0x59c107807903dd 0xc434c8687004e 0x1e1435788430046))) (q (q (w 0x2400780030c5a 0xa1c2bf832a804f 0x2834154800f0016 0x8c3168031004e) (w 0xc00086db0dce 0x227c2be80488063 0xc40b381eb0c02 0x1e143b487b30372)) (q (w 0x18b40138009001e 0x1b6c001802300b6 0x247c07040098002 0xf2c0de848d13c2) (w 0x2435480210a46 0x112010c1870006 0x84001800b001e 0x1aa400440218012)))) (q (q (q (w 0xf94398800c8047 0xd4c024400d8146 0x20dc0068af90f66 0x1e140c387b10d5e) (w 0x3441e38073001e 0x5942a586e70552 0x2401080010db6 0xf32006c0030046)) (q (w 0x341578053035a 0x840b2854b0dce 0x400186db0046 0x192402a40018012) (w 0xad400040038eaa 0x362e180008013 0x1f4412488871445 0x3e29a86910ec2))) (q (q (w 0x2010c2450001 0x474000402385c2 0xc608c8000804f 0x2022c2cd0001) (w 0xb3c0004049822a 0x156236800080a7 0x201bc0370001 0xb8c000405b814e)) (q (w 0x26004860c80bb 0x2032c86d0001 0x4040004073940a 0x21e52f800080fb) (w 0x2046c10b0001 0x69c000408f86ce 0x26e08f80008133 0x204ec67b0001))))) (q (q (q (q (w 0x484000409f887a 0x1ae0358000814f 0x205ac16d0001 0x25400040c38696) (w 0x1b60368000812b 0x2063c57b0001 0x53c00040c982ee 0xbe017800081a3)) (q (w 0x552000c6770001 0xeec3e840d981e2 0x1b404480e681b7 0xa9c042806a8113) (w 0x1e4440a87d081bf 0x6bc46740db81b6 0x1e0c3c987a681c3 0x2e4437840e387b6))) (q (q (w 0x202c1ed805481cf 0x25405288750616 0xea44f940f1830e 0x266c0e586b9066e) (w 0x1e1457483110dee 0x35c3d986c701e2 0x1eb4393879d030e 0x343ae87b50f62)) (q (w 0x3c403b86c681e3 0x192423d805481e3 0x1e743c2875501ae 0x3c40c386db0f62) (w 0x11840c340f1801a 0x343ce87b90f1e 0xc4024815681ef 0x3de07b80548203)))) (q (q (q (w 0x58c029810d0cd5 0x554027808f00b6 0x7406f80a50136 0x13e052809a803b) (w 0x34005801d0d8d 0x1ae200ec0f101ee 0x1e1418883db06a6 0x61c3d987b10f3a)) (q (w 0x7602a800d003a 0x1e9c3d181970f49 0x21d401580b88137 0x74a015c09501e6) (w 0x1b2a04ac1a5033e 0xd6405281a9032e 0xf6c32484310616 0x3c04d875501ae))) (q (q (w 0x37e0d786db030e 0xef410880bf00b1 0x2fe00e800d01be 0x2fc01580a5012d) (w 0x1cd2015c01d001a 0x1442c981dd0966 0xac02a40518016 0x10602086a88057)) (q (w 0x7c3d182f10f11 0xac0c3800f0c5a 0x740208551001a 0x9e01380348057) (w 0x1f22015c02b00a9 0x26c073847b05e2 0x20641758524806b 0x12f41d3862d0286)))))) (q (q (q (q (q (w 0x10404bc4b9091a 0x215a05fc01d0056 0x40c576800308ce 0x2fc006844508d2) (w 0x2c0c3801d0056 0x1294573400380aa 0x2e945798ae31726 0x2fe30489228057)) (q (w 0x340d180510245 0xfda06fc003003a 0x11f407c83ab0086 0x4f409c80d50f36) (w 0x19240c3803507b6 0x19cc20b87550ca6 0x15c404d80e70d5e 0x1b0a01ac6990d0e))) (q (q (w 0xcec01a4043868e 0x179c073809b030e 0xd63aa86530c92 0x15204dc08b0295) (w 0x740d7800b006a 0x3400180a701be 0x2140468286806b 0x8ac011805d0056)) (q (w 0x154357867300a6 0x33c077808e8057 0x74c04580d0810b 0x8b40218085016a) (w 0x1a64343800b0056 0x37c006803500aa 0x136c36a402b8006 0x25c23284690d6a)))) (q (q (q (w 0x1040158035803a 0x4fc03e402b803a 0x124018809b051e 0x1d542f3802b0456) (w 0x2c0b140438006 0x10c015808901a2 0x222c07c40038006 0x2c0c3802701c6)) (q (w 0x1a1c021822d0006 0x7435786990cce 0x10402a802b0212 0x740208035003a) (w 0x1d741ed82c48007 0x13ea00ecb310f3a 0x7418583590176 0xc00684c90342))) (q (q (w 0x340288182803b 0x1b3200ec055003a 0xf4064402785e2 0x23b2015c4c90006) (w 0x2f4316846312ce 0x1ecc37387070f72 0x36c0b3893a806b 0xd40d4800d0656)) (q (w 0x1c00581870db6 0x184434f86730056 0x13242e885350d5e 0x15400e81af0006) (w 0x17401184dc800f 0x5bc4d1822b003b 0x1c029809900aa 0x3f435a402b8006))))) (q (q (q (q (w 0x268c0b3801a806b 0xc26485d10c22 0x1b6c0c3802b045a 0x2ac05880348087) (w 0x41c04a824f019e 0xc021815b01fe 0x1e02a80070056 0x372015c0670eb1)) (q (w 0x1dc075800d05e2 0x61c02087b30d8e 0x114003c055000e 0x1240188080806b) (w 0x640ce40438006 0x10c38386d50d6e 0xd4003800302b2 0x2744c9869a8033))) (q (q (w 0x42402480310012 0x194c0c3822b0013 0x64264803d0eaa 0x1b1a00cc0070006) (w 0x124082403d8082 0x10401e87070146 0x15401a80070032 0x6ac5de889c800f)) (q (w 0x1c04c80b70256 0x2b401e40198006 0x30c01480e50656 0x240c27a8091011e) (w 0x2dc01b805b0992 0xa600180070032 0xa40e980a30079 0xc0038019016e)))) (q (q (q (w 0x14ec2aa400780aa 0x202c1ed87a50f4e 0x14d433c802b01ae 0x2cc410384fd0616) (w 0x5cc27a84fb001a 0xc050817902a6 0x166413740198992 0x3040118619160a)) (q (w 0x26d438386e70d8e 0x8400180070346 0x1c1417880fa8043 0x3407083cb0286) (w 0x61c3168021018e 0x50420d80190192 0xdc00180070992 0x6c0154019808a))) (q (q (w 0x264510401b845a 0x362014c0a10172 0x1b1a015c04f014a 0xae003802b0346) (w 0x7400dc01b00a5 0x61c2e8861102ce 0x1c141788142806b 0xd401bc7010e0e)) (q (w 0x5bc006802b0656 0xa40c3800b0992 0xd600180070032 0x2438080bf0e09) (w 0x3401587550ca6 0xa40c380350212 0xba004c0030032 0x1ca437386c700c2)))))))) (q (q (q (q (q (q (w 0x1c01081a30306 0x61c011801a8043 0x841958167001a 0xdc00184c90016) (w 0x3401085d10c22 0x640148009030e 0x6e26480070006 0xaac2348a7b1649)) (q (w 0x3408087070daa 0x6401480090036 0x2602a8003000e 0x5404380af0209) (w 0x15c2d8838f130e 0xf342898b63004a 0x154264817f013e 0xfc36340158006))) (q (q (w 0x540af8a4d0146 0x1c00480550a1e 0xf2c35a40098006 0x1c03582a90dce) (w 0x1b540018009016e 0x2dc003806b0552 0x2bea001c0030012 0x1c1a003c6950ec6)) (q (w 0x24c3694009825e 0x20f40e6806f0de6 0x124416e40158006 0xa64476820d0f46) (w 0x213400a87cd0072 0x1f8410780170e76 0x19e4001853b1486 0x7c3c840158a6a)))) (q (q (q (w 0xa640544019895a 0x5400c87cd0f12 0x8ac007853b101e 0x1c1078011002e) (w 0x210c2f181870db6 0x14d435786990cf2 0xa4c13a40078006 0xf2c38640158462)) (q (w 0xc0b88637144a 0x6e0a187b28033 0xa5c11c80750366 0x540f5827b03de) (w 0x83c00b801915f6 0x1b6c0c3800301ae 0x1abc42185350cf2 0x18b400ac6990bc6))) (q (q (w 0xac40c74007800e 0x9ec14880d71662 0x1a642f1817104ea 0x66457d40198006) (w 0x13ac2868335062a 0x26da00fc171112a 0x10fc22086510616 0x32c06b8b310562)) (q (w 0x2cc2010c00302e2 0x13b440584fd0bf2 0x1b3440d86af0cce 0x18bc00f84c30ade) (w 0xa4434485dd0cd2 0x6413c81470472 0x153402383030042 0x178c35786670b46))))) (q (q (q (q (w 0x1d403781710d32 0x66001807100f2 0x143200fc2ed1079 0x221c26182990326) (w 0x19a407580190a9a 0x8e400f80790d12 0x5c413c827b028e 0x199c0c386db01ae)) (q (w 0xc34c85e30d5e 0x3b2003c0070166 0x6cc3d94019819a 0x1d4075829700b2) (w 0x11ec57d801900de 0x3740b887cf107a 0x19240c380d70166 0x1a1c2b885e30eaa))) (q (q (w 0x3400580030d32 0x7e36d800704a6 0x178c010c2ed15f5 0xc05981710d32) (w 0x7e00f86db030e 0x1bac00a83ff070d 0x7c3d886cb0f96 0xa5c0d9800e804b)) (q (w 0x2bec00c8075002a 0x61c34c85e304a6 0x20f43e78171000e 0x19e400b86db004a) (w 0x18b4001801f0a6a 0x840c34007803e 0x1c34c85e30db6 0xc36d802502e2)))) (q (q (q (w 0xa9c0c0806a800f 0x1c141e586c4801f 0x5e154806a802b 0x1e7400cc2f10f65) (w 0x1c02010c1870f0a 0x203c17883a707f2 0x19e431680150036 0x3401081870a6a)) (q (w 0xbc437640158006 0x1b1200dc1870dca 0x61c00d83ff004e 0x3401080150456) (w 0x8400a822b009a 0x640754015801a 0x66006818701ba 0xf3c25d80d30979))) (q (q (w 0x1d5432486530032 0x54354800d01ba 0x20c0024015830e 0x202c18584c901ea) (w 0x1b1c00a86db01ae 0x61c001879d07b6 0x3140044005801a 0x1ca400980610062)) (q (w 0x5c032801d02ba 0x14016800f0552 0x1b9c38386c7002a 0x3e17482dc8013) (w 0x118c2c0820d041e 0x15c43d985870a76 0x181433c86870022 0x1ed42e885350d32)))))) (q (q (q (q (q (w 0xc3ce80090f72 0x8aa004c00d0016 0x164a009c01500be 0x35c34c803b088a) (w 0x17c00681870db6 0x660048013002a 0x49435a8033083d 0x82c0658445077e)) (q (w 0xc6c405814d00f6 0x1d5432480150616 0x3a00dc18707b6 0x23b42318371041a) (w 0x1e94107880f0a76 0x1a7c33c87a70f56 0x174430280110a6a 0x2c34c86870ae2))) (q (q (w 0x10740118132801f 0x6c10584150b36 0x8600a805f0636 0x88c17e83b712b5) (w 0x84080859a8047 0x132400780230036 0x4c02f800d0006 0x2c00a806d0012)) (q (w 0x18420740098032 0x6609a812d02ba 0x2dca003c009000d 0xaa400b80650032) (w 0x540018007005a 0x1b9c38386c70012 0x1c09487b8800f 0x1a4433c87b10f6a)))) (q (q (q (w 0x1a1c2b885350d3e 0x1814008800b0d32 0x340c380090ba2 0x3c00140078006) (w 0x129c2468a008013 0x194c3248593088a 0x2431e81870eaa 0x54003805f0026)) (q (w 0x1cc0ab4007801a 0x66c1e68063070a 0x2c645b489490a26 0x35402540098782) (w 0x1924405894f029a 0x1a4000400f8eaa 0xe8c4ad801d02ba 0x1244007830b09f6))) (q (q (w 0x134c1ab852b091e 0x118432984c10292 0x1b9c38387550e76 0x161c0c383db1632) (w 0x37400281ad0f66 0xf0400487b9001a 0x1c1c00380150d52 0x1c00f80018dce)) (q (w 0x2da40b58016800b 0x3a406e40098782 0x1400487b9001a 0x61c00186e70002) (w 0x600386a9002a 0x23441ed834f0a89 0x123424c833f01ba 0x17c25d86d508e2))))) (q (w 0xf04000807f1066 0x1c0c3800b0d52 0x55002a 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h15 h16 h31 h32 h55 h59 h61 h62 h79 h95 h96 h97 h117 h123 h125 h126
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u14 := (R u32 (R u16 (R u15 Z780 15) 16) 32)
  have u12 := (R u32 (R u16 (R u15 Z783 15) 16) 32)
  have u8 := (R u32 (R u16 (R u15 Z785 15) 16) 32)
  have u48 := (R u32 (R u16 (R u15 Z787 15) 16) 32)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u64 := (R u63 (R u62 (R u32 Z3268 32) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2523580 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z1179 u95 95) u119 119),Z2117,Z3538⟩,⟨Z332,Z1375,Z2307,Z3832⟩,⟨(R Z614 u80 80),(R u98 Z1737 98),Z2653,(R Z3949 u14 14)⟩,⟨Z952,(R u98 Z1943 98),(R u125 Z2957 125),Z4103⟩⟩,⟨⟨(R u65 Z125 65),Z1227,Z2170,Z3619⟩,⟨(R Z405 u80 80),Z1423,Z2370,Z3874⟩,⟨(R Z666 u79 79),Z1781,Z2694,Z3996⟩,⟨(R u82 Z1000 82),(R (R Z2008 u111 111) u119 119),(R Z3017 u126 126),Z4126⟩⟩,⟨⟨Z194,Z1264,(R (R Z2221 u111 111) u123 123),Z3704⟩,⟨Z491,(R (R Z1470 u31 31) u61 61),Z2488,(R Z3906 u8 8)⟩,⟨(R (R u15 Z750 15) u31 31),(R u98 Z1828 98),(R u62 Z2767 62),Z4018⟩,⟨Z1052,Z2047,(R u127 (R u125 Z3163 125) 127),Z4147⟩⟩,⟨⟨Z275,(R u82 Z1323 82),Z2262,Z3774⟩,⟨Z547,Z1532,(R u98 (R u82 Z2587 82) 98),(R Z3928 u12 12)⟩,⟨(R u82 Z912 82),Z1882,(R (R Z2909 u119 119) u128 128),(R Z4045 u117 117)⟩,⟨(R u82 Z1121 82),Z2086,Z3328,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u32 Z1184 32),(R u34 Z2134 34),Z3559⟩,⟨Z345,(R (R Z1390 u95 95) u123 123),(R u125 Z2321 125),Z3840⟩,⟨Z618,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2665,(R Z3953 u14 14)⟩,⟨Z963,Z1955,Z2968,Z4108⟩⟩,⟨⟨(R u65 Z129 65),(R Z1233 u96 96),Z2185,Z3639⟩,⟨(R u65 Z437 65),Z1430,(R u63 Z2396 63),Z3881⟩,⟨Z707,Z1792,Z2699,(R Z4000 u48 48)⟩,⟨(R u82 Z1010 82),Z2014,Z3091,Z4130⟩⟩,⟨⟨(R u1 Z213 1),Z1273,Z2231,Z3722⟩,⟨(R Z510 u66 66),(R u125 Z1482 125),Z2513,(R Z3911 u8 8)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1838 98),(R (R Z2801 u117 117) u126 126),(R Z4025 u48 48)⟩,⟨(R Z1074 u117 117),Z2054,(R (R u62 (R Z3198 u61 61) 62) u64 64),(R Z4153 u117 117)⟩⟩,⟨⟨Z288,(R u82 Z1331 82),Z2268,Z3799⟩,⟨(R Z559 u79 79),(R u32 (R u16 Z1618 16) 32),(R (R Z2615 u55 55) u59 59),(R Z3933 u12 12)⟩,⟨Z922,(R (R Z1904 u97 97) u117 117),Z2920,(R Z4056 u48 48)⟩,⟨Z1141,Z2093,Z3339,Z1141⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u32 Z1197 32),(R u98 Z2152 98),Z3579⟩,⟨Z391,Z1394,(R u62 Z2337 62),Z3858⟩,⟨(R u15 Z633 15),Z1763,Z2679,(R Z3957 u14 14)⟩,⟨(R u18 Z971 18),(R Z1979 u55 55),(R u62 Z2978 62),Z4112⟩⟩,⟨⟨Z174,Z1239,(R Z2196 u59 59),Z3661⟩,⟨(R u65 Z446 65),(R Z1442 u96 96),(R u63 (R u15 Z2402 15) 63),Z3885⟩,⟨(R Z719 u80 80),Z1799,(R (R Z2721 u55 55) u61 61),Z4006⟩,⟨Z1025,Z2039,(R (R Z3096 u59 59) u64 64),(R Z4135 u48 48)⟩⟩,⟨⟨(R u65 Z227 65),Z1286,Z2253,Z3737⟩,⟨Z528,Z1500,Z2541,(R Z3915 u8 8)⟩,⟨(R u82 (R u65 Z866 65) 82),Z1854,Z2878,Z4030⟩,⟨(R u82 Z1103 82),Z2060,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),(R Z4160 u117 117)⟩⟩,⟨⟨(R u15 Z314 15),Z1341,Z2273,Z3805⟩,⟨Z595,(R u34 (R u1 Z1663 1) 34),Z2630,(R Z3937 u12 12)⟩,⟨Z935,(R u34 Z1916 34),(R (R Z2933 u59 59) u61 61),(R Z4060 u117 117)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2103,Z3467,(R (R Z1155 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1214,(R u98 Z2160 98),Z3595⟩,⟨(R Z400 u80 80),(R u32 Z1401 32),Z2359,Z3862⟩,⟨Z652,Z1777,Z2690,Z3985⟩,⟨(R u18 Z985 18),Z1991,Z3007,Z4117⟩⟩,⟨⟨Z185,Z1251,Z2211,Z3684⟩,⟨(R u65 Z452 65),Z1453,(R (R (R Z2484 u80 80) u111 111) u128 128),(R Z3899 u8 8)⟩,⟨(R u16 (R u15 Z725 15) 16),(R u34 Z1811 34),Z2753,Z4010⟩,⟨Z1038,Z2043,(R (R Z3120 u123 123) u128 128),(R Z4139 u48 48)⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1299 18),Z2257,Z3749⟩,⟨Z532,(R u62 Z1507 62),(R u34 (R u18 Z2561 18) 34),(R Z3922 u12 12)⟩,⟨(R u82 Z906 82),Z1874,(R (R Z2884 u55 55) u64 64),Z4038⟩,⟨(R u82 Z1114 82),Z2067,Z3321,(R u82 Z1114 82)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z1366 u31 31) u59 59),(R Z2297 u61 61),Z3826⟩,⟨Z606,(R u34 Z1719 34),(R (R Z2645 u119 119) u123 123),(R Z3943 u14 14)⟩,⟨Z941,(R u98 Z1936 98),(R u125 Z2944 125),Z4088⟩,⟨Z1167,(R Z2112 u97 97),Z3495,Z1167⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1180 u95 95) u119 119),(R u34 Z2119 34),Z3540⟩,⟨Z333,Z1381,(R u125 Z2308 125),Z3833⟩,⟨Z615,(R u98 Z1739 98),Z2655,(R Z3950 u14 14)⟩,⟨Z960,(R u98 Z1944 98),(R Z2962 u123 123),Z4104⟩⟩,⟨⟨(R u65 Z126 65),(R Z1229 u96 96),Z2172,Z3620⟩,⟨Z406,Z1424,(R Z2376 u126 126),Z3875⟩,⟨(R Z667 u79 79),Z1789,Z2695,Z3997⟩,⟨(R u82 Z1007 82),(R (R Z2009 u111 111) u119 119),Z3071,Z4127⟩⟩,⟨⟨(R u1 Z205 1),Z1265,(R (R Z2222 u111 111) u123 123),Z3706⟩,⟨Z497,(R (R Z1471 u31 31) u61 61),Z2499,(R Z3907 u8 8)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1829 98),(R u62 Z2768 62),Z4022⟩,⟨Z1057,Z2051,(R u127 (R u125 Z3166 125) 127),Z4148⟩⟩,⟨⟨Z277,(R u82 Z1325 82),Z2265,Z3784⟩,⟨Z548,Z1534,Z2594,(R Z3929 u12 12)⟩,⟨(R u82 Z914 82),Z1887,(R (R Z2910 u119 119) u128 128),Z4046⟩,⟨Z1129,Z2088,Z3333,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u32 Z1187 32),(R u98 Z2145 98),Z3574⟩,⟨(R Z347 u79 79),(R Z1391 u123 123),(R Z2324 u111 111),Z3848⟩,⟨(R u15 Z630 15),Z1746,Z2671,(R Z3954 u14 14)⟩,⟨Z964,Z1958,(R u62 Z2971 62),(R Z4109 u117 117)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1234 u96 96),(R Z2191 u59 59),Z3641⟩,⟨(R u65 Z440 65),Z1436,(R u63 (R u15 Z2398 15) 63),Z3882⟩,⟨Z715,(R Z1794 u97 97),Z2706,Z4002⟩,⟨(R u82 Z1011 82),Z2017,(R (R Z3092 u59 59) u64 64),Z4131⟩⟩,⟨⟨(R u65 Z221 65),Z1274,(R (R Z2245 u12 12) u48 48),Z3732⟩,⟨Z512,(R u125 Z1492 125),(R (R Z2537 u97 97) u117 117),(R Z3912 u8 8)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1839 98),(R (R Z2804 u117 117) u126 126),Z4027⟩,⟨(R u18 Z1083 18),Z2055,(R (R u62 (R Z3199 u61 61) 62) u64 64),Z4154⟩⟩,⟨⟨(R Z296 u66 66),(R u82 Z1332 82),Z2269,Z3800⟩,⟨(R Z560 u79 79),(R u32 (R u16 Z1620 16) 32),(R (R Z2616 u55 55) u59 59),(R Z3934 u12 12)⟩,⟨Z924,Z1905,Z2921,Z4057⟩,⟨(R (R Z1151 u31 31) u55 55),Z2094,Z3341,(R (R Z1151 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u32 Z1200 32),(R u98 Z2154 98),Z3591⟩,⟨Z392,(R u32 Z1395 32),(R (R Z2351 u14 14) u48 48),Z3859⟩,⟨(R u15 Z634 15),Z1764,Z2680,(R Z3958 u14 14)⟩,⟨(R u18 Z972 18),(R Z1982 u55 55),Z2989,Z4114⟩⟩,⟨⟨Z175,Z1242,Z2198,Z3670⟩,⟨(R u65 Z447 65),(R Z1446 u96 96),Z2472,Z3886⟩,⟨(R Z720 u80 80),(R u34 Z1801 34),(R (R Z2722 u55 55) u61 61),(R Z4007 u117 117)⟩,⟨Z1027,Z2040,Z3117,(R (R Z4136 u48 48) u117 117)⟩⟩,⟨⟨(R u65 Z231 65),Z1288,Z2254,Z3739⟩,⟨(R u15 Z529 15),(R u32 Z1501 32),(R u34 (R u18 Z2551 18) 34),(R Z3916 u8 8)⟩,⟨(R u18 (R Z900 u2 2) 18),Z1866,(R (R Z2880 u55 55) u64 64),Z4031⟩,⟨(R u82 Z1107 82),Z2063,Z3317,Z4162⟩⟩,⟨⟨(R u15 Z315 15),Z1343,Z2276,Z3806⟩,⟨Z599,(R u34 (R u1 Z1666 1) 34),(R (R Z2641 u119 119) u123 123),(R Z3938 u12 12)⟩,⟨Z936,(R u34 Z1917 34),(R (R Z2934 u59 59) u61 61),Z4061⟩,⟨Z1156,Z2106,Z3488,Z1156⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1215,(R u98 Z2161 98),Z3596⟩,⟨(R Z401 u80 80),Z1403,Z2362,Z3866⟩,⟨Z653,Z1778,Z2691,Z3986⟩,⟨(R u82 Z997 82),Z1997,(R Z3012 u126 126),(R Z4119 u117 117)⟩⟩,⟨⟨Z186,Z1259,(R (R Z2217 u111 111) u123 123),Z3686⟩,⟨Z455,Z1455,(R (R (R Z2485 u80 80) u111 111) u128 128),(R Z3900 u8 8)⟩,⟨(R u16 (R u15 Z726 15) 16),(R u34 Z1813 34),(R u62 Z2755 62),Z4012⟩,⟨Z1039,Z2044,(R Z3121 u123 123),Z4142⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1303 18),Z2258,Z3756⟩,⟨Z541,(R u62 Z1509 62),(R u98 (R u82 Z2577 82) 98),(R Z3923 u12 12)⟩,⟨(R u82 Z907 82),Z1875,Z2904,Z4040⟩,⟨(R u82 Z1115 82),Z2076,Z3324,(R u82 Z1115 82)⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z1367 u31 31) u59 59),(R Z2299 u61 61),Z3828⟩,⟨Z611,(R u34 (R Z1729 u2 2) 34),(R (R Z2646 u119 119) u123 123),(R Z3944 u14 14)⟩,⟨Z948,(R u98 Z1937 98),(R u125 Z2945 125),(R Z4093 u117 117)⟩,⟨(R Z1176 u95 95),(R Z2114 u97 97),Z3496,(R Z1176 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1181 u95 95) u119 119),(R u34 Z2122 34),Z3543⟩,⟨Z336,(R Z1388 u95 95),(R u125 Z2310 125),Z3835⟩,⟨(R Z616 u80 80),(R u98 Z1740 98),Z2656,(R Z3951 u14 14)⟩,⟨Z961,(R u98 Z1948 98),Z2965,(R Z4105 u48 48)⟩⟩,⟨⟨(R u65 Z127 65),(R Z1230 u96 96),Z2174,Z3632⟩,⟨(R u1 Z424 1),Z1428,(R Z2380 u126 126),Z3876⟩,⟨(R Z668 u79 79),Z1790,Z2696,Z3998⟩,⟨(R u82 Z1008 82),(R (R Z2010 u111 111) u119 119),Z3086,(R Z4128 u117 117)⟩⟩,⟨⟨(R u1 Z206 1),Z1267,Z2223,Z3718⟩,⟨Z498,(R (R Z1473 u31 31) u61 61),Z2511,(R Z3908 u8 8)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1836 98),Z2795,Z4023⟩,⟨Z1063,Z2052,(R u62 Z3194 62),Z4149⟩⟩,⟨⟨Z282,(R u82 Z1328 82),Z2266,Z3787⟩,⟨Z554,(R (R Z1548 u96 96) u126 126),Z2604,(R Z3930 u12 12)⟩,⟨(R u82 (R Z916 u66 66) 82),Z1893,(R Z2911 u128 128),Z4053⟩,⟨Z1130,Z2089,Z3335,Z1130⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1189,(R u98 Z2148 98),Z3575⟩,⟨Z380,(R (R Z1392 u95 95) u123 123),Z2329,Z3849⟩,⟨(R u15 Z631 15),Z1751,Z2673,(R Z3955 u14 14)⟩,⟨Z966,Z1969,(R u62 Z2972 62),Z4110⟩⟩,⟨⟨Z139,Z1235,(R Z2193 u59 59),Z3642⟩,⟨(R u65 Z441 65),Z1440,(R u63 Z2399 63),Z3883⟩,⟨Z716,(R Z1795 u97 97),Z2710,Z4004⟩,⟨Z1021,(R (R Z2033 u8 8) u48 48),(R (R Z3093 u59 59) u64 64),(R Z4133 u48 48)⟩⟩,⟨⟨(R u65 Z225 65),Z1277,Z2250,Z3733⟩,⟨(R u15 Z524 15),(R u125 Z1493 125),(R Z2538 u97 97),(R (R Z3913 u8 8) u117 117)⟩,⟨(R u82 (R u65 Z862 65) 82),Z1850,Z2859,Z4028⟩,⟨(R u18 Z1087 18),Z2056,(R (R u62 (R Z3200 u61 61) 62) u64 64),Z4156⟩⟩,⟨⟨(R Z298 u66 66),(R u82 Z1334 82),Z2270,Z3801⟩,⟨(R Z564 u79 79),(R u32 (R u16 Z1623 16) 32),(R (R Z2619 u55 55) u59 59),(R (R Z3935 u12 12) u117 117)⟩,⟨Z926,(R u34 Z1906 34),Z2922,Z4058⟩,⟨(R (R Z1153 u31 31) u55 55),Z2097,Z3385,(R (R Z1153 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1211,(R u98 Z2157 98),Z3593⟩,⟨Z395,Z1398,Z2356,Z3860⟩,⟨Z650,Z1768,Z2681,(R Z3959 u14 14)⟩,⟨(R u18 Z974 18),(R Z1983 u55 55),Z2994,(R Z4115 u48 48)⟩⟩,⟨⟨Z176,Z1247,Z2200,Z3680⟩,⟨(R u65 Z449 65),Z1447,(R (R Z2482 u111 111) u128 128),(R (R Z3895 u8 8) u12 12)⟩,⟨(R Z721 u80 80),(R u34 Z1802 34),(R (R Z2724 u55 55) u61 61),(R Z4008 u117 117)⟩,⟨Z1032,Z2041,(R (R Z3118 u123 123) u128 128),(R Z4137 u48 48)⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z1293 18),Z2255,Z3741⟩,⟨(R u15 Z530 15),(R u32 Z1502 32),(R u34 (R u18 Z2557 18) 34),(R (R Z3918 u12 12) u14 14)⟩,⟨(R u82 Z901 82),Z1867,(R (R Z2881 u55 55) u64 64),Z4032⟩,⟨(R u82 Z1109 82),Z2064,Z3318,Z4163⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z1363 u31 31) u59 59),Z2281,Z3808⟩,⟨Z600,(R u34 (R u1 Z1668 1) 34),(R (R Z2642 u119 119) u123 123),(R Z3941 u14 14)⟩,⟨Z937,(R u34 Z1922 34),(R (R Z2935 u59 59) u61 61),Z4063⟩,⟨Z1158,Z2109,Z3489,Z1158⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1218,(R u98 Z2163 98),Z3613⟩,⟨(R Z403 u80 80),(R u32 Z1407 32),Z2364,Z3868⟩,⟨Z654,Z1779,Z2692,Z3993⟩,⟨(R u82 Z998 82),(R (R Z2005 u111 111) u119 119),(R Z3013 u126 126),(R Z4124 u48 48)⟩⟩,⟨⟨(R Z190 u66 66),Z1260,(R Z2218 u111 111),Z3691⟩,⟨Z486,Z1464,(R (R (R Z2486 u80 80) u111 111) u128 128),(R Z3901 u8 8)⟩,⟨(R u16 (R u15 Z729 15) 16),(R u98 Z1826 98),Z2756,Z4013⟩,⟨Z1043,Z2045,(R (R Z3122 u123 123) u128 128),(R Z4144 u117 117)⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1316 82),Z2259,Z3763⟩,⟨Z542,(R u62 (R u32 Z1513 32) 62),(R u98 (R u82 Z2583 82) 98),(R Z3924 u12 12)⟩,⟨(R u82 Z909 82),Z1877,(R (R Z2906 u119 119) u128 128),(R Z4041 u48 48)⟩,⟨(R u82 Z1119 82),Z2077,Z3325,(R u82 Z1119 82)⟩⟩,⟨⟨Z329,Z1369,(R Z2300 u61 61),Z3829⟩,⟨(R Z612 u80 80),(R u98 Z1735 98),Z2647,(R Z3945 u14 14)⟩,⟨Z950,(R u98 Z1938 98),(R u125 Z2955 125),Z4095⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2115 u97 97),Z3500,(R (R Z1177 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1182,(R u34 Z2128 34),Z3553⟩,⟨Z342,(R (R Z1389 u95 95) u123 123),(R u125 Z2319 125),Z3837⟩,⟨(R Z617 u80 80),(R u98 Z1742 98),Z2664,(R (R Z3952 u14 14) u48 48)⟩,⟨Z962,(R u98 Z1949 98),(R u62 Z2966 62),Z4107⟩⟩,⟨⟨(R u65 Z128 65),(R Z1232 u96 96),Z2179,Z3635⟩,⟨(R u1 Z426 1),Z1429,(R u63 Z2394 63),Z3880⟩,⟨(R Z670 u79 79),Z1791,Z2697,(R Z3999 u48 48)⟩,⟨(R u82 Z1009 82),Z2011,Z3087,Z4129⟩⟩,⟨⟨(R u1 Z211 1),Z1271,Z2226,Z3719⟩,⟨(R Z509 u66 66),(R u125 Z1480 125),Z2512,(R (R Z3909 u8 8) u48 48)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1837 98),(R (R Z2800 u117 117) u126 126),Z4024⟩,⟨(R Z1072 u117 117),Z2053,(R u62 Z3195 62),Z4150⟩⟩,⟨⟨Z287,(R u82 Z1329 82),Z2267,Z3789⟩,⟨Z558,(R u32 Z1617 32),Z2610,(R (R Z3931 u12 12) u48 48)⟩,⟨Z917,(R (R Z1903 u97 97) u117 117),Z2912,Z4055⟩,⟨Z1135,Z2091,Z3337,Z1135⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u32 Z1191 32),(R u98 Z2151 98),Z3578⟩,⟨Z385,(R (R Z1393 u95 95) u123 123),(R u62 Z2335 62),Z3854⟩,⟨(R u15 Z632 15),Z1754,Z2678,(R (R Z3956 u14 14) u117 117)⟩,⟨Z967,Z1971,(R u62 Z2977 62),Z4111⟩⟩,⟨⟨Z172,Z1236,(R Z2195 u59 59),Z3651⟩,⟨(R u65 Z443 65),(R Z1441 u96 96),(R u63 (R u15 Z2401 15) 63),Z3884⟩,⟨(R Z718 u80 80),(R Z1796 u97 97),Z2719,Z4005⟩,⟨Z1023,(R (R Z2037 u8 8) u48 48),(R (R Z3094 u59 59) u64 64),(R Z4134 u48 48)⟩⟩,⟨⟨(R u65 Z226 65),Z1285,Z2252,Z3735⟩,⟨(R u15 Z525 15),(R Z1494 u95 95),(R (R Z2539 u97 97) u117 117),(R Z3914 u8 8)⟩,⟨(R u82 (R u65 Z864 65) 82),Z1852,Z2872,(R Z4029 u117 117)⟩,⟨(R u18 Z1094 18),Z2057,(R (R u62 (R Z3201 u61 61) 62) u64 64),(R Z4158 u117 117)⟩⟩,⟨⟨Z300,Z1337,Z2271,Z3803⟩,⟨Z593,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R Z2620 u55 55) u59 59),(R Z3936 u12 12)⟩,⟨Z934,(R u34 Z1910 34),Z2932,Z4059⟩,⟨(R (R Z1154 u31 31) u55 55),Z2102,Z3465,(R (R Z1154 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1212,(R u98 Z2158 98),Z3594⟩,⟨Z398,(R u32 Z1399 32),Z2357,Z3861⟩,⟨Z651,Z1769,Z2682,Z3984⟩,⟨(R u18 Z981 18),(R Z1984 u55 55),Z2995,Z4116⟩⟩,⟨⟨Z184,Z1248,Z2205,Z3682⟩,⟨(R u65 Z450 65),Z1452,(R (R Z2483 u80 80) u111 111),(R (R Z3896 u8 8) u14 14)⟩,⟨(R Z723 u80 80),(R u34 Z1810 34),(R (R Z2726 u55 55) u61 61),Z4009⟩,⟨Z1037,Z2042,(R (R Z3119 u123 123) u128 128),(R Z4138 u48 48)⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1297 18),Z2256,Z3745⟩,⟨(R u15 Z531 15),(R u62 (R u32 Z1504 32) 62),(R u34 (R u18 Z2560 18) 34),(R Z3921 u12 12)⟩,⟨(R u82 Z903 82),Z1872,(R (R Z2883 u55 55) u64 64),Z4034⟩,⟨(R u82 Z1113 82),Z2065,Z3319,(R u82 Z1113 82)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z1364 u31 31) u59 59),Z2294,Z3809⟩,⟨Z605,(R u34 (R u1 Z1669 1) 34),(R Z2644 u123 123),(R Z3942 u14 14)⟩,⟨Z940,(R u98 Z1932 98),(R (R Z2938 u59 59) u61 61),(R Z4085 u48 48)⟩,⟨Z1161,(R Z2111 u97 97),Z3493,Z1161⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1224,Z2166,Z3614⟩,⟨(R Z404 u80 80),(R u32 Z1412 32),Z2368,Z3873⟩,⟨Z664,Z1780,Z2693,Z3994⟩,⟨(R u82 Z999 82),(R Z2006 u111 111),(R Z3016 u126 126),Z4125⟩⟩,⟨⟨(R Z191 u66 66),Z1262,(R (R Z2219 u111 111) u123 123),Z3696⟩,⟨Z489,(R (R Z1469 u31 31) u61 61),(R (R Z2487 u80 80) u128 128),(R Z3902 u8 8)⟩,⟨(R u15 Z735 15),(R u98 Z1827 98),(R u62 Z2762 62),Z4014⟩,⟨Z1051,Z2046,(R u127 (R u125 Z3162 125) 127),Z4146⟩⟩,⟨⟨Z244,(R u82 Z1319 82),Z2261,Z3773⟩,⟨Z546,(R u62 (R u32 Z1515 32) 62),(R u98 (R u82 Z2586 82) 98),(R Z3926 u12 12)⟩,⟨(R u82 Z910 82),Z1880,(R (R Z2907 u119 119) u128 128),Z4043⟩,⟨(R u82 Z1120 82),Z2080,Z3327,(R u82 Z1120 82)⟩⟩,⟨⟨Z330,Z1370,(R Z2302 u61 61),Z3830⟩,⟨(R Z613 u80 80),(R u98 Z1736 98),Z2652,(R Z3947 u14 14)⟩,⟨Z951,(R u98 Z1942 98),(R u125 Z2956 125),Z4099⟩,⟨(R Z1178 u119 119),(R Z2116 u97 97),Z3536,(R Z1178 u119 119)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
