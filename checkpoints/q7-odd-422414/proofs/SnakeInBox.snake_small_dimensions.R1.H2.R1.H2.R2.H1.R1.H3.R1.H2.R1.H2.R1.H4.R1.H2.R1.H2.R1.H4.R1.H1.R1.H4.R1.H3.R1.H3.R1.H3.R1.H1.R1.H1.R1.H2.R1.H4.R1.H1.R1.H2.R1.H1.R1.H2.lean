import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s2404215 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 15369502784) (lf 90119) (lf 90119)) (lf 12550758539) (lf 1712329) (lf 2048222)) (node (lf 96216999387275) (lf 3691405331) (lf 66526426882073) (lf 3350935)) (node (lf 819738705199775878) (lf 1126002723126591642) (lf 123709890896033) (lf 3449251)) (node (lf 53330676293657) (lf 1035945575462789254) (lf 1941677) (lf 12482723870))) (node (node (node (lf 10134560903) (lf 15369764960) (lf 10134560903) (lf 10134560903)) (lf 12685025453) (lf 5839151123) (lf 3244301)) (node (lf 7674638256168252850312) (lf 12148170901) (lf 123709622493337) (lf 3342667)) (node (lf 972865490711134356) (lf 106115557187765) (lf 1892455) (lf 10939924496)) (node (lf 1859747) (lf 15638143177) (lf 7852417075) (lf 12885426211))) (node (node (lf 900812294652502150) (lf 97318524510351) (lf 16443416787) (lf 3440927)) (node (lf 14161240211) (lf 12282380438) (lf 1810525) (lf 3375457)) (node (lf 3959644171) (lf 1441187618913386528) (lf 1908841) (lf 10939990040)) (node (lf 100616656707719) (lf 6241755149) (lf 1135043461982748852) (lf 105564793733166))) (node (node (lf 11476885643) (lf 11879702701) (lf 118211661586583) (lf 3162419)) (node (lf 47832447000599) (lf 94300641405253634983526424) (lf 123160135106764) (lf 3244397)) (node (lf 35736342749213) (lf 1876169) (lf 16846266571) (lf 11677319196)) (node (lf 11342766217) (lf 14966988943) (lf 16980598971) (lf 126456051843126)))) (node (node (node (node (lf 1335431) (lf 14362001475) (lf 1335431) (lf 1335431)) (lf 4094009387) (lf 1712273) (lf 3227907)) (node (lf 11745239183) (lf 100617462112403) (lf 66526963769369) (lf 3506497)) (node (lf 963870385950048390) (lf 35738222026781) (lf 1013431976446263456) (lf 3219847)) (node (lf 123708011454617) (lf 7047094345) (lf 16980484269) (lf 15033171998))) (node (node (node (lf 11208351879) (lf 15435874405) (lf 11208351879) (lf 11208351879)) (lf 15906218125) (lf 14228807826) (lf 3227925)) (node (lf 1812111379) (lf 16443154581) (lf 136904298930329) (lf 3408215)) (node (lf 1269787) (lf 139100906021037) (lf 6913024071) (lf 105562780467216)) (node (lf 1417385) (lf 1486229663507824650) (lf 203417436438578) (lf 14362632278))) (node (node (lf 1812062219) (lf 96768768688270) (lf 16443482325) (lf 3178789)) (node (lf 10182981059645284720658) (lf 66524279136309) (lf 6510321693) (lf 3514795)) (node (lf 102264984453258) (lf 12953551024) (lf 16712016103) (lf 105563317338136)) (node (lf 127005338427527) (lf 15906480331) (lf 66528305946681) (lf 11677769774))) (node (node (lf 24740957921293) (lf 12953460911) (lf 972895731106496662) (lf 3408183)) (node (lf 30238650327047) (lf 1414163272303001626) (lf 15101321431) (lf 3211631)) (node (lf 53328528793625) (lf 125358554317000) (lf 16846184619) (lf 548892)) (node (lf 1044931881915957384) (lf 114362766901390) (lf 1711436585663037532) (lf 12482797626)))) (node (node (node (node (lf 89070240874630) (lf 16912449603) (lf 89070240874630) (lf 89070240874630)) (lf 3288702989) (lf 15101206729) (lf 3350935)) (node (lf 1187857) (lf 837768498751226002) (lf 119311441764505) (lf 3195205)) (node (lf 84628054252196339615170568) (lf 68723570860061) (lf 827491) (lf 3441021)) (node (lf 123158188531856) (lf 7047028745) (lf 15906709681) (lf 16643981342))) (node (node (node (lf 13356032135) (lf 16912449637) (lf 13356032135) (lf 13356032135)) (lf 26941189316623) (lf 6241820755) (lf 3490073)) (node (lf 3422773267) (lf 31339772698647) (lf 9150562459341049888920) (lf 3211609)) (node (lf 2080612379) (lf 1135011022429913260) (lf 128108608643239) (lf 9664503824)) (node (lf 1876141) (lf 1679437) (lf 8121131093) (lf 15435874339))) (node (node (lf 5033385995) (lf 35737416622125) (lf 1761367) (lf 3309861)) (node (lf 116560313360530) (lf 66524279136297) (lf 8389369885) (lf 3260771)) (node (lf 17044242358287) (lf 581699) (lf 136904835915945) (lf 10201374744)) (node (lf 8486322021408760414342) (lf 15906611405) (lf 1693419987324829752) (lf 138550143057966))) (node (node (lf 112161729912970) (lf 11879686289) (lf 53332287348821) (lf 3211577)) (node (lf 84023517546404981246148614) (lf 103916399648923) (lf 1585320401323098192) (lf 3391859)) (node (lf 18143888220177) (lf 14430052551) (lf 129757540335786) (lf 1875996)) (node (lf 10994466657705893576714) (lf 1712209) (lf 139104664527069) (lf 15369453626)))) (node (node (node (node (lf 2617368583) (lf 126458199326806) (lf 2617368583) (lf 2617368583)) (lf 7315234829) (lf 1728595) (lf 3514795)) (node (lf 97317584773263) (lf 4094107701) (lf 136903762043081) (lf 3342661)) (node (lf 119307817394327) (lf 68723839311901) (lf 1876195) (lf 83572547584016)) (node (lf 811043) (lf 13490512009) (lf 15839592624) (lf 12214255651))) (node (node (node (lf 84122371432583) (lf 138555109113976) (lf 84122371432583) (lf 84122371432583)) (lf 3154468879) (lf 6241820693) (lf 3490077)) (node (lf 10403111059) (lf 1396146124410372118) (lf 190221686292554) (lf 3490139)) (node (lf 32437673615371) (lf 35738221944865) (lf 127558852821158) (lf 138548129792016)) (node (lf 56628540153895) (lf 6241787981) (lf 139104933028021) (lf 16912449571))) (node (node (lf 13624254603) (lf 35737416572945) (lf 1540278906820018198) (lf 3457327)) (node (lf 17044108140551) (lf 35737953443865) (lf 68725718491165) (lf 3178857)) (node (lf 1288046537603203086) (lf 630857) (lf 9150634525732254580904) (lf 138548666662936)) (node (lf 3288670217) (lf 14966989003) (lf 16712106200) (lf 117659958689846))) (node (node (lf 25840603766799) (lf 12953460881) (lf 66526963769431) (lf 3473723)) (node (lf 118207768879239) (lf 1126003273486450858) (lf 12986944727638820388896) (lf 3252619)) (node (lf 53328528777233) (lf 15503909063) (lf 68726792233005) (lf 286750)) (node (lf 12550774955) (lf 15101206733) (lf 1139548161054572732) (lf 12885450816))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 126456722931776) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 6862972516324592599178) (lf 14027399313) (lf 3162371)) (node (lf 9731956875) (lf 3959840787) (lf 66526963769429) (lf 3375425)) (node (lf 963853893275631750) (lf 1548349) (lf 1013431976714764496) (lf 3506553)) (node (lf 53330676293649) (lf 5436416071) (lf 16980484301) (lf 12885426206))) (node (node (node (lf 11208302727) (lf 126458870415456) (lf 11208302727) (lf 11208302727)) (lf 11879686285) (lf 679955) (lf 3244303)) (node (lf 7674638256168252833928) (lf 16443154611) (lf 136903762026649) (lf 3244369)) (node (lf 972861642219094152) (lf 106115557187757) (lf 7047274595) (lf 95667175669776)) (node (lf 10773348927599370633250) (lf 14564270217) (lf 6644457523) (lf 12886237248))) (node (node (lf 1138699) (lf 97318524477583) (lf 14832836821) (lf 3473695)) (node (lf 14161436819) (lf 12282282134) (lf 6510321749) (lf 3408225)) (node (lf 10403070090) (lf 1441187618644951072) (lf 66527500755017) (lf 95667712540696)) (node (lf 127005875314855) (lf 7315496973) (lf 1117027413064843444) (lf 11677491246))) (node (node (lf 13624369291) (lf 106114751783081) (lf 999917878962176198) (lf 3277107)) (node (lf 30238650327059) (lf 1531963) (lf 138553499295956) (lf 3309933)) (node (lf 53328528793629) (lf 1745101) (lf 16846266539) (lf 12214255644)) (node (lf 15637749927) (lf 14966939791) (lf 2056379) (lf 136351656640566)))) (node (node (node (node (lf 1204363) (lf 15033172035) (lf 1204363) (lf 1204363)) (lf 3020251149) (lf 15101206733) (lf 3260675)) (node (lf 11745222795) (lf 102816485367955) (lf 103972048106303450790821912) (lf 3522881)) (node (lf 1253401) (lf 68723839311931) (lf 1859683) (lf 3375485)) (node (lf 123708011454609) (lf 5436416009) (lf 843823) (lf 827422))) (node (node (node (lf 13355835527) (lf 15436914790) (lf 13355835527) (lf 13355835527)) (lf 1433647) (lf 14363025554) (lf 3277077)) (node (lf 3422724115) (lf 1098981675319574676) (lf 136903761928345) (lf 3424599)) (node (lf 17044376608787) (lf 139101174472885) (lf 6913024039) (lf 9664225296)) (node (lf 1482921) (lf 1679563) (lf 203416228479026) (lf 15033172003))) (node (node (lf 2885804043) (lf 96768768655502) (lf 14832803989) (lf 3195173)) (node (lf 10182981059645553156114) (lf 35737953558569) (lf 8389369941) (lf 3539297)) (node (lf 85835946946058649289785356) (lf 12953551008) (lf 15638257865) (lf 10201096216)) (node (lf 127005875298439) (lf 13758980237) (lf 1693419988130267224) (lf 15369355310))) (node (node (lf 42333143965709) (lf 11879702673) (lf 999917878962077846) (lf 3424567)) (node (lf 47830836371463) (lf 1414163272302936090) (lf 1843423) (lf 3285391)) (node (lf 35736342749201) (lf 1630279) (lf 16845988011) (lf 14362001436)) (node (lf 1400875) (lf 122059750981774) (lf 1711436585663037500) (lf 117660227125306)))) (node (node (node (node (lf 1006706695) (lf 123159664394326) (lf 1006706695) (lf 1006706695)) (lf 7315267629) (lf 123709085524113) (lf 3416479)) (node (lf 26939175854093) (lf 1482805) (lf 123709622509769) (lf 3227973)) (node (lf 84628054252200188107210760) (lf 68723839311925) (lf 860261) (lf 3506557)) (node (lf 1335331) (lf 14027399367) (lf 15906513073) (lf 16912449566))) (node (node (node (lf 7305658333200028598407) (lf 16913309820) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288719399) (lf 7852433491) (lf 3522841)) (node (lf 10134659219) (lf 1396146674501828646) (lf 9150593986187708924056) (lf 3359067)) (node (lf 3959660571) (lf 1135012671898681516) (lf 128108608413863) (lf 15369109520)) (node (lf 1876149) (lf 5436448843) (lf 8121131061) (lf 15436374118))) (node (node (lf 5033517067) (lf 35737416622121) (lf 1540279456911474758) (lf 3326245)) (node (lf 1237015) (lf 66524279136281) (lf 68725987057749) (lf 3309923)) (node (lf 1288047087694594070) (lf 614467) (lf 16712016073) (lf 15369175064)) (node (lf 1384489) (lf 14832738445) (lf 136905641238745) (lf 102266795671606))) (node (node (lf 1171471) (lf 106114751733905) (lf 66526426882133) (lf 3359035)) (node (lf 100615582834835) (lf 138001394393267) (lf 1585320401323098144) (lf 3424627)) (node (lf 35736342732825) (lf 15503794375) (lf 137454792818858) (lf 15435874332)) (node (lf 102816082665643) (lf 53331750395921) (lf 139104664527037) (lf 126456320278586)))) (node (node (node (node (lf 2617434119) (lf 136353804124246) (lf 2617434119) (lf 2617434119)) (lf 11879686315) (lf 5839167571) (lf 3547567)) (node (lf 7674566190327676371080) (lf 7852204085) (lf 119311441666201) (lf 3211591)) (node (lf 119307280507017) (lf 68723570810909) (lf 1908965) (lf 9663905808)) (node (lf 1368227) (lf 14564335817) (lf 15839396016) (lf 12215148598))) (node (node (lf 92919001391241) (lf 3154436111) (lf 7852433429) (lf 3522845)) (node (lf 12013723795) (lf 100617327796375) (lf 190221686292506) (lf 3539291)) (node (lf 2080595979) (lf 35737953509409) (lf 1044962122311188646) (lf 10200776728)) (node (lf 30239724199943) (lf 7315529805) (lf 136905641074869) (lf 16912769148))) (node (node (lf 10403045515) (lf 11215841098488869093392) (lf 119311441748119) (lf 3506479)) (node (lf 30238650343447) (lf 66524816023593) (lf 105181121531399715324264476) (lf 3309929)) (node (lf 1318945) (lf 11953940565911115726914) (lf 16846266595) (lf 245788)) (node (lf 3825541129) (lf 14027415695) (lf 16712007896) (lf 123157516910646))) (node (node (lf 25840603750411) (lf 7084346957107568115856) (lf 53332287348761) (lf 3506491)) (node (lf 118209782161559) (lf 1126003273486450842) (lf 123710025212121) (lf 3375481)) (node (lf 53330676293661) (lf 14430036103) (lf 1639370194458083372) (lf 1335326)) (node (lf 102816082649227) (lf 1712333) (lf 1139548160517701820) (lf 117660629778496))))) (node (node (node (node (node (lf 1138823) (lf 136352327729216) (lf 1138823) (lf 1138823)) (lf 1417261) (lf 1843409) (lf 3187075)) (node (lf 96216999387271) (lf 92484965266054652776169490) (lf 66526963769417) (lf 3408193)) (node (lf 963870386017198226) (lf 35738222026805) (lf 1013431976714764448) (lf 3539321)) (node (lf 106113677861009) (lf 5973286983) (lf 16980484269) (lf 548894))) (node (node (node (lf 13355786375) (lf 136354475212896) (lf 13355786375) (lf 13355786375)) (lf 15906250925) (lf 118211795902611) (lf 3457297)) (node (lf 1204243) (lf 12685058197) (lf 136904298930377) (lf 3293521)) (node (lf 972865490711134344) (lf 139101174472891) (lf 57731273482279) (lf 100065222246416)) (node (lf 1417379) (lf 15638012041) (lf 203417436569682) (lf 1335363))) (node (node (lf 1006739467) (lf 96218744414351) (lf 16443449557) (lf 3490079)) (node (lf 7748434236364146507923) (lf 100617260679318) (lf 6510321741) (lf 3440993)) (node (lf 12483518610) (lf 106115557105825) (lf 66527500754985) (lf 100065759117336)) (node (lf 100617059360903) (lf 14027432139) (lf 1135041811574325428) (lf 117659421818926))) (node (node (lf 13624500363) (lf 11879702697) (lf 8191327264458147414166) (lf 3309875)) (node (lf 47830836371475) (lf 33539064487963) (lf 138553499295948) (lf 3342701)) (node (lf 18144022437905) (lf 1876173) (lf 15906463915) (lf 12482723868)) (node (lf 15637815465) (lf 14966907023) (lf 2072701) (lf 138550679928886)))) (node (node (node (node (lf 1335435) (lf 15435874371) (lf 1335435) (lf 1335435)) (lf 7315234859) (lf 123709085556881) (lf 3293443)) (node (lf 11745222791) (lf 102816619585683) (lf 123709622509781) (lf 3547567)) (node (lf 48932092846103) (lf 68723570860085) (lf 13060754226330580041762) (lf 3391869)) (node (lf 105563922038928) (lf 7047159881) (lf 24562679854) (lf 1875998))) (node (node (node (lf 11208417415) (lf 16643981413) (lf 11208417415) (lf 11208417415)) (lf 26941189349415) (lf 1744981) (lf 3211543)) (node (lf 1812127763) (lf 1499191) (lf 9150593986187843240136) (lf 3490135)) (node (lf 17044376608779) (lf 139101174472877) (lf 13208337187768711561254) (lf 117657408552976)) (node (lf 1876137) (lf 13758980235) (lf 2007157) (lf 15033720928))) (node (node (lf 5033287691) (lf 96218677297294) (lf 16443416725) (lf 3227941)) (node (lf 99516071190675) (lf 35737953558553) (lf 8389369933) (lf 3162467)) (node (lf 85837127663781805736280084) (lf 106115489988768) (lf 15638257833) (lf 117657945423896)) (node (lf 6715398561535624495238) (lf 14832771277) (lf 1693419988130267192) (lf 126455514972206))) (node (node (lf 9887797121270329483274) (lf 106114751766673) (lf 999917328870719638) (lf 3506487)) (node (lf 47832447049751) (lf 1414162721943142426) (lf 1827031) (lf 3482023)) (node (lf 53328528793617) (lf 56630687899719) (lf 137454793015498) (lf 15033171996)) (node (lf 32438747504683) (lf 122059750949006) (lf 1711436585662906428) (lf 123157785346106)))) (node (node (node (node (lf 2617319431) (lf 14362124374) (lf 2617319431) (lf 2617319431)) (lf 4094009357) (lf 14027399313) (lf 3449251)) (node (lf 82209907429036952849072140) (lf 4094074931) (lf 136904298930391) (lf 3260741)) (node (lf 84628054252200188107194376) (lf 35738221912093) (lf 893029) (lf 3539325)) (node (lf 352291) (lf 14564270279) (lf 15638077617) (lf 11677319203))) (node (node (node (lf 40134926082057) (lf 136354877866086) (lf 40134926082057) (lf 40134926082057)) (lf 3288719375) (lf 6241853525) (lf 3375389)) (node (lf 10403094675) (lf 1396146674501828630) (lf 6241804315) (lf 3391835)) (node (lf 32437673615379) (lf 1581121) (lf 127008828350631) (lf 126453501706256)) (node (lf 1026919682631073954) (lf 6241755211) (lf 8389566517) (lf 16643981347))) (node (node (lf 9597722763) (lf 35737416622097) (lf 1540279456911474710) (lf 3244331)) (node (lf 17044108140563) (lf 35737953542169) (lf 68725987057741) (lf 3342691)) (node (lf 1288047087694594062) (lf 680003) (lf 16712016041) (lf 126454038577176)) (node (lf 3288670247) (lf 15906480269) (lf 136905574121688) (lf 105565330604086))) (node (node (lf 17043571204107) (lf 12953460905) (lf 48934106603545) (lf 3391803)) (node (lf 118207768879251) (lf 102816351084699) (lf 1585320401323032608) (lf 3506547)) (node (lf 53328528777241) (lf 13490512007) (lf 137454121730218) (lf 16643981340)) (node (lf 11745468587) (lf 53331750363153) (lf 1139548161054703836) (lf 136351925076026)))) (node (node (node (node (lf 4764917767) (lf 138552827412566) (lf 4764917767) (lf 4764917767)) (lf 12684992683) (lf 696403) (lf 3383707)) (node (lf 7674638247921714299016) (lf 4094074901) (lf 136903762043033) (lf 3342663)) (node (lf 119307280490633) (lf 68723570745373) (lf 1941733) (lf 9663922192)) (node (lf 1400995) (lf 15638077641) (lf 15570960560) (lf 12482723875))) (node (node (lf 110511187435657) (lf 11142049619144025096206) (lf 14564368595) (lf 3359007)) (node (lf 14161207443) (lf 100617260679318) (lf 190221686226970) (lf 3244381)) (node (lf 3959676955) (lf 1441187618913452080) (lf 127558852591782) (lf 10200793112)) (node (lf 100617059377319) (lf 5436448781) (lf 139104664330421) (lf 100067235512366))) (node (node (lf 11476787339) (lf 106114751783085) (lf 122610110881943) (lf 3522863)) (node (lf 47830836387863) (lf 66524816023577) (lf 139103322218709) (lf 3342697)) (node (lf 18144022470681) (lf 1679561) (lf 15906660555) (lf 286748)) (node (lf 7046897705) (lf 14966988999) (lf 136905574121688) (lf 12214640694))) (node (node (lf 25840603750407) (lf 1466419) (lf 66526426882121) (lf 3522875)) (node (lf 118209782145171) (lf 1126003273486385306) (lf 123710025212113) (lf 3408249)) (node (lf 35736342700049) (lf 15503777927) (lf 2072813) (lf 11677319198)) (node (lf 12550791339) (lf 14027432081) (lf 1139544861982818492) (lf 123158187999296))))) (node (node (node (node (node (lf 1204359) (lf 138551351017536) (lf 1204359) (lf 1204359)) (lf 3288703019) (lf 15101206673) (lf 3195139)) (node (lf 9731956871) (lf 102816619602099) (lf 53332287234073) (lf 3440961)) (node (lf 963870386017198214) (lf 35738222026797) (lf 1013431976714698912) (lf 3187075)) (node (lf 123705863905425) (lf 5973352521) (lf 16980484301) (lf 14362001438))) (node (node (node (lf 10134610055) (lf 138553498501216) (lf 10134610055) (lf 10134610055)) (lf 15906349229) (lf 14363033811) (lf 3178773)) (node (lf 1543675923) (lf 16443220149) (lf 123709622395033) (lf 3359063)) (node (lf 972865490711117960) (lf 139100906021045) (lf 7047274567) (lf 102264245534736)) (node (lf 1482915) (lf 1663051) (lf 203417436569650) (lf 14362001443))) (node (node (lf 2885787659) (lf 96768768688294) (lf 14564368533) (lf 3522847)) (node (lf 1220629) (lf 35737953558581) (lf 8389402717) (lf 3490145)) (node (lf 12483518602) (lf 106115489988768) (lf 13282128667113555558440) (lf 102264782405656)) (node (lf 127005875364007) (lf 14832738507) (lf 2039929) (lf 123156980039726))) (node (node (lf 15944059559947) (lf 106114751783057) (lf 999917878962176150) (lf 3359031)) (node (lf 47832446984211) (lf 1414163272303001642) (lf 138553297895628) (lf 3162479)) (node (lf 35736342749209) (lf 1876181) (lf 16846184651) (lf 12885426204)) (node (lf 15637749897) (lf 122059750981830) (lf 68727329235005) (lf 105565599039546)))) (node (node (node (node (lf 1335443) (lf 16643981379) (lf 1335443) (lf 1335443)) (lf 4094042157) (lf 14027432081) (lf 3326211)) (node (lf 783705509597364358) (lf 819754100241744018) (lf 136903762043093) (lf 3178821)) (node (lf 84628054252200188107210772) (lf 68723570860077) (lf 126459139874978) (lf 3416479)) (node (lf 123156108083344) (lf 5973286921) (lf 15906709713) (lf 15435874334))) (node (node (node (lf 13355901063) (lf 16644874360) (lf 13355901063) (lf 13355901063)) (lf 3288719403) (lf 5973385299) (lf 3375385)) (node (lf 3422740499) (lf 31339772796967) (lf 8265118743802991411352) (lf 3539287)) (node (lf 32437673631771) (lf 864795044787683500) (lf 128108608643271) (lf 123154966773776)) (node (lf 1482925) (lf 1663115) (lf 8389599349) (lf 1876131))) (node (node (lf 2885902347) (lf 1450033) (lf 9003002018649834406036) (lf 3260709)) (node (lf 117108257235091) (lf 66524816023607) (lf 6241755165) (lf 3195235)) (node (lf 85837127663781805736280076) (lf 12953452704) (lf 136904835915977) (lf 123155503644696)) (node (lf 8486285992611741450374) (lf 15906513101) (lf 1693419988130136120) (lf 136351119769646))) (node (node (lf 112709673787531) (lf 12953460909) (lf 1777753) (lf 3522871)) (node (lf 47832446984199) (lf 103916399648939) (lf 1843297) (lf 3359091)) (node (lf 53330676293663) (lf 12027736542807803314182) (lf 137454793015466) (lf 827420)) (node (lf 32438747488267) (lf 122059348295822) (lf 1711436585126035516) (lf 12483076154)))) (node (node (node (node (lf 1543626759) (lf 15369683030) (lf 1543626759) (lf 1543626759)) (lf 7315365933) (lf 15101206673) (lf 3482023)) (node (lf 82209907429036952849072136) (lf 7852171315) (lf 123709622509721) (lf 3293509)) (node (lf 88520954929289) (lf 68723839311917) (lf 958565) (lf 3383707)) (node (lf 417827) (lf 15638012103) (lf 15839592656) (lf 11678277678))) (node (node (node (lf 9740205152083120300038) (lf 138553901154406) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 3154468903) (lf 5973385237) (lf 3391773)) (node (lf 12013707411) (lf 1396146674501730326) (lf 6241738779) (lf 3440987)) (node (lf 2080595987) (lf 35738222010417) (lf 127558852821190) (lf 136349106503696)) (node (lf 1368103) (lf 7315497035) (lf 139104933028053) (lf 16644333688))) (node (node (lf 10403029131) (lf 35737416605713) (lf 1540279456911376406) (lf 3326251)) (node (lf 47830433718291) (lf 66524816023605) (lf 68725987057693) (lf 3359079)) (node (lf 1288047087694561294) (lf 811075) (lf 136904835670185) (lf 136349643374616)) (node (lf 3825606697) (lf 14027415751) (lf 16712106216) (lf 12214362166))) (node (node (lf 17043571204103) (lf 11879653521) (lf 53332287348809) (lf 3440955)) (node (lf 100615582834823) (lf 846779546229620890) (lf 1585320401054597152) (lf 3539315)) (node (lf 35736342732817) (lf 127008023060679) (lf 1941613) (lf 16912449564)) (node (lf 102815948431499) (lf 1513254010118275088) (lf 1139548161054703804) (lf 138550948364346)))) (node (node (node (node (lf 9597689991) (lf 15033213024) (lf 9597689991) (lf 9597689991)) (lf 15906218155) (lf 712787) (lf 3211529)) (node (lf 7674638256168252850316) (lf 12685058227) (lf 136904298930389) (lf 3162443)) (node (lf 720660063086346376) (lf 95509714816837451367415836) (lf 2007269) (lf 9663963152)) (node (lf 1466531) (lf 14027399305) (lf 129757943038128) (lf 12483584058))) (node (node (lf 900812294115631238) (lf 97318524510375) (lf 14832804051) (lf 3408159)) (node (lf 12013756563) (lf 12282380454) (lf 190221015138330) (lf 3318163)) (node (lf 3959644179) (lf 1441187618913452064) (lf 127008761233574) (lf 10200834072)) (node (lf 127005338443943) (lf 7315628109) (lf 1135043461982748884) (lf 102266258800686))) (node (node (lf 13624270987) (lf 97318524526737) (lf 119311441649815) (lf 3211569)) (node (lf 47830433718279) (lf 66524279021593) (lf 139103322218701) (lf 3178861)) (node (lf 18144022470673) (lf 1745097) (lf 15906660523) (lf 1335324)) (node (lf 11879653543) (lf 14027382927) (lf 2072827) (lf 15369420854))) (node (node (lf 9961448974183116652550) (lf 3959873587) (lf 48934106505241) (lf 3277117)) (node (lf 118209782145159) (lf 9224218816401005428890) (lf 123710025179297) (lf 3424633)) (node (lf 53328528744465) (lf 127008023044231) (lf 1941709) (lf 12214255646)) (node (lf 11745452171) (lf 15101206729) (lf 2056415) (lf 12885729344))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1b5a41dc39b06d1 0x1c5c31e46d78e2e 0x54c41fc683107b 0x210e24487549083) (w 0xd02422c7170d05 0x4f40a94847907e 0x212e02e808e9093 0x213604483fd07d5)) (q (w 0x208a345c61b0d15 0x1a22421c8351086 0x213e32283430c32 0x1a1c428c7010dfd) (w 0xd0c42ac5cd10a7 0x216609e87ec90af 0x1b1242dc49b06d1 0x217e37f885d8e02))) (q (q (w 0x13da430c5cf09ee 0x4f43f9486382de 0x219e41e86c090cb 0x1b04339c7170ce5) (w 0x1e439a486985d6 0x21b601383ec90d7 0xfb4437c3c51075 0xff4201836890e3)) (q (w 0x191e30d86468807 0xb0a439c1fd0499 0x21de07b8875838a 0x1e0243cc0ed1091) (w 0xb0243dc77d03fa 0x3e4235487d81a6 0x220609e815490ff 0x21c41f7488382de)))) (q (q (q (w 0x5bc0b5872e90e3 0x19863838660910b 0x1562443c2cf0565 0xcf2444c3970a66) (w 0x17c2b9488b8616 0x36c0ab488d8492 0x19cc341488f82d2 0xcfc449c2e71123)) (q (w 0x165a44ac16f0616 0x10142cb48978afa 0x18a637c86289133 0x14e2437c43d10dd) (w 0x15f42b6489b838e 0xd0441f8156913b 0x1c3438786c2913f 0x228e20285089143))) (q (q (w 0x1c2a452c7a90021 0x1b2436348a78c3a 0x13d4454c6890d8f 0x22b613a834e9157) (w 0x19aa457c4110a11 0x229c31e466b8c2a 0x22c643384f48c7b 0x22ce386870f0d09)) (q (w 0x1c5c35948b58682 0x19ea45cc6c1116f 0x1c3c33a48bb8c32 0x1ae245fc63f117b) (w 0x22dc38548bb9176 0x230e3dd80109183 0x423d1c7a30021 0x1e7c00847ad8f5a))))) (q (q (q (q (w 0xd6c30886988f3f 0xffc1b448c58ca6 0x1424463c4df09ba 0xde41f348c98a0a) (w 0x137c1fc85069197 0x232425384a106d2 0x13741b448cd89d6 0x124442d48cf89be)) (q (w 0x2346454834090b7 0x51230bc6170cb1 0xda20a2c1470016 0x1ebc008414787f2) (w 0x1c5c333465986d2 0x234e42985ce8f5f 0x1a0a46ac68b0681 0x236615b88d78f5e))) (q (q (w 0x17d246dc6190cd9 0x1aaa46ec51d0a3e 0x238632088df8e02 0x1c5c35348e388ae) (w 0x1902472c6fb0d4f 0x2e408448e78cd6 0x1e6e3cd80108213 0x206a32ec61b0cb9)) (q (w 0x23a63fd87d9059e 0xae2475c1c70589 0x11e43f148ed84fe 0x1b02477c7db0fb2) (w 0x1c3c38648f18d4e 0x186630c864491e7 0x209224ec49d0bb1 0x19163ed87fd059e)))) (q (q (q (w 0x68c33887090c95 0xc8413181b48ce3 0x1fac40b87a90f8a 0x1ea40da48f58442) (w 0x1a3c1ad47a9902e 0x147428f85f691ef 0x20cc3dd81b491f3 0x23ee2c585468f77)) (q (w 0x18460d186110ca5 0x194e30986f10b51 0x180247ec05b0499 0x86c17c48ff8bc2) (w 0xbe2480c3230692 0x91a481c2fb00c2 0x7f42b9490583fa 0x9a41a449078bc6))) (q (q (w 0x242e45e86689213 0xba2486c2b905d2 0x13ac300490f84fe 0x244e38786b49223) (w 0x245e25d89158d52 0xfb248cc549106d 0x107c25d491b86f2 0x247e13487d0923b)) (q (w 0xd32490c5491031 0x23a491c32d04de 0x24961f683e700be 0x141c1f383c706d1) (w 0x24a614f82be924f 0x9321fcc3f9124d 0xc243bb492b838e 0xc243b9492d8616)))))) (q (q (q (q (q (w 0xc643e8492f8fe6 0x213c0ab49318ec2 0x20b433882e09267 0x7ec47e82fc85c3) (w 0x1e5c00846718bfe 0x23f615080d08f2f 0x119a49ac1310ed9 0x24de2488425884a)) (q (w 0x15620e7c19b039d 0x24e62cd8599073a 0x92a49dc2a30521 0x1dca49ec1bd04c6) (w 0x1fcc49fc78f025e 0x250e14382f89283 0x251628d851f0bad 0x251e079828d0581))) (q (q (w 0x25261cd83a10b39 0x252e3e284790f9d 0x25363b684d1104d 0x253e10e82270ae5) (w 0xd0a4a8c2fb0fd9 0x1c04379495384aa 0x1bba380c6770de7 0x16bc2f647178e2e)) (q (w 0x184e309870d12ab 0x22cc19f49578d0a 0x17b24adc5ed12b3 0x229c377495d9166) (w 0x13e642f84f8914f 0x1bfc2f686150e21 0x1bfe47986fc8c2b 0x16624afc5cd0bd2)))) (q (q (q (w 0x2244174496184d2 0x2596383860292c7 0x259e0d180030c92 0x173a4b4c5410b99) (w 0x12242e7496b8b62 0x25be2d7879092db 0x1bc24b8c30305f5 0x93c2cd46f18e1e)) (q (w 0x187437785a692e7 0xfa377c68304fa 0x25bc3c949758746 0x1814301800292df) (w 0xe4e1c983808c07 0x16a2302c02f07d9 0xe4c1f549778b5e 0x9fc15a439387de))) (q (q (w 0x1a0c30e866712f3 0x1d5a333c30b067e 0xbaa4bdc2cd059e 0xcc41a4497d9122) (w 0x6a40d5827512ff 0x260e20083689303 0x19f24c2c27f05d9 0x15dc2f7461b8c36)) (q (w 0x25b6169896c8cfb 0x143a27cc48909f2 0x1c2a287c1a10a32 0x135c2f449878ce6) (w 0x262e16783429313 0x9224c6c57d0add 0xc0c2fc498f83fa 0x15f42fa49918b5a))))) (q (q (q (q (w 0x265616787829327 0xad24cbc27f0b55 0x16b42fc499991ae 0x242c173499b8982) (w 0x17ec15385f49217 0x8741108248933b 0x26860ef8248933f 0x165a4d1c40107d9)) (q (w 0x15dc2cb49a58a96 0x26a622485fa934f 0x140a4d5c7070d3d 0x9f416049ad880a) (w 0x26c61698804935f 0x119c1b8848d06d1 0xde41f749b388da 0x26de1888766936b))) (q (q (w 0xf9a4dcc44306d1 0x21bc23549bb86e2 0x166c0f2855890df 0x124c1b449bd8b2e) (w 0xdec23649bf891a 0x270e25283689383 0xda24e2c57712e5 0x1c3c35449c7887e)) (q (w 0x173a33ac6751393 0x10fc21449cb8902 0x273e0ff824c939b 0xf9a0a3c3ff028d) (w 0x178c2b643ff880a 0x1d063a0801093a3 0x187630e870b0bdd 0xd6c00189650d1d)))) (q (q (q (w 0x119c21f850492cb 0x14241e6850493a7 0x275e19182fc93ab 0x1412462c8c50345) (w 0x17d24ecc5070736 0x4cc3b549db888a 0x277e46884f293bb 0x138e271836309c9)) (q (w 0x1c92272c85b10fd 0x13ca43fc7bd00f2 0x278e0a989e190ce 0x143a4f2c0dd02a5) (w 0xa2416049e78a6a 0x27ae387863e93d3 0x27b60c5840d0a0d 0x55a4f7c8bf05d5))) (q (q (w 0xcfa4f8c2b511ce 0x234c19f49f38632 0x12e430e86b291a7 0x118422f844e8c3b) (w 0x27de13a859893eb 0x16721ffc4eb07fd 0x23c427b49f98a92 0x27ac35a48f188ae)) (q (w 0x4f425e88490d6b 0x1c1c34f83a893d7 0x13434fc35b0d1e 0x106c4b249fb8766) (w 0x12841b444218842 0x15042ce49fd894e 0xd0c2e889ff849e 0x270a501c2dd1403))))))) (q (q (q (q (q (q (w 0xa9c17c49c3893e 0x219c27b4a058546 0x54a504c155140f 0x57c39d4a0b825e) (w 0x7c0204a0d8e32 0x11b200fc0a3013e 0x12f2507c4ed06f2 0x26841264a11898e)) (q (w 0xfb401489249343 0x12ec45c84f29427 0x169436486f4942b 0x1a043504a178d72) (w 0x286600183a90c1e 0x286e1d585830ad9 0xbf246dc8db0d59 0x239c15a4a1d8606))) (q (q (w 0x13ca50fc15311cf 0xfa2355c6ab10ba 0x23840ab485d80e6 0x281c0a94a2188aa) (w 0x3b447181529447 0x28960ba876091c7 0x1d82513c273069d 0x7041614a298992)) (q (w 0x1a6634c835a9457 0x1c3638689c908ad 0xcfc4e4c8b30bdd 0x13d2516c30b0302) (w 0x6244664a2f87e2 0x28c62c785d4919b 0x1ab2519c8a10bd1 0x1a2c4f946ad8d92)))) (q (q (q (w 0x1a343374a358d96 0x28de1f883e68cdf 0xac1f34a3986d6 0xc441744a3b87d6) (w 0x28fe01783ee947b 0xd2a520c4051475 0x9d41a44a438312 0x291e33782b8948b)) (q (w 0x28ee1f38a3b0701 0x2926276838107d1 0x140a525c46f09e5 0xb40e74a4d892a) (w 0x54a527c2bf0582 0xf3c2814a5181da 0x1c1c34743cf87a2 0xd3a347c35b0d9a))) (q (q (w 0x1f043918a5384f2 0x295e46f845494ab 0x176a52cc0bd0581 0x1a4c1ad4a5b8aa2) (w 0x29761be853e8d27 0xfb252fc5490ba9 0xe9c2b94a618052 0x1b0427a4a6383d6)) (q (w 0x299e1d58a3a94cb 0x12f2534c5ad0bd9 0x1a5c1ad4a6b827a 0x29b60bd87608d2f) (w 0x1c8a27fc4ff0695 0x5bc0b687c104f2 0x1ae636486b894df 0x13ca359c8450d65))))) (q (q (q (q (w 0xe9c2b64845946a 0x29c61818348946b 0x29ce28384430a11 0x26b253ac5410b31) (w 0x15042e549ad89d6 0x29e61f884f694ef 0x17b253dc37908c5 0x15242cb4a7d930e)) (q (w 0x2a06094830094ff 0x2a0e160802d057d 0x23f2542c15d13c9 0x67c14848fd816e) (w 0x7360cd81cc8523 0x170a2dfc51f0b7d 0x147c2e245c38a3e 0xa3e0cf828e8b8b))) (q (q (w 0x742101c19d0405 0x146c44441d18336 0x170628f85c09113 0x24ea2acc51b0ab1) (w 0x13b4465493b833e 0x29362748a4c9197 0x151a0f8c19503e1 0xd4c1d445478a26)) (q (w 0xa160cb82848753 0xdba2bdc5150af5 0x664286436f86a2 0x23ee28988fa8a1b) (w 0x270249bc0f5126d 0x13ac52049c189da 0x28ae07b8a2a9483 0xb82543c4eb1191)))) (q (q (q (w 0xd4c50c42e18f6a 0x10861aa84209433 0xfe2493c4eb124d 0x183400143f986ba) (w 0x183e30780028c1b 0xa303c6070005 0x182c00146098c12 0x182e32481a28007)) (q (w 0x68a324c64b0345 0x193c0d1464b8c9a 0x68e32881a28c9b 0xd6a327c69106b5) (w 0x1ba42c6435b8d2a 0x1636373858c8ca3 0x189231bc70f0c6d 0x1b2431846258dda))) (q (q (w 0x18e636486388c63 0x18ea319c68d0c65 0x1c1c366463b8d1a 0x1636383858c8d1b) (w 0x181a348c7090d9d 0x1c2432446078e12 0x193e384864e8c93 0x192a304c6f90c11)) (q (w 0x1be4349464b8df2 0x1a5637586d08d27 0x1932001c6eb0005 0x1bac1ad464d8dd6) (w 0x1a9635f86a486b7 0x1a5a306c6bf0c19 0x1a0432b46978d7e 0x183e340860e8caf)))))) (q (q (q (q (q (w 0x420cdc19b0021 0x68400841a7834e 0x64e0c980108343 0x420cec19d0021) (w 0x694008419f833e 0x1a063d28010834b 0x4235fc77b0021 0x1d7c00846c98f66)) (q (w 0x1b3e3db80108d9b 0x6d2008c7210021 0x340da40098012 0x3e00781b4801b) (w 0x6d628883570a19 0x26ca286c1e31111 0xd941fc46d189d2 0x11f4239869687f3))) (q (q (w 0x1ba61b583e68dcf 0x67a375c1331479 0xcfa376c00d0012 0x4cc3b046f98612) (w 0x166a384c4bb0e0f 0x1514462470f87a2 0x1ad40aa47218a86 0x173c47284548ebf)) (q (w 0x1b9e37381a28ef7 0xad23d2c8510ba1 0x4c452847b38cde 0x2226072860e8f6f) (w 0x12f24d9c3170c21 0x4cc51ec5ef1182 0xd02544c31109a2 0x183c36a4a8b9392)))) (q (q (q (w 0x2a3e1278340951b 0x15041a188530ba1 0x2a462cd8597049e 0x3400780090f2d) (w 0x2a5616d89669527 0x1d8454bc13113c9 0x2a660ad81890e86 0x166c35d824f11a9)) (q (w 0x93c54548d58aee 0x15242cb859d0aee 0x19042408a569517 0x2a6e19285fa94af) (w 0xafa54ec0ed1265 0x230425d4a9f83be 0x12ec48a84549543 0x107c24080dd1547))) (q (q (w 0x1bd435c84ba954b 0x1dee070877a954f 0x2794554c6b50975 0x6243be87430262) (w 0x15dc2cd4aab82b6 0x2a842f64aad8bde 0x1efa550c3110266 0x2abe20f8aa10bc6)) (q (w 0x1df2558c7cf0b5e 0x191c2f187bf1092 0x15dc0ad85e90e2a 0x101406989bd0a12) (w 0x130455887c50da2 0x17fc3b0843f0886 0x1f443e785af1222 0x2ac63e5836909ba))))) (q (q (q (q (w 0x1d842608aaf0f89 0x1f443e785af1222 0x29ec3e5836909ba 0x17fc21f84431562) (w 0x13763e583691222 0x17b437585a10975 0x2ac62d085ec955f 0x110c22485d909b9)) (q (w 0x287a26ec7cb06d2 0x22d42f64ab384fe 0x22d62d784d10632 0x37452b4ab582ee) (w 0x1d0c3be841f1532 0x38422a4a578312 0x2ade014819a9533 0x1dea55cc27d10f9))) (q (q (w 0x18542e7477b85a6 0x18562d784d10632 0x115255dc5ad0b49 0x26442e74abd81ba) (w 0x1a9c34586fb067e 0x1a5c37149918d5e 0x2b0610b8abf8af6 0x2572561ca8d0369)) (q (w 0x16924aec9f309a2 0x173a562c4530a52 0x2792563c2b50b42 0x177c3e84ac982ca) (w 0x2b361db8a189597 0x2a82567c4dd1359 0x10142834aa189a2 0x137626e89110bfe)))) (q (q (q (w 0x1d82568c27d0b4d 0x1f0456582dd0c2a 0x1f143a184dd14ae 0x2b3c237848d0942) (w 0x24443e787cb06d2 0x9bc191834c89bb 0x295e2ca834e869b 0x119a565c12902a5)) (q (w 0x16042cc4ad38832 0x2b5e2d685d895ab 0x4cc5574ad98bda 0x127c5674aaf89a2) (w 0x137626e87cb06d2 0x2b3e09884d10975 0x170a52cc0c314b1 0x1bcc35b4adb854e))) (q (q (w 0x285e50b84b895bb 0x2b6e2fa8adb0bf5 0x2a4a56fc3c70ad9 0x5ec4ef4a938f96) (w 0x2b8e0ee854695c3 0x2b6c4edc44313b5 0x2b9e0c0833e95cb 0x10a2574c8f30bd1)) (q (w 0x2bae2358463017a 0x17a42f682170af5 0x2bbe370857a95db 0x172c2f48541134d) (w 0x2bce2f1860095e3 0x166257ac54d0b2d 0x68a57bc59b073a 0x9e42ce4af9862e)))))))) (q (q (q (q (q (q (q (w 0x2bf60e182c295f7 0x2b8e2e58ae30b9d 0x26a57fc57d15b5 0xd6457143cb8796) (w 0x22842794ae395da 0x22a42794b018bda 0x2bb2582c33f1607 0x2b82583c6970dc6)) (q (w 0xfc42cb4ae18612 0xbf414f828e9613 0x22c40a94b0b8602 0xe6c1d08896961b) (w 0x2c460a38506961f 0xc8c589c1f905f9 0x2c442468504962b 0x142c2d24b1789d2))) (q (q (w 0x23cc4288af09633 0x2c6e0da85a495e3 0x49409380b301a1 0x5ec0bc8a548167) (w 0x16b42eb4a5582b6 0x13d436188f30bda 0x7c2545ca8b07e2 0x2a2a32ac64b0caa)) (q (w 0x22842f74a8b8a92 0xc40e648a189ea 0x176258ec5390a6e 0x15f451a4b1f88de) (w 0x2c862bf856c946b 0x123e24c848f06d1 0xda2591c54f0a6d 0x1f02592c4ab0946)))) (q (q (q (w 0x15242ed4b27869e 0x110c1e6883a9653 0x2cae2a985da9077 0xda2596c57f0b2d) (w 0xc2c19f4b2f8b06 0x2cce18583409663 0x2cd62c283290bf5 0x2cde2dc83270bf1)) (q (w 0xbf459cc0bf051d 0x3744784b3b85f2 0xa3416248f182d2 0x2cfe2dd85d8967b) (w 0x2aea5a0c2a70b89 0x177c3004abb836a 0x2d162aa85da9687 0x9ea5a3c541112d))) (q (q (w 0xd8c26e4b498436 0xf1c5264b4b86be 0xc2c4ef4a4d878a 0x2d3e45c84bc969b) (w 0x2cb25a8c3f10b39 0xfc42cd4b2d828e 0x2d4e27984f114de 0x2a2a5aaca5b1639)) (q (w 0x22a427b4b578616 0x2d6e11385f896b3 0x269a5aec0db02a5 0x1c2c27885e907e2) (w 0x17da4d3c4c70d82 0xc8c1a44b5f8b12 0x1ba61d386e896c3 0x15c410d805d0405))))) (q (q (q (q (w 0x143c2bf859b13a2 0x2d8e1d588cb07d6 0x1d84557c311155d 0x18042f18b658f7e) (w 0x1b0c30d88b711e6 0xfc427886cb0d82 0x11bc3e5848f16c6 0x15845a9877c96cf)) (q (w 0x1b0c229836b07ce 0x12ec35b891311be 0x178c3df841f0e0e 0x114c37484b896a7) (w 0x1d82374c6a7116e 0xb941424b6982f2 0x14a43a185ab01c2 0x17bc1b784a30b6a))) (q (q (w 0x1a7433283690bd2 0x18341d88359076e 0x2b40288a190c1e 0x115425c84bb003a) (w 0x22dc38b88f308a6 0x13c436086c30d4e 0x2dae2bf83688ccb 0x2d4e2378b530c01)) (q (w 0x2d4c1f8839b0cc9 0x1f2c5b387c5083e 0x199623787950f86 0x1f1a5a9c3790a6d) (w 0x1d82332c7d10cca 0xe5451d4a5594aa 0x20ec2fa4b6787ce 0x19965a1866496db)))) (q (q (q (w 0xdba5b7c3ab06d1 0x183c50c869d06b2 0x12ec00e8051015a 0x2dc622a84530972) (w 0xfac03988810ef9 0x1c1e3838a1096e7 0x191c45b8b73074e 0x2dd627986cb0d82)) (q (w 0x79411082a71525 0x1f041a5834f0bb2 0x1efc5ba815b14da 0xbb25bac6010bc6) (w 0x26ac2d083a900a6 0x12ec1d988f7160e 0x34c3be813d13d6 0x1c224d5c7c30f92))) (q (q (w 0xe1c4d584670832 0x244c47986c109ea 0x2dcc31f883d117a 0xf9c1b88369085a) (w 0x178c3df8a550f96 0x9bc59f8a928e13 0x1f045368b329357 0x1c1c35d868b1356)) (q (w 0x15542cd8369049e 0x1c241d385611656 0x1f443e585e30f7e 0x192432f470796c6) (w 0x21b4235425b84b6 0x1c1c300464986f6 0x2d0c2ed87d116ea 0x1c1e04183ee8cbf)))))) (q (q (q (q (q (w 0x1c2604380830f2d 0xde4575844114bd 0x9c425486d94f6 0x12e41d383ef0ae2) (w 0x212e231846b0832 0x212c1eb89d116c9 0x1b0c30d88b711e6 0xfc427a86cb0d82)) (q (w 0x56c0c18b269097 0x1c8c2ca858f1096 0x15dc57449ab8812 0xfc427a884b0d86) (w 0x143c4d585da9097 0x19943e3865f10da 0x197c5a187d08cbf 0x21b6287856c8cbf))) (q (q (w 0x26ae2aa8549039d 0x17a2536c5b706d1 0x1a7c1db8ae995ae 0x297c3488aba964f) (w 0x2ca255dc5210ca2 0x2b5c50b4b658cca 0x1adc46f84530a52 0x2c1a5bac41f0972)) (q (w 0x2dde3e187c915ae 0x2de62c082710b35 0x13d45bb83bb15d1 0x166c537877c96ef) (w 0x2ddc56b85e90aee 0x1b0c3858b7508ee 0xda448988b7085a 0x28ec1d383ab0972)))) (q (q (q (w 0x107c3e587d11656 0x29be5a187c50f9a 0x17bc4e882e50f7d 0x1a7c2d683b71462) (w 0x14a41b685a50b56 0xda421687c30f92 0xe9c3e5840107f6 0x11dc59342e580a2)) (q (w 0x12ec02882e508a6 0x22dc38b88f30972 0x1f2436086c30d4e 0xda4216841f0f86) (w 0xb963e5840107f6 0x60c3e08a570bb5 0x177c51a436d82b6 0xb9445b87d10972))) (q (q (w 0x1c8c1b684f50d82 0x143c53783f10812 0x1f1420f8b650f9a 0xb963e386650cbe) (w 0xbea1b6c47b1531 0x1996151865f854e 0x11b406981570ef9 0x191c45b84b90832)) (q (w 0x289427986cb0d82 0xeac039885b0e86 0xde446583ed074e 0xdba518c46f0f96) (w 0x28d622a8453003a 0xda452bc58315b5 0x107c5b84a6f8bbe 0x2b6e2d78ae29533))))) (q (q (q (q (w 0x1f44571c5df1325 0x163436c86df15b6 0x1b1422288f310a2 0xfec27883690d86) (w 0x28c41f8839b1076 0x1b6629087cb08de 0x1c442f483b715d9 0x6d42d28a170de6)) (q (w 0x163432886df0d22 0x177c518c7d10b5e 0x2b6c4c98a3095b7 0x2bac20c843f0882) (w 0x14841bc86d914f6 0x269e53b89a68db3 0x28c63618af10d89 0x1d0c5128af189e6))) (q (q (w 0x11bc3e58b6310b6 0xaac5494a258b5e 0x169c4fb826f04fa 0x150429187c10b32) (w 0x172c2bb83030616 0x23cc42885e90bda 0x1b1422284470e2e 0x13c41b486c10d86)) (q (w 0x28941f8839b07f6 0x177c3df87d10b5e 0x180423787cb0bc6 0x2baa155c7cd0f9e) (w 0x2dca3e6c35f06e2 0x17a438a864714aa 0x1f2c4de85770ac2 0x1f442d785e30f7e)))) (q (q (q (w 0x212a512c7cf0bbe 0x2894204872316d2 0x1f3c2ef87d10b5e 0xfaa391c2ab0a1e) (w 0x1c8c300484b80ba 0x1f3c36c82ab0f9a 0x2c3c4ed84ac8557 0x1bec4d344ad8afa)) (q (w 0x1a9c38b8ac48db3 0x1c8e20f85af0db2 0x107c2ef8adb0fa2 0x1c5c3488b1a934f) (w 0x16bc39186d90ca2 0x14844364a25883e 0x269c3004a55874e 0x1f1c15587c51296))) (q (q (w 0x169a155c2e50f9e 0xeac59042e5935e 0x2b6e07e8a0e934f 0x1a6a42fc85f09e5) (w 0xd7c2704b1b8c9e 0x1a9c45b8a989643 0x168415a4b278d82 0x2da6076815696cb)) (q (w 0x21b25b8c41f0dd1 0x295425c486d874e 0x22dc353841f1532 0xfaa5b9c6c114ab) (w 0xf1c4dc4b75874e 0x2df61d783ea96f7 0x152446583c90b2d 0xeac1f34b7f87f6))))))) (q (q (q (q (q (q (w 0x260e1fd89829703 0x299a4ddc4011375 0x276c1b44a6786ba 0x27da5c1c57d161e) (w 0xf1c4e349f78a9a 0x2c9e59384f2938f 0x1d823afc75f0975 0x198c1424b8582c6)) (q (w 0x3b42da80030b56 0x15dc2f4801d0a52 0x2954479845308aa 0x1b0436186a70e2e) (w 0x2c9c09b813b027a 0xe20f8a1509e6 0xe9c2b6857715d1 0x1b0c45b88f30972))) (q (q (w 0xecc50c45b58d82 0x3ac072813b14ab 0x22dc0ab81550972 0x1c2c5bb4ae9907a) (w 0x2ba44fd84b896ef 0x16d427a8b77116e 0x11c43e48b290a1e 0x17fc001846f08ee)) (q (w 0x1f1420f87c30f2a 0x1f1c3be87d109da 0x252c51245b58556 0x1f443e385b50f9e) (w 0x2e1415584ed0f8a 0x13ca2dac77d0f8e 0x2aec43647c996e6 0x21b645b87170972)))) (q (q (q (w 0x143c4d38a6d0bb1 0xfc444b85490aa6 0x1f2c43686c109ea 0x1f24237894b0afa) (w 0x107c3ca87c30afa 0x1f1c27685ff0f8a 0x1df45c285b50556 0x11e427b42ab8f8e)) (q (w 0x1e560e58a5c8b6b 0x1f260e5837d0a79 0x283c436c43d0851 0x27ee27686009297) (w 0x13b423580bd14f5 0x77c29e4a2586f2 0x30405c8a0e94bb 0x29b61d782028183))) (q (q (w 0x1f1a55dc56d0ade 0x1bd2155c2ab1452 0x16b42d44a298d5a 0x295e1b18a5695d3) (w 0x732591c3731645 0x107c22a4b7383be 0x2e1620f845296ef 0x1372469c5af11a5)) (q (w 0xfac1f683950756 0xaac5a5814709d6 0x107c51044dd8f96 0x2d8c4df4b8781ba) (w 0x51c2758b870f8a 0x11bc3e582ab1696 0x13763a184dd00e6 0x2e2625c891508b1))))) (q (q (q (q (w 0xeac1f54b8b883e 0x12541bc89bc971b 0x1f2c1558b4b028e 0x2abc57987be971f) (w 0x1abc354861b1226 0x107c3748b850e16 0xf441b58b8f0f8a 0x11bc273835d07f2)) (q (w 0x51c27585090a0e 0x13443e582ab1696 0x2e3a1fcc7610fa2 0x124c4df8b810afe) (w 0xaac5a5814709d6 0x13743be47bf8f96 0x17b42d787cf0952 0x1ba43e0870b1262))) (q (q (w 0x1efc3e2841f1556 0x2d2c0a384eb08de 0x1f4426887cb0556 0x13761fc815b0ec2) (w 0x2d2c0a384eb16c5 0x140c27387cb0556 0x1f2c5a5814709ba 0xbaa374c2ab09d6)) (q (w 0x93c45a47bf9176 0x1f04594859b0f9e 0x1f1451d841f1556 0xd741e783c70dd2) (w 0x56c26e850309ce 0x51c27584d107f2 0x1d843e582ab1696 0x13ac5a143f98fa2)))) (q (q (q (w 0xaae15583f909bb 0x17621fcc8cf14dd 0x20ec2ea46e98b72 0x129446747618bea) (w 0x27c2252c5090a0e 0xf442cb493181b6 0x152429b4a6f86d2 0x17d42e985969557)) (q (w 0x2aa45284b4b8b0e 0x184c3614b63883e 0x11142e2461389e6 0x2c025c8c5d7171f) (w 0x12ea5c9c4d702f2 0x2f40cd4b958266 0xdec2354b97805a 0x2e6e26487629733))) (q (q (w 0x2c9a5a6c4c71699 0x1f943ec8b9d898e 0x2e8624b846a973f 0x277a422c4d71089) (w 0x28525d1c31909ae 0xb743f14ba5883e 0x2ea60fe8300974f 0x2cca5d5c0610339)) (q (w 0x17ba5d6c4c71156 0x7ac1244baf8622 0x11ac21e88709763 0x2cca5d9c9c106f6) (w 0x80418049c99392 0x2ede2d787e2976b 0x2ee624482dd1609 0x4d609a81390c1d)))))) (q (q (q (q (q (w 0x4e616b8313067d 0xc4c19f829b0bd9 0x944129860a8537 0xc2c4be8b329777) (w 0x4dc09d860c977b 0x2f060b18762977f 0xcfa5e1c4c915c1 0x68a5e2c30505aa)) (q (w 0x2132128c25104a6 0xa7c18042538756 0x343cd484d85fa 0x2c6a3cdc7df001e) (w 0x2a6451a84cd0996 0x28d620f88b70d4e 0x2a662638b0f0fc9 0x2c6e014824316e5))) (q (q (w 0x2dce3f0853d0b3a 0x2dcc1f4855d0b2d 0xe541d085370736 0x29ac3e94b738fc2) (w 0x5540988762978f 0x5b427986cb0c8e 0x1cc044877f0e4a 0xd7c23787df10e2)) (q (w 0x162c3de8a99072a 0xe9c42e4bc996e6 0xbf40948a1102aa 0x1f4c32388b703fa) (w 0xc0c18586cb0d82 0x1f540b789df09e6 0x16743bf824f04d2 0x225c3f28bc90bfe)))) (q (q (q (w 0x2a645b9858b0f7a 0xe6c1ca83a108de 0x5ac16e89329533 0x1dfc39287d501ba) (w 0x162c3de808904d2 0x2c6c2ae853b0fc2 0xf9c2ce8597049e 0x1f64438807309d6)) (q (w 0x124c27587e30e8a 0x2a643ed89c3094e 0xd7c1d083950736 0x2bc229dc7df06ba) (w 0x285254cc5af098e 0x243cd4af18992 0x1f645e080028f37 0x1f6c26384ed0efe))) (q (q (w 0x11bc3cc87d709d6 0x13b425640038bfe 0x276c3ef853b07f2 0x264a1fcc5ff0afa) (w 0x15242e9850f15be 0x225c2be8b8307f2 0x1f7c2ff80030fca 0x28d21fcc6010007)) (q (w 0x1b662d786d90e46 0x6043928afb0fa9 0x1f6442d874502fe 0x172c2a083890db2) (w 0x17a4278871110a2 0x1f7c2638a991462 0x11bc3ee87990fae 0x2dc438546d98b5e))))) (q (q (q (q (w 0x13443b147238bd2 0x26fc3ec87231463 0x1f942d786d90fb6 0x1f7c2bb857f0afa) (w 0x442391c00308de 0x2abc16f80350196 0x2c1c142864b01a6 0x108c20e829508da)) (q (w 0x6d42d285a70832 0x1b8434686610c52 0xec43a28aed0dbe 0x1f5c3ef89bf092e) (w 0x85c23787dd0f32 0xd62d785ed0bd2 0x2a64088cbc10efd 0x23cc51880350fb6))) (q (q (w 0x18cc30d88b70e2e 0x172c38286fb0dfa 0x165c4de85410a42 0x1f7c2e387230b5e) (w 0x1f94001853b08de 0x123a01ac3f90bbe 0x1f7c01a87e31702 0x44427940358006)) (q (w 0x1f942638b710d82 0x152453341118bbe 0x1f6c24f89c3165a 0xc23787df0222) (w 0x44601a87d907f2 0x142c29f8b1b07d9 0x172c37d87170b4a 0x165c2cd89bd0a82)))) (q (q (q (w 0x4443f187230b5e 0x1f9401a87d9083e 0x11bc3ef83f90bbe 0xd3a001c0030a76) (w 0x2e6c593403584ce 0xfe618589548223 0xbf2314c26b0491 0x1b7e2f1866183fa)) (q (w 0x2eb450887d30252 0xd0418185fd0fca 0x1b2c360868b116e 0x164c3ea818309ee) (w 0x17f61f8824f04d2 0x1abc3238a970ec5 0x59406e841f08aa 0x123425087d90e8a))) (q (q (w 0x11bc20381470e4a 0x1b863bf87df0006 0x131c09e8b4f09e1 0x177c2f187e50fa6) (w 0xfc423783a70c02 0x283c4c98b9e8e47 0x55c3e980d30bc6 0x13dc36586471102)) (q (w 0x1f5c204872502da 0x28c629083f10f32 0x11bc39183ef00e6 0x1dfc3ef80031076) (w 0x10f422286e10fb6 0x28d628785748e47 0x1f4c54bc5e303fa 0x1ef403983db1102))))))))) (q (q (q (q (q (q (q (q (w 0x2f1a54cc7e10b16 0xe9c2fe8b9b131e 0x191c45b8a9907de 0x5b427b86cb0d82) (w 0x162c3de84090e4a 0xfc423787230fc2 0x1dfc3ef80031076 0x17f622286e10fb6)) (q (w 0x241c391c5930491 0x4f448e490783fa 0x22dc48387d31533 0x5b426384f70d82) (w 0x10244c987250fca 0x264e1f8858b0f7a 0x2b7e27888b90975 0x2b7c2638b830fc9))) (q (q (w 0x107c1b183f1027a 0x1f7c3bf86e10fb6 0x1f642ff846f0006 0x1f4a56fc5fd09da) (w 0xf841ec8adf120e 0x28c256fc0030bfa 0x1f8456f840910fe 0xf641f087d91326)) (q (w 0x10f42fe85ff09da 0xc41d846f088a 0x1b843ed877f0fbe 0x1f7c1fd83688bfb) (w 0xe2fe80030a76 0xfba2fec2610491 0x1a9c5c246e18116 0x74412649938d82)))) (q (q (q (w 0xa7c2fc4a319342 0x13c626384f095bf 0x1abc30d8aaf0ec5 0x2e14354891311e6) (w 0xc1b5846f15db 0xde457687d895f7 0xc1b5846f0fc2 0x178c3e985df0fca)) (q (w 0x15fc24a89bc95db 0x1f62583c40514ce 0x1f7c58389bf15f6 0x177c3f285ff0a76) (w 0x2bb429085e30fa6 0x26f42bb86d8960f 0x14ee3f1853b0fbe 0xc2c2a089610fa9))) (q (q (w 0x23cc42885ed0b96 0x28c436186c50ac6 0x14ec1f883df09e2 0x123c1bd87e30b5e) (w 0x11bc3ef8afb0fb2 0x14842f187d30006 0x131c576858b0f7a 0x177c3f28b070fb6)) (q (w 0x15c4120859a87bf 0xeac1fd857f07d6 0x162c28787bd07be 0xf7e2ff8aed0a42) (w 0x165a29dc50f134d 0x269c1fd857f0a5e 0x2e1420f89168db3 0xf7c36c853a8f7b))))) (q (q (q (q (w 0x2a143a2453b8006 0x1ef426487db13fa 0x1abc32387630262 0xdac23787d9170a) (w 0x27ec3ef853b0006 0x932001c77f07be 0x2cb44e143df8062 0x9ac125453b893e)) (q (w 0x245e26385e88db3 0x18024b0c1bf0a71 0x234a4fdc59b0ac6 0x15fc2cd4a858616) (w 0x22e645c84b895db 0x24542294afb89e6 0x1f7c3cd4b07897e 0x2d3e044824a8f37))) (q (q (w 0x28c0f383a5003d 0x2dce0f181d0803f 0x1e6a5cdc1bf048d 0xbe25cfc3230642) (w 0x166a5e0c2fd017e 0x1a9c5bb4bc78442 0x4c40aa4bc98d82 0x2f360bc875a9797)) (q (w 0x2f3e1bd808707d9 0x11aa5e8c27f0b4d 0x24e2231c463172e 0xd025cbc1a904c2) (w 0x23641a1497d92fa 0x2f4e436846a91b3 0xfb25eac0bb033d 0x21442e6486f90de)))) (q (q (q (w 0x2f660fd8b0a97af 0x9325edc1c70585 0x23625eec19d0336 0x78c0e648d9859a) (w 0x259a0e6c5370a7e 0x9fc1594bdf8a8a 0xc240bb834097c3 0x270421e846a97c7)) (q (w 0x10243974be586f6 0xe8429e4be784aa 0x2fae1bc853e97d3 0x7321bbc37706d1) (w 0xa441604bed86f2 0x2fbe16181cf0356 0x13825f8cbd308d9 0x9fc2d44bf387a2))) (q (q (w 0x2fde4a2882e97eb 0x20aa5fcc50f0ae1 0x2d4e28c851b16a6 0xde44da886f141d) (w 0xd5c288896690df 0x2fee1378b608a23 0xaca5fec40904f5 0x1b25ffc6830f5e)) (q (w 0xb0a036c6090c42 0x2cca310cbef0052 0xfc45ba4c0184aa 0x1bfe37f85ea96eb) (w 0x14e21bac3751345 0x2dec28349a38a92 0x2fa61b98be89807 0xe02602c94916d5)))))) (q (q (q (q (q (w 0xa7c1484397872e 0x19c0348966980f 0x30262a9859680d3 0x302e2b783c90ae9) (w 0x1ca2606c0ed08a9 0x303e3fe878302da 0x15ba608c4d709e5 0x3b44f84c138b02)) (q (w 0x30560bd875a93e3 0x2254dc5e11535 0x1e7a60bc26304ba 0x30663f8800d0012) (w 0x240ce819b048d 0x11e450a4c1b801a 0x91c02d8ab6983b 0x3c60c4ab78492))) (q (q (w 0x307e5e08ab69833 0xbf260dc00f1835 0x3435f4c1f983e 0x1e34007878d0012) (w 0x17dc22485c29843 0x15ba612c5fb1847 0x1bfc2e64c278a1e 0x3400787a28dff)) (q (w 0x2a82614c8010012 0x217c2e74c2b8b5e 0xc0410e82fa90bf 0xce1be8032985b) (w 0x2cd2617c41f1541 0xca42c285df1846 0x30c61b5853e9847 0x2cea60ec41f1839)))) (q (q (q (w 0x26a42e14c338652 0x26a60fa824c8b87 0x15ba61ac589172d 0x177c0fa8c378b0a) (w 0x7cc4cf82fc9873 0x17062e185c09877 0x170e26384c90eed 0x1cea61ec9131239)) (q (w 0x1d9261fc7750912 0x1662620c7ed0992 0x131c3f24c438afa 0x311e2638a14988b) (w 0x20da015c02b17e1 0x16bc2d987b90e42 0x16bc39c4bf18a26 0x1aae3558b769893))) (q (q (w 0xbf2625c3210695 0x7f42ba4c4d8482 0xd741af84e6989f 0x25362e1894c98a3) (w 0x184a4eccc5113b1 0x2ffc19e4c538912 0x1034209836897ff 0x9c016824a98ab)) (q (w 0xb0c15f8c5797aa 0x9941308c2098b3 0xf3446784e098b7 0x162c3be4c5d8892) (w 0x72c0e28c5f8f1e 0x318e0fa8c1298c3 0x3196144800f0a1e 0xa9c502806105f5))))) (q (q (q (q (w 0x3082633c5ff0546 0xd22634c27104ee 0x13a45d04c6b864a 0x26762be899c9743) (w 0x31762fb8c5d0bf5 0x922636c5490b31 0xe9c4a74c6f80e6 0x13d436088b7097a)) (q (w 0x10143c484c90266 0x1d6c1f8871d02ee 0xcb419487810f06 0x1e342c4840118ba) (w 0xc9c2fb4c718812 0x15f4639c5e10b72 0x175c2f8859698eb 0x15543c68b451076))) (q (q (w 0x31e62aa8c4298ef 0x13da63dc1470a05 0x2c2634486c71612 0x2c241a0824f0b31) (w 0x17ec181875b02f6 0x178463b846f0afa 0x9d46354b098aaa 0x2d2a584cb090f06)) (q (w 0x2c243c489c30816 0x176c2f08c770f1a 0x102e63a8c210aaa 0x3082584c57d0bed) (w 0x2b8a5a5cb450dd2 0x2b8a63ac78d119e 0x177c2fb4c778ba6 0x1e0c4b98bc298fb)))) (q (q (q (w 0xda42c38c7d0656 0x31dc41d84430eb6 0x174c6108c750f12 0x1e043c685550aa6) (w 0x102e5a5846f0816 0x2d2c3c6883b112d 0x234427b49738816 0xc0c0a387890306)) (q (w 0x11bc3c68c5d13b6 0x1e0c2ef839b07e2 0x31a413a85930e3a 0x30846218897049e) (w 0x2b8a205c40b1696 0x102e4b9840b0b72 0x2bca468c5490f1d 0x131c279497389d6))) (q (q (w 0x31d62a885389697 0xda23bdc4810ef5 0x166a63bc57f0a96 0x2241f54c7f98e2) (w 0x1e42640c4eb080e 0x320e23784790bb6 0x32163fa84810e8d 0x321e002803108c5)) (q (w 0x322623c84810e9d 0x32243ab847b1049 0x204c244874c9917 0x323e2ca8248991b) (w 0x206a648c41f097d 0xafa645cc8b191a 0x229c2f54c938546 0x9741968348992b))))))) (q (q (q (q (q (q (w 0x326602e8246992f 0x10a264dc25d1841 0x2ec1484c9d8882 0x223264fc2c3057e) (w 0x3264125488d83fe 0xd744fe88ae9933 0x9d41378c20915f 0x175c2228c049943)) (q (w 0xbcc15f4c058bb6 0x28a42d542f3993e 0x92a514c41f16ee 0xfb2651c1e503c6) (w 0x2d721cbc397191e 0x176c6454c8f82ba 0x12bc2ea4ca588de 0xd8428f83670a36))) (q (q (w 0x1a8632b86a0994f 0x1e221ccc399007d 0x2216442871d0306 0x12ba654c9bf0a11) (w 0x1c22655c35d06c6 0x178c58a47098112 0x2cde2f08b36995b 0x303a4dac4ed1369)) (q (w 0x6145134885910a 0x32266448c8c981f 0x26ea53dc4ed14f5 0x13b45e749bb89da) (w 0x1bb600786ec979f 0x2f92604c4011811 0x6c461a4be589da 0x32360fa85fc986b)))) (q (q (q (w 0x19224cec5df1339 0x13b43e6464989da 0x6660cc85108f9b 0x31da288c1af1845) (w 0x177c2564c238a3a 0x2e0e2ef8b82895b 0x1a7a478c47b11e1 0x13b4437469f86a6)) (q (w 0x2e8e0bd8ba290df 0x2fc2390c5130e41 0x1c08345b18b62 0x6c45cb4105820a) (w 0x2e5e0058bd8820f 0x2eca5dcc1811771 0x188c03f4bb389da 0x58c3bb407f8c12))) (q (q (w 0x1fc460c4609904e 0x2f6618c895a8c47 0x2fc626481331749 0x3066018853316e5) (w 0x306c63bc32b0691 0x32c64e185d8995f 0x922659cc5118f5 0x16bc5c94cb58ad6)) (q (w 0xa4400381ce996f 0x32ee14f82f31973 0x32f628d851d0b31 0x32fe0e381bd1271) (w 0x1c0138c070579 0xdac1d38b06980f 0x18455b4cc187d6 0x331606982bc9987))))) (q (q (q (q (w 0x331e25e88c112a9 0x15b2664c1c3193d 0x77c64f4a6d94da 0x333615385d69997) (w 0x1afa667c2910579 0xb02668c08d0116 0x2552669c5d70546 0x3c5ee4cd58622)) (q (w 0x98c60b800d19af 0x3c3674c1784ba 0x20bc66cc009001a 0x141d7839299b7) (w 0x337e5bb881299bb 0x2072670c57717f1 0x26744034ce38b5e 0x339e2c9856c99cb))) (q (q (w 0x307a3dec4c90f79 0x31fa674c5e303fa 0x2e40a14c7f8b12 0x33b60fa824699d7) (w 0x230656788c10bd9 0x63a677c3a50081 0x1c2678c409080a 0x22404e43d587aa)) (q (w 0xc8c1908c1a99e7 0x166c1ed856c99eb 0x2e465c885da99ef 0x33e605c85e305f5) (w 0xb0267dc57d1535 0x157c2cc4cfd81f6 0x34062748af299ff 0x30925ebc5ad17ad)))) (q (q (q (w 0x17045af4d038bc2 0x13445524d058b12 0x20bc2d788329a0f 0x3400781a09a13) (w 0x1bb2685c5190012 0x3c0cd4d0d850e 0x2d82688c00d1a1f 0x13443ba4d1384ba)) (q (w 0x1936326867e9a2b 0x50a33fc2630691 0x345e5e082fd00c6 0x183a68cc03107d9) (w 0x3082096c12d0256 0xd3c191832104e6 0xebc2ba4d1b8696 0x5e468d871c9a3b))) (q (q (w 0x346e0bd878302b6 0x143a68fc8f315b1 0x2141264d219256 0x9b41398d0c9a47) (w 0x349623785da84db 0x704693cd0d0581 0x71c2874d29805a 0x34b62f085f69a57)) (q (w 0x34b2697c5e30add 0xe544dc4d318b82 0xbe24dcc46708da 0x12045bb4d338606) (w 0x34de07b81229a6b 0x34e601480270585 0xe6e1ce839b0bb5 0x267a1cec2870b89)))))) (q (q (q (q (q (w 0x91a69dc30100b6 0x34ec17c4d3d98b6 0x34fe07d873c9a77 0xafa6a0c0fd0581) (w 0x70c6864d43838e 0x25526a2c2c10586 0x15545c848a7914e 0x35261318b9a9a8f)) (q (w 0x34f268dcd1b0eb5 0x1e3c2c5877d03fa 0x22823bec1e30a9a 0x16642ce857707e2) (w 0xc0c68d82750efa 0x135c19183211842 0x1d6c19287930f12 0xc0c33e85988efb))) (q (q (w 0x15445c8467d84ea 0x346e0fe8d489143 0x169a69ec189069d 0xc9c17d4c95992a) (w 0x255c1a04d498bc2 0x34007874092af 0x1d063a980090ea6 0x76c1c784711189)) (q (w 0x218c27a83c1042a 0x25404b83410686 0x20f431286830d82 0x6f416140958c86) (w 0x3c004819c812f 0x85614482be83b7 0x26321c7c57d18f9 0x152458e43c18bbe)))) (q (q (q (w 0x240ce83c08c4b 0x190e685800f001a 0x29141c7851f0b72 0x190a4c6c34904de) (w 0xcac19685c717ee 0x9d463c498d931a 0x1bcc320498d931a 0x1b2263ec5a718f3)) (q (w 0xc946964d4b8b16 0x6dc0f582469a9b 0x3b406d874c9a9f 0x354e2c588189aa3) (w 0x20d26aac58b0ea9 0x13243d64d578b16 0x243d64d598d9a 0x1c626adc00d001e))) (q (q (w 0x2d720bcc17902ea 0x17fc6434b5d827a 0x4cc09e875a990f 0x357e09887649abb) (w 0x1d1c3c080dd0fd5 0x1d1406e87d89ac3 0x5a43974d639aa2 0x20846ad4d6582ca)) (q (w 0x3c00486c89ab7 0xd2a6b3c82b001a 0x10242ce4d698656 0x221412a83409ad7) (w 0xada6b6c7fd0e5e 0x7e461b4d6f81da 0xb340b3833e986f 0x3d407c819c9ae3))))) (q (q (q (q (w 0x15cc1e384e09ae7 0x16f42ff857d133a 0xebc298856c9aeb 0x15f44c182030b2e) (w 0x17fc41085bd1aea 0xa8c52782bf035e 0x14c42cb4d758356 0x7ac2bb84090ade)) (q (w 0xc2c17585eb1ada 0x1e2409e8d75104e 0xafc3e385ad0bfe 0x1a240d582a3149e) (w 0x1fb43fe87130cf6 0x319c67c819a9aeb 0xafc160802d054e 0x35d66ba8d778546))) (q (q (w 0x35e62a48d2519bd 0x12ec25f83b50d3d 0x337c20f847d08e6 0x35e44128813103e) (w 0x1cbc03c823d03de 0x190448988df04f2 0x13b409e88490c7e 0xd240ad824f0f12)) (q (w 0xa9c32d8d750696 0x6dc0d58a4f0f8e 0xa8c16080d3057e 0x1db232dcd770fda) (w 0xd2c3fe8d7582c2 0xa9c3c4884902b6 0x186415182c101a6 0x196e6bb87ed0cb6)))) (q (q (q (w 0x54c6bcc6b5159d 0xd2c0ad876d126a 0x253418c88c09af7 0x2a326bec8270eda) (w 0x1f403d81b50502 0x5642d285a90b16 0x1aec35b86470de6 0xe161c2868e951b)) (q (w 0x17fc094813d12a1 0x8dc15b468f8f12 0x190445e866b05d6 0x107c6bd49518c7e) (w 0x6d421a83849af7 0xed42d28cdf08b2 0x12ec25f86f111be 0x107c31f8641151a))) (q (q (w 0x13b440980ed14a2 0x207c405868f0b16 0x1f1c15185ad0f56 0xd2c0ad865b0fb6) (w 0x24ca1c2c789054e 0x35f26bfc25500f2 0x2a3425d84c1133a 0x16b43d5880b083e)) (q (w 0xe143fe865b0fb6 0x1e2415182a70d1e 0xe163e384ed1026 0x3b4347c4ed1025) (w 0x1e2432d87db070a 0x196e20f8bf4870b 0x2a362df8983112d 0xba42d484b50bd9)))))))) (q (q (q (q (q (q (q (w 0x12d645e86f111e6 0x13cc5fac5ad163d 0x146c2ea4d7d8bda 0x13444604d818a3e) (w 0x1efc25e48c18632 0x45606581148f7f 0x2ace3ec8d631565 0x360e1148225013d)) (q (w 0x4f46c2c07902a9 0x31ec2f284e69b0f 0x13ac1ff8369072a 0x1e43c34d89902e) (w 0x26ce18989b29b17 0x134e26a84d30d31 0x72c6c6c0f70585 0xb4416486109b1f))) (q (q (w 0x34ee0fd8d3a9b23 0x364e19483270f51 0xafa5e8cce317a1 0x22cc19e4d959a1a) (w 0xce419d86fe9b2f 0xcee04582488673 0x2b4638b8ad105f1 0x92a6ccc08b1149)) (q (w 0xb9a6cdc08d038a 0x2afa6cec5a70e02 0x10bc1d983870426 0x12ec27a84f30bde) (w 0x19cc35c86c70e16 0x2ef417587bf0cf6 0x5bc18584c7027a 0x36862a485d69b3f)))) (q (q (q (w 0x2c9443183f115d9 0x23a412785d908de 0x205c0b788950682 0x35c43a6867b0d8e) (w 0xc2c17386730d06 0x204a576c7d90ff6 0x12a42ec4da39222 0x31d60df8c749b4b)) (q (w 0x1354325c64b15dd 0x16b42f585ed0426 0x1a0c3858aed0682 0x225433982cb058e) (w 0x20540b7827f05ce 0x1fec18587d90f4e 0x22563c38da303d6 0xd02576c12f0ed5))) (q (q (w 0x13040ad85ef138a 0xc2c20289ad0a12 0x99413087a8938b 0x225644a87ea95df) (w 0x369e1d3813d1421 0x101451d835f1b11 0xeac2b94d8989d6 0x16043d44da98afe)) (q (w 0x27144fe874c9b57 0x205c341870b1ae2 0x105c2ce49c58616 0x204c27589c49b5b) (w 0x19ec33986b91b4e 0x302c2ba813d05d2 0x271613f830b0a1e 0x6c0da81350da9))))) (q (q (q (q (w 0x221c4bc82e917a2 0x20243d786730e2e 0x9fc18585e50f4e 0xe341df8abe8037) (w 0x25542f58213086a 0x1c2c44585cf0b9a 0x338c00d86830df6 0x2054404881b11d2)) (q (w 0x1f643fd830b0bca 0x10d62638a8a8037 0x10d2605caed05d1 0x6c6d1830b02de) (w 0x1f643fd89c50a42 0x13ac2038508938b 0x27164e287869b47 0x36be23784c11359))) (q (q (w 0x22563f588951389 0xcfc4e2c1610ed5 0xc2c60586730d06 0x1fec3c387d904fe) (w 0xe4c01883ee9817 0x158c2b58c6d0bfe 0x1cc127824b0492 0x186434188810682)) (q (w 0x4f4174867b0ce6 0x9fc3c389c50616 0x1fec3f58c0b11d2 0xae244ac8950fb2) (w 0x1cc5d84c0b836e 0x191c30d815505d6 0x3a40268a549763 0x220450884f501c6)))) (q (q (q (w 0x186435c86c71092 0x131c09e82e90cf6 0x36ce188876a9b63 0x1f6413f87a71b62) (w 0x212469e8d629b63 0xba4409867b0c32 0x1f6413f813d1b62 0x36cc3c382690fd6)) (q (w 0x1daa69ec8950fd6 0x22fc0ac4db182c6 0x1daa6dbc2eb1b6b 0x99c3968db982be) (w 0x34f40ad8787069e 0x26646b84895912a 0x1f643a68d63059a 0x34f607486029333))) (q (q (w 0x29c00b838712c9 0x17b41de80450876 0x5540a984f309ea 0x1b1c385814f029a) (w 0x19ec33986390c32 0xc4409784d705d2 0x4f42638b0c814f 0x36f614f89089b77)) (q (w 0x16726dfc54d1885 0x25d21cfc3a5073e 0xa94090811f0046 0x37060148b7292eb) (w 0x2e526e1c1e31885 0x31bc4404dc58992 0x371e59285da98df 0x2c92547ca8f0ff5)))))) (q (q (q (q (q (w 0x17d42ec8dc98b0e 0x372e44a881d102e 0x1ea410e821f0bf5 0x370c1248dcb0b72) (w 0x177c44a881d0496 0xcfc0aa88e900e6 0x1a0c5478895103a 0xba433d86190ce6)) (q (w 0xc2409787d904fe 0x1e1c3f587fb0ed6 0x1f6413f87ea951f 0x26664cc87869b87) (w 0x26646e5c3090ed5 0x370c3f58a8f0ff6 0x258e09789629333 0x38c07480450c05))) (q (q (w 0x1160978a0b02aa 0x18640a782110c16 0xb1c174867b0c72 0x20241a0833f0596) (w 0x1fec3ec87a7102a 0x1dac4b1812f0982 0x26643fd8dcb0f0e 0x1e1c4e287eb1b86)) (q (w 0x127c28242118ff6 0x128462a49639622 0x20724ccc5050a0e 0x243a547c8951686) (w 0x2bda588c6cb0c36 0x28bc2cd4dc38afa 0x2ec42be86cb145f 0x36c43f5812f0992)))) (q (q (q (w 0x37361a482109b63 0x2aca6e7c5df18b9 0xc0c6d84ab382ba 0x9a46e6876b103a) (w 0x1e1c40988950422 0x1ea2108ca8f09d6 0xe1c47b4895865a 0x13d421b8045077a)) (q (w 0x1b1c0a6814f09e6 0x11609786390c32 0xef6022867b121d 0x2d5a00dc58b0035) (w 0x10de2c58819098e 0x2a3e2d6846f14bd 0x205c4908c0518d9 0x10dc00d4db19032))) (q (q (w 0x1fec3e2881302de 0x1e1a6e6c787103a 0x156c5aa401b8036 0x1014488853b14fe) (w 0x205c2c588191242 0x373400d855b8f8a 0x207410887c50fd6 0x2d560bd876a8037)) (q (w 0x15046b54437886e 0x15fc2078a7e9b9b 0x205c49085db164a 0xf441b44dd18a42) (w 0x19ea6e9c59b1292 0x4bc26b82eb008a 0xace48582b2808b 0x25a2485c7d904fe))))) (q (q (q (q (w 0x19dc29c896990a2 0x9fc6ce82e70a16 0x20643f587d919c6 0x206c10887c50b16) (w 0x242e3f5890b036e 0x9fc5f084b50cd1 0x8dc40d881d19c6 0x1f143f587d91216)) (q (w 0x1143b544b58422 0x1e9c40a880902b6 0x38c30640459026 0x8f415c807b00fa) (w 0x19dc36986170cd6 0x367417381b50cf2 0x1e9c4048ce304fe 0x1f142c587eb0fb2))) (q (q (w 0x2f4230bc81b0422 0x4d437986d5036a 0xac41738db70cee 0x185c0dd823b055e) (w 0x162c3f587a71012 0x1e1c25a82110f8a 0x17b209ac7d91036 0x1c5c2bd870b09aa)) (q (w 0x338c5e8827f192a 0x364436a86e5036a 0x205425a813503da 0x204c3f587d90f4e) (w 0x8443e2858b103a 0x1fac40e8db31036 0x38c0748ac2826b 0x1864378815917a2)))) (q (q (q (w 0x1e9c404866d0cd2 0x1f646d980448377 0x93c117834f103a 0x1e1c00d87eb026a) (w 0x35aa022c2110f8a 0x29c3b5413584f2 0x4d4396816d055f 0x20743ec827f1026)) (q (w 0x248440488150f4e 0x1f143f5858b008a 0x6e3c3801b0422 0x29da022c9211ad5) (w 0x15dc4d6859708de 0x1c2c4aa85eb0982 0xb9c33b867310a2 0xb440cc42b1880a))) (q (q (w 0x38c0748bd10592 0x6ec48686f317c2 0x8dc0f781ed0cee 0x4bc158890f0472) (w 0x206c671876b0622 0x1f142c58787103a 0x6663ec855b04fe 0x228a0ddc0e31a79)) (q (w 0x66400d41ed89d6 0x17b200dc2110fd6 0x270c2844199898e 0x182c34681b483df) (w 0x8442c587c48563 0x2ffc11782b2896b 0x1f143ec87eb04fe 0x224c19e42b38422))))))) (q (q (q (q (q (q (w 0xacc13f8233046e 0x8443e287d90fd6 0x260a159c7fb11d2 0x29fc3b084d58b6e) (w 0x206440b89210afa 0xacc00d86178bbe 0x1fec3f58dcb096a 0x19e62c586168567)) (q (w 0xef23b0c32b1129 0xd2c3c389dd02b6 0x1dac3b085fb0982 0x20242be85df13ee) (w 0x1f643f587a7102a 0x206440982b30036 0xef610887c50b16 0x1d8603e807b0c19))) (q (q (w 0x80c02e852f07d1 0x36a44d383ab1127 0x2a344c181af09c2 0x17ec2fb84490b82) (w 0x84440b857d0bbe 0x20641de83030036 0x12d430b43bd896a 0x166a1dec01b077a)) (q (w 0x358c3c344b58afa 0x22562218dd28c2f 0x1d32451c46f0a05 0x2334576876b1566) (w 0x1672485c787102e 0x23343a6490d880a 0x206c159890b05a6 0x6c3ec87eb102e)))) (q (q (q (w 0x8442ad401b877a 0x2ec200dc01b077a 0x25544ab8715049e 0x5bc18584c7027a) (w 0x846409881b0fd6 0x131c6cf822f12ad 0x8443e2816f0616 0x1fac40988151012)) (q (w 0x84640e87871036 0xace32786b10915 0x122e10d82250ae5 0x156e2f78577145d) (w 0x1ac613b82710f51 0x14c03b80af1431 0x29ac2f782e90776 0x2eb46cf88811092))) (q (q (w 0x22dc47984c7027a 0x1a0c342883d0ce6 0x93c13583410e5a 0x204c3d388151012) (w 0x1de3f5881d0616 0x1c546d38ce10bdd 0x367c5d881eb0d76 0x205440484c7027a)) (q (w 0x36c4290830b1026 0x8443f5881d00ee 0x212203bc7870f8a 0x7ac495490b81a6) (w 0x2abc3b5495780e6 0x1a1433988b711e6 0x326462b4a2f8d06 0x29de0e38bdb057e))))) (q (q (q (q (w 0x204c3f5843700ed 0x2d543fd8211103a 0xbaa03bc8130ff6 0x84609e888112ae) (w 0x19cc4248ab905d1 0x4f41a08683107a 0x32fc4468c58886f 0x6c21b87ea92af)) (q (w 0x143c11f83c0951b 0x17dc1518d43057e 0x9943d48a8d0606 0x15f44ab824f04c2) (w 0x1e1c00d88170bbe 0x2a3664c8c5892af 0x1fea559c50f0781 0x13d24abc07712ae))) (q (q (w 0x2b843b54bb18992 0x26742ec84c108de 0x1fac1278aef0b72 0x34c2648b0c95c3) (w 0x1dac632812f0582 0x155462c81c5114a 0x12d4621888d07e2 0x177c2be8ae114ee)) (q (w 0x1e1c00d87eb102e 0x1dc3fd881312ae 0x255e07988a4911b 0x3412446c88d0f89) (w 0xf02570c7a90442 0x8ac0d7850f14da 0x223403b857d0bbe 0x80c10e8d0494db)))) (q (q (q (w 0x143c1e0856d00ca 0x177c446822b14da 0x12f2536c0770afa 0x19cc45b82eb14c6) (w 0x1dac18483410d06 0x298e26085df13ba 0x2f462be87fb049e 0xc0c4ee822f10d1)) (q (w 0xfc462e8a6309ea 0x13045e884b515ee 0x204c3f58817133a 0x15f42ef888d0ff6) (w 0x332c00d486980ee 0x327a531c5df15c2 0x317410e83c10a62 0x310c6df8af70f52))) (q (q (w 0x29b44348a63096a 0x177c00d88170afa 0x1dc446867900ee 0x1de3fd881316aa) (w 0x331a434c1bd193d 0x36241d389dd09a2 0x13ac2028a670ed6 0x1fec3f5830b00ee)) (q (w 0x1e1a446c81b103a 0x20f400d87eb0422 0x29da108c6830ce6 0x22341088b33049e) (w 0x1fec3f5881d0616 0x308a108c7c50036 0x166c2ce818714e6 0x1cb416e84170e9a)))))) (q (q (q (q (q (w 0x2ccc600833f049e 0x354c275830b145e 0x1fec3f5881d00ee 0x2cca108c2111036) (w 0x3622446c81d145e 0x1014533859b0ac2 0x2234127881d0c02 0x13ac3f587fb00ee)) (q (w 0x14ec2ed488d80ee 0x205c44689dd8a92 0x1cb2108c21100ee 0x2d0c1084045808a) (w 0x223633c87c48423 0x1de10884eb00ed 0x1e1a108c1871331 0x1de3fd8077138a))) (q (q (w 0xaf24ccc1610f0d 0x25d614f81ab12ea 0x271626389e11b0d 0x1b2517cc050b31) (w 0x3641e180470432 0x53c17585ef01aa 0x18ec30d88f31416 0xc4436586c30c8e)) (q (w 0x9a4527406d825e 0xb3c19f40d98a92 0xf0e12a89de8433 0x25da531c2cf0ec5) (w 0x3b45bb4a6d883e 0x2bde263883895c3 0x17fc17d830311a5 0x2d5626389e091a7)))) (q (q (q (w 0x162c5934bd196d2 0x1b1c5a54bff898e 0x9544c54c058d12 0x262c5e887829317) (w 0x2c0c4c54bd1980a 0x2f4403c8783098e 0xb3c03c8a9c9607 0x107c2d44a9d84aa)) (q (w 0x4dc075896697a3 0x5540ab82db0276 0xc4c34586470686 0x13cc1e186cb062e) (w 0x68a1e1c079098e 0x29441658c05977e 0xb2c18b8c0498af 0xd0c1a08a510536))) (q (q (w 0x1b0c345864711e6 0x6dc11e4c058d96 0x34c17e82c303d6 0x5540ab83030252) (w 0x1a2c32e86470682 0xb6c57c423d8bfe 0x1e143bc8bfe8cbb 0x12ec028869e95f3)) (q (w 0x13d41f9841f0972 0x20b42388477098e 0x316636586bb08f2 0x173c19f85e709e5) (w 0x214434186c118cb 0x319264ac641107a 0x1ebc36386830df6 0x1cac5ff4c658cda))))) (q (q (q (q (w 0xc64309471f8e3e 0x340cd82c497ff 0xb16686800f0012 0x35aa663c08d0499) (w 0x135c5ff4ccb8a9a 0x33860db887297ff 0xbec180821d0665 0x1a0c5004d3d8bfe)) (q (w 0x190441e83f110a2 0x3b409881531446 0x1f943bb8793059e 0x1b2c32387b69403) (w 0x2244c74d8989e6 0x36460c8826b0322 0x1f5423c84d71b11 0x1e0c40388050ece))) (q (q (w 0x166c1ea809c9b3b 0x2ab26d3c409010e 0x93c36188f30812 0x135c18c8ba309e6) (w 0x55a556c4790ec6 0x32546328d6f0476 0x11e455682cf01da 0x1d6c1678844955b)) (q (w 0x280423c8aad0efe 0x4ac3b04a0188f2 0x9443238b6914a2 0x211427982c70d96) (w 0x17ba422c4d71746 0xb1c12886970776 0xd0427a89f3155b 0x20f447986830d82)))) (q (q (q (w 0x11dc23887b70c7e 0x1e4426b8319108a 0x1ed441c87750fc6 0xaac500880f105a) (w 0x6440ad8d9d1b22 0x7ec0408628908b 0x92264ac6cd18cb 0x34c03982c105ea)) (q (w 0x3646094815302aa 0x21dc4a38bff1929 0xc0c4a689de992b 0x93c12f8d0d05f2) (w 0x2041268249037a 0x325441988c303f6 0x21dc4a385ff08f2 0x2b2e0698aca992b))) (q (q (w 0x1a0c1608301107a 0x93c12f83411a1a 0x2041268249037a 0x1e44367831903f6) (w 0x325441788390eea 0x32564a385ff10ee 0xccc366820105f9 0x17fc0d581a91456)) (q (w 0xbec0fc8d0c9b3b 0x25541818db185fa 0x17fc27986c311e6 0x251c6ce894d0ee2) (w 0x4a44a68ba49b3b 0x11e46ce84791b67 0x94630682509b3b 0x2ffe23c8bff1b39)))))))))) (q (q (q (w 0x1ec03e812b04a1 0xc0c0ab815313be 0x34f417d80d30526 0xbf2095c5ff0582) (w 0x253a128c227043e 0x80417e8333075e 0x143c60942938bfe 0xb0c68681cb03f2)) (q (w 0xa4c46180f71456 0x1b2c323812b050e 0xaac4a385ff09e6 0x1ee441988311022) (w 0x32544a687930eee 0x11e46d98bff08f2 0x3dc100819a8257 0x17fc15f82c10602))) (q (w 0x72c6ab4bff928e 0x1b3a6cec0f70586 0x2ffc1438d9d0526 0x4ac64a82ab128e) (w 0xbff82b6 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14564114486),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(13,117660227911766),(15,70427603630808318149271692),(21,8191322725120096723079),(25,8523143442064859005063),(26,106114617442449),(34,9187442415791483043856),(52,16616688715103144019930474951534026758),(54,480499473145944359174848778923432426545168),(59,117660630597718),(63,163421989087055435124835434502),(74,214768032062890090241803503869556212477074084810858510),(75,100617059377302),(83,20771215915279992755492794126762762269),(89,7969948301930314014856),(96,127008022683795),(108,75264229323044360119787688),(130,117659959230615),(131,1117022465396433069),(132,963870386218524806),(136,3691651116952316379195664612212768),(138,381162111102365694651421762979758390525960),(149,188591443028348073125532820498867532612195357859258400),(150,123615100178952994481725446),(154,15570837649),(156,11806479223652350337056),(162,1523867),(163,125359426797777),(188,684626314707345437),(201,80273610948643),(204,1711436585662947388),(205,91819019944070),(206,94018043199622),(207,98416089710726),(208,124804368777350),(209,14905419600110310195234),(210,95117554827398),(211,99515601338502),(218,23757373539),(221,117570471175457090184601610),(230,8523413684433464967302),(231,1035923583082487942),(232,1035927981128999046),(237,8412526040113959207050),(246,15101264032),(247,75264044999740253590356128),(248,1342097980676988938),(257,837765199746654346),(264,8412728729588269785233),(266,100617462005907),(268,11806461178467179749408),(286,71948988712245071390695617676752183310),(296,1126030211521290394),(297,122059549434001),(301,247603725700719154157431570448),(310,68915893003520062491336849),(322,11289668611578937106450),(327,100067639189650),(328,102266662445202),(329,76170554748372457339699339),(333,114859759342597481028821024),(341,1425454),(343,291302477300238610762291549787091032604703),(344,30831298194872739230449698),(345,2434136767347830231678982132613144),(354,68915671624575129729958038),(368,614054529363309102598229131288),(370,1666432477508304994),(377,1130507422601216166),(412,309521584107519482296655028257),(413,96768768688267),(422,106115422855328),(429,14794739153262386675778),(438,12618009843415447429145),(439,1468229558448218118),(442,122059280728199),(443,8523422700980582056135),(450,9039913525041905909856),(455,16980541628),(457,8486502190684971319430),(459,576949579732933284546512797830),(460,896308694488260742),(461,16711819465),(462,9298262511619103187123),(463,13490323593),(468,181424519471114),(478,1008923976758902870),(480,16980394154),(481,93547158510479405826523912558323531735231469273210897),(485,62871706699349633019265160),(487,1067476821644869837),(490,130303671771274),(495,896312544523829383),(508,14020088512499308568635),(511,15101149382),(513,125358554357905),(517,139104932429854),(528,247614305056154502556540813318),(530,8191327264458348347539),(538,75264155229776004036132896),(539,55310754594347283441254431),(561,8191327264457341853834),(581,137452510912685),(583,1121521666105204940),(590,136905573982361),(594,76473745596118427655340192),(598,1139547060200743126),(602,16980246704),(617,123315045737123898500644930),(618,1139547611365933265),(622,2072801),(625,16913268957),(626,68916963040788673358667911),(632,1585335794821431376),(636,299616551934913576221182001177),(639,1013432526269063356),(646,136355079839911),(647,1884387),(648,139104865444013),(669,1121523865866739929),(675,1621353597059530792),(684,1117020816129196200),(685,940940821822832013522380488736),(701,200118431744044),(710,26106183726),(728,623991297499098544450279325740),(730,12987052816778589241376),(735,138555110105300),(736,9224489064268377325748),(737,16912228445),(738,138554908508340),(766,96218878656654),(769,14351864145614343323654),(770,999913476620140679),(771,14499438098204019736582),(772,1135030259721445407),(773,14315123789751604543522),(774,14942159955973048975366),(775,15089733908562725388294),(776,15089887040847405711394),(777,37783396411922746716946464),(778,4612231002365173891101),(779,963870386016665623),(780,3514655),(781,3547451),(782,4612172457770182328380),(784,69520097640890996886749327),(785,837768498281513018),(786,9187519004478308466856),(788,96218677125262),(792,3514649),(793,3547417),(795,3416349),(796,3514653),(797,3547421),(798,3121439),(801,1139536062131306664),(802,9150593972441799458873),(803,3547423),(804,118761685909639),(805,32946918275615548856664098),(806,11695686131284848214050),(807,14499591248083033849922),(808,26307510318),(809,229255959691314),(810,247603725590029681966163705866),(811,3350827),(812,7822338331537795268742),(813,1666395639640449079),(814,8194403001458791881268203455152162),(815,9224475521579966939290),(816,1126003273486426266),(818,1126034609567867034),(819,37781330205429911982964758),(821,3449143),(823,3547447),(824,8228094636420488282251),(825,3383611),(826,2810171),(828,1139547609284395055),(830,114856513021938616102789212),(831,106115489980585),(832,80273610948675),(837,3547457),(838,3187043),(839,123160268374102),(840,3219811),(841,14647165200672710262850),(842,3285347),(843,14942313105852063088706),(844,15052993570294320398402),(847,3689727158897085054986),(848,2711851),(850,3318097),(851,3383639),(853,3579082729849721454614),(854,3514711),(856,963869288183242838),(857,2842945),(858,2842911),(860,3514715),(863,80273610948638),(867,3514721),(868,1035908187906162790),(870,80273610948636),(871,1116972981198831736),(872,8412728725739308417174),(875,3383655),(876,96218408689806),(879,103366643802266),(880,999910181239644299),(883,20106601897586841678289148997976522786),(884,139104932790453),(885,1414199006430904349),(886,1026919683100868776),(887,176483629695074),(888,3416435),(889,3449203),(892,11806208973589243494429),(895,37783396497499936803749944),(896,3039547),(899,999910181239398539),(900,80274080784430),(902,1715919842378825750),(903,121509995192496),(907,3383667),(911,356564513825117191231429148688),(912,2454431560583041301546289728946210),(913,1067468022397354126),(928,810742502202212376),(943,3394570222326268510222),(944,122406174417886809864421391),(957,4464634531228745654297),(958,1008912432088178718),(970,127008761110663),(971,783706608773414958),(973,819754099772031030),(975,837749804301860922),(977,864771402066083904),(978,1896081970556502072),(980,963869287847886934),(982,1008886590141939808),(983,3383607),(985,1950089428668399638),(987,10551929453568162258973),(989,1135006073687965820),(990,3579064714900315283482),(991,3394534208924291514394),(996,127558852468871),(998,14497276105),(1053,125359158403281),(1054,3383583),(1055,2629919),(1056,1445673074652561430),(1057,9150621011629736509529),(1058,5111781306086636785867792222789719),(1059,1292568831210160160),(1060,1288061931168718870),(1061,999913480042930315),(1062,1126002723327918234),(1063,1292568830941724704),(1064,3449209),(1065,3088705),(1066,1445722008624889912),(1067,36574286156377732283760672),(1068,1008908577555079195),(1069,1026940026482163865),(1070,114362766901263),(1071,36574286124867380446691360),(1072,36574286124865180886564896),(1073,12986944725439260139551),(1074,1035930175721955355),(1075,2892063),(1076,837770148085883049),(1077,8486150848330982481935),(1078,14564352146),(1079,1040456872677785742),(1080,8412715216040072102030),(1081,102816082608270),(1082,100617059221639),(1083,100617059246215),(1084,10551929455768729026591),(1085,94012136865822),(1086,12282380311),(1087,6715398548333900587023),(1088,1288061931168718862),(1089,10551974495063806042126),(1090,123158188392481),(1091,11437526296992653131814),(1092,1012661248707141040212998701062),(1093,11806479192865622130736),(1094,1139547609285115990),(1095,10551974489564368805902),(1096,2629947),(1097,4726373434563204072960972771655851),(1098,1026942225639669936),(1099,16980443344),(1100,15839592673),(1101,1044962122311065775),(1102,139104999981258),(1103,19647258394216945615552526),(1104,1135044010798645417),(1105,1013431976714698841),(1106,963850593868234838),(1107,1670904189352116284),(1108,2892097),(1109,1445708812874547232),(1110,12953395360),(1111,8412728729586994774169),(1112,1292586425543950368),(1113,3121473),(1114,4612230989719649124381),(1115,3383643),(1116,194069976989770),(1117,2842939),(1118,3416379),(1119,2580767),(1120,4612208481068501950493),(1121,1134987379708313724),(1122,2028448957264014187371642338213922),(1123,1139536065151606993),(1124,9335079445722031653024),(1125,127008023118026),(1126,1139536065151377561),(1127,1139536065151606984),(1128,136904834859038),(1129,37056023633853615061444443393793392672),(1130,12802977195804668166176),(1131,2629943),(1132,19647073926779507122053142),(1133,2810167),(1134,139105000005852),(1135,3449175),(1136,2810143),(1137,26599578080272879938953242),(1138,3088727),(1139,1292563883072307222),(1140,9150548936445525671993),(1141,1040432131183337622),(1142,1396148323769171990),(1143,9150593984536427307062),(1144,3579060207452397232153),(1145,3416445),(1146,64684652643872754857623598),(1147,14315123807345938333762),(1148,139105000005820),(1149,1621353595046060072),(1150,14228545685),(1151,16980361403),(1152,1126006022265520301),(1153,1126003273486450827),(1154,102816149790886),(1155,941363385345630350),(1156,12953551023),(1157,1288112510515544095),(1158,15571099824),(1159,1414163272303042586),(1160,2048225),(1161,3416411),(1162,2842967),(1163,1711436585663037537),(1164,1135044010932404326),(1165,1040453574143377550),(1166,190221686333466),(1167,1135013220848730158),(1168,1121524414682021974),(1169,139101174341792),(1170,8191291226312863252614),(1171,68917073707744515891708064),(1172,103916131229862),(1173,1040432130981970062),(1174,138542827675707),(1175,1035930175722233917),(1176,16926990841650492131713038),(1177,19647110820264355939139598),(1178,123151745015835),(1179,999917329071677587),(1180,9150648036531136495784),(1181,134702658117778),(1182,869295345141883022),(1183,126450682781723),(1184,126456320278555),(1185,9224218816401341063338),(1186,2040037),(1187,102816619372691),(1188,14564270256),(1189,1040450825363832978),(1190,16913268829),(1191,137452511010989),(1192,710595718614070529746301829142),(1193,11806208971939372072977),(1194,1711436585998450748),(1195,64684283546847403920375894),(1196,1715907196183052320),(1197,37783211921949166198521888),(1198,37783211800349227211816989),(1199,37783396497499936804012088),(1200,1044962122311000233),(1201,9187505493132355272864),(1202,2028448957264014187361744988487686),(1203,2028404384168011861222355525255174),(1204,1896143544348737592),(1205,1693419986251063352),(1206,13872496542762679066649),(1207,138555109056542),(1208,1126002723126460477),(1209,1843387),(1210,57128497300361709953925264),(1211,1666400589724663858),(1212,1396148323836420118),(1213,1116976274834137143),(1214,19647258443765338347929626),(1215,9298028310144358940844),(1216,138551418634409),(1217,15302557905),(1218,1414162722278686746),(1219,3121467),(1220,14020088509751603503133),(1221,96718529974000387191210001),(1222,16980582593),(1223,102816149790862),(1224,6957492967278382196123699555794976),(1225,194069708595270),(1226,864757652734271518),(1227,1666385743700254775),(1228,963817603619627037),(1229,1139548157295632477),(1230,16980345013),(1231,103915594293390),(1232,96218677321870),(1233,136904701657254),(1234,129757875929289),(1235,16779067597),(1236,96218878623886),(1237,1121524411998199942),(1238,15101296856),(1239,12282150963),(1240,9150449786876590481433),(1241,123617277192009961460531234),(1242,127008023068814),(1243,864759852227338299),(1244,68916963067816319242567830),(1245,14430060745),(1246,9150648036531136757960),(1247,1026944424662982860),(1248,118211594076295),(1249,1121521666642092236),(1250,309514329519363418673834614801),(1251,1026942225236975816),(1252,309517654212968340240143351840),(1253,13872496542762007986201),(1254,14832787602),(1255,96218408665227),(1256,129757540335803),(1257,68010268680587349425651862),(1258,1013431976446238880),(1259,9224241334398806737050),(1260,1135030816055304352),(1261,1139548160517677269),(1262,136904701673697),(1263,29319845722916825407553568),(1264,1292586425544015904),(1265,29319845722898681519357974),(1266,10551929440923711389721),(1267,15235342503),(1268,100617461874835),(1269,3394534208372723671062),(1270,8302034753246612430993),(1271,1292566082363932698),(1272,26296202859679909463449614),(1273,11806479192865420607517),(1274,73752592532275843088703636),(1275,129757875806377),(1276,136904701509808),(1277,122059750768811),(1278,1026944424662892697),(1279,13959503921),(1280,5111617874122546335247912873091104),(1281,931027631282565655659077173273),(1282,1126034609567867050),(1283,1292586425275514912),(1284,29319698112917294823981070),(1285,10551803340134145040406),(1286,684626310412361752),(1287,127008023134358),(1288,1558314197057093658),(1289,8191291226312863441040),(1290,3579082729849385910298),(1291,522471439019425866),(1292,2804242887868810346502),(1293,139104999981261),(1294,1126002722589589565),(1295,16926990841650492131721238),(1296,26599578134303431016497166),(1297,29319698112917294823981078),(1298,127008090284179),(1299,106114214789265),(1300,441401147832811542),(1301,100616656593031),(1302,309517654397557380915957006361),(1303,136904768782512),(1304,8486322025257252274310),(1305,1589839395724034140),(1306,137454390165674),(1307,122059348295761),(1308,122059347337287),(1309,8486502190685374464200),(1310,4612172457769645342746),(1311,999910178085257351),(1312,15101149319),(1313,123708011675801),(1314,12953551017),(1315,1950088878576943126),(1316,69521462812557838596030598),(1317,1585386372356341792),(1318,1121520016703463627),(1319,1035928531555958952),(1320,10551929453568162258970),(1321,12953321617),(1322,2988710328605905862662),(1323,1139548161323008205),(1324,14161469587),(1325,136904701575337),(1326,1044962120431968425),(1327,136905574113496),(1328,999913479774462087),(1329,819721656997453852),(1330,1855536378965262368),(1331,1035949974448898253),(1332,1711502556964552764),(1333,1558296053571608607),(1334,1666400589724704818),(1335,8560316192426536075464),(1336,12953452605),(1337,1013431976244936864),(1338,15839133801),(1339,127005875372207),(1340,1585381974309797920),(1341,127008090284242),(1342,1418702609883824188),(1343,136905037242576),(1344,1126002723126591515),(1345,12282380423),(1346,37783396371375504717447200),(1347,1139536065151565984),(1348,563009332015751197),(1349,616563959642325039907743432736),(1350,100617126535334),(1351,136904700764249),(1352,71334297747781722267123744),(1353,810743601982406702),(1354,164713282278481511039913544070692832624646),(1355,126457394716847),(1356,1558296054444023839),(1357,1139540462862344379),(1358,299607786041963098112555999249),(1359,100617260769449),(1360,563013730599133213),(1361,3394597274164025049110),(1362,4464526444834265972761),(1363,203965581639706),(1364,157786093273114),(1365,136904701657286),(1366,2329486767356351424437063343924869841002446768916767563810),(1367,14021083914122044071965),(1368,14020088496555785945139),(1369,16980426922),(1370,4612230989719649099793),(1371,792729753094414482),(1372,12281339927),(1373,9224435010624132858028),(1374,12617969311018800898073),(1375,32946918311657541894422572),(1376,32946918311657541894422589),(1377,30831261152755906758393862),(1378,111838256409773803523727442),(1379,931024605758134528723592339478),(1380,10551929440373620023313),(1381,1288114715712815135),(1382,4021727996733640753158),(1383,1558314196050108445),(1384,124830815094026862756528226),(1385,999917878961684563),(1386,15570698413),(1387,16711876725),(1388,14020647011082119643196),(1389,1040449725516931219),(1390,3039579),(1391,9335178535359059763379),(1392,1540279456911253535),(1393,16980541660),(1394,9335178537559157080281),(1395,11806353092076122865689),(1396,203426093482034),(1397,999917878962192582),(1398,963817603216957467),(1399,963869288183488598),(1400,3579064712148986077210),(1401,1818811),(1402,129757875929257),(1403,1135043453593067613),(1404,37782510927672060481372190),(1405,3579082729849386254368),(1406,127005875314838),(1407,1139548161323008212),(1408,37783211944482009621430304),(1409,31904007499649246613700844516400168977),(1410,29319845722916825407619104),(1411,3247018815225405685786),(1412,139105000128700),(1413,9224214310052061986962),(1414,29319845686869884500394006),(1415,16980320457),(1416,1589803657770491930),(1417,1126003273486409882),(1418,1126006022265479322),(1419,1026944424864309408),(1420,203424885801042),(1421,100067437764751),(1422,8560329705972183711912),(1423,16712106073),(1424,123160135041225),(1425,136904701657289),(1426,1121521666105114777),(1427,252569087859940504999859339296),(1428,16711999704),(1429,16711876809),(1430,1044960472976752845),(1431,1139541013155184840),(1432,11806479192865622130720),(1433,11806479192865622065184),(1434,1139548159443689645),(1435,1139547609687875765),(1436,100067639189659),(1437,9224218816401273946282),(1438,842273746773524627),(1439,136903694917813),(1440,138554908508349),(1441,2072798),(1442,16711876777),(1443,16980246633),(1444,7084346957107501006992),(1445,1585335794821431328),(1446,37782510927659966658904096),(1447,96768768655505),(1448,15570698321),(1449,15369691238),(1450,1292601819042349088),(1451,616563959642325039907743424544),(1452,1445708812606111776),(1453,9335178535360200933549),(1454,10551803352778595885081),(1455,1139548161054310573),(1456,106115422879917),(1457,3394592752968856231962),(1458,11437508292489815449622),(1459,8486502192335044608202),(1460,10551929453568162258958),(1461,130307430449352),(1462,76473782561670216829051089),(1463,125358554308808),(1464,15238010518356749910103),(1465,1049465169229701254),(1466,122055320805451),(1467,188022394642454),(1468,13960061073),(1469,1026942225639629000),(1470,122059750490251),(1471,136904701567181),(1472,122059751006406),(1473,139103523512524),(1474,188022394642502),(1475,3247018787734728941582),(1476,3394592767815082098710),(1477,414378999440523286),(1478,122059751006350),(1479,138554908549300),(1480,138555177107636),(1481,37783211944479808718872593),(1482,1558296054108479517),(1483,9224214310052397531275),(1484,999917878961684615),(1485,1040428282691272873),(1486,309515841008809956668782952480),(1487,7121294495598012334134),(1488,1013428126947156118),(1489,4612122915974116933661),(1490,3579082729849721454618),(1491,9150404751430072582169),(1492,1126002723126632602),(1493,94018647244934),(1494,37782510891631169639940128),(1495,14020088505352482938909),(1496,1585320400517333021),(1497,1026938922607952007),(1498,1126002723126460555),(1499,1116992771535577142),(1500,4464548965583463874585),(1501,117269494144196338226946082),(1502,37781330205425513064038426),(1503,14942159955973921529862),(1504,1126003273486385299),(1505,3579064702804949336093),(1506,11806208973589042167833),(1507,129756332269741),(1508,194069708595222),(1509,1288047087694618638),(1510,53328528785425),(1511,118211459817607),(1512,203417436479538),(1513,8191322758658691088530),(1514,98416425255046),(1515,1896150141418405944),(1516,37783211921949165929889821),(1517,127005875363990),(1518,788210208669253766),(1519,164714113796514690470278985388312387207174),(1520,1396148323836420134),(1521,11806208973588706598929),(1522,118211795402887),(1523,8265082650124920168495),(1524,127008157278374),(1525,127008761372838),(1526,8523413693779313803398),(1527,69520097640890996886749318),(1528,3579064714899577110557),(1529,130307162087636),(1530,16711065689),(1531,1876088),(1532,129757808771242),(1533,12953542829),(1534,7711603811257505120424),(1535,188591443028348073125532820501285716436959520006791233),(1536,96718677547955175890878481),(1537,564568668182818492454092210336),(1538,32245773806316188451875117772038195254659289178118),(1539,6973707030009356607623),(1540,16712040649),(1541,1396207697397170198),(1542,12617969311018801094687),(1543,106114214731921),(1544,12987070831177165439005),(1545,137454121492650),(1546,53330676293662),(1547,8412584591307564245134),(1548,128106460790951),(1549,8412526042313250930856),(1550,4464548965584940040218),(1551,9224218816400871252138),(1552,98967590600734),(1553,130307766149332),(1554,9335178537559156818100),(1555,137454793048234),(1556,864790096045736000),(1557,563016479378202653),(1558,1126002723126616218),(1559,563013730934677533),(1560,127008760971335),(1561,76473782304935348033396906),(1562,1139547060603052205),(1563,1139548159846342829),(1564,139103388950701),(1565,9224214306203972616334),(1566,229254349119514),(1567,1116976276981882908),(1568,123157785321530),(1569,16980443312),(1570,1135007168165814326),(1571,4612122915975257653274),(1572,1134986279055695888),(1573,106115422920864),(1574,75564800543956487053197455),(1575,1126024165214085295),(1576,16913244361),(1577,37783396411922744837668889),(1578,1026944424327389329),(1579,26125456922979047331997520038408801358731972698118),(1580,1069655151955507581047024123921),(1581,98967926202398),(1582,76473782525637020488368316),(1583,15436464158),(1584,100616522227742),(1585,137454121509037),(1586,102816082436235),(1587,1103504516803109003),(1588,98967925956638),(1589,139101174456496),(1590,136905037242544),(1591,86444690144583328991543327),(1592,1139548158705377310),(1593,1139547610761617589),(1594,1121523315976298665),(1595,139101174407344),(1596,3039519),(1597,8412728729588270301396),(1598,157787704016946),(1599,1139548156490784798),(1600,123708615549073),(1601,1044888445837303838),(1602,9150422813659485626426),(1603,1130522268155568263),(1604,1008923974476701785),(1605,1117015867252736089),(1606,11745468558),(1607,10551785325185745502233),(1608,190221350682650),(1609,134702456807590),(1610,23021416385296395543784689170878891197686019006496),(1611,139101174358189),(1612,96768768655499),(1613,7121253957703338098718),(1614,16443400338),(1615,102266863780006),(1616,106114953125918),(1617,128104850071694),(1618,1044958273214808153),(1619,1121522216330772632),(1620,68917073752784360993030304),(1621,1008925627905581208),(1622,106115422855322),(1623,76472970675214403706912936),(1624,1121530462936506572),(1625,76170739364451226008322249),(1626,1130515118712807566),(1627,37783396411920545814388753),(1628,69520097627382948394500263),(1629,621515419929595769187135242408),(1630,1876144),(1631,74962108706231131907154087),(1632,549708248927772503640134795290),(1633,792729752087707787),(1634,100617260679191),(1635,96218677297287),(1636,1040433780786364585),(1637,127005405552785),(1638,136904768463029),(1639,6863013053118949802130),(1640,96217066496030),(1641,1121523862846480534),(1642,14020088512499308519453),(1643,564555066033151200969620537478),(1644,9150611980242568675448),(1645,1116991675178483832),(1646,1035949974448357515),(1647,12618581870388051640342),(1648,102816082411559),(1649,1135024761962668118),(1650,990897483285495872),(1651,1126024165683970225),(1652,103366643810479),(1653,10403111050),(1654,96768768712870),(1655,1049431082355728518),(1656,14027071640),(1657,7674638264414590042248),(1658,68915893012529460567990440),(1659,1126029664382746767),(1660,846779546229465235),(1661,139102986444987),(1662,118209782366361),(1663,127558583976107),(1664,15101255867),(1665,9335169523759611076788),(1666,9335178537555935527085),(1667,37783396366853211378892825),(1668,138555109974133),(1669,124806650757288),(1670,8412557571359201657000),(1671,68915413320611904489603206),(1672,8412526040113757872262),(1673,106115422871725),(1674,136347831435357),(1675,1126011519890841770),(1676,999913477693882503),(1677,1040437629345456297),(1678,137454121468043),(1679,15385706072536626462780),(1680,1022417732472488078),(1681,788223404419457159),(1682,16712007769),(1683,8412557571358731862166),(1684,8412557571358731853959),(1685,124806852108455),(1686,1139544861982556347),(1687,129757540212906),(1688,76473782579684612653932724),(1689,1126002723126591549),(1690,1540297598852866070),(1691,7969817682696907849863),(1692,12282093703),(1693,9224214307853374431371),(1694,76170554748372457339895962),(1695,968374535332282392),(1696,118209782366355),(1697,127005875388591),(1698,8523422685585472848022),(1699,138555176681641),(1700,1139513522210095258),(1701,1035908187906162735),(1702,1139544861982597307),(1703,96768767647783),(1704,963853886832238615),(1705,126458199195695),(1706,126454038126616),(1707,136354877866031),(1708,1008886590141939805),(1709,1008905284121591904),(1710,483355),(1711,102258473951259),(1712,963872585039691799),(1713,963870386016215063),(1714,1008885483583037465),(1715,1035926881885814886),(1716,139101174407328),(1717,15570698385),(1718,96722330575285655590895663),(1719,11437373169657520111647),(1720,11806208974138932191257),(1721,968367938397724810),(1722,1008859097451470879),(1723,1103504516803125429),(1724,1292601818035249181),(1725,554655475207185543463096803350),(1726,940940824516056648283975024672),(1727,19647110815760756311769105),(1728,16711983320),(1729,8744693534779314937998),(1730,10551749296938616569873),(1731,10551803348380549373969),(1732,240188176162233710180628160541),(1733,963817602411536399),(1734,100616455266439),(1735,127005875183751),(1736,708158226505605561885999235103),(1737,9335016375533689962582),(1738,8412557571358731862182),(1739,1715907196183052336),(1740,7895994673756424421462),(1741,100617126535303),(1743,309515236545801058067295846431),(1744,16712106215),(1745,123709554950289),(1746,136905574064281),(1747,6494028612805525045383),(1748,16778895530),(1749,1067470771511951446),(1750,127558449758353),(1751,15100256345),(1752,75566276287991481539821722),(1754,1418650926796947470),(1755,18136064199188363872485390),(1756,963817601472126993),(1757,37782510891627869292978198),(1758,106115020251311),(1759,139103724503209),(1760,1049465169229701263),(1761,16980189360),(1762,1558298802887548957),(1763,1121523865866567833),(1764,9335174027911678861465),(1766,11812348009),(1767,9335115476167445512380),(1768,9187518997879292305494)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404215,get4 s2404215 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404215 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd046cec23502a9 0x2b3c35d868b0c8e 0xc645ff8129083e 0x4ac41c87750f22) (w 0x2ffe0ad8c950556 0x17fc17d830312a9 0x148c1584c95900e 0x172c18e831b03ba)) (q (w 0x16bc4aa85cf0b4e 0x1c5c3d087ff04fa 0x214436188f30d82 0xac626b84f30d8a) (w 0xac41608acb1929 0x1b0c47986cb0c8e 0x1d9c26b847909e6 0x2ffc3c18805100e))) (q (q (w 0xac60c8815b108a 0x92a18dc94d09e5 0x1c5c5e8431d811a 0xefc10986e6908b) (w 0x4e438585eb0682 0x20fc0aa43bf8d06 0x1a6426c89548dcf 0x9f4469847308fa)) (q (w 0xad400c8129025a 0x23cc5b48a511ade 0x1a0c342883d0f5e 0x1f6c32280ed13e6) (w 0x209440587ab103e 0x1ff43b683190f12 0x8040d3412d904e 0x34f418082c101ee)))) (q (q (q (w 0x172a239c9470bfe 0x93c2bb83bf14ea 0xd042f685eb05b6 0x1a0c37d870b13e6) (w 0xefe13e85af108a 0x202c3d5881f08e6 0x209c3fe876d0632 0x23cc4a6895488e7)) (q (w 0xb0406981530c7e 0xefc23ec129104e 0xc6440587ab103e 0xefe23988270eda) (w 0x1ff44128789025a 0x35f2158c15b0562 0x20f4360863f11e6 0xd441aa845888e7))) (q (q (w 0x8c412582aa89b3 0x8c61278073036e 0x1a62422c5550b39 0x234e23b847107e6) (w 0x1a6427a83bb0bd1 0x134e23b847109a6 0x48a565caf910f5 0x11bc5654bd183ce)) (q (w 0x239c5284bff968a 0x30f431f48e781da 0x32562638b62987b 0x2d1218fc64d063d) (w 0x984686464d88de 0xaac1618d91037a 0x5540a9807901a6 0x26826bec129128a))))) (q (q (q (q (w 0x162c41b4d918116 0x372e03c889e9b67 0x107c4608bf51429 0x2fd62398a510ec6) (w 0x2fd418c8b630ec5 0x4a45fac94d16c7 0x37562aa8a2e9ba7 0x374e158815b1ba5)) (q (w 0x18fc489894d1239 0x375e09487e514a2 0x375a6ecc9190bb5 0x2b626e9c15b1ba6) (w 0x285445b846f0e16 0xc64268841f0976 0x1e4c6ebc75b0252 0x374e158815b1ba6))) (q (q (w 0x1dca6edc1fb0d99 0x26ca6eec58b1516 0xad42f684d30596 0x1c5c33786c70e16) (w 0x134e2d486f70dea 0x134c13e865f1a79 0x1aac23785d90b5a 0x1da43b7875d083e)) (q (w 0x2fd407681310bfe 0x7f469144d3929a 0x374c0ad84d28cbf 0x4c45b149b38562) (w 0x26cc5b1c76309ae 0x1bb24d9c2b102b6 0x11bc5c94b139626 0x2fd62eb85db0b5a)))) (q (q (q (w 0x348e2c58a8b0f1d 0x30ec6108bff1341 0xaac2ff82e30112 0x1d6c18c81911a46) (w 0xa7c3304bff82b6 0x17fc5d446618bfe 0x2ffc69182ab0cc2 0x19860ad875b0632)) (q (w 0xac25ffcb250bb1 0x170c4d98dd30cc2 0x4c461e87b68cc3 0x89c1108c6c9367) (w 0x1ddc0ad89b29ba7 0x2da24d9c94d0f26 0x26cc3f24ddf93c2 0x1bcc57446618cc2))) (q (q (w 0x12ec23786b70bb2 0x9f44d9c41f142a 0x2ba62ff830305f2 0x1da43ae8ddd00fd) (w 0x11bc68f868480ff 0x1fc11a8ba30682 0x3ac07286290556 0x2ba4239815302aa)) (q (w 0x50c021805b00c2 0x251c0488129129a 0x56c0c88dd700ff 0x251c43b8dda95d3) (w 0x34343268b269a3f 0x1da44a281f90b16 0xbec68f82ab0eba 0x17fc181831905fa)))))) (q (q (q (q (q (w 0xc0414383329baf 0x1c2461d8d1f05fa 0x37744a385ff0556 0x4645a24d1f9bae) (w 0x1c2461d8d0d012e 0x251c4a285ff0556 0x67c01c8d369bb7 0x251c2ec839d089a)) (q (w 0x34de11a8bca873b 0x56c1ce846f13be 0x6441438ddb0526 0xe760ad894d08e6) (w 0xb0415381190bb1 0x34f62ff8d3d05f6 0x56c6ed839d1a45 0x347c0c8894d1a7a))) (q (q (w 0x56c4a681911bae 0x162c48c439d95d2 0x2854155846f0bb6 0x4a40a1841f18ca) (w 0x56c0c8894d128e 0x4c44d94ae9873a 0x9f468fc7771367 0x56c3c9894d1baf)) (q (w 0x19841ce8ae91a7a 0x107c567439d8562 0x2ba631f89130cc3 0x1d9c0ad8ddb8f6e) (w 0xe743ea8783100e 0x56c13e89b29bc3 0x201c3b384d70f06 0x18469984729bc7)))) (q (q (q (w 0x3dc09487a302a6 0x378c1608d3d01a6 0x1e0c4a385ff02b6 0x3784403876709ae) (w 0x302a1cec2b1073a 0x9546e54d338cd6 0x1db46ed88269b97 0x1f6c3c4815b1bb7)) (q (w 0x36844114de1873a 0x107c2d4858b0b5a 0x8f42d4c6f704fa 0xd026f1c25500f2) (w 0x34de34586471a6e 0x1eb26f2c3190b52 0x3794155887718ca 0x17b2632c947104e))) (q (q (w 0x18fc2d688f3129a 0x46409481530bb2 0x31941608d3d01a6 0x1db418c878902b6) (w 0xe740c888270ffa 0x2fe2158cde10562 0xa8c2eb8da10b22 0xbc41a48d17051e)) (q (w 0xe762ff82f5017e 0xd2410d82750dd9 0x21aa69ec94505de 0x11cc37681571142) (w 0x275c17e83030642 0x1aaa435c9450bfe 0x34f415185d908de 0x21ae155858b10d6))))) (q (q (q (q (w 0x3b44ebc9b30ec5 0x347c13e839d10d6 0x19021cec27d129a 0x50c0a986711a66) (w 0x9f409480bf05e2 0xbf41a282488ce3 0xd22435c1fd0bfe 0x2da42398303189a)) (q (w 0x3b4338886b00e6 0x56c4eb85ff02b6 0xe744a68dd704fa 0x91a1cec15b030a) (w 0x345c2b949d785de 0x308410d8225189b 0x320c2ec81e50546 0x347e1a485ff08de))) (q (q (w 0x2be4699c9090555 0x1e4c3be8d1f1a7b 0x36221cec15b073a 0x19843ba4d1f88f2) (w 0x244c36084f308f2 0x1c6a6c4c63f107a 0x375e3db8b6900f2 0x1b04279864718b1)) (q (w 0x11e439b8839107a 0x375c41e86c109e6 0x219c5e54c59929a 0x23bc3b1887f09e6) (w 0x11441558c5910cf 0x1cc4354c59929a 0x13ca435c15b16d2 0x1b0441c8de188f2)))) (q (q (q (w 0x2534435883d1b12 0x19c60ad80ed0ce2 0x1d8c435c1311749 0x253462c867111de) (w 0xe740c2815b08a2 0x1e4423c8d3c8ce3 0xe7433887930efa 0x23c524439d82b6)) (q (w 0x15242a983a7000e 0x4a40308a110286 0x11cc18182fb05f2 0xfc431f89130bfe) (w 0x13cc23785db09ea 0x2464338c83d0d82 0x13cc2c5846f0bb6 0xaac6eb883d0d82))) (q (q (w 0x19c63388bca9493 0x29243b187e510fe 0x7f417c487f929a 0x17fc23983031493) (w 0x29440948ba89a7b 0x37962ff815b1a7a 0x24242ce855519e9 0x4c458683f1123e)) (q (w 0x56c0768de50eee 0x247e11585c717ee 0x1cc6518b9f1491 0xc69e85db1796) (w 0x56c48f87630fca 0xe7443f894d0bfe 0x1f8243fc15b030a 0x9d46ea491f8a92))))))) (q (q (q (q (q (q (w 0x2e7e098891c9493 0x48c69ec3a5007d 0x1c05c80b503ca 0x2be40a1846f1906) (w 0xbe41a4806110f6 0x21fc3c9877d05f6 0x6142ff815b05c6 0x11e4355487b873a)) (q (w 0x3b46c487b70eea 0xedc325487f82b6 0x17b414c81dd042e 0x16bc2e785cb0bd2) (w 0x22dc47988511422 0x4c436086c30d8a 0x23bc3b187e309e6 0x114443f87dd0f32))) (q (q (w 0x1f920eec94d02b6 0x77441c87771a3e 0x2b2a0eec15b129a 0x1df43c882f908f2) (w 0xe7443d81dd0f26 0x7762ff815b05c6 0x176c5fd85551a19 0x21ee4d9871a873b)) (q (w 0x2514279846f0739 0xe764a2839c90ff 0x175c0f18b151a19 0xe7408c8b8f0586) (w 0x21fc36586471afa 0x56c13e828710f6 0xe764a281850bfe 0x66c43dcc670019)))) (q (q (q (w 0x3dc2ed85d903c6 0xb0415f89010232 0x21fe4a289470bfe 0xe760ee894d073a) (w 0xac24d9c5ff1629 0x1d4444439d873a 0x191c0aa8153002e 0x4c420f8acf0d76)) (q (w 0x20b43da87750d32 0xfd423c8471101e 0x222627a84f307e6 0x344c49e8c171835) (w 0x24f603980790556 0x77c0f1867d0691 0x4a416189b31a1a 0x24f40ab815501a6))) (q (q (w 0x1b2c361864711e6 0x21aa33ec2871112 0x26ce39b871b08f2 0x1b043b888b70cc1) (w 0x25344d988890cfa 0x1ddc4a6886a8cfb 0x19f441c84791113 0x4c46c481528cfb)) (q (w 0x26ca565c4790eea 0xc842f68d09127a 0x54c09482fb0606 0x1b0c32388f302ae) (w 0x17fc56584f30d96 0x2534565c2c101a6 0x4c44f14b158cfa 0x1ddc41c847913c7))))) (q (q (q (q (w 0xb04069894d162a 0x6140ad839d0cfa 0x32821cec2b103ba 0x3dc5d54b15850e) (w 0x2c5416082fb05f2 0x17fc1ce877d0692 0x77615881dd128e 0x6f433f826313ad)) (q (w 0xe7668989451a1a 0x1e244ebcddb0fb5 0x16a258ac15b03ba 0x208449e8bcb0c8e) (w 0xe761ce87c7050e 0x2f2c20f86530c7d 0xe7441285af0b53 0xa1c13e8821127a))) (q (q (w 0x21ea1cec789104e 0x194e2ed85d903c6 0x2ed243dc5ff1205 0x1eb443d830308fa) (w 0x17fc4a382c101ee 0x3dc3d68653104a 0xb0415f89010232 0x1e2458a8947073a)) (q (w 0x774410876d0e5e 0x17fc0ad82b1030a 0xac62a8853c83bb 0xe762378ddf0005) (w 0x1d6a23ec3f312c9 0xe8425746538632 0x240e2ec85d70886 0x167249ec4c70d55)))) (q (q (q (w 0x2c56204855504ee 0x2e3a5d5c25f0491 0x2e9c3a24b8f8546 0x26c43a44ba792f6) (w 0x38439e497b92f6 0x304a4d8c4511ac6 0x8d40ab4bb583f2 0x1b2c34586470686)) (q (w 0x37449e4c1789e6 0x76e00681da98cf 0x342628f851d1a59 0x347e0ee86e91671) (w 0xa3c47e80bb0245 0x1ba401d85d90b6e 0x17fc6848b129afb 0x35f437683291672))) (q (q (w 0x36040ee86e90322 0x1ef43b14b1388de 0x238c3de875a9673 0xff41f4836b1672) (w 0x64468b8083164a 0x2fc68f81431a12 0x17fc09482f505e2 0x1bb2178c1dd02b6)) (q (w 0x31ca1fec6e91afa 0xff23decb3717e6 0x1bb2471cd0903f2 0x7e43de8b37962a) (w 0x342417e88e30946 0xff23dec1dd0bfe 0x251459b43fd9b02 0x6443de8329064e)))))) (q (q (q (q (q (w 0xbc658982f103ba 0x1ef632088df16ed 0x238e3db84c913c1 0x2940d187610b51) (w 0x176414782050b5a 0x207c13e86e907fa 0x8163b6880b0f56 0x237c102846f19bd)) (q (w 0x239c32082c70596 0x6443b689350f6e 0x1e243fe87db01da 0x13b40ad827d05e2) (w 0x48a102c1dd0556 0x7e40ed428f8076 0x50c05c80b5051e 0x17fc17d82f910f6))) (q (q (w 0x11bc05acd810dd2 0x3c0068142851f 0x1ba42d4cb1505e3 0x27423b0c3291b02) (w 0x143c2ab8b1396de 0x296c2ed85b70be6 0x1d8418081db0bb2 0x1ba42ff828f0652)) (q (w 0x30f2147c46f1b02 0x2c9a2f9c4c90262 0x191c52887990fae 0x143c27985210d96) (w 0x160c2fd8b130982 0x29422c1cd090bfe 0x160c3ed80ed0f7a 0x2d425584a3164a)))) (q (q (q (w 0x17fc17d81291a12 0x2d40fc840a816b 0xc0205ac5ff05f2 0xc9c19485ff0b52) (w 0x2c540ed4583928a 0x251419383290b06 0x8140c8828f016a 0x234205ac15b03ba)) (q (w 0x378c39742058b16 0x8142ed45838ffa 0x7e42c28c4c8b53 0x2cbc58947618bfe) (w 0x251452d85570a1e 0x155e2ec85b70bb6 0x3434468c3290ec1 0x2c4a2abc9450aae))) (q (q (w 0x25146a2850f1b92 0x23442ab84a30956 0x2d40ee85570232 0x21ec194800c8957) (w 0x1ba42ed81e30336 0xb0415f8a830232 0x2d44a289470956 0xc9c6ad40b583ba)) (q (w 0x2e3c2ed44ab8652 0x155e40c89211b42 0x204c2c584351031 0x1fec40e876b0632) (w 0x18b221ac4ed02b6 0x10d2597c0f10c0e 0x13b405a82ab0cf2 0x10d6276888c816b))))) (q (q (q (q (w 0x13ca33cc69b06dd 0x1b1c34dc5cf1336 0x2236343868910a2 0x1edc1a182cf0ee9) (w 0x19b43d786190d06 0x3b411a823b0572 0x2cde2648b9e9337 0xb3c31f87751226)) (q (w 0x9f44cd89f116d2 0xb5c18a81a29337 0x21aa4f8c34105b6 0x23bc3b1886b8992) (w 0x238a4cdc4ed1336 0x1d9c3ea8b3988f2 0x266e4cd8b6f900a 0xd0c2e8824f1b99))) (q (q (w 0x1b2c362868b10a2 0x11e416784c909e6 0x1e0c3bf87910eb6 0xaac0ad81911336) (w 0x95411e499b816a 0x2e3e1d78572847b 0x20d466c840915e9 0x28ac0cf4af5905e)) (q (w 0x15bc2b98d0b075e 0x15f4698832905de 0x774143828d0bfe 0x1eda4cdc0b51336) (w 0x1f8c3c887750be6 0x1e643eb8110973f 0x15f454882cf0223 0x10242c58b9f08f2)))) (q (q (q (w 0x2dbc3c14bf38556 0x56c0c88b6f97e6 0x2e3a626c1dd016a 0x34b25c7c5ff0402) (w 0x2bd2639c3271aee 0x15f4639858b11a2 0x13244f14af58556 0x3dc07986cc93c7)) (q (w 0x11e45c7886b0582 0x102463484b490d7 0x15f44358c7319b3 0x31340c8815b15ea) (w 0x21ae0ee80b51336 0x1a0c6b782330685 0x1edc320883d0cd6 0x56c3ed86450eda))) (q (q (w 0x9dc25a499b8ffa 0x2bd64688d5b0812 0x644626c57d18e6 0x77443587891336) (w 0x11f2435c0b50556 0x13d409d8483090a 0x20f4363815509e6 0x1a0c34480e901c6)) (q (w 0x11f603c898b1afe 0x338c2f68d370e29 0x131c3b58d178632 0x206c3fd815b103a) (w 0x1a1c5eb8d2c9a3f 0x93c3588343064e 0x15f444b84b50a82 0x23a40c88bd78812)))))))) (q (q (q (q (q (q (q (w 0x347c40d87fb02b6 0x2d443588130f0e 0x1ac269bc4ed0556 0x10242be84b518e6) (w 0x34dc0c88d7d89da 0x21ac40987871a3e 0x2d627682ab016a 0x17fc68581db0add)) (q (w 0x2cd62ff8b3490d7 0x3468fc19b057d 0x138446e4d378012 0xd9e2ff836506ce) (w 0x11ca6c0c5ff1675 0x17fc1284d898632 0x3726263879284a3 0x373637681db0601))) (q (q (w 0x138223ec2cf08f9 0x9c42db859b081e 0x17fc59a8b5f0b12 0x76c1788300881f) (w 0xca42074b358bfe 0x2d7e6398d30881f 0x1c9c639cd9f0e71 0x1e411c872b0e62)) (q (w 0xc2c0768dca9a63 0x377e09e8c949bab 0x1f6c3978dd50fd9 0x8dc1764dd5904e) (w 0x378e076827f0572 0x1e3c53f8c710815 0x2a2a638c58b0afa 0x1fdc3b287f30632)))) (q (q (q (w 0xbac11783409517 0x18fc41e88bd0d06 0x1f9411c8d9e9bcb 0x29440aa87dd0fae) (w 0x2a2c496813d1bca 0x25344eb82ab0b16 0x15f453f49d780ee 0x1fcc6f3c4091b3f)) (q (w 0x22f43358de29bd3 0x4f443c863f0c82 0x37b66f387e09bd7 0xaac2c58de91bd6) (w 0x1e4a6f4c07713ae 0xc242648d2318e2 0x37a43c4875b0f02 0xaac0ad85ff0322))) (q (q (w 0xc0c6e54def816a 0x1c0432d4df181da 0x20fc4f94701921e 0x93c63f840a9be7) (w 0x11e45814c7f8bfe 0x1f4c3fa87270fee 0x1ce44c588389607 0x20f43418de50616)) (q (w 0x37d60768849027a 0x1e443c9847915f1 0x1f9447789c49bef 0x2c0c6fb8df50e4a) (w 0x37543c44b0380ee 0x1c9a581c0771606 0x1f4c3c087f5153a 0x375609e8de2953b))))) (q (q (q (q (w 0x1b1c27b83f11521 0xb3c4c586890afa 0x37ac3c8871d08f2 0x130c1fa88c49bc7) (w 0xc1418382db098a 0xd044a984f310c6 0x361c41e86830d82 0x1c943f188ef04aa)) (q (w 0x1f743cc87d70efe 0x266c3c44de39bc6 0x56c5818a9d1bc6 0x2d403b8def0556) (w 0x1fd459c87649337 0x37945b7892c953b 0xaac54e813d10f2 0x21e41848950953b))) (q (q (w 0x19143f6876d126a 0x254615580ed153a 0xc2454ecde51b39 0x23bc3b1813d1786) (w 0xaac4a887db0fa6 0xb3c582495180ee 0x1e0418484c908f2 0x1d6c3c887890efe)) (q (w 0x37bc4cd807712a2 0x1e0a4a8c0b502b6 0xaac0ad87d51bd6 0x2d44a880770fce) (w 0x128c66985c492a3 0x15246d085db0232 0x225a4cdc58b0fe6 0x2c0e2a48da109aa)))) (q (q (q (w 0x2c164a2858b0fe6 0x2d44a882ab1336 0x2a2e2c58a8a9337 0x36842a484d50b2d) (w 0x2514581873496df 0x36766f281549607 0x10dc6f1c13d1539 0x24ba6f7c2ab125a)) (q (w 0x2a7421b492f9bce 0x162c6f7813d125e 0x56c0c8892f8556 0x6464cd8951016a) (w 0x1e3c3c98dc916ad 0x2a762ff858b18e2 0xaac4cd819102b6 0x37d62c588229337))) (q (q (w 0x162c2be8b6f1045 0x266c0c8878896df 0x11e412a83c28323 0x266e6208b268787) (w 0x1e74155815b0b16 0x1dc3fa84790fd2 0x23126fcc191016a 0x254c27982db0986)) (q (w 0x1a0c36083f507e6 0x11e4440883d012a 0x20c43dc88390e72 0xc2c18283071022) (w 0x1cac3988c72918b 0x220a117c255045e 0x23141a08683107a 0x2aba117cd31045e)))))) (q (q (q (q (q (w 0x231645b873191e6 0x20e43ba8c738ce6 0xd0423c86830d0a 0x34c649685c313be) (w 0x378e0ad892d1bc6 0x2c9a6fdc57d0bf5 0x11e42be85fb0982 0xc243b4875d0eea)) (q (w 0xbaa6fec5ff0606 0x220c3398dff8472 0x37f41a08de50d06 0x3806155858b027a) (w 0x220409e8dfd1bc9 0x56c2c58e01046a 0x1dc0c88df91bc6 0x2ef26f1c0b50556))) (q (q (w 0x379444082350472 0x10da5dec30b027a 0x1fb40ad876d0612 0x2f9c25a4437816a) (w 0x209c1558437049e 0x56c6f187ed177a 0x10de4a880b50556 0x378e28b85130b95)) (q (w 0x2c9c6fcc4c90eb5 0x11e43c287790b16 0xaac0ad8dfd8f22 0x10dc0c880b500ee) (w 0x176a0c8c4370f12 0xafc54181191356 0x7ac6d444378582 0x9f42ed82ed164a)))) (q (q (q (w 0x162c40184370a92 0x22f409e88010bfe 0x1ca40ad8d870c7e 0x225c05388069357) (w 0x10dc204854904fa 0x26ac3b3858b1006 0x1fe43d087ff02b6 0x1f9c3fe89510556)) (q (w 0x2e9221bc0b50322 0x56c09e87670992 0x10dc40284790fce 0x6443fe80b500ee) (w 0x2d627681910f06 0xae41a0827d12e1 0x190441e866b0d06 0x32546ec41918bfe))) (q (q (w 0x292a21bc16f073a 0x11bc38f4951898e 0x2c0c2a487390bb6 0x134a38fc72d0e6a) (w 0x24645b184370252 0x5bc2e1839d0bb6 0x48221bc58b00f2 0xfc003802101a2)) (q (w 0x17642db80b3074a 0x865a286e90bb6 0x17fc1ce84c11bf5 0x1d8c41e8bca8167) (w 0x35fc4a980ed0d06 0x2ca068c07902de 0x10dc01080031be2 0xaac03c816f016a))))) (q (q (q (q (w 0x1c6c2f98dd68167 0x5bc15580b30e4a 0xc6421a881c8167 0x2f2c41e86830682) (w 0x1cb43b5825500f2 0x2ce0b782ab0166 0x4863b184c910cd 0x254471861111a5)) (q (w 0x20b43da8775062a 0xb2c1638dcb101e 0x3440768dd7059e 0x25603c825502de) (w 0x206c3b584c908f9 0x25440488150f4e 0x2ce438d409582de 0x48404a872d0e6e))) (q (q (w 0x2560b782ab0166 0x85c18c8769157d 0x16b42f485ed0a2a 0xfcc2ed85d91232) (w 0x13d4237847708e2 0x1dca059c5c309e6 0x218c26483f11b3e 0x2cc010846f09e6)) (q (w 0x2ce0b782ab0b16 0x1e411e87150d96 0x2072068c16f0556 0x13cc6c4846f0042) (w 0x3443b584c91796 0xaac03c823d0d96 0x79443540d182de 0x15f44ce84b5112e)))) (q (q (q (w 0x1ddc26083f111a2 0x11e41e184f310c6 0x1dbc3ae87710eea 0x1aec59b816f0ed2) (w 0x5bc03c823d0d96 0x27c44a941218556 0x120c1f986830d2e 0x13cc27a883d090a)) (q (w 0x206c3b584c91796 0x48440488150f4e 0x1e411e86cb01a2 0x3460b782ab04aa) (w 0x26ca090c58b0e3d 0x48438d84c902de 0x5bc15580d10e5a 0x1b8a04ac0b5012a))) (q (q (w 0xeec2bd83f70d4a 0x11cc47983170bd2 0xeec56040d18c7e 0x2e2a090c5e90bda) (w 0x1a7434c836f0766 0xd545c4423d8c1e 0x291a18ac35106a6 0x48411e8715032e)) (q (w 0x1524414436f862a 0x3b4528813706de 0x24642d680d1123e 0x11bc27a85db0bb2) (w 0x5bc279847108ee 0x1ec03e858b0122 0x315a1b7c2ab0476 0x17a418a81970a2a))))))) (q (q (q (q (q (q (w 0x16b418b80ed0572 0x176c2ec8919123e 0xa14cc29902de 0xd0c14c846f15c2) (w 0x19bc35388f30682 0x1b04361868b0c8e 0x162c0b7836f0d96 0xaac11d823500fa)) (q (w 0x65c1d984208533 0x4a415c84bb097a 0x19040c889130cd6 0x15fc6e341918c7e) (w 0x24640cbc4090b2e 0x344532436f9066 0x247c2d68b69107a 0x3460b785db0bb2))) (q (q (w 0x1904119866b1add 0x5bc0768b691266 0xe962c08a7e8467 0x20621e1c8d71add) (w 0x642210c58b1ba2 0x1edc4718b0d08ee 0x1dcc41481310992 0xa6221ac0ed02de)) (q (w 0x10242a488970b86 0x162c11a823b086a 0x10d6155807b00fa 0xa3e23783fd051d) (w 0x238a1fecd491669 0x37b414c443788de 0x1d8c26482ab0b16 0x11dc0684299886a)))) (q (q (q (w 0x170c1b7839d09e6 0xaac2c5809102de 0xdbe6f3877281a3 0xdbc47188d1051d) (w 0x1b04155858b01a2 0xa640b78b69107a 0x247c2ed40d1812a 0x13cc23782ab0b16)) (q (w 0x13245e5883d0d82 0x5bc14c80d10ec6 0x2541558421012a 0x294409b823c81a3) (w 0x1ed460284f50322 0x11e423b8471105a 0x3b4263831502de 0x1ed43238c568323))) (q (q (w 0xb1c3658317105a 0x305c27989df059e 0x5bc26383150322 0x64603d807d01da) (w 0x8f60b783c30685 0x191c0d18bbf02a5 0xb6c16b86cb062e 0x131c60b84f313be)) (q (w 0x19741a1428f82de 0x180c3068bbb13be 0x55c09d813701d6 0x1a2c323813902aa) (w 0x5bc26384f30d96 0x28441d988f6826f 0xe1c0a881bb0906 0x1b1c27a82b709e6))))) (q (q (q (q (w 0x1a2426387af116e 0x2f5c1a1881d0d06 0x20240b782350476 0xa6603d87a7102a) (w 0x20e218acce30241 0x8f40c882cf17e6 0xaac2c582350476 0xb3c5cf419182de)) (q (w 0x5bc15581910466 0x1f8c5f98a008323 0x6460b782ab0322 0x2f5c5e58df31039) (w 0x23a43b5816f0532 0x3440c887d91036 0x2aaa068c0950556 0x34e41f286c90342))) (q (q (w 0x34945d241918106 0x5bc094807f1232 0x25142ff8db080ff 0x176453489188467) (w 0x1a1423788f30bb6 0x8cc181834113be 0x162c0b78235162a 0x11cc5e5423d8b86)) (q (w 0x222214cc16f1bba 0xc0c14c89191a4a 0x1fc11e8b150466 0x1fe2c5816f0b86) (w 0x349c178811b0dd1 0x10242078b150136 0x251405a814300ae 0x251c155858b0322)))) (q (q (q (w 0x2c5468683fc8237 0x108403f811b081e 0x25406889450556 0x46e23c8b2680ff) (w 0x64641a87b1101a 0x1b3c34081930235 0xca08dc1911b1e 0xe407b80870396)) (q (w 0x6466868a4e8067 0xec6ca41939056 0xfa46c1809b13ce 0x18c2048b8f0aea) (w 0x20bc041806100ae 0x17fc4a3812b0286 0x1400381428467 0x5bc05a8232847b))) (q (q (w 0x1dac68b881c8467 0x5bc2e182331036 0xaac04a80d100fe 0x3434193887a8467) (w 0x102404d429985e2 0x20c46882990076 0xd9c4a3814300ae 0x2d404a80d10466)) (q (w 0x143c01981a080af 0x9440fc856e8467 0x4ac45242518bfe 0x64a14cc9470d9e) (w 0x94414c8a2b0066 0x25403f816f0466 0x251c155858b00ae 0xf642cd419381a2)))))) (q (q (q (q (q (w 0xa4c14383008467 0x3442ff81930402 0x111c47e405780ae 0x2a0c0c9c125023e) (w 0x46a128c03901ee 0x2e3a08dc9471ab2 0x162c6be811b0afa 0x46e0b782ab04a2)) (q (w 0x15a128c6ed1669 0x25405a807f0236 0xa8c376405781a2 0xb0c011819280ff) (w 0x1b2204ac0f71506 0x3c685800d0c4a 0x9c456a40d18012 0x64e09e87d28237))) (q (q (w 0xa4e28c86251055 0xa665928b2b06d1 0x347a1b7c6ed1a6d 0x5bc4eb439d833e) (w 0x846f580028787 0x2d46f4816f160a 0xf0c03b816f0556 0x5bc545402180ae)) (q (w 0x5bc1558def0b86 0x23cc36080b28787 0x1e4440863f107a 0xaac2c58b051606) (w 0x24bc58240b382de 0xf0c059816f0556 0x15c03b80b50042 0x2ce5de88388043)))) (q (q (q (w 0xf0e0b78bbd0fc9 0xd0c07283171529 0x1a2c14789df0272 0x1b2c03e807b046a) (w 0x131c23c84f3026e 0x1fa43f787f70fea 0x2ca09bc16f0f3a 0x5bc69840b382de)) (q (w 0xff60b78d9c851f 0xff432083370f49 0x35ac2a0813d1106 0x11e4147824f046a) (w 0xaac09b822f0166 0x11e44cd40b382de 0x4de3ce87e90fea 0x8be2ff888d0685))) (q (q (w 0x131434986a307ed 0x115c27984310706 0x1b046f184d908aa 0x190441e885111be) (w 0x4f423c88491446 0x2cc7008136851f 0x1dc01082ab0b16 0x1a6a1c1c16f00ae)) (q (w 0x2144360877508f2 0x20f41818309066e 0x4f444183fd0c82 0x2cc09b8383046a) (w 0x5bc15585ff0b16 0x8602b802100ee 0x8202bc5af0241 0x18b4078402189da))))) (q (q (q (q (w 0x209c18c876c8167 0x209441082ab16de 0x379c6ed41378042 0x372c397858b1046) (w 0x4dc41280ed0556 0xe0e01088130fb6 0x1cbc2c1887d1b95 0x34c574815287fb)) (q (w 0x1db44138c650582 0xaac1fe8b6f126a 0x209409b88131042 0x846ba83830042) (w 0xe0e13b8cca826f 0x15f425583851a59 0x208c1c1812d15ea 0x3b46bf872f0b16))) (q (q (w 0x8415587db0c8a 0x2e3c3d6412d8b8e 0x209c4a380950afa 0x20f43418d6d0632) (w 0x1cbc03c876d1796 0x4dc09682ab016a 0xefa04ac0211026 0x4dc0968095189a)) (q (w 0x846ba80211026 0x19ac6ea87ec812b 0x4b631f8641117a 0x15f42fb83850b81) (w 0x2dbc15541378bfe 0x2ef441381371042 0x1fb4155876d02c2 0x208a09bc021012a)))) (q (q (q (w 0x1eda1dfc58b0706 0x1f6c3b68161025a 0x8404a88130556 0xbac33a8458825b) (w 0x14d42ba81eb083e 0xebc04183e906d6 0xb0406980f30f5a 0xcc6ad829f1252)) (q (w 0xefc411840916f2 0x204c15585ff0b16 0x361c39740338606 0x4f415580331bca) (w 0x4b43b681610606 0x8404a87ed026e 0x194c691402189da 0xaac6e48793110a))) (q (q (w 0x28145ff40338042 0x29fc634855f0afe 0x2c542048d6b0c4a 0x162c3c785490066) (w 0x843c682ab0bfe 0xcc60a8df68067 0x1e0401082ab0f0e 0x17fc63840958042)) (q (w 0xb3c60a822e825b 0x1e1c096879108f2 0x843bf80210556 0x2e8c3ad4137812a) (w 0x1e4c2d4846f045f 0x1e4423c822e877f 0xefc117c7870f26 0xff607986be877f))))))))) (q (q (q (q (q (q (q (q (w 0x103e2be85ff16bd 0x8415583bf025a 0x13b401081370f02 0xda45928b3e826f) (w 0x166c2a98c210afe 0x10246b58b1516f2 0x25bc19c43bf8f1a 0x35ac2cd85410aee)) (q (w 0x1c741278df70812 0xce63c8879304aa 0x8415587870066 0x15f420a8c5c8067) (w 0x1e3438e8033096a 0x95412785ff0f02 0xce01082ab026e 0xce220ac4c7106d))) (q (q (w 0x1c743c3824f077e 0x84155813704aa 0x1e0463f840e8673 0x8409b80330672) (w 0x298c3ba403389da 0x1e4423c89de826f 0x1d6c205817b0992 0xca418180210f0e)) (q (w 0xefe66c871c8673 0x34004800f0d99 0x28402a83d4881f 0xefa02ac59b0146) (w 0xaac19c832704aa 0xcc01087810042 0x348a04ac4ed012a 0xc0c3ad85c302f6)))) (q (q (q (w 0x8415580330f26 0x1d6c0bd812a8673 0x8bc12a871d0f22 0x8415583390f0e) (w 0x13244ef4095812a 0x152095c75b02f6 0x95438e803b0812 0x1e4423c812b049e)) (q (w 0xc0c3c38c21025a 0xaac04a8329064e 0x1e0401980b50042 0x29fa019c4ed0042) (w 0x16b432d403b8afe 0x9fc20f85aa80ab 0x15602a85d8812b 0x841558c151539))) (q (q (w 0x50452a40b58066 0x12e4278801d015a 0x1b1c5c28b770976 0x1c2c38986a7116e) (w 0x1de42638955083e 0x1e4c3c8830b08f2 0x2b63858954803b 0x2d400e412b8ce6)) (q (w 0xcc17180770042 0x31c460a8dfc803b 0x1dc01082ab0bfe 0x7600e803305c6) (w 0x2aea019c4090b35 0x2d62ff856f043a 0x13b400e412d8a1e 0x5060a0860c803b))))) (q (q (q (q (w 0x76010801d0f11 0x1f02010c13f0281 0xa6209fc8030b16 0x4fa0a0c5ff134e) (w 0x6dc618422f803a 0x20042a481968673 0x15f41938d2c832f 0x16942d685af100e)) (q (w 0x1f9c61486d3036a 0xa0413f8b790c1a 0x8ec15c83830812 0x1abc354866f0de2) (w 0x1fe43d0841f16ee 0x11e427687fb0a42 0x1fec0768197100a 0x1ec03e87d509da))) (q (q (w 0x1f043c180790e52 0x2ca44d38b2480fb 0x1d9a0cbc8010bfe 0x10865b483bf82c6) (w 0x1e0c27687fb0ffa 0x169454784548863 0x18fc32086f111be 0x107c0cb850b0862)) (q (w 0x1f5427687fb01da 0x1ff4117878300fa 0x191c2104197803a 0x1f540768b770d5e) (w 0x11e4117878300fa 0x13b43fd8197100a 0xea03ec01d0ffa 0x176c2518b251306)))) (q (q (q (w 0x7440081978a92 0x89c2cc4421845e 0x86c4a38aba8863 0xf641d784b50f46) (w 0x17fc2be856f0ada 0x2ae42d544359b1e 0x107c46f86f316ee 0x1f9c6e2876688fb)) (q (w 0x128e27687fb083e 0x128c4a38b8f0f45 0x142c23e86b70afa 0x1fec23c8d8f086a) (w 0x253a21ac80509da 0xefc59342338466 0x1e8421a8807098e 0x11e43c185210ff2))) (q (q (w 0x1f411784ed0ff6 0x743fe8421100a 0x1f610d81da803b 0x3602117c1630ec9) (w 0xcb468244218436 0xc0419181da886b 0x55223ec5ff05f6 0xcac68544a3825e)) (q (w 0x22c45e544ab865a 0x5b438d44d38992 0x18243c944f182c6 0x1fdc44087928a6b) (w 0x9bc6b48d5a8b07 0xdba2d4c34f04ea 0x45c0f4436f801e 0x45e0e18afd0a9a)))))) (q (q (q (q (q (w 0x1c720f4c18514a5 0x9422f9c4f1179a 0x289c625834d197a 0x134a304c18504f2) (w 0x15a306c54d16a2 0x1b0425d84f3085e 0x18fc41e891311e6 0x134c5e5813107ea)) (q (w 0x194e0af876c80af 0x15f41b3807f0bed 0x2bb43f5465d8bfe 0xaac62c8df68ceb) (w 0x1a761fd859a8d37 0x36a205ac4ab0169 0x138428783ab1126 0x12d444b826f1576))) (q (q (w 0x17dc224851f1306 0x17fc2be80b50bf6 0x1e3c2a48c82816b 0x1a963c98df715f2) (w 0x17643b984370fc1 0x160411944379b42 0x1a6a119c5ff04de 0x1a9419882a7086e)) (q (w 0xef4155858b0be6 0x8cc05a81e909da 0x57c6ed4233803a 0x1cbc3ed87890eda) (w 0x13b41de81e90466 0x143a119c01d016a 0x5044c182990076 0x251421b80d10b76)))) (q (q (q (w 0x17cc13786a518b2 0x13b41de81e90692 0xaac05a82330b16 0x58c471403b803a) (w 0x1f6c0768d7a81a3 0x8cc01d8789104e 0x13b41de801d016a 0x48c1ae803e8077)) (q (w 0xaa411e810909c2 0x34b443582fb0b7a 0x15f425687610cba 0x13b42ff860919f6) (w 0x744c683251a12 0xd3412841098076 0x42434d41419896 0x1e433842338be6))) (q (q (w 0x1e1c40e872d0aae 0xa4c0a081dd0ed6 0xaac2c585f3129a 0xec30484ed0212) (w 0x1e402b4293803a 0x202440a881b0e5a 0x8cc3b58787103a 0x18244a685f30526)) (q (w 0xec00e82ab09da 0xd346ad40578212 0x204c0ee82339896 0x13b401d810900ae) (w 0x36fc096403b803a 0x9d463583490afa 0x183202bc01d0076 0x1dac396881900f2))))) (q (q (q (q (w 0x56c19881dd0efa 0x6ac13a834f0692 0x13b42c58c0f0352 0x15c00e803b0556) (w 0xd240ee83308213 0xa4e13a812d869e 0x6a402b81091026 0x13b400e803b0356)) (q (w 0xcb4195836e8077 0xbec43d814280af 0x17fc05a865d128e 0xd9c02b834904de) (w 0x134a05ac01d0076 0x1dcc25a807907e2 0x17cc2c5878f0e6a 0x9d4155834f022e))) (q (q (w 0x7405a8c0f0076 0xa6661e8bca8213 0x9d42d481171be9 0x2d4084801d0f8e) (w 0x7740a040b58076 0x13b46fb87868213 0x7762c5878e822f 0xc4408b820517e9)) (q (w 0x1c742f981090f02 0x13b43c3878d03d2 0x743ad80b50f26 0x361c1888472840b) (w 0x1dac40e872d0fd6 0xd360cb87348553 0x4821dec1970ee5 0x152448c85ad1052)))) (q (q (q (w 0x106c23785db0bb2 0x12f425d84f306a6 0x20f448988f30d82 0x134c5e583f50c7e) (w 0xd3403c83bd0262 0x17cc27682a90b16 0x21fa154c94503d2 0xaa40a08bfb1a1a)) (q (w 0x11e44e24141928a 0xaa63bb87650eea 0x1e415481310531 0x23cc18a42999366) (w 0x134c31f8483090a 0x206c03c8d87138a 0x202440a872d0fd6 0x17cc14c876b103a))) (q (q (w 0x19f456588328533 0x7a42f9894d0212 0x13cc2178314869b 0x244c47986c10976) (w 0x134c31f883d07ea 0x20743b5813102aa 0x1e440d88151012 0xa641a683158e5a)) (q (w 0x8140f485f30282 0x74276803b129a 0x5b44e24141816a 0xd3608c834a840b) (w 0x2fd42ed82c30606 0x1d6c09681e503be 0x1e1c3c9871d022e 0x17cc0d481ab09da))))))) (q (q (q (q (q (q (w 0x7945c843bd981e 0x6b4524441b8356 0xafc33e8298886f 0x6a40d5812d03be) (w 0xef460785f3129a 0x10dc18a84ed086e 0x303c4a685f3077a 0x7401d84ed0282)) (q (w 0x9bc1a4403b816a 0x22f44898730825b 0x57c5e5863f0283 0x57c6c3429980f2) (w 0x50431f81e90e5e 0x50408487ec8283 0x1db427688131042 0xaac01d8789104e))) (q (q (w 0xa4a084c01d016a 0x204c08481ab0352 0x2d4155803b09da 0x240c2fc401d803a) (w 0x5bc0b487488077 0x5bc0c0873c816b 0x1e1c6458b268213 0x1de43c28df918e2)) (q (w 0x506276858b0bfe 0x37423d89e30ecd 0x1e0c3a487fb016a 0x13b4277822b003a) (w 0xc564f187748527 0x1cea1decafd00ad 0x1d6a239c16902c6 0x5d6239873d02ea)))) (q (q (q (w 0x1dcc239c57d13ed 0x1d5406e8818895b 0x12b44f180d3077a 0x162c115801d00ae) (w 0x63a02bc4ef06ce 0xef61a5834904f2 0x5042768c8b00ae 0x2634277822b003a)) (q (w 0x13bc115801d02ea 0x50603c8b8680af 0x1fd202bc0570525 0x5fc38d42938912) (w 0x20720bcc1790e76 0x13b43f5417f89da 0x55c03c8726895b 0x1d64244883889c3))) (q (q (w 0x16a62768c8a8aaf 0x20243b58d8700d9 0x12b43a6881d0f4e 0x8ac00e84ed022e) (w 0x1b2c32384ef129a 0xa4e149874680db 0x1c622fcc4c71039 0x182609e8d8713ca)) (q (w 0x11443048d6109c1 0x8ac00e83bc89c3 0x11ec40e460989de 0x36143c3460d8eb2) (w 0x4a4656465d8e5a 0xaa414787648ce3 0xc54279806d13c6 0x34c6d081171916))))) (q (q (q (q (w 0xa9c4a682c1149e 0x13bc115801d053e 0x166a036c4ed0c12 0x2abc3ad411799e2) (w 0x89c08b834e851f 0x7403683310442 0x1b630484ef0456 0x1dc45fb84d718a5)) (q (w 0xc8c1b787bb0e82 0x8ac00e806d0642 0x5d4304830309de 0x1b6277822b003a) (w 0x2ec08180051b4d 0x78c0f382c3057e 0x9d41a7818f026a 0x8ac00e84ed0352))) (q (q (w 0x17b2036c06d09de 0xaa640e881b19c6 0x319a18ac4ed0ff5 0x1e0c05a831508f6) (w 0x8ac00e8749100e 0x15e02b806d09de 0x1b626389e11091 0x1bb218ac5bb095d)) (q (w 0xa9c1de460997ee 0xef66d085491722 0x138233ec5c30d55 0x1cc1b583ed0812) (w 0x191c353815708ae 0x13bc18d86cb0d82 0x11ec06e81690216 0x10d218dc33500ae)))) (q (q (q (w 0x15f455d4435835e 0x1a6e470884889c3 0x15c5a146a596ee 0x2d0c18d46e3866a) (w 0x2e7218dc33500ae 0x1c7e41b87b1101a 0x1cc619a805715e5 0x3324287431b8636)) (q (w 0x162c38f475d8356 0x205415787ea8e3f 0xabe40e87a71012 0xd2c1a48273031d) (w 0x9ce0d481ab0662 0xa4e1498dbb0aad 0x10c613784310691 0x1c9a3b0c13d0fed))) (q (q (w 0x55c0a98079027a 0x3f407f81a08edf 0x329429983e68f4b 0x27ac36083a709e6) (w 0x212426383f1107a 0x13bc40e87eb1b76 0x2dfc24785da8a67 0xcd402b85330a92)) (q (w 0x251418d81690216 0x34c1158a4f057e 0x9e42ca89248a67 0x8ac15780ff08be) (w 0x17642eb833500ae 0xa4414f82a30692 0x5a4299827d0176 0x322c03645338636)))))) (q (q (q (q (q (w 0x1b6277881d0fd6 0xfc40ab8293140d 0xa4e4da88cb00e6 0xafc527819b075e) (w 0x1b407f80fd0456 0x5a418d80d30a66 0x159c14947c78216 0x2dac4de429397d6)) (q (w 0xfc4492837113ea 0x218e27984f70982 0x1b04431858b1085 0x9e43b78293107a) (w 0x42c277822b0c02 0x1b407f80d302d2 0x5a4085833500ae 0x6cc29980d30636))) (q (q (w 0x24a41a482a10546 0x1f1c05d82910576 0xa4e2a48b9080db 0x284a299c29f1976) (w 0x36845f785950062 0x1bb4151828919a6 0x14cc1a4826f04f2 0xb0c4a2822b0c02)) (q (w 0x334c5c847c78582 0xcd402b87c69087 0x283c1bc8bd28f8f 0xb0413e8289055e) (w 0xabc0618a0e90c7 0xb0413e88630522 0x6cc5f2898290c7 0xc41488a13055e)))) (q (q (q (w 0x8ac43181cf000e 0xb0413e81690636 0xcd402b806d0586 0x30c286846c90c7) (w 0x1bb414882af0862 0x9e41a48cbd053e 0x1f1c19a805710c6 0x9f416181690636)) (q (w 0x260a036c06d0582 0x2d4c509846b087a 0xabe2908a0f06f2 0x20b441c80a70ee9) (w 0xc6e3fa880f0f6a 0x2fba218c3af0e0d 0x11b616186211a32 0x9ca310c1ab1991))) (q (q (w 0x1b603684ef0216 0x6464a28bfb0321 0x351a036c73100d9 0x110457542738356) (w 0x11aa383c37914f6 0xcb409647b586f2 0x340048d0e825b 0x1b6371806c8f8f)) (q (w 0x42c27783bd03b9 0xd6447d43bd80da 0xb7c308864b0dba 0x172c2e7830f061a) (w 0x23cc42885ed0bd2 0x372427986c30d8a 0x12243c9878b0ef2 0xef43c8878112de))))) (q (q (q (q (w 0x1b8c085817500da 0x1b619a805715e6 0x1d6216fc2730321 0x46438c8747040a) (w 0xa9c1a4834b04f2 0x36842ed8b911086 0x19d432e43598a92 0xd660368358877b)) (q (w 0x1b0c39d861b1189 0x5d427986cb0d82 0x19d63a38759098e 0x1b760aa88811abd) (w 0xabc1de89b300f2 0x191c3b780d30586 0x8ac4a684f30d96 0xcd402b835909de))) (q (q (w 0x1b433a81e909e2 0x210c153834c86b3 0x15246d085db1722 0x13c607989e8869b) (w 0x23cc360812109e9 0x5b46c3863f107a 0x106453d416d898e 0x322c2d78c3f1542)) (q (w 0x13bc3a387590eae 0xa643ba467588de 0x20b641c87f50e6e 0x20543f58ce302d9) (w 0x5b6396881d1012 0x5b407d82af0585 0x20b4241848508f2 0x1b4115867503d2)))) (q (q (q (w 0x11bc594833500ae 0x1b46aa42af86b2 0x11b62ca846c86b3 0xa8c2ec85d70232) (w 0xd2c137860909e2 0x9cc52785330692 0x8ac1ac85c70c02 0x9ce157833500ae)) (q (w 0x1fcc41b82050e69 0x30c5f745338b16 0x11ac23382c30062 0x11e40b680fb19fa) (w 0x14cc2378483090a 0xcd402b822b105a 0x5b6157827306b2 0x327a139c031039d))) (q (q (w 0x35521acca4f1972 0xabc036816d03d2 0xbac029869e82db 0x2a8420e848507e6) (w 0x2e4c27a8d5d1422 0x1b1c0f4871d0be6 0x1c2c389861b116e 0x1e444b789550e2a)) (q (w 0x1d6c26b8311069a 0x1e4c3c5806d0e7a 0x5b40ee816d0f02 0x103a036c7310dc6) (w 0xebc1ce416d8ee2 0x1d1c23d87ea855f 0x1cec23d876a869b 0x20e45578774881f)))))))) (q (q (q (q (q (q (w 0x79c67745338fea 0x8a611483d48b2b 0x10d21eac2ad1361 0xd945964435931a) (w 0x1b8e0148c068ceb 0x2282398c0bb19f1 0x155406c48438356 0x13862ef84e081b3)) (q (w 0x3412431ccbd1271 0x145455f4867835e 0x145628a864a90ff 0x29a325c4ed0e0d) (w 0x32f451740a782c6 0xd861b088ae8e0f 0x278a444ccbd1129 0x58c269488d82c6))) (q (q (w 0x1b3c65b88c289a7 0xbe2008c6cd0022 0xf342cf489383b6 0x2e14404459f87a2) (w 0x67c180489586a2 0x22be264871a9143 0x2bc20edc21f03b5 0x186c174421f8266)) (q (w 0x231610682e69163 0x1db45798c2f0fd9 0x234e41385af1026 0x1fb420f8aa10ed9) (w 0x209403688d291af 0x30bc3c048d380da 0x1e4c3ad896f15e6 0x1e45c3875891c7)))) (q (q (q (w 0x1d5247dcc490b5e 0x250441b87731a0e 0x14f42028a1291fb 0x172c22b854106d6) (w 0x1dbc320885111be 0x2a843ac44578456 0x3746b0873b083e 0x162c57988fd08ae)) (q (w 0x23f60a0875488af 0x115e47188fb08ad 0x284c47dc5670a7d 0x2bcc6178c84923f) (w 0x120439d87590b5e 0x23cc154445788ae 0xef4188863f09a2 0x1e1c3b58af30fd6))) (q (q (w 0x115e22b83bd903a 0x244c4798af30a65 0x3740ab863f117a 0x1cdc3ab881b00f2) (w 0x62c0c484570f22 0x115e5a1815b11a6 0x15dc41180d918d9 0x1bac5d7858b04fa)) (q (w 0x16b430d870b0bae 0x2e5455086bb116e 0x209c3b6894d083e 0x115c0368af30fda) (w 0x115c4c6806d1026 0x234e06e8a0a8a67 0x20dc16f82990fe5 0x8ac39a87730f1e))))) (q (q (q (q (w 0x25144ee42998b16 0x115c0c5829905bf 0x8ca14ccb430a66 0x1b46fa4233915a) (w 0x142453984b088af 0x1c6a299c9d9080a 0x57c5e5492f82ca 0x1e4c39c877700f2)) (q (w 0x24e6506873c9267 0x2506191832119b5 0x24ba4b8c9fd0a11 0xd2a497c93902ba) (w 0x37fc0ac499b8532 0x4f435786470c36 0x1d3c3f680dd19be 0x204c3c482331916))) (q (q (w 0x238e47187869357 0x266c18185331355 0x235a299c29900da 0x204c41382330b5e) (w 0x1c342f64233904a 0x141c49384c106d6 0x24ca386c5af080a 0xef2386c70d0f7a)) (q (w 0x1c321dec72d1b72 0x11bc06981b30606 0x3dc01f81270942 0xcc4152836112ea) (w 0xd3c110823315e6 0xd2c47183bd00da 0x14cc0f48299115a 0x7a44718af3105a)))) (q (q (q (w 0x3c68f41278a66 0x106c3048009001a 0x8844a285c70642 0xa9c06c85d68467) (w 0x15241ac40d9853e 0x8cc20d80d91722 0x8ac093834b069e 0x2022093cb430532)) (q (w 0x6f4482423389b2 0xd86146819e8533 0xef63f584790fd9 0xbca299c0bb0205) (w 0xbce0e386011252 0x34ca386c089031d 0xa6467a47bd824e 0xd1409382ab197a))) (q (q (w 0x15941c942998f7a 0x63c04487eb8492 0x218c0c78b4f038a 0x260409382ab068a) (w 0xaac17987bd0532 0x1eb246bc7bd024e 0x1b8c07980118022 0xc0c1258c99057a)) (q (w 0x22c278801091c7 0xc0c47181c50fd6 0xbcc43182270662 0x1b340978db68023) (w 0x34c07986bf0f3e 0xaf40f580730dc6 0xc0c123824b1932 0xfe1cf803e8dc7)))))) (q (q (q (q (w 0x1b3a1cfc08b0f59 0xe7c23c88e38116 0x18042b182491b32 0x71401f812301e6) (w 0xa94008846f0dc6 0x218c11383311b7a 0xbcc46b81851302 0x1ef41a282990556)) (q (w 0x25246594011824e 0x167414cc55906be 0x26041cfccbd19e2 0x9a457987bd05e6) (w 0x49c00881890556 0x1cbc32987888023 0x22c66e42f38be6 0x1b8e134834e8ca7))) (q (q (w 0x49c00887bd8556 0x209c23c881c8023 0x235e0ae876c824f 0x241612481eb05d5) (w 0xfaa18dc31b1049 0x21a2120cbf90482 0x9741a449278356 0x25d609782e89267)) (q (w 0x26fc4e9499b8622 0xdda206c40d18aa 0x2b4a1bbc46b13aa 0x1b43c4446b88de) (w 0x1f4403688269357 0x361c31e89548fa3 0x1e3c3f9831109a2 0x56c2c587350ee6)))) (w 0xaac0368df50316 0x18f61558db315e6 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14564114486),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,9298276027917355458743),(13,117660227911766),(14,123160269013145),(15,70427603630808318149271692),(16,14942159969718018203654),(21,8191322725120096723079),(25,15839133841),(26,106114617442449),(29,626473226929705883598476247192),(31,792725903058739334),(34,9187442415791483043856),(42,13651712129605378203703),(43,1004403328727646255),(52,16616688715103144019930474951534026758),(54,106115153797167),(59,117660630597718),(62,1026919682966642856),(63,1103507265045233832),(74,1666385744035799095),(75,100617059377302),(83,2535548817783202240660741470543901),(86,1855551774074306620),(89,118477903405421912725274630),(90,864774697848676383),(96,127008022683795),(104,3579064714899308666909),(108,9187347847351570440369),(130,117659959230615),(131,1117022465396433069),(132,83569393803297),(136,55009888365154212403134496),(138,381162111102365694651421762979758390525960),(139,129754184556696),(141,15570673809),(144,7707625169459994638185018889404482),(147,9298167937122211668057),(149,1418702610219368508),(150,16980123821),(154,15570837649),(155,1116992767508553756),(156,11806479223652350337056),(159,126456723521600),(160,26599577976677444058554385),(162,1523867),(163,125359426797777),(182,98967590600732),(186,10201341985),(188,83572548182049),(191,138553431392342),(200,75264118642582117221253288),(201,837769589873172507),(203,136904701673625),(204,1711436585662947388),(205,91819019944070),(206,94018043199622),(207,98416089710726),(208,124804368777350),(209,14905419600110310195234),(210,95117554827398),(211,99515601338502),(218,23757373539),(221,117570471175457090184601610),(230,8523413684433464967302),(231,1035923583082487942),(232,1035927981128999046),(237,1067478468093370536),(238,15435423774),(244,12953264273),(246,15101264032),(247,75264044999740253590356128),(248,1342097980676988938),(257,837765199746654346),(258,37782510927656667318575121),(264,8412728729588269785233),(266,100617462005907),(268,11806461178467179749408),(271,3579064712150798041117),(276,15905955978),(279,837722860897443871),(280,3288653839),(281,188030850195478),(286,1269895),(288,71335109859450507744387247),(296,8412719703144877359272),(297,122059549434001),(301,247603725700719154157431570448),(310,68915893003520062491336849),(313,1035937327380496551),(322,11289668611578937106450),(327,14021083914122044071966),(328,102266662445202),(329,138555177099444),(332,5111781308808122017221538108276904),(333,114859759342597481028821024),(340,114857251139413282717876284),(341,1425454),(343,111612712337542),(344,1121523314097201318),(345,2434136767347830231678982132613144),(354,68915671624575129729958038),(367,16711999713),(368,614054529363309102598229131288),(370,1666432477508304994),(376,1026919682631073947),(377,15033565217),(394,616568194535689516738900566168),(397,623996741465626846084613799967),(398,96768768655495),(399,2515266397298923014271456770277404),(412,127008760193063),(413,96768768688267),(422,7896044216647773003834),(428,8486340044054479618216),(429,14794739153262386675778),(432,842273747645841542),(435,139103590678751),(438,12618009843415447429145),(439,1026921332435419304),(442,122059280728199),(443,4685801187111718681924518406258838),(449,15503532177),(450,9039913525041905909856),(455,16980541628),(457,8486502190684971319430),(459,576949579732933284546512797830),(460,896308694488260742),(461,16711819465),(462,100615112966278),(463,5111781307901243158021289708626072),(466,136904701509805),(468,181424519471114),(478,8265105217604838694970),(479,864744459064320031),(480,16980394154),(481,623976789503585240891257118751),(485,62871706699349633019265160),(487,1067476821644869837),(490,83568722632727),(495,896312544523829383),(508,14020088512499308568635),(510,6752197464743073595422),(511,15101149382),(513,125358554357905),(517,139104932429854),(518,564568668182809485801707192465),(519,963853889651286044),(522,1135033556780458077),(525,138555176657065),(528,67404551261560489238732973),(530,8191327264458348347539),(536,122059079426187),(538,139104999710893),(539,16711688361),(555,1035951072551034927),(561,8191327264457341853834),(565,999917324843294803),(566,4726370957171156485369552562208914),(569,139103724642473),(574,564568062649862405480688976026),(581,137452510912685),(583,1121521666105204940),(590,136905573982361),(593,10551803340134145040398),(594,76473745596118427655340192),(597,1139535513248047272),(598,122608029450298),(602,16980246704),(617,436893146400661518),(618,1139547611365933265),(620,188022327369750),(622,2072801),(624,1139534963022348460),(625,16913268957),(626,68916963040788673358667911),(632,100617461899411),(636,299616551934913576221182001177),(639,1013432526269063356),(646,136355079839911),(647,1884387),(648,139104865444013),(650,4021732510230617849890),(665,963868736749756550),(666,138553498501153),(669,1121523865866739929),(675,1621353597059530792),(683,9298275989428407902297),(684,1117020816129196200),(685,940940821822832013522380488736),(701,200118431744044),(705,10552672619530864033806),(710,26106183726),(714,128103306305670),(719,127558181560496),(724,1117015867856715865),(728,623991297499098544450279325740),(730,12987052816778589241376),(735,138555110105300),(736,9224489064268377325748),(737,16912228445),(738,138554908508340),(761,9664471073),(764,1135024760351858774),(766,96218878656654),(769,14351864145614343323654),(770,999913476620140679),(771,14499438098204019736582),(772,810746350761476216),(773,14315123789751604543522),(774,9298122867041077305433),(775,15089733908562725388294),(776,15089887040847405711394),(777,37783396411922746716946464),(778,4612231002365173891101),(779,963870386016665623),(780,3514655),(781,3547451),(782,4612172457770182328380),(784,127006076756137),(785,837768498281513018),(786,9187519004478308466856),(788,96218677125262),(792,3514649),(793,3547417),(795,3416349),(796,3514653),(797,3547421),(798,623991301225683163798819840121),(801,1139536062131306664),(802,9150593972441799458873),(803,3547423),(804,118761685909639),(805,134705678319831),(806,16711491673),(807,14499591248083033849922),(808,26307510318),(809,1035949974448627851),(810,247603725590029681966163705866),(811,3350827),(812,7822338331537795268742),(813,1666395639640449079),(814,86446091957475162175307802),(815,842269348726972551),(816,1558314196385652765),(818,1126034609567867034),(819,37781330205429911982964758),(821,3449143),(823,3547447),(824,106115422855195),(825,3383611),(826,127558450053325),(828,1765467133854670854),(830,9297595910697819308054),(831,106115489980585),(832,80273610948675),(837,3547457),(838,3187043),(839,123160268374102),(840,3219811),(841,14647165200672710262850),(842,3285347),(843,14942313105852063088706),(844,15052993570294320398402),(845,1544767109928837142),(846,15839371440),(847,3689727158897085054986),(848,2711851),(850,3247018802578203074582),(851,3383639),(853,3579082729849721454614),(854,3514711),(856,963869288183242838),(857,2842945),(858,2842911),(860,3514715),(863,80273610948638),(867,3514721),(868,1035908187906162790),(870,80273610948636),(871,1116972981198831736),(872,8412728725739308417174),(875,3383655),(876,96218408689806),(878,1288131750157082638),(879,103366643802266),(880,999910181239644299),(881,12953444512),(883,1445673074652561422),(884,139104932790453),(885,1414199006430904349),(886,1026919683100868776),(887,176483629695074),(888,3416435),(889,3449203),(892,11806208973589243494429),(895,37783396497499936803749944),(896,4280036471257505914906),(899,16712007856),(900,80274080784430),(902,1008902534604193935),(903,121509995192496),(907,3383667),(911,76170812574893092605648928),(912,2454431560583041301546289728946210),(913,1067468022397354126),(920,103366643605651),(928,810742502202212376),(942,124807053500585),(943,3394570222326268510222),(944,1135009369000501275),(951,86445058939785592957034518),(957,4464634531228745654297),(958,1008912432088178718),(970,127008761110663),(971,783706608773414958),(973,819754099772031030),(975,837749804301860922),(977,864771402066083904),(978,1022435325195247754),(980,963869287847886934),(982,1008886590141939808),(983,3383607),(985,1950089428668399638),(986,1040453574210543766),(987,10551929453568162258973),(989,1135006073687965820),(990,12953321518),(991,3394534208924291514394),(995,1026919682631073959),(996,127558852468871),(998,14497276105),(1000,9298167925581299433596),(1013,586853100047216327295797149830),(1046,76171477058530901525651487),(1053,125359158403281),(1054,3383583),(1055,2629919),(1056,1445673074652561430),(1057,138555177099433),(1058,136903157743785),(1059,1292568831210160160),(1060,1288061931168718870),(1061,999913480042930315),(1062,1126002723327918234),(1063,1292568830941724704),(1064,3449209),(1065,3088705),(1066,1445722008624889912),(1067,36574286156377732283760672),(1068,1008908577555079195),(1069,1026940026482163865),(1070,114362766901263),(1071,36574286124867380446691360),(1072,36574286124865180886564896),(1073,1117022465396441256),(1074,1035930175721955355),(1075,1139548161322746029),(1076,837770148085883049),(1077,8707890146113576337576),(1078,14564352146),(1079,1040456872677785742),(1080,8412715216040072102030),(1081,102816082608270),(1082,100617059221639),(1083,100617059246215),(1084,10551929455768729026591),(1085,1004406083547447435),(1086,12282380311),(1087,4021768552223655608364),(1088,1288061931168718862),(1089,10551974495063806042126),(1090,123158188392481),(1091,11437526296992653131814),(1092,121510599196848),(1093,11806479192865622130736),(1094,436897544447172630),(1095,10551974489564368805902),(1096,2629947),(1097,619038935351226215125623341224),(1098,188030850367555),(1099,16980443344),(1100,15839592673),(1101,1044962122311065775),(1102,139104999981258),(1103,19647258394216945615552526),(1104,75564763573894499638788230),(1105,1013431976714698841),(1106,963850593868234838),(1107,1670904189352116284),(1108,2892097),(1109,1445708812874547232),(1110,12953395360),(1111,79171347521552),(1112,1950091627960090650),(1113,3121473),(1114,4612230989719649124381),(1115,3383643),(1116,194069976989770),(1117,2842939),(1118,3416379),(1119,2580767),(1120,4612208481068501950493),(1121,1134987379708313724),(1122,11585046203638290464813),(1123,1139536065151606993),(1124,9335079445722031653024),(1125,127008023118026),(1126,1139536065151377561),(1127,1139536065151606984),(1128,139103187722413),(1129,86441406101644783734988825),(1130,12802977195804668166176),(1131,1008859095303970841),(1132,19647073926779507122053142),(1133,2810167),(1134,139105000005852),(1135,3449175),(1136,2810143),(1137,9150373270768673931384),(1138,3088727),(1139,26296202859679909463449626),(1140,9150548936445525671993),(1141,1040432131183337622),(1142,1396148323769171990),(1143,9150593984536427307062),(1144,3579060207452397232153),(1145,3416445),(1146,64684652643872754857623598),(1147,14315123807345938333762),(1148,139105000005820),(1149,1130530513687724198),(1150,4665330573442682372080462217863185),(1151,16980361403),(1152,1126006022265520301),(1153,9187577550176570228888),(1154,94907170881870340119027738),(1155,941363385345630350),(1156,12953551023),(1157,1288112510515544095),(1158,15571099824),(1159,1414163272303042586),(1160,2048225),(1161,3416411),(1162,2842967),(1163,1711436585663037537),(1164,1135044010932404326),(1165,1040453574143377550),(1166,190221686333466),(1167,621515723378634871897452822672),(1168,1121524414682021974),(1169,139101174341792),(1170,8191291226312863252614),(1171,102266863739049),(1172,103916131229862),(1173,1040432130981970062),(1174,138542827675707),(1175,83572547657759),(1176,16926990841650492131713038),(1177,106115489980589),(1178,123151745015835),(1179,999917329071677587),(1180,83572547657752),(1181,134702658117778),(1182,4612122915975593197590),(1183,126450682781723),(1184,9150454359204419666040),(1185,9224218816401341063338),(1186,2040037),(1187,102816619372691),(1188,14564270256),(1189,1040450825363832978),(1190,16913268829),(1191,137452511010989),(1192,1585386374235430944),(1193,11806208971939372072977),(1194,1711436585998450748),(1195,64684283546847403920375894),(1196,1715907196183052320),(1197,37783211921949166198521888),(1198,37783211800349227211816989),(1199,37783396497499936804012088),(1200,1044962122311000233),(1201,9187505493132355272864),(1202,2028448957264014187361744988487686),(1203,2028404384168011861222355525255174),(1204,1896143544348737592),(1205,1693419986251063352),(1206,13872496542762679066649),(1207,138555109056542),(1208,68917073752780512433537177),(1209,1843387),(1210,11584825526706189361181),(1211,1666400589724663858),(1212,1396148323836420118),(1213,1116998270905163831),(1214,19647258443765338347929626),(1215,9298028310144358940844),(1216,138551418634409),(1217,15302557905),(1218,1414162722278686746),(1219,3121467),(1220,14020088509751603503133),(1221,96718529974000387191210001),(1222,16980582593),(1223,102816149790862),(1224,6957492967278382196123699555794976),(1225,194069708595270),(1226,864757652734271518),(1227,1666385743700254775),(1228,963817603619627037),(1229,11585118260681968443421),(1230,16980345013),(1231,103915594293390),(1232,96218677321870),(1233,136904701657254),(1234,129757875929289),(1235,16779067597),(1236,96218878623886),(1237,1008912431684378654),(1238,15101296856),(1239,12282150963),(1243,864759852227338299),(1244,68916963067816319242567830),(1245,14430060745),(1246,9150648036531136757960),(1247,1026944424662982860),(1248,118211594076295),(1249,1121521666642092236),(1251,1026942225236975816),(1252,309517654212968340240143351840),(1253,13872496542762007986201),(1254,14832787602),(1255,96218408665227),(1256,129757540335803),(1260,1135030816055304352),(1261,1139548160517677269),(1263,29319845722916825407553568),(1264,1292586425544015904),(1266,10551929440923711389721),(1269,3394534208372723671062),(1270,8302034753246612430993),(1271,1292566082363932698),(1273,11806479192865420607517),(1275,129757875806377),(1276,136904701509808),(1277,122059750768811),(1278,1026944424662892697),(1279,13959503921),(1281,931027631282565655659077173273),(1282,1126034609567867050),(1284,29319698112917294823981070),(1285,10551803340134145040406),(1287,127008023134358),(1288,1558314197057093658),(1290,3579082729849385910298),(1291,522471439019425866),(1292,2804242887868810346502),(1293,139104999981261),(1294,1126002722589589565),(1295,16926990841650492131721238),(1296,26599578134303431016497166),(1298,127008090284179),(1300,441401147832811542),(1302,309517654397557380915957006361),(1304,8486322025257252274310),(1305,1589839395724034140),(1306,137454390165674),(1307,122059348295761),(1308,122059347337287),(1309,8486502190685374464200),(1310,4612172457769645342746),(1311,999910178085257351),(1312,15101149319),(1313,123708011675801),(1314,12953551017),(1318,1121520016703463627),(1319,1035928531555958952),(1320,10551929453568162258970),(1321,12953321617),(1323,1139548161323008205),(1324,14161469587),(1325,136904701575337),(1326,1044962120431968425),(1327,136905574113496),(1328,999913479774462087),(1331,1035949974448898253),(1333,1558296053571608607),(1334,1666400589724704818),(1335,8560316192426536075464),(1336,12953452605),(1337,1013431976244936864),(1338,15839133801),(1339,127005875372207),(1340,1585381974309797920),(1341,127008090284242),(1342,1418702609883824188),(1343,136905037242576),(1344,1126002723126591515),(1345,12282380423),(1346,37783396371375504717447200),(1347,1139536065151565984),(1348,563009332015751197),(1350,100617126535334),(1352,71334297747781722267123744),(1353,810743601982406702),(1355,126457394716847),(1356,1558296054444023839),(1357,1139540462862344379),(1359,100617260769449),(1360,563013730599133213),(1361,3394597274164025049110),(1362,4464526444834265972761),(1363,203965581639706),(1364,157786093273114),(1366,2329486767356351424437063343924869841002446768916767563810),(1367,14021083914122044071965),(1368,14020088496555785945139),(1369,16980426922),(1370,4612230989719649099793),(1371,792729753094414482),(1372,12281339927),(1373,9224435010624132858028),(1374,12617969311018800898073),(1377,30831261152755906758393862),(1378,111838256409773803523727442),(1379,931024605758134528723592339478),(1380,10551929440373620023313),(1382,4021727996733640753158),(1383,1558314196050108445),(1384,124830815094026862756528226),(1385,999917878961684563),(1386,15570698413),(1387,16711876725),(1388,14020647011082119643196),(1389,1040449725516931219),(1390,3039579),(1391,9335178535359059763379),(1393,16980541660),(1394,9335178537559157080281),(1395,11806353092076122865689),(1397,999917878962192582),(1399,963869288183488598),(1401,1818811),(1403,1135043453593067613),(1405,3579082729849386254368),(1407,1139548161323008212),(1408,37783211944482009621430304),(1411,3247018815225405685786),(1412,139105000128700),(1413,9224214310052061986962),(1414,29319845686869884500394006),(1415,16980320457),(1416,1589803657770491930),(1417,8707890147764991492283),(1418,16711491729),(1419,1026944424864309408),(1420,203424885801042),(1421,100067437764751),(1422,8560329705972183711912),(1423,16712106073),(1424,123160135041225),(1425,136904701657289),(1426,1121521666105114777),(1427,252569087859940504999859339296),(1428,16711999704),(1429,16711876809),(1431,1744450650320982378149293051691014),(1432,11806479192865622130720),(1433,11806479192865622065184),(1437,9224218816401273946282),(1438,842273746773524627),(1439,136903694917813),(1440,138554908508349),(1441,2072798),(1442,16711876777),(1443,16980246633),(1444,7084346957107501006992),(1445,1585335794821431328),(1446,37782510927659966658904096),(1449,15369691238),(1450,1292601819042349088),(1451,616563959642325039907743424544),(1452,1445708812606111776),(1453,9335178535360200933549),(1454,10551803352778595885081),(1456,106115422879917),(1458,11437508292489815449622),(1459,8486502192335044608202),(1460,10551929453568162258958),(1462,76473782561670216829051089),(1464,15238010518356749910103),(1465,1049465169229701254),(1466,122055320805451),(1467,188022394642454),(1468,13960061073),(1469,1026942225639629000),(1470,122059750490251),(1471,136904701567181),(1472,122059751006406),(1473,139103523512524),(1474,188022394642502),(1475,3247018787734728941582),(1477,414378999440523286),(1478,122059751006350),(1480,138555177107636),(1482,1558296054108479517),(1483,9224214310052397531275),(1484,999917878961684615),(1485,1040428282691272873),(1488,1013428126947156118),(1489,4612122915974116933661),(1490,3579082729849721454618),(1491,1116992773347090489),(1492,1126002723126632602),(1493,788225053955334286),(1494,37782510891631169639940128),(1496,1585320400517333021),(1497,1026938922607952007),(1498,137454121607341),(1499,1116992771535577142),(1500,4464548965583463874585),(1501,117269494144196338226946082),(1502,4611978784841914384415),(1504,1126003273486385299),(1505,3579064702804949336093),(1506,11806208973589042167833),(1507,129756332269741),(1508,194069708595222),(1509,1288047087694618638),(1511,118211459817607),(1512,8597155608787164512404),(1514,98416425255046),(1516,37783211921949165929889821),(1517,127005875363990),(1518,788210208669253766),(1519,164714113796514690470278985388312387207174),(1520,1396148323836420134),(1521,11806208973588706598929),(1522,118211795402887),(1523,8265082650124920168495),(1524,127008157278374),(1525,127008761372838),(1526,8523413693779313803398),(1528,3579064714899577110557),(1531,1876088),(1532,129757808771242),(1533,12953542829),(1534,7711603811257505120424),(1536,96718677547955175890878481),(1537,564568668182818492454092210336),(1540,16712040649),(1541,1396207697397170198),(1542,12617969311018801094687),(1544,12987070831177165439005),(1545,137454121492650),(1548,128106460790951),(1549,8412526042313250930856),(1550,4464548965584940040218),(1551,9224218816400871252138),(1552,98967590600734),(1553,130307766149332),(1554,9335178537559156818100),(1555,137454793048234),(1556,864790096045736000),(1557,563016479378202653),(1558,1126002723126616218),(1561,76473782304935348033396906),(1562,1139547060603052205),(1563,1139548159846342829),(1564,139103388950701),(1565,9224214306203972616334),(1568,123157785321530),(1569,16980443312),(1570,1135007168165814326),(1571,4612122915975257653274),(1575,1126024165214085295),(1576,16913244361),(1581,98967926202398),(1582,76473782525637020488368316),(1583,15436464158),(1584,100616522227742),(1585,137454121509037),(1589,139101174456496),(1590,136905037242544),(1591,86444690144583328991543327),(1593,1878228102153723933),(1594,1121523315976298665),(1595,139101174407344),(1596,3039519),(1597,8412728729588270301396),(1598,157787704016946),(1600,123708615549073),(1603,1130522268155568263),(1604,1008923974476701785),(1605,1117015867252736089),(1606,11745468558),(1607,10551785325185745502233),(1608,190221350682650),(1609,134702456807590),(1611,139101174358189),(1612,96768768655499),(1613,7121253957703338098718),(1614,16443400338),(1615,102266863780006),(1616,106114953125918),(1617,128104850071694),(1619,1121522216330772632),(1620,68917073752784360993030304),(1621,1008925627905581208),(1623,76472970675214403706912936),(1624,1121530462936506572),(1626,1130515118712807566),(1630,1876144),(1631,74962108706231131907154087),(1632,549708248927772503640134795290),(1633,792729752087707787),(1634,100617260679191),(1635,96218677297287),(1638,136904768463029),(1639,6863013053118949802130),(1640,96217066496030),(1641,1121523862846480534),(1642,14020088512499308519453),(1643,564555066033151200969620537478),(1645,1116991675178483832),(1646,1035949974448357515),(1647,12618581870388051640342),(1648,102816082411559),(1649,1135024761962668118),(1650,990897483285495872),(1651,1126024165683970225),(1652,103366643810479),(1653,10403111050),(1654,96768768712870),(1656,14027071640),(1657,7674638264414590042248),(1658,68915893012529460567990440),(1659,1126029664382746767),(1662,118209782366361),(1663,127558583976107),(1664,15101255867),(1665,9335169523759611076788),(1668,139103590383803),(1669,124806650757288),(1670,8412557571359201657000),(1672,8412526040113757872262),(1673,106115422871725),(1674,136347831435357),(1677,1040437629345456297),(1678,137454121468043),(1680,1022417732472488078),(1683,8412557571358731862166),(1684,8412557571358731853959),(1685,124806852108455),(1686,1139544861982556347),(1687,129757540212906),(1689,12953550894),(1690,1540297598852866070),(1692,12282093703),(1693,9224214307853374431371),(1694,1049431081818857606),(1695,968374535332282392),(1696,118209782366355),(1697,127005875388591),(1698,8523422685585472848022),(1699,138555176681641),(1701,1035908187906162735),(1702,1139544861982597307),(1703,96768767647783),(1704,963853886832238615),(1705,126458199195695),(1706,126454038126616),(1707,136354877866031),(1709,1008905284121591904),(1710,483355),(1711,102258473951259),(1712,963872585039691799),(1713,963870386016215063),(1714,1008885483583037465),(1715,1035926881885814886),(1716,139101174407328),(1717,15570698385),(1720,11806208974138932191257),(1721,968367938397724810),(1723,1103504516803125429),(1724,1292601818035249181),(1733,963817602411536399),(1734,100616455266439),(1736,96218677321867),(1737,9335016375533689962582),(1738,8412557571358731862182),(1739,1715907196183052336),(1740,7895994673756424421462),(1741,100617126535303),(1743,139104932913360),(1744,16712106215),(1745,123709554950289),(1746,136905574064281),(1749,1067470771511951446),(1750,127558449758353),(1751,15100256345),(1753,138553901154351),(1754,1418650926796947470),(1755,18136064199188363872485390),(1757,37782510891627869292978198),(1758,106115020251311),(1759,139103724503209),(1760,1049465169229701263),(1761,16980189360),(1762,1558298802887548957),(1763,1121523865866567833),(1764,138544975421470),(1766,75566276283484032883556506),(1767,9335115476167445512380),(1769,136904701354157),(1775,37782510923153068228083743),(1776,12987052816778924843040),(1777,206716307021912),(1786,126458870366255),(1788,6510321694)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404215 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x141c2ac867509cd 0x7b420289d9091a 0x18f40088457115a 0x162c6b3463d8556) (w 0x22b44a0834a9363 0x20d42c587ce9367 0x246a31ec63d136b 0xffa48dc073080a)) (q (w 0x242a4e2c3a706f2 0x106438a8a0f0c8e 0xc444a68aa112aa 0x1f443c4876d0b5e) (w 0x1f46155806d0fda 0xde4202891f07fd 0x247e2688cd49217 0x443e8818b1215))) (q (q (w 0x2bcc0ad863d0c02 0x244c4e284bc8317 0x34540988bcb0c7e 0x20943c8891b0eea) (w 0x62c41c87cf00da 0x62e31e801102b6 0x1f443e7ca5305e5 0x1f44529890a8fa3)) (q (w 0x18f40c5860115e6 0x294c416463d8022 0xaac31e87911366 0x1e45e5418b8316) (w 0x1c3231ec7650e4e 0x306c1248dbd19fa 0x180465e85810ac6 0x2bcc134898110c6)))) (q (q (q (w 0xe7a2b1c0110316 0x9a44c085630312 0x8ac3de8af30316 0x15a45f5439f8316) (w 0xe7c0e382470c02 0x2d0c008818b04d2 0x62e54f8a4e8023 0x24e43ad81710e39)) (q (w 0x237c69a4171925e 0x1fd21cfc64101ba 0x18f43c043bd877a 0xafc11f82f88ac7) (w 0x6f464c463d9a1a 0x2d408487828e1b 0x1f462638b008213 0x1e0a416c4c90d55))) (q (q (w 0x3ec4ab43bf877e 0x246e0418b7c9217 0x11bc23c846700ed 0x12ec219869e925f) (w 0xa341804433897a 0x1b0453c493983fa 0x12fc1b588b707da 0x255e1c983a7160e)) (q (w 0x1d6a4d9c4c90ee5 0xefe1df817b02de 0x2716401816f0f1d 0x274e3d1816f0d7d) (w 0x2f7a482c61b1209 0x12f42e88017009a 0x22dc42888831092 0x1b1418383050c8e))))) (q (q (q (q (w 0x13cc5dc86cb0d82 0x14b24eac2dd027a 0xdac17684bf0b46 0xfac1f681eb074e) (w 0x93c11883f10492 0x1b5c363834309ee 0x1c0c345861b116e 0x1cc2e887050df6)) (q (w 0x16cc31981148a5b 0xfdc27b88610d96 0x18ac3078075006e 0xd6c34c86a30c3e) (w 0x15142a186930c9e 0x220c42480170a5a 0x130c26282dd027a 0xe9c51c403793aa))) (q (q (w 0x1b0425f845309ee 0x190441e891311be 0xda208ac8810c7e 0xfde49b885b0f9a) (w 0x3242296c50f1a39 0x212a2a1c393074e 0x107c57d406580ca 0x11e44d98b268b47)) (q (w 0x24e40fe88a08c1f 0x2ef43c7461f8bc6 0x2d0c36bc8370d47 0x162c40187f30556) (w 0x212e57980110556 0x22c1f587230ae1 0x212c391c1ff075e 0x994386484b8a1e)))) (q (q (q (w 0x1c7e23c871e8e1b 0x13841e0821d10cd 0xc2c3e848618bbe 0x1fcc450c8370b5e) (w 0x26ce155858b1006 0x1b2407e8a59125d 0x1c7c03b89b30b16 0xaac425850f10c2)) (q (w 0x172a364c01115e6 0x1a9c4288b850a4e 0x131c27986c10d8a 0x11e43f987f70b5e) (w 0x1c5c4b785a48a4f 0x13cc50a86c1027a 0x26ce1d38a368e3f 0x244c36084bf09ee))) (q (q (w 0x1cc440863f107a 0x1c7c6e4813d12ae 0x1c7e20f836b0a52 0x160c09e807312ad) (w 0x1b0427984c71b92 0x2e1435786a70c8e 0x107c29384790e3e 0x1c7e579801100ee)) (q (w 0x11e438f88a11005 0x2bcc00880770a4e 0x6f467b824a8a4f 0x267446e800f04ca) (w 0x168a38fc5df0afa 0xe9c0ce871f0982 0x177c2be83c10ada 0x1dc23c8527186a)))))) (q (q (q (q (q (w 0x1b244258af30022 0x148c17245278a1e 0x1c5c42882e58b96 0x13cc2d1c6c10d8a) (w 0x1fcc3fb84c70b5e 0x5c0268b2e9143 0x160c53589d51092 0x25bc40387b91022)) (q (w 0x114415685a30b5e 0x1b2c32380fd014a 0x21446f186c1116e 0x20da2d1c4f30d8a) (w 0x23cc2d1880307f2 0x3f445084f30d86 0xfdc4c18b8c87f3 0xdc0398759126e))) (q (q (w 0x20cc41880a50b06 0x174201bc8110f72 0xba416e83070b62 0x12fc1fb85a10eb2) (w 0x204441983a70756 0x184416d85d0814b 0xd021fbc5b30b62 0x1a641fb830704ae)) (q (w 0xfac044873907ea 0x20443dc8831014a 0x1b0427b82e507e2 0x244c37888510d06) (w 0x18fc320883d117a 0x201c6e4813d006e 0x132426284c7106e 0x4445083f90986)))) (q (q (q (w 0xe745798b4301fa 0xde29386c91096 0xdc49780c31a81 0x44293839d01fa) (w 0x91a01bc84b15e6 0x41a052c265037a 0xc0c61242e58b02 0xfde13e828905ce)) (q (w 0x13821fcc58b0555 0x184a293c3c1043a 0xa8c56f45a38616 0xf9a2d9c2910b63) (w 0x16c66e46139306 0x8fc3f58cbe8d93 0x16c1c947eb848a 0x102448d483380c6))) (q (q (w 0xdc00883be9097 0xf601e8380806f 0x206a450c0371369 0x1c8c36745438a86) (w 0x1c8e01b88a10a1e 0x1ae444180730a85 0xb822a1c13d0c32 0x285410981d708f6)) (q (w 0x2ccc14d85ef067e 0x4f40b7830b098e 0x33144f542e18f22 0x7ac3f583a707ee) (w 0x1c7c1e0856d0982 0xb8441c857d0bbe 0x1a2433d871305ca 0x107c30f87f50a86))))) (q (q (q (q (w 0x5bc41782ad1036 0x2c00888050f22 0xdc28788a10e46 0xfde005861e85c3) (w 0x150e33d89af05d1 0x1b1c25d846b09e5 0xc2c26385430d72 0x1fd409e8b431072)) (q (w 0x5bc17080fd07ee 0x1c8c00888050f22 0x2702170c0371142 0xfde5f280070852) (w 0xfb2015c0070055 0x14742cb442980be 0x6845f5471f8a36 0x118e1bc8a2508c6))) (q (q (w 0x26fa391c9590bd5 0x15fc4df47eb8756 0x124c3f588cb137a 0xf5430b4883935a) (w 0x232c1d7846287ab 0x5dc38c46178c92 0x22860ad85088e33 0x5f60b9817d0e35)) (q (w 0x1c238cc7190e75 0x26e04d80a10446 0x1c62111c3571585 0x25ec3ea417d82fa) (w 0x5ac0b0871a8e33 0x237609e84ba8e37 0x1e2248dc8490d6a 0x5e60bc874f1aca)))) (q (q (q (w 0x1d9c3a4815d0f05 0x255e0b3873a925f 0x25666b880db1081 0x26f2387c3cd0e1d) (w 0x1c3a4bdc3cd07a2 0x7a4d7c3c70916 0x255a00fc3cd07a6 0x61c28443cd82c2)) (q (w 0x5843c444138826 0xefe1df87fd0eda 0x182a4abc35d1641 0x22c436549b585ae) (w 0x27566ae82e89163 0xf3439e81730eb5 0x58440343cd925e 0x4c4647492f8eee))) (q (q (w 0x1e046bc856293af 0x14222b1c7f70eca 0x6fc15849d9892e 0xdfc0e4853e8563) (w 0x93c1818c1e86ff 0x11242ec49dd867e 0x1d6c0bb871c93c7 0x27764ee834293cf)) (q (w 0x27a6412816f0f21 0x23e42be8c5d1379 0x27c62aa859691f3 0x105c38dc71b13cd) (w 0x1baa4f3c15b0a12 0xba248fc91f130e 0xc6c3c8412b8256 0x67c013824c8637))))))) (q (q (q (q (q (q (w 0x1dfa4c3c28d0576 0x1efa1eacd6307aa 0x238422c47bf8266 0x293c14f835891c3) (w 0xa40e841918322 0x280645d8b9493eb 0x92229dc53b0bb9 0x357a503c2471b82)) (q (w 0x139a506c1531092 0x284e2748c7b0e1e 0x40c00783210e61 0x343416082bf1a52) (w 0x288e5fd8437128a 0x3732512cd8b0e59 0x9c01542f185e2 0x289e2f08c328057))) (q (q (w 0x17621bbc43f06ed 0x1b9c5f14a2b9926 0xddc23346e7825e 0x13a407d84970a0a) (w 0x28be04183ec86ef 0x109251bc18706ed 0x3fc5cc442581fa 0x324c6d04a3989da)) (q (w 0x140058102948f 0x10e405489649493 0x25962c48bc68873 0x2f62525c5b714bd) (w 0x2d644a94a5589ae 0x29662c08c6c92a7 0x54a3dac4ed0f69 0x2a606a810f0152)))) (q (q (q (w 0x10206ac00b1985 0x11142eb40418746 0xe8e2a88b2306d2 0x21ca25cc4c70971) (w 0x22c0cf4551838a 0x2e4180419f998e 0x17fc14682c1051a 0x299607f87a294c7)) (q (w 0x34d42d788e51395 0x29e62f18ba894d3 0x14fa545cd0d0601 0x15c3fe4a8f838e) (w 0x2a56470815880af 0x237c15c833908b1 0x2c945a243398cd6 0x1ad635a84be953b))) (q (q (w 0x2a7e006800919ad 0x1641144aa1991a 0x299a02cc3eb013a 0x30244c1836914fe) (w 0x5060a0874e813b 0x8a63a480e10fa9 0x295a38ccba70e31 0x107c22c44df89be)) (q (w 0x17c44d288ce94af 0x1ad444045f18a06 0x2c8c32c4aab827a 0x3c00680090b0e) (w 0x260c1d28a7f1a16 0x292c5a2851f0b72 0x1c7c321400d94be 0x2aca321c8970aaa))))) (q (q (q (q (w 0x15f42cd86430436 0x19662c587f28c87 0x2122321c6e90c85 0x292e09e89ef93de) (w 0x190a52bc8df14ad 0x32f41784643801a 0xcbc1a085e1049e 0x102420288851852)) (q (w 0x8741e042f18606 0x1b2c34582f1065f 0x102444283f109ea 0x356a178c50f080a) (w 0x101428782f1065e 0x1db2006c00d0c86 0xbc63fe87ed0df2 0x10040d885891b9d))) (q (q (w 0xbac0f583c0865f 0x342c3118309025e 0x342437688928803 0x1b2c30d84010bc2) (w 0x30a46ad816d09ea 0x22141f8832f0816 0x190c0068409080a 0x260c2db85dc801b)) (q (w 0x190c00681ad0aaa 0x147c26a400d8dd2 0x1d3c49a895882db 0x2b8a197c7fd0fb6) (w 0x190c00684c102da 0x5b62be8c5c801b 0xf044d7821d0bf5 0x59c46c44018b12)))) (q (q (q (w 0x6f454644d581b6 0x190e0fe89dc8b6f 0x7c2240c4811579 0xed41d4c3a90d42) (w 0x237425f820900a6 0x186c35c82ed05d2 0x4f42d586f70dea 0x1a860fa8baa8413)) (q (w 0x176a449c16713c9 0x17fc61644ff89fe 0x19fc31e834891b3 0x6cc1908d130bfe) (w 0x23a46cb82a88c7b 0x143c0e385310bae 0xe9c51e42a98ff6 0xaa42b785750aee))) (q (q (w 0xc0440e812909a2 0x2a7c502829f064e 0xc0c40b81df0486 0x23d4110824f03fa) (w 0x1e1a154c2e30456 0xd04341883d1796 0xaa412680731332 0x1fec12781fd0606)) (q (w 0xaa6171822b11ea 0x1daa27ec4fd15e5 0xaa60fe82f90552 0xe0c3588dab0065) (w 0x1e1c5128bca91eb 0x2b543d4495991ea 0x2bbc1238b9b0a62 0x22b4685453183fa)))))) (q (q (q (q (q (w 0x1cb40bb87fb0646 0x1f144ac815b11ea 0xe405041778a62 0x56c52948ad810a) (w 0x23d44cc87fa91eb 0x2566275801c91eb 0x1e1a47ac8f50ed5 0x23d4396876b02be)) (q (w 0x213e427815491eb 0x16724cccce310bd 0x131c4cc49af8a9a 0x9ac0194999903a) (w 0x93c12a804493bb 0xc8c12e8c1e808b 0xc8c3d44a3d83e6 0x62400e4a8d8642))) (q (q (w 0x9244fa82469567 0x104e253841293eb 0x1daa55ec211119e 0x7246634abf8632) (w 0x9f40fd82f89583 0x6dc0e48887114a 0x9346638d988393 0xc9c5028d2c9587)) (q (w 0x7f41e04acb8bc2 0x233c2a5890c95ab 0x14341ee859c95bf 0x2b8656a801a8a1b) (w 0x7f43d48a051b41 0x206c63a85e318c6 0x23a437f4ae98036 0x164460f8303151a)))) (q (q (q (w 0x15dc2e3801b0a82 0x164c1ed898e8dff 0x178c0fe856f0aea 0x2f040e48ac28b27) (w 0x1ebc47985eb0606 0x23a41a186830d0a 0x23d412782690ff6 0x15bc2bb85c70fb2)) (q (w 0x72600d85e303fa 0x2e6c37f85930b39 0x178c0fe856f0392 0x21544f941c98036) (w 0x171c47a87fb11d2 0x2ba467181c88b27 0x15d20e4cae1103a 0x9242ce85e307b6))) (q (q (w 0x7f413486ff940e 0x6a4c7c01b10ab 0x6c37fc6ff03fa 0x23cc48b88129587) (w 0x15bc34285771222 0x93c1a185e303fa 0x263c3fd88e91586 0x207400d88f50b8e)) (q (w 0x1daa48bc1c915c2 0x1774409846f1746 0x15bc50285910a76 0x2bbc12788170bc6) (w 0x1bfc40d853b83fa 0x2b8440e801b0ff6 0x6c42a89170392 0x14ec56145dd8392))))) (q (q (q (q (w 0x16bc40d898f0ff6 0x2b8440e81c90bba 0x1bbc15441c98036 0x9a43fd88e90686) (w 0x178c28588f5049e 0x25743b542a98036 0xc0c54687fb11d2 0x207467182a9183e)) (q (w 0x368440d81ab11ea 0x143c29885e3140a 0xaa600d81c903fa 0x7f4154857d1595) (w 0x6c0e4850f0a62 0x4a426784bc8393 0x9f421783010d2e 0x151c36d85a70b4a))) (q (q (w 0x20542e785cd071a 0xaa61d385e31012 0x130427a84fd1025 0x23a415485ad15c6) (w 0x1c5c42886c71036 0x1a1c3448b45116e 0xf141a08b830d06 0x93c3fd876b07e2)) (q (w 0x36fc4fb8303112e 0x1ea459d81d30a9a 0x205c47a8acb144e 0x15cc28785210a16) (w 0xaa62be801b0bc6 0x3174201827b1b85 0x93c2a08856871b 0xe34267c59b0b2e)))) (q (q (q (w 0x1ea42dc881b11d2 0x16b43fd881711ea 0x34b42f185fb0892 0x2d121c6c01b0afa) (w 0x178c2fd8d031076 0x153444b81ab0afa 0x2ec440944fd8a1e 0x1dac34486c7080a)) (q (w 0xfc427e83030682 0x205c47a854d112e 0x13f612787fb0a1e 0x6c3d483270719) (w 0xe3427e8dbe871b 0xaa40fc850f0392 0x205c4c142a98036 0x2d0c00e818e871b))) (q (q (w 0x9e41c689a5119e 0x35341a5844918d6 0x15f415483251536 0x143c0e488170036) (w 0x322c169885e8553 0x23d4409801d0e9a 0x25cc00d438d9036 0x204c263838c89fb)) (q (w 0x206c671860109fa 0x143c0e487d914fe 0x6c154881d0bc6 0x1bdc323865c89fb) (w 0x9e440d8ce30b4e 0xd246d0812904fa 0x157c17e82f9140a 0x142c0e487c511ea)))))))) (q (q (q (q (q (q (q (w 0x6c15485e30a1e 0x14ee26388128a63 0x9f417d81290cb9 0x191c38b81e90b4e) (w 0x13e436586c10e9a 0x1014409853b09ea 0x20742f188f519c6 0x2acc25744f987e2)) (q (w 0xd2c27f8b290b76 0x1524300839b0bae 0x14c427e84f91036 0x142c0e487c50fb2) (w 0x6c154850f0bc6 0x157c4fb87a889f3 0x143c27c8b3b03f2 0x5da27cc01b0bc6))) (q (q (w 0x338c2f587150c8e 0x210c3b585771036 0xc0c546832113ee 0x2074287801b09f2) (w 0x338c39141778552 0x13e640e88f5059e 0x206a199c5810665 0x10144a644fd8526)) (q (w 0xb3c67184cf12b6 0x23d4181833309fa 0xcce3fd881d0a1e 0x10144098a550ed5) (w 0x1f64167881d11ea 0xaa467181770ff6 0x133c2af8b3a89ff 0x23d41678ce309fe)))) (q (q (q (w 0x5dc19987fb0bc6 0x13f400d87d90552 0x1c1a199c50f0552 0x9ec28784fd8a92) (w 0x72419981af0356 0x25a4343453182ee 0x338c27f898b0b3a 0x9ec298881b11d2)) (q (w 0x1f143ec88f50e5a 0x5dc3fd82a90392 0x14c619981af0356 0x133c2bb8abf09f1) (w 0x206c4748ce309fe 0xaa440e87d911ea 0x1a0a27cc1770ff6 0x2afc1a044ff95a2))) (q (q (w 0x16b46d0454791ea 0x29fc2af854709fe 0x6c2f1850b0812 0x5dc3fd82a9103a) (w 0x13e42a48ccd0a62 0x13e402283330a1e 0x143c29081770ff6 0x1752022c1c90f8a)) (q (w 0x16bc40d8b1d0746 0x15dc2c785e90b5a 0x20641fd8045102e 0x20740e487c50b16) (w 0x23d427a86c311e6 0x5de202881307e2 0xaa600d83d915e5 0x27442be85f902ed))))) (q (q (q (q (w 0x6c20288130552 0x9d458e4177808a 0xaa62ce80450392 0x130423789ad0a75) (w 0x23cc42885e90b9e 0x23a41a186850d0e 0x207447a881b19c6 0xe8c52d43338ff6)) (q (w 0x225c15483330c4a 0x162c40c85e3134e 0x165c2ce8577049e 0x7243e288170036) (w 0x34b2154c177008a 0x133c2d68ce31b26 0x164c3b5433391ea 0xccc2be881d19c6))) (q (q (w 0x5dc00d87fb11d2 0x152440d854d0a82 0x2a341a443a38552 0x13e600d82a90a9a) (w 0x180227fc5bd1a99 0x204c2f184c7071a 0x15242248445135a 0x1daa1c6c4ff103a)) (q (w 0x138a298c8f51796 0x11bc3a6844f1486 0x21442e685cb05a6 0xa8421585310c82) (w 0x6c3ec82fb0516 0x36bc40942a199c6 0x214450884bd0b96 0x197431f86411226)))) (q (q (q (w 0x1e1c51282a10252 0x23d42f189d1074e 0x207454685410f8a 0x152440d8ce3071a) (w 0x153413787a909fe 0xe8c27c859104f2 0x1f640e480450552 0x164458942a18036)) (q (w 0x11440b801b09f2 0x11615082a90a96 0x1fec4748c230665 0x152440d82a1008a) (w 0xaa40bb801b0a9a 0x6e0e487c51aa6 0x196a022c6950cc5 0x3b460689790b92))) (q (q (w 0x1bcc46f86bb0cde 0x280a0bbc41f0d6e 0x1d8a0e4c6830df6 0x26fc4d642a1825e) (w 0x11ec5e484f68553 0xe3644485068667 0x4c107829d12cd 0xd0c054810f03b2)) (q (w 0x26d2054c1570226 0xd0419f825704b2 0xfb41ca8b7a83b3 0xc0c6db429d87d6) (w 0xe8e56984ba872b 0xcfa227c6b91921 0x210419f40a98152 0x93402d898689f3)))))) (q (q (q (q (q (w 0xa746d144ff8576 0x141c27584070112 0x1f9a298c4eb080e 0x300a29dc7f5059e) (w 0x368c20384eb094e 0x80c2978570894f 0x19d22a3c2710cea 0x2e042a38b130a5e)) (q (w 0x29cc20984a714ce 0x27f41e88497080e 0x20c27582111b46 0x5843ba452f8a62) (w 0x14bc1f54531900a 0x129e253840709d6 0x191205ac0b50ff9 0x35e44eb452f8692))) (q (q (w 0x152e45f899a8a8f 0x322afc8db12f1 0x15fc04e45819706 0x27ac4d98b0c813b) (w 0x7fc2ba4593827a 0xf141e545bd875e 0x12d40f288968797 0x9240ef88728b93)) (q (w 0x3dc48541df83fa 0x17562b283e88b9f 0x40a2eec83b1111 0x21ca2fcc4951b4a) (w 0x18961b08d390576 0x1e2405ac1670169 0x20da084c1090e9e 0x162c51189a70b02)))) (q (q (q (w 0x143c4a285ff01ee 0x2232ec36101fe 0x17945c88555176a 0x25142ff82870cba) (w 0x189415583610a1e 0x20745aa81528c4b 0x66232eca290f0e 0x14f2331c3411166)) (q (w 0xbc15d86250a92 0x1fea312caf306c2 0x2e0c594467596ee 0x15f42b9850f075a) (w 0x18942f082010782 0x178c60943ad928a 0x143c37681f70d2b 0xeb45c882930aaa))) (q (q (w 0x7de3128945050e 0x17621d6c60d104d 0x37243c445f98bf2 0x1b6e55988fe8c4b) (w 0x2a7a1c0c45f0701 0x22c38685fd128a 0x73a2fec28703f6 0x7dc14382c30526)) (q (w 0xa1c2fe8d47000a 0xa1c6a386ec8bfb 0x9b6136818e8ddf 0xc8c0d88b610696) (w 0xd2237dcd13003a 0x19fc00e834b04da 0xa1c1928d090dda 0x1b4549426d8df6))))) (q (q (q (q (w 0xd2452282691ab6 0x1a3a37fc6fb050e 0x20944a68935154a 0x1b43a787890e0f) (w 0x1f1600e82ab04da 0x2943ecccbd19e9 0x1bfc17787c504d2 0x1bfe0fe8d2e85df)) (q (w 0xbbc2e38bf70ddd 0xdba136c6fb04da 0x1e5a177c63d037a 0x21ec39887ad00da) (w 0x18f61368a830582 0xdbc0e184570555 0x2404177863d0642 0xbbe13682bf0bfe))) (q (q (w 0x115e2ff80b91271 0x7ec180826901a9 0xb0415f84570336 0x1b43e585ff1506) (w 0x35613682ef1042 0x309a0cdc2691979 0xa8c15f8d43047e 0x17042ff85f718ee)) (q (w 0x16da0fdc5ff0bee 0xd9c1b7426384c6 0x7ec196832b04c6 0xcac493836e83f7) (w 0x306a136c51d065a 0x3dc0c742ef84d2 0x35a41618c7704ce 0xe7404589ce865b)))) (q (q (q (w 0x63a10ac215065a 0x14b2196c39d09e2 0x8fc19681c70bfe 0x31dc1338215038a) (w 0x147433f82ef1ad2 0x16140fd80d504da 0x54c3c841fb83f6 0x87c2d08b00842b)) (q (w 0x246a11fc311098e 0x107c40d426d90fa 0x9f413685a919fa 0x20e426387910636) (w 0x22c2136c0d50fea 0xc441368c11047e 0x1fd43ba81331072 0x58c3c8423f81aa))) (q (q (w 0x8fe0fd8775047e 0x56c1a782670be5 0xdba136c2ab04cf 0x1a7a0cdc9270336) (w 0x22341c383b3085e 0x34c58689eb1236 0x10c053827d0582 0x205440487a70ed6)) (q (w 0x30746ae88a50f0e 0x2e9440e40439aba 0x13b46ae8043024e 0x7ec11f887709e2) (w 0x5fc5f887768087 0x36f4160417f8aae 0x191c42480d305df 0x1e1a18dc4f30d96))))))) (q (q (q (q (q (q (w 0x3222196c31b09da 0x10c11f832d09da 0x1b2c30d828e865b 0x1b0c47986c1116e) (w 0xcb423c831b09e6 0x9b40cd804302fe 0x35415581fb047e 0x10e15581fb129a)) (q (w 0x1d94567841f0959 0x131c27986c1116e 0x7ec13680430fee 0x10c3c080d50556) (w 0x13b41de417f81aa 0x10e06a804302fe 0x5fe12e81f50491 0x71c12283e31469))) (q (q (w 0x5fc12e8ced0bfe 0x8ac021c2ab0086 0x89c1f0859a82ff 0x66e12e8349133e) (w 0x9a42cd811919e1 0x7ee11585d90f7a 0x31dc41386610ed9 0x356c276881304d2)) (q (w 0x18fc489819b04c6 0x56c3c480d31092 0x1b8c17780d50fda 0x8fe0cd82631ab6) (w 0x131c48d417f82fe 0x163c6794245883e 0x29241b1807103f6 0x46402084af031e)))) (q (q (q (w 0x5fc66685d90aa6 0x366c17781ab0336 0x1061348349054e 0x10422e85d90085) (w 0x8ac1348349054e 0x8ac3de82ef047e 0x2fdc131836e8083 0x66c11580430b8e)) (q (w 0x25fa020c041047e 0x2fdc1b7841b01aa 0x22fc4ea40438b8e 0x204c3b6878911a6) (w 0x10a038c7ed0e9e 0x3743474043931a 0x89c08b417f9092 0x74137834f0692))) (q (q (w 0xaaa021c0430082 0x26aa08bc04100da 0x743a782ab11ae 0x37466f419b8082) (w 0x237c2768c8b1026 0x10c4d5817f0c82 0x1d3c06a87ed0556 0x1b40cd8041003a)) (q (w 0xe12021c0410556 0xaac1958b0900da 0x5fe2ff80410086 0x64455d85910691) (w 0x17fc6d085d70a1e 0x1d3a0cdc1af0356 0x66c3c4801d0e0e 0x1040218117070a))))) (q (q (q (q (w 0x20ca020c17f01aa 0xfb2021c0611256 0x282a08bc3ef078a 0xbc438417f8a96) (w 0x17642fc849f1a72 0x2ec00889451276 0x2ec49d8da11bea 0x4403682bf0586)) (q (w 0x334c6d0846c80db 0x2ee15d82890546 0x464081845f1249 0xfaa0cdc9451306) (w 0x66c005808f0ac2 0x36842dd898314fe 0xb040c5802d1652 0x251430082790176))) (q (q (w 0xa9c6d08a4e8177 0x2ee05d8349053e 0x293c0168dd31a21 0x374c0c8418b8582) (w 0x171c1a4818b0c12 0x9bc3e3418b928a 0xd3a0c5c9450316 0x62c05d834b01b2)) (q (w 0x1b6155806d0022 0x2ee0e7827314c1 0x1b406cc4370021 0x141c58788ce80db) (w 0x62e202871f150e 0x64646e85a10331 0x22f448988f305d2 0x131c440813d0c7e)))) (q (q (q (w 0x73e64b8cae8337 0x63c0fdc08907d9 0x176408c838119e2 0xa9c0e282c10aa6) (w 0x24244948dbd199a 0x441348a77069e 0x166c1ed8bf88023 0x306c10e899f044e)) (q (w 0x29dc4848cbd0022 0x2602008c0d904d2 0x32c414c40d98afa 0x166c4868cbd0afe) (w 0x73c60d82a7080a 0x10142cd822701b2 0x32f44848a770022 0x102008c06d04d2))) (q (q (w 0x2bca008c01109d6 0x444b9801101aa 0xafc0fb82c28023 0x76a036c1c10083) (w 0x28bc49240d58a3a 0x4660e080ba81b3 0x1d9c3c1815f0e51 0x3dc1fe41cf8e36)) (q (w 0x364c6800c83b7 0x2d20fbc5e3189d 0x7e434a40b58216 0x8fe2f18938844f) (w 0x2a72131c5e3186d 0x61c253426d835a 0xa3e65e85dc84e7 0x26f20c5c4eb0315)))))) (q (q (q (q (q (w 0x13b423142998e3e 0xbbe20288828577 0x195218dc35d12f5 0x13a46544195832a) (w 0xd760b086e6865b 0x160217ac2f509fd 0x16c0214367931a 0x36600280d88087)) (q (w 0x17c21c0c4e90819 0x178c32143c58a3e 0xff628b843287b7 0xda19bc3371559) (w 0x177c20040378b8e 0xc6e1b2831a8803 0x23e2021c0050085 0x177c0b643658bbe))) (q (q (w 0x954423815482db 0x264422a440d80f2 0x10ce4ca877e8837 0xa5410781d5063d) (w 0xa56099876c841f 0x1d3a18fca6d0f21 0x1fd222bc17511ae 0x17d222ec74705ba)) (q (w 0x7d44fa445f96b6 0x118e4f4880483eb 0x1f4a236c4330f21 0xfc41d2449f8a76) (w 0x12b61678b30894f 0x1fda27fc1d10495 0x145e49687650632 0x932296c1c90eb1)))) (q (q (q (w 0xc2c4e4419f833e 0x2f540ff819e8a77 0x2f6c6a181c701e6 0xeac0fb83f88a97) (w 0x15b406a85748aaf 0x160623d893c81ab 0x1a7c32780010cf1 0x12fc5bb845908fe)) (q (w 0x132c266891311be 0x212448d863f0c82 0x10140324001827a 0x12fc45d82ec80cb) (w 0x23aa22cc41f04fe 0x21dc1ce44cb84fa 0xf5c67344cd89e2 0x110c41d8a6e8b0b))) (q (q (w 0x1dc008801a8887 0x16a6132884480ef 0x182a2e0c57f13e1 0x75c2f7829b0426) (w 0x1e420ebc341067e 0x26ea109c73d05ba 0xa6e1b889830852 0x1e221b8c2650b6d)) (q (w 0x104c5bd442982ea 0x13ac6408da30422 0x162c12082aa8b6f 0x140c1e783c70e1e) (w 0x299a1e7c78f0bfe 0xf3e2ff83cf092a 0x140c59589e306d1 0x17fc3c683cf1386))))) (q (q (q (q (w 0x1d6c1e689f2879f 0x110c59445c78f06 0x31cc34245dd8a92 0x1e342ee45f18d06) (w 0x1cf416e85c68bbb 0x95445a45c78f06 0x2f6c0ad871d0556 0x1e3407d8377146e)) (q (w 0xa121bbc0110f06 0x169405881b5008a 0x107c18f8c2b0976 0xddc3c340458f22) (w 0xab429082d7008a 0x25543858717116e 0x443c183190f22 0x93c6d6871a808b))) (q (q (w 0x173419e833f0a82 0x1a2c42885c7008a 0x25bc4aa87150e22 0x1d6c00887830632) (w 0x13042ee87910f26 0x109a022c78d119e 0x10fc4e381471196 0xa1624a8a7a8163)) (q (w 0x35745ca88bb121d 0x25cc20f87810622 0xa163ad82850f0e 0x1e0219ec27f123d) (w 0xa143c8833d15e6 0x1d6c26084eb0162 0x233c3c980450efe 0xc8465040458f1a)))) (q (q (q (w 0x2c60c4834f0696 0x1dfc23682d30e7a 0x15dc4af42858f22 0xdde2ce859b0a82) (w 0xfe22eec41f0ef5 0x14041bb85f984d2 0x1143c787930982 0x1e34467896f0f22)) (q (w 0xddc2fc834e86ef 0x1cf416980450f1e 0x2f621bbc77f0f22 0xddc3ad8783079a) (w 0x1e4c260873d05a6 0x1e34467896f0f22 0x56c0f643778efe 0x1e0c30a8bd908de))) (q (q (w 0x1e041bb82850162 0x1e4c260877f067a 0x233c4b787910eb6 0x76c09140b18f1a) (w 0x24342ac81e70e1a 0x112c4f388b5049e 0x171c18d836913fa 0x1c5415584eb0d16)) (q (w 0x1e0c18c89550b16 0x13043c880b10022 0x1e343ad88cf0f26 0x15b2058c0450f1e) (w 0x51c1e883c7079e 0x114287844906d2 0x2d9a0edc78d0162 0x13ec24a883b16f6))))))))) (q (q (q (q (q (q (q (q (w 0x176405880450f1a 0x140a022c0b103b6 0x35743b240b189d6 0x2aa40a941db8262) (w 0xdde13a89ae850b 0x22f41e3ca71121d 0x2f421543cf8c7e 0x70e0e1804087a3)) (q (w 0x10ae003823d1615 0x349a27dc0ed0fc5 0x2d9422a4501812e 0x2722b6c6a70f5e) (w 0x5ec3a4409d86c6 0x721b1c73b0e9e 0x33843f345c793ea 0x223c42482b700e6))) (q (q (w 0x201a2fcc6470cde 0x17441f88609968e 0x1b2c38284f71696 0x1c6440284890bf2) (w 0x1f5406d84ef016a 0x225c40345f98e92 0x17442d786088c17 0xfc4244870512da)) (q (w 0x18561c584388c13 0x43c15b801900f6 0x19bc44781530226 0xee430486470c66) (w 0x1fe43ff84f709e6 0x13bc05a84890f42 0x8ec15b407b81b6 0x1b2c323866f111e)))) (q (q (q (w 0x36c2fc82ab00f6 0x1c643ea88050e92 0x3d407c87a280f7 0x17e653e82ea816b) (w 0x34f2304c08d0555 0x5dc46e41e783ce 0xebc370463d883e 0x193e2d7865a8c87)) (q (w 0x1b6232ac16d112d 0x13ac02b82ab038a 0xfb2330c0870022 0x1e8c33080870812) (w 0x1b6415546618022 0xdf401888030b16 0x443d180870cc2 0xafc48185b28cc3))) (q (q (w 0x4408445b38082 0x19fe09e84be8cf3 0x13ac02b468f883e 0x4f43c146958022) (w 0xaf2377c0110dcf 0xbb43a4827d01ee 0x44323861b1592 0x1aec64846fb83d6)) (q (w 0xe9c37787830df6 0x71466387e70e52 0x3392383c0110f46 0x1ff454c84c1098e) (w 0x44400807d1482 0x23412587e704ca 0x443d181c5198e 0x1e0c37d86bb0e0e))))) (q (q (q (q (w 0x71466387e70e52 0x1f9c37780110f46 0x4409f46ef8022 0x180447d83ee827f) (w 0x1a5409f81cb06fa 0x1e8c3778d390556 0x1a54579413f8022 0x1fec330813f0556)) (q (w 0x2342a846958022 0x4fc3d186950aa3 0x4fe00887fb0cc2 0x1e3c40c88930ea9) (w 0x15641d081ec8d2b 0x1bbe6cd82aa8743 0x208a37dc47908a5 0x20343d888350c1e))) (q (q (w 0x1c1e00888848c1f 0x183e2c5860f1031 0x7e4541854d1a19 0x15ca386c7c90a36) (w 0x163e2ff83d90b1e 0xbf413e81290cb9 0x9ec28882211506 0x17fc008854d0b36)) (q (w 0x1e2232ec01d1916 0x50639788130282 0x163c1f4855d0cb9 0xb0c06980270e1a) (w 0xaac3838c8b0282 0x1f242758551003a 0x142c0e5837d15e6 0x163e0e580410f2a)))) (q (q (q (w 0x10428782271a51 0x1e3a386c9450cbb 0x162c39a881911fa 0x742c7870d1916) (w 0x13ac38385510556 0x163e204855195e6 0x1c1e3ab81670f21 0x120620f848103b9)) (q (w 0x354c24086a70391 0x4fc6aa86791916 0x2a2a0e4c005000e 0x178c113856504ee) (w 0xa64012823d00b2 0x29041ba83ed0e3e 0x962a8808709d6 0x163c01281c91aad))) (q (q (w 0x183a012c50f0556 0x442c58823138a 0xf2c04d41c98556 0x10240e481871482) (w 0x9401c8087000a 0x2de46ca40258aa2 0x1f2428d858f0706 0x962a880250396)) (q (w 0x9404dc1c50cbd 0x143c11340258aa2 0x8f632e80248393 0x9411e81cb0081) (w 0x6c43ca89b0847b 0xaac11e81b30a32 0x154404d802500da 0x26a44a28008804b)))))) (q (q (q (q (q (w 0x1c2004c08d038a 0x1b64a6851713be 0x2601289270011 0x11ec1a6817f0e79) (w 0x1b4038860d081e 0x93c03b813f0a2e 0x34c00386790496 0x9415f827d0586)) (q (w 0x1b60468005038a 0xa8c03685df0b65 0x7140038009057e 0xda2004c1c51b1a) (w 0x48c1cd85d9089a 0x2ec08b8945164a 0xa4004801d01ee 0x8c01881c10396))) (q (q (w 0x15243e440299b1a 0x1c62c587f300db 0x26e2248da50319 0x369449d80f70581) (w 0xe9c52040bb800e 0x18fc48980771922 0x34c43a83f882ff 0x4f40bf869502a6)) (q (w 0x1b40028007027e 0x21d42b58a3e82ff 0x2340e28cc71222 0x1d844f241c189d6) (w 0x1e3a0e5c7590f26 0x162c05d806d02fe 0x1b432c81c10556 0x441e681c10556)))) (q (q (q (w 0x125451c40bb8176 0x5fc01280bb02ff 0x5fe03c87388177 0xb0a11ec0270c09) (w 0x24036823d0232 0x2ef463041198176 0x240c2d880711b66 0x4fc036893b0522)) (q (w 0xaac0128005000e 0x2ec01486790012 0x9de08c8a830bfe 0x1e3c20f80010ea9) (w 0x36cc2c5880d1052 0x1b449d85b300e2 0xaac0128077000e 0x2ec01486790012))) (q (q (w 0xb0c0698a830bfe 0x1b5a000c11904ee 0x21b44e041198b16 0x1c0008a3901fe) (w 0x9de4a2848e8003 0xa4600083fb1472 0x37d403b847b1aa9 0xd9c60088368737)) (q (w 0xfec038858b0e6a 0x13dc365868b0812 0x19e4653839b1bea 0x4fc01480090556) (w 0xa440128005000e 0x41f8806d0176 0x260b087708003 0x14141c080451002))))) (q (q (q (q (w 0x73c0ad84130a12 0xefc1e6849709d2 0x2004004878c8053 0xf3407d80288013) (w 0x76c553406d8022 0x1c613e828d12ee 0x2ee00888a1077d 0x1c406289470289)) (q (w 0x14c4051841f023a 0x128425483d3084e 0x23d40ad80bb13fa 0x9cc079840700da) (w 0x241df8abd125e 0x130400881cf079a 0xefc00483cd0422 0x1b32036c011039e))) (q (q (w 0x282038c66102c2 0x101c043803904e6 0x27c0378970810f 0x21c038808304e6) (w 0xefc0ad840700da 0x4400481cf079a 0x1be2758abc80db 0x145a038c1fd1581)) (q (w 0x742043c30305fa 0x27e01181e1006e 0x2cc2051c27d1a85 0x342c4d140bb9152) (w 0x45c1b4411d8f8e 0x33d208bc37916a6 0x51665e8909068a 0xa46260899d15ed)))) (q (q (q (w 0x60416e848912a5 0xd161c681ec8303 0x8446d18273051d 0x21ca0c3c4eb030e) (w 0x1b92016c02d004e 0x7c60f8857b0cae 0x82c023806b0751 0x244c0a782eb097a)) (q (w 0x2812023c637117a 0x1422035c1fd0bc6 0x5b2105c4eb053a 0x71c59e416d9b86) (w 0x7140e3803684e7 0x92c60c83ec838b 0x5b60b684b4851f 0x2972147c28f0b39))) (q (q (w 0xedc0f841e583ca 0x14ec25e820d00a6 0x7c65998683116e 0x281a14ec18912e1) (w 0xa340cf43818b22 0xe366a181fd038e 0xe340e38289193d 0x292409f439b9a86)) (q (w 0x42c0e3839b0586 0xea620f82088737 0xe6c3a488770a95 0x327a1cdc0110f82) (w 0x16442b843cb835e 0x1bb414481a700be 0x200444d837f0796 0x249c6a181c70022))))))) (q (q (q (q (q (q (w 0x31f21bfc92b071a 0x201440381570b5e 0x291c1c7872902ca 0x2f5407d80810e92) (w 0xb0c69c878301a6 0x200437682a3053e 0x446a1827d038e 0xdfc28583cb00e6)) (q (w 0xe3449381c71256 0xa2453282c28103 0x249c04081ff00fa 0xe340e380111002) (w 0x1f041cd8a771a86 0x3f43d1407d8022 0x16fa040c01101fe 0x10144d683c50892))) (q (q (w 0x232c18d82ee81fb 0x26fc24a81470756 0x12f20a3c48d0ea6 0x1344544813311aa) (w 0xcf439d42a38616 0x1d1c3ac87450eae 0xd7c14d431b9a02 0x1564127890c8537)) (q (w 0x1a2c49383410f9a 0x25542c587150556 0x1d540a381ed02b6 0x443a4830b0eae) (w 0x34043a387590636 0xc6e0a389ad0982 0x26b21bfc58b0e85 0x6321c6c14713c6)))) (q (q (q (w 0xfac04c837f04d2 0xe341b48a13149a 0xc6c0f684051656 0x51c27487530eaa) (w 0x13a420286168133 0x13740a380990637 0x51e1858ad88133 0x12c21bfc02d1765)) (q (w 0x177c2be8b0f13b6 0xe6e1358d6a871b 0xb9a1e2c33506c5 0x8b613f8be1045a) (w 0x23fa1e5c3251211 0xc941a543d389d6 0x11262c587e08827 0xd22226c3cb07f1))) (q (q (w 0x1cd21a4c32504f2 0x63a226c349089a 0xf4c209844d0122 0xf4e22482aa8123) (w 0xe3a0c7c349031d 0x2634192838d01fa 0x246048818f09d6 0x3f63a780e119bd)) (q (w 0x24619280910695 0xf2c19286db0695 0x147c03f40918122 0x63e06d809880ff) (w 0xc9627584050689 0x54a1a4c40507d5 0x113c336434b879e 0xf2e13c8032871b))))) (q (q (q (q (w 0x67a0c7c18f1aa1 0xbe45e0827d1816 0x1f8c2f18d1b1282 0xf3e320866b0022) (w 0xde436780630dc1 0xf3a209c0c109da 0x20bc1bf43cf83fa 0x140a4437f811a)) (q (w 0x12f2002c37f000e 0x7dc41c83a71a2a 0x244c287837f8782 0x1e4403981550c7e) (w 0xd04359837e889b 0x4412788050a1e 0xc0c2268a310492 0x148400385e31782))) (q (q (w 0x16dc39b437f8252 0x58c0af8757104a 0x1dd4417815b02ba 0xdfe3c8837f089b) (w 0x253c5cd83271835 0x2b3c1d3824f1072 0xc0c20f8c910682 0x201441785e31782)) (q (w 0x20f41e789130d06 0x1f8c0768a510c7e 0x20d406088eb1036 0x1e443ba844d06fe) (w 0x30609480b9017e 0x3b45288a570c81 0x11341f787e306d6 0x22c03180431036)))) (q (q (q (w 0x2b0436784130f22 0xa4441240438252 0x244c25e8aa1080a 0xfbc1f6863f074e) (w 0x1f8c4d0803114a2 0x1b3c012808d198e 0x4a441784510d92 0x18c54b437f8086)) (q (w 0x141bf881a80c7 0x18e02180630d9e 0xc0c4a083411009 0x1a0c15c827d05f2) (w 0xdfe320883d0cd6 0x1e421e7c1290429 0x29e2209c07302ae 0xf3e341883d079e))) (q (q (w 0x93c66d8341053e 0x20141818249133e 0x2ac4567429f9282 0xc042f088391a2a) (w 0x1dd40db82b904fa 0x23cc335824f048e 0x1904060889f1226 0x104c36787910c7e)) (q (w 0xa7c039808b011a 0x250440283030fc6 0x1b3c060823e853f 0xd0211fc08b011a) (w 0x267c1278d0d079e 0x201414f823f0492 0x8fe41783031282 0x20bc2f189431541)))))) (q (q (q (q (q (w 0xbda1e7c23f053f 0x23436780c1051a 0xbde11f83cf0116 0xae21e7c23f0dbd) (w 0xe9c17c827d071a 0x1f8c11f83ef0bc6 0x90c0db812905ee 0x206c01880c1156e)) (q (w 0x852002c3cf000a 0x28c2018c5ff06fe 0x90c0188043000a 0x4a417b87e3036e) (w 0xf3c0608ab7049e 0x331c471824c800b 0x161e780c1000a 0x216a018c265048d))) (q (q (w 0x206c3ab81230aae 0x2dc41780ed01b6 0x59408f87568087 0x19b430c841302b6) (w 0x2f5405b80430572 0x1cdc3c8830104fa 0x20d40f081b70112 0x1b3c06081bf0a1e)) (q (w 0x1f8c6c889a1011a 0xc62f18031037a 0x283c00280ed1035 0x8843c889f5089a) (w 0x2f540618cdb0fc6 0x2f04180884d051a 0x1c00580c10bc6 0x2340d240438062)))) (q (q (q (w 0x336c110899f0676 0x10c018884d05fa 0x349c27d881a816f 0x1403180d309da) (w 0xc44178221089a 0x206a060c043156e 0x1403180ed09da 0x1134002c0430062)) (q (w 0xc44178d0d0fc6 0x18e05b80c105f2 0x5ac002829f0fc5 0x28f412f88050e6e) (w 0xbe40cf824300c6 0x2dc55b80310182 0x162f187910086 0x260e78009030d))) (q (q (w 0xaaa018c3bf079a 0x17fc51e40438b52 0x2de044801c80c7 0x30641e868307b5) (w 0x30e09e830b05d1 0xd0208fc26119d9 0x146c29c419f840e 0x13f20d2c6ed1a16)) (q (w 0x280437541bf84d2 0x93c48286ca83c3 0x378210ac9df09e6 0x8fe26484791326) (w 0x1c92121c39f13c9 0x2443f2406f80de 0x1d8c0ae877e849b 0x1bc3ed425f8e8a))))) (q (q (q (q (w 0x1dfc3ef816302be 0x842037c76304be 0x1d143ed872509d6 0x1dfc0ae816302be) (w 0x138a0aec7630fbe 0x1c92037c15d00de 0x56c037815f1b46 0x1be001877f0ec6)) (q (w 0x5762cc85d30019 0x2212108c2710065 0x221212fc2210066 0xca468142118422) (w 0x97c4334271835e 0x248c5a185ff09d6 0x1fb212fc15b0b12 0x5ee3f3876502f6))) (q (q (w 0x56c4b188c70949 0x97c4c68210853f 0x13ac14f42118b12 0x8460d8825f0422) (w 0x97e20f8479043d 0xa7e0d8840106cd 0xaaa131c2630fe5 0x177c131858b18c6)) (q (w 0x2db400642638a1e 0x41c0aec15d0b36 0x6c42c582ab04c2 0x57441a41078b12) (w 0x1be41a082cf049e 0xc2448786730d06 0x41c49f87731006 0x4b410885890362)))) (q (q (q (w 0x255a083c2630bbe 0x374c32a85fb0822 0x16240d8854914fe 0x2b7c27a87ec82bb) (w 0x17342d685f50982 0x1a1c34488510d8e 0x1fd424f87e7067e 0xa52131c5990a82)) (q (w 0x19cc363890f09ea 0x2c4214ac6830d12 0xbc43b384f50266 0x4da14ac295067e) (w 0x186c48786e70266 0xa5432284f50d96 0x98c2608adf055a 0xc0c110896507e2))) (q (q (w 0x41c0ae827110ce 0x1624108812d0bbe 0x1c0209bc2ad0362 0x16b4325801b1aba) (w 0x98c09b8ae508be 0xc0c110896507e2 0x41c0ae886704e2 0x8442c481b1055a)) (q (w 0x1a72083c5df025a 0x2dc36c412d8b0e 0x58c36640b7803a 0x1f3c1df41378f5a) (w 0x107c551415d82b6 0x98e4e288228423 0xea14ac43d084d 0x1dea01dc5b90656)))))))) (q (q (q (q (q (q (q (w 0x3844bc42f18b5e 0x193a17bc7db0fda 0x15c03e42fd914e 0x1aac260841a8603) (w 0xbde33782f68653 0x1ab436384f301f9 0x153c5f485da8677 0x107c1b687fc86ff)) (q (w 0x107c1b6438d859a 0x11ec1c285d8873f 0x26dc403438588de 0x1c2c0a343cf8a2e) (w 0x162c37f82aa8803 0x2262208c51d0a32 0x1612209c51d0a36 0x32f441585370bc6))) (q (q (w 0x146c28c84110b2e 0x60c5d644118a3a 0xfc4127826b0e66 0x147428d8597197a) (w 0x1eec20988211852 0x1fc40d981b1035a 0x2ff465e41838822 0x146c0d881ad0b2e)) (q (w 0x3520c1c1830a3a 0x6cc5a185df07b2 0x146c2cb81ad0a32 0x21d20c1c1830a3a) (w 0x3fc1fb441181fe 0xaac58e89b081ff 0x14640d98cbd04d2 0x4428d81b1035a)))) (q (q (q (w 0x274c3d641838306 0x317a0d6c8850106 0x1e420d8c0bd19a2 0x1c7469f81811652) (w 0x1afc02f88cb07e2 0xf4422d82ab0f06 0x2f466881b1004e 0x23942e8405f8022)) (q (w 0x11463d418188aa 0x1afc0c184ed0536 0x2f41e8845b1472 0x6c421f89ac8363) (w 0x13d20d8c3d108b6 0x1d6c26481b39172 0xfbc1f683a707e2 0x1184276841900be))) (q (q (w 0x440d881090f12 0x13b421883d101f6 0x116c51c86bf08c2 0xfba02fc0bd07a2) (w 0xaec6a541b189da 0x2f40d880830e12 0x2baa041c45b1472 0x21a0d8c45b09da)) (q (w 0x227c57185170bc6 0x2b8c4a684f50ffa 0x55c41e86c10022 0x34c1f383ff07e2) (w 0x134c3b3408789da 0x21c02f429b8ffa 0x6c421f844100e6 0x13d202dc05d00b6))))) (q (q (q (q (w 0xa6c5f38255115e 0x1b041ff83e707e2 0x73c0ab805b107a 0x4406986e10556) (w 0x1cc02f808309da 0x116c51c80bd073a 0x1ad202dc4ed07de 0x1c9c3b7805d827a)) (q (w 0x17602e884880bf 0x28e41ce83af00b5 0x16e1e880bd08b6 0xf42041c05d0fd9) (w 0x20e202dc05b08c2 0x145c3f34087824e 0xe9c0d94127879e 0xbc11e83ef07e2))) (q (q (w 0x55e263802f804e 0x6c630082691969 0x6ce04181db1619 0x1cf43c082cd0ccd) (w 0x6cc3c1877f0f26 0x34c01681b1129a 0x40401381790832 0x2f464e8ae3074e)) (q (w 0x1e246e4802e805b 0x2aac0ab87f6805f 0x34c041805f00f2 0x118401383ef074e) (w 0x16c0808179005e 0x10641e884ed017a 0x2b8c01682ab15e6 0x9c32483ef07e2)))) (q (q (q (w 0x2f464e805b0202 0x116c2308aeb087e 0x2bca013c3d109da 0x76c25d402d89da) (w 0x1dbc31f8913129a 0x131c2c9402f8832 0x190c3d688c30f3e 0x13b4016802f0556)) (q (w 0x7344b78b18805b 0x1b043c7871714be 0xaac1f884f50b16 0x1afc1d7864307ce) (w 0x106401687891b92 0xbcc5718c9d09da 0x16c069802701f2 0x2bac21f80bd193a))) (q (q (w 0xf44276845b08c2 0xe9c181861c804f 0x15bc2ba82ff0aee 0x246c094879f0bc6) (w 0x2b8c46184c7050a 0x1afc0d08bd50f5a 0x106406980f91ae6 0x2bac21f80bd193a)) (q (w 0xf44276845b08c2 0xbe2048bce805b 0x16c0168101004e 0x1afa016c3d1017a) (w 0xf4401680f9026e 0xb40ba805b817a 0x17c22b878880bf 0x9c218802d00b6)))))) (q (q (q (q (q (w 0x9e1e8846109da 0x140a016c05d0fa5 0xf4422d84ed139a 0x9c20280bd004e) (w 0x16e0c18368804f 0x216a02fc183119d 0x60c36840798306 0x2f60c184e48107)) (q (w 0x270a080c183137d 0x60c4fe41378306 0x3e0c1800e82af 0x2c5a0bcc1831705) (w 0x60c41d41a18306 0x6ce0c18b248363 0x21ba0e6c1831765 0x60c466423d8306))) (q (q (w 0xa6e0c1898284ab 0x306a15dc18316f5 0x60c69442ff8306 0xf3e0c189b886d3) (w 0xb121e8c1831a89 0x60c43542c58306 0x9460c1825087ff 0xdba0cbc183032d)) (q (w 0x60c23e436f8306 0x106e0c186128827 0x1faa177c18305dd 0x60c55044278306) (w 0x10fe0c18a9e8863 0xcb2226c1831191 0x60c201432d8306 0xd9e0c183668807)))) (q (q (q (w 0x371a227c1830f8d 0x60c280445b8306 0x110e0c1844288bf 0x272230c1830b6d) (w 0x60c105409d8306 0x4760c1811c8417 0x7ba0c3c183030d 0x60c0b641ef8306)) (q (w 0xa760c1829c82db 0x44a0c1c1830551 0xaa61dc810f0c2a 0xee63c0877d1211) (w 0x232c2cd83c900f1 0x9c3da43c98c2e 0x2dfc13b802794f6 0x191c3db876888fb))) (q (q (w 0x202407684d90d5e 0x58c3b4448189da 0x33fc4b041638902 0x202a240c54d1736) (w 0xd120b1c4eb02c6 0xd5c4cb448d84d6 0x1f64674448f86aa 0xd541a9867e8943)) (q (w 0x123e24786f50d72 0x123c3f4816315e5 0x2dfc57241638f0a 0x123e013857d02f2) (w 0x12961aa83530971 0x1bea254c58b1019 0x1da2258c35506a2 0xd541a984bf0266))))) (q (q (q (q (w 0x51e4a881468267 0x1e14555816b0e55 0x11bc594880e82d7 0xd4440484530962) (w 0xc244ba445386aa 0x16bc2ec880e8973 0x2bec50b846f0b5a 0xd4c5a18811098e)) (q (w 0x1e140b7835506ae 0x1f5c40580110ff2 0x1fc16044d182c6 0x11bc4078b1f168a) (w 0x318c40488950962 0x202c26885ff09da 0x20342c587c30a1e 0x1f5a258c1630fae))) (q (q (w 0x16ac13e81630582 0xd5c25886a90de2 0x2b5440844b186aa 0x1745c584c70fd2) (w 0x34c26884ed1012 0xd442c587c30962 0x1e140b7835506a6 0x58c3eb80110ff2)) (q (w 0x12c6287880d1016 0x6c601381b11195 0x11bc57d84c90ed1 0x5bc1aa8353004e) (w 0x202c00887f90f0a 0x13460b187d70962 0x1d2c47883f11b3d 0x202c1a88b43003a)))) (q (q (q (w 0x136611584b10f0a 0x1364407823f0ed1 0x1fe43c2816f06a2 0x58c3eb880b0022) (w 0x114a11fc4d11012 0x8fc40884a5122a 0x8fe258880b09a2 0x13b432187a517b5)) (q (w 0x71c1a8cbeb06f2 0x1ab41a88452894b 0xd5c13e85ab0dea 0x1f0c0e3880b06aa) (w 0x58c3eb84b1047e 0x1f0c0b187d71a86 0x1da211fc4b1047e 0xd545a188111856))) (q (q (w 0x1fa416f880f06a3 0x114e11f84eb15e6 0x12a2213c4271195 0x8fa229c7c308a6) (w 0x13ac11f44a992e6 0x12a43f483510963 0x34c2654351901e 0x237c37982330b56)) (q (w 0x2a3c1bc81330d6e 0x58c3eb835506ae 0x32040b5423388a6 0x443fc835506a6) (w 0x114c11f81630fae 0x15a42b3892b00e6 0x114c0b187d70466 0x8fc27587e90c02))))))) (w 0x2d7 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16711606407),(1,14564114486),(2,1116995523670524024),(4,123707944280097),(6,16980582616),(7,98967590600851),(8,1581239),(13,14362787926),(14,123160269013145),(15,70428083376767420421308561),(16,14942159969718018203654),(18,117660295028871),(19,15503917271),(20,118210386116641),(21,122060220260487),(22,460568703764553252039676911638),(23,14429593735),(24,1572897),(25,15839133841),(26,106114617442449),(27,8486502173637977514081),(29,626473226929615806106961354904),(30,69521130730605173451858054),(31,792725903058739334),(32,136901748514982),(33,136903157686318),(34,123709890822174),(35,8457992603826039293959897564266513),(42,13651712129605378203703),(43,8265145753304180457519),(44,71637046103380994890514568),(45,14228750536),(46,3025599326898532638742),(47,139103322218696),(49,1004408832326492333),(50,123709957693579),(52,16616688715103144019930474951534026758),(53,134702725243055),(54,122058071875615),(55,12214255649),(56,127006143799431),(59,14362820694),(60,119311441690777),(61,74960485185570014874828831),(62,127005874454574),(63,134702188298408),(64,968374535333167168),(65,1013428127752880278),(67,9298276029016866521177),(72,139102583791803),(74,1666385744035799095),(75,100617059377302),(76,123709487775768),(77,75263934301256463947145360),(78,136904097579213),(79,8486502164842085818465),(81,127005875363891),(82,100617059385513),(83,2535548817783202240660741470543901),(84,239478555724302879372056982676053456799775627191435274),(86,1855551774074306620),(88,123709823844560),(89,118477903405421912725274630),(90,7932964726946336424000),(91,1008928923218813073),(93,13023964301730452537376),(94,8191322754810400415879),(96,10589273367651230875680),(97,11585118263981107462175),(104,3579064714899308666909),(106,1126024165214027944),(108,999913479774519435),(126,846818694612989590738297348151),(127,14429905031),(128,123709622509772),(130,117659959230615),(131,16979959863),(132,123158188458017),(136,55009888365154212403134496),(138,36888044494666713761447073433597984782),(139,69823657405504043420336230),(140,9298194876801996939296),(141,15570673809),(142,1121523312889266344),(143,11745468582),(144,7707625169459994638185018889404482),(147,138551351525437),(149,37783396389387154447810586),(150,16980222128),(153,23220215867),(154,15570837649),(155,136904298930380),(156,11806479223652350337056),(159,963870935370252352),(160,554661820739658515352163573792),(162,7121285482350973878433),(163,7708187234435536062742323737878560),(171,123709622419609),(174,1835041),(177,548919),(181,15503671363),(182,16980082864),(184,10201727009),(186,10201341985),(187,12802585370542056333343),(188,16980320460),(189,1008911882129981473),(190,83572547919905),(191,9297807599668830658575),(192,36573843362474465589395478),(193,123709823836364),(195,15100747921),(197,16980385952),(199,1013393482733314071),(200,7708172341677331189921802071990303),(201,837769589873172507),(202,30225064158939170161885194),(203,16711999641),(204,1711436585662947388),(205,37782510801555876745568270),(206,94018043199622),(207,11806208974138261200928),(208,123709823836320),(209,14905419600110310195234),(210,8523206508404574322854),(211,99515601338502),(214,8265006116424280752161),(216,127008425828554),(217,136903761952921),(218,23757373539),(221,117570471175457090184601610),(223,136904701386927),(224,123707340480647),(225,1121523313359118505),(226,8191178623677325320289),(228,15436570797),(229,86447494099212237502341152),(230,118207567478919),(231,12886081569),(232,1035927981128999046),(235,64475265903537215234865257122017591328),(236,7870367244415686452791706793541649),(237,12482502683),(238,15435423774),(239,102816082632846),(240,4612100394677042561053),(242,127006882013353),(243,128102769434758),(244,12953264273),(246,15101264032),(247,9187491980683266064544),(248,2535529001070908813700483432841242),(250,8486322025807343886504),(251,124258371461295),(253,999913479774527633),(257,837765199746654346),(258,37782510927656667318575121),(260,3615931166055465336863),(261,1013431426153185422),(263,2515266397298923009770605854867484),(264,414379550068391958),(265,1116976274834137118),(266,29079742750146929419105613692732178458),(268,11806461178467179749408),(271,3579064712150798041117),(273,3763581666092763922438),(275,15168135341),(276,7084369463005371957271),(278,777520038636113978410867761199),(279,837722860897443871),(280,3288653839),(286,127008022642830),(287,1835075),(288,71335109859450507744387247),(289,4464503896599559356441),(290,37782510923153066684571670),(294,7896075761092322623542),(296,1004405533321822376),(297,122059549434001),(298,139103321989273),(301,247603725700719154157431570448),(303,4464548962834281922589),(305,1035951072483262497),(307,106114616926241),(310,136902889250969),(312,1139547061005803693),(313,8523238035801190350995),(315,136903762043084),(322,3394570222326268510230),(327,8191291217516904702094),(328,1116992221444055133),(329,138555177099444),(330,14564376787),(332,1117022465396703432),(333,1736913),(334,8302034746649475555481),(335,139104932872365),(336,819687571398582299),(337,62868754639281254985629725),(340,209530010150096005081521412084636491548285924710367238),(341,1425454),(343,111612712337542),(344,1121523314097250473),(345,2434136767347830231678982132613144),(349,121510599155912),(354,6899906541266771706006),(367,16711999713),(368,74961887318280648151580769),(370,136354878316717),(375,136354543141079),(376,4612231001816558919705),(377,15033565217),(378,6899906540717217112215),(379,1072123780730046240630956818457),(382,37783396389401997921968183),(383,810744701695393960),(384,8523404690978776735808),(394,616568194535689516738900566168),(397,127008694272215),(398,96768768655495),(399,13651707575977971695646),(402,15100936352),(404,344407296153269752655014966084105662627862),(406,1013428127618662560),(407,554655172754491308109415579679),(409,3579060207449847046166),(411,284361177655804617240852458975203837999482091549876258),(412,1042415336882693115867868577814),(413,8701708381787306036197144228454432),(414,563016477834666013),(418,1013431975909130400),(420,123709957947534),(421,477898050077183346066248122390),(422,7896044216647773003834),(424,2031683),(428,8486340044054479618216),(429,14794739153262386675778),(430,19647221500728248306376718),(432,842273747645841542),(433,1008911879848075288),(434,1139547060603257020),(435,16980582604),(436,842273747176317063),(438,12618009843415447429145),(439,100617394946216),(440,12282355881),(442,122059280728199),(443,127007553233065),(447,136904701452454),(448,8744806156107557232810),(449,15503532177),(450,616561847638080900204046508057),(454,103371422583134777353101337),(455,16980541628),(457,8486502190684971319430),(458,57123921881760154756759566),(459,576949579732933284546512797830),(460,896308694488260742),(461,15570690193),(462,100615112966278),(463,1540284404713578521),(464,9150634525732052992160),(465,104580274723929877732098074),(466,136904701509805),(468,3615953684053602189343),(470,9298167937124090740825),(476,1008912431147597854),(478,9150593984536695742522),(479,15033958433),(480,16980394154),(481,623976789503585240891257118751),(482,1008889883777048600),(483,11585424569778664038426),(484,8523395679382549168281),(485,15839273105),(486,12886147105),(487,8191349782456284315798),(488,1040434330542112918),(489,126456052432950),(490,117659959230487),(493,11806758476516061282336),(495,896312544523829383),(507,14429634695),(508,1425511),(510,104576400349151623639154698),(511,1062972119686938792),(512,124528546871701757514752059),(513,14228791441),(517,139104932429854),(518,19647258389713345988214801),(519,963853889651286044),(520,118209782341767),(521,67404735729000126688329882),(522,1135033556780458077),(525,122060019417286),(528,67404551261560489238732973),(530,8191327264458348617875),(531,1040455223545094352),(532,123155503128606),(533,1126002723395027079),(536,98967791927438),(537,864791192133902366),(538,139104999710893),(539,16711688361),(540,16617236399593237087901235419493253126),(543,810744151738220686),(545,127558181658824),(548,126456051449903),(550,1139534415682797728),(551,98967590600871),(553,1425475),(555,123155503128607),(556,3210066767637171748890),(557,136904768585881),(558,9150422813657874776121),(559,842273747377684630),(560,1013406134164463761),(561,1117015865776078881),(565,999917324843294803),(566,1116998272918429726),(569,139103724642473),(574,16711999703),(576,127005405601961),(581,137452510912685),(582,8302034746647529128081),(583,1139548160182157527),(590,136905573982361),(591,9150449853955188408377),(592,869297544232296616),(593,10551803340134145040398),(594,127008022913199),(595,136904701222993),(597,1139535513248047272),(598,96718677800160054364004384),(600,1826883),(602,16980246704),(604,11584848044704326213661),(614,824258249356419210),(615,71334297747797115429912608),(617,436893146400661518),(618,2398324453952576544793),(622,2072801),(623,1139548161323049165),(624,1139534963022348460),(632,100617461899411),(636,19647258430245742634549270),(638,16711999664),(639,69519950035413760782483590),(646,1117015316490485927),(647,1884387),(648,139104865444013),(650,4021732510230617849890),(659,1139534963223773358),(662,8356976741354039034996821630394400),(663,74961665804228828026634297),(665,963868736749756550),(666,138553498501153),(669,37782916774043986778521632),(673,15791237168294584082458),(675,4612055343835482660889),(677,1040432130981830790),(684,1117020816129196200),(685,940940821822832013522380488736),(687,1544767111539646486),(689,76169189473080488170479648),(694,124825907809688310046449686),(704,4612122915422146338838),(705,10552672619530864033806),(710,26106183726),(714,128103306305670),(719,127558181560496),(721,309521583406471141105561198624),(728,1139548159443640499),(730,12987052816778589241376),(734,137454121509003),(736,136903157981353),(737,16912228445),(738,138554908508340),(739,569520126145240954462455267481),(740,16980246697),(743,824242854582894678),(746,1067467474185052302),(750,544999332425162777),(760,176480005349405),(761,9664471073),(764,37783211921946417352228890),(766,9298280512273448853643),(769,14351864145614343323654),(771,14499438098204019736582),(772,9597673518),(773,1044949475645161536),(774,9298122867041077305433),(776,15089887040847405711394),(780,3514655),(781,3547451),(783,6899906538516784431238),(784,127006076756137),(785,837768498281513018),(786,138553498247198),(788,96218677125262),(792,3514649),(793,3547417),(796,3514653),(797,3547421),(798,4464526444836145258527),(802,9150593972441799458873),(803,3547423),(806,16711491673),(807,13651153631024781942839),(808,26307510318),(809,1035949974448627851),(812,126456319918127),(813,1666395639640449079),(817,37783211944467164335308832),(818,1126034609567867034),(819,37781330205429911982964758),(821,3449143),(823,3547447),(824,106115422855195),(825,3383611),(826,12618536822296612962326),(830,9297595910697819308054),(832,80273610948675),(837,3547457),(838,3187043),(839,1558293304792539167),(840,3219811),(841,14647165200672710262850),(843,14942313105852063088706),(844,15052993570294320398402),(845,1544767109928837142),(847,3689727158897085054986),(848,96218878451854),(849,69517846773262505013010464),(850,3247018802578203074582),(851,3383639),(853,3579082729849721454614),(856,963869288183242838),(860,3514715),(863,80273610948638),(867,3514721),(875,76170812597398444479733792),(876,96218408689806),(878,1288131750157082638),(881,12953444512),(884,139104932790453),(887,100617126207534),(888,3416435),(889,3449203),(892,11806208973589243494429),(896,4280036471257505914906),(899,1116976278525190177),(907,3383667),(908,1116998272919207993),(912,2454431560583041301546289728946210),(913,37783211994006760236449824),(928,810742502202212376),(942,124807053500585),(943,3394570222326268510222),(944,1135009369000501275),(951,86445058939785592957034518),(973,819754099772031030),(975,837749804301860922),(977,864771402066083904),(980,963869287847886934),(982,1008886590141939808),(983,3383607),(985,1950089428668399638),(989,1135006073687965820),(991,3394534208924291514397),(1000,4612208489316382900256),(1046,3579064714897765146646),(1054,3383583),(1055,2629919),(1057,138555177099433),(1060,1288061931168718870),(1061,14899355787),(1062,1126002723327918234),(1063,19647110820264355939172366),(1064,3449209),(1065,3088705),(1068,1008908577555079195),(1070,114362766901263),(1071,36574286124867380446691360),(1072,1139547060334706862),(1073,1117022465396441256),(1074,1035930175721955355),(1076,837770148085883049),(1081,102816082608270),(1083,100617059246215),(1084,10551929455768729026591),(1087,4021768552223655608364),(1088,1288061931168718862),(1090,123158188392481),(1091,11437526296992653131814),(1093,11806479192865622130736),(1094,436897544447172630),(1095,10551974489564368805902),(1096,2629947),(1099,16980443344),(1102,139104999981258),(1103,19647258394216945615552526),(1105,1013431976714698841),(1106,963850593868234838),(1109,1445708812874547232),(1110,62870636662092568835793031),(1115,3383643),(1117,2842939),(1118,3416379),(1119,2580767),(1120,4612208481068501950493),(1121,1134987379708313724),(1122,11585046203638290464813),(1125,127008023118026),(1128,139103187722413),(1132,1004405533187612826),(1134,1558296054108479519),(1135,3449175),(1136,1292580927314640918),(1139,26296202859679909463449626),(1142,1396148323769171990),(1143,9150593984536427307062),(1145,3416445),(1146,14362001441),(1147,14315123807345938333762),(1153,9187577550176570228888),(1155,941363385345630350),(1156,12953551023),(1158,15571099824),(1159,1414163272303042586),(1160,2048225),(1161,3416411),(1164,1135044010932404326),(1165,3394570237169742635030),(1166,190221686333466),(1168,1121524414682021974),(1171,102266863739049),(1176,16926990841650492131713038),(1177,106115489980589),(1179,999917329071677587),(1182,4612122915975593197590),(1188,14564270256),(1189,1040450825363832978),(1190,16913268829),(1194,1711436585998450748),(1195,15034196169),(1196,14966702233),(1197,37783211921949166198521888),(1205,1693419986251063352),(1206,13872496542762679066649),(1207,138555109056542),(1209,1843387),(1211,1666400589724663858),(1212,1396148323836420118),(1214,19647258443765338347929626),(1216,138551418634409),(1218,1414162722278686746),(1220,14020088509751603503133),(1222,16980582593),(1228,623986461795730004595855261728),(1229,11585118260681968443421),(1230,16980345013),(1231,103915594293390),(1232,96218677321870),(1234,129757875929289),(1235,16779067597),(1238,15101296856),(1253,13872496542762007986201),(1260,8302034750498034417817),(1262,15839125649),(1264,1292586425544015904),(1265,136904030486741),(1266,10551929440923711389721),(1269,3394534208372723671062),(1270,8302034753246612430993),(1271,18136064199188913963876374),(1274,8486322025807343861928),(1276,136904701509808),(1277,122059750768811),(1279,13959503921),(1283,8597218666330316988586),(1284,29319698112917294823981070),(1285,10551803340134145040406),(1286,1288131750157082646),(1287,127008023134358),(1288,1558314197057093658),(1290,3579082729849385910298),(1292,2804242887868810346502),(1293,139104999981261),(1294,1126002722589589565),(1295,16926990841650492131721238),(1296,26599578134303431016497166),(1300,441401147832811542),(1301,1121515066753458342),(1302,309517654397557380915957006361),(1304,8486322025257252274310),(1305,1589839395724034140),(1306,137454390165674),(1309,8486502190685374464200),(1315,1121523313090666662),(1316,117657945956491),(1317,2213875024315052974102),(1320,10551929453568162258970),(1321,12953321617),(1324,136904701247661),(1325,136904701575337),(1327,136905574113496),(1329,1004405533523132563),(1332,4612231001814813843478),(1333,1558296053571608607),(1338,15839133801),(1343,136905037242576),(1344,1126002723126591515),(1346,37783396371375504717447200),(1352,71334297747781722267123744),(1354,26297162157915291007500302),(1362,4464526444834265972761),(1365,3025599326898532638734),(1367,14021083914122044071965),(1370,4612230989719649099793),(1372,12281339927),(1378,111838256409773803523727442),(1379,931024605758134528723592339478),(1382,4021727996733640753158),(1386,139103389049007),(1387,16711876725),(1389,1040449725516931219),(1390,3039579),(1395,11806353092076122865689),(1401,1818811),(1403,1135043453593067613),(1405,3579082729849386254368),(1407,1139548161323008212),(1415,16980320457),(1418,16711491729),(1421,100067437764751),(1422,8560329705972183711912),(1425,136904701657289),(1427,252569087859940504999859339296),(1428,16711999704),(1429,16711876809),(1432,11806479192865622130720),(1433,11806479192865622065184),(1437,9224218816401273946282),(1439,136903694917813),(1440,138554908508349),(1441,2072798),(1442,16711876777),(1444,7084346957107501006992),(1445,1585335794821431328),(1446,37782510927659966658904096),(1451,616563959642325039907743424544),(1454,10551803352778595885081),(1460,10551929453568162258958),(1464,15238010518356749910103),(1465,1049465169229701254),(1466,122055320805451),(1467,188022394642454),(1472,122059751006406),(1475,3247018787734728941582),(1480,138555177107636),(1483,9224214310052397531275),(1488,1013428126947156118),(1491,1116992773347090489),(1494,37782510891631169639940128),(1499,1116992771535577142),(1500,4464548965583463874585),(1501,117269494144196338226946082),(1502,4611978784841914384415),(1505,3579064702804949336093),(1506,11806208973589042167833),(1512,8597155608787164512404),(1517,127005875363990),(1518,788210208669253766),(1520,1396148323836420134),(1521,11806208973588706598929),(1526,8523413693779313803398),(1532,129757808771242),(1540,16712040649),(1552,98967590600734),(1557,563016479378202653),(1564,139103388950701),(1565,9224214306203972616334),(1568,123157785321530),(1569,16980443312),(1570,1135007168165814326),(1571,4612122915975257653274),(1576,16913244361),(1581,98967926202398),(1585,137454121509037),(1590,136905037242544),(1591,86444690144583328991543327),(1596,3039519),(1603,1130522268155568263),(1605,1117015867252736089),(1608,190221350682650),(1613,7121253957703338098718),(1615,102266863780006),(1617,128104850071694),(1621,1008925627905581208),(1632,549708248927772503640134795290),(1639,6863013053118949802130),(1640,96217066496030),(1641,1121523862846480534),(1647,12618581870388051640342),(1653,10403111050),(1659,1126029664382746767),(1669,124806650757288),(1680,1022417732472488078),(1685,124806852108455),(1689,12953550894),(1693,9224214307853374431371),(1696,118209782366355),(1697,127005875388591),(1703,96768767647783),(1709,1008905284121591904),(1710,483355),(1712,963872585039691799),(1713,963870386016215063),(1717,15570698385),(1723,1103504516803125429),(1741,100617126535303),(1744,16712106215),(1746,136905574064281),(1753,138553901154351),(1754,1418650926796947470),(1757,37782510891627869292978198),(1759,139103724503209),(1762,1558298802887548957),(1764,138544975421470),(1769,136904701354157),(1775,37782510923153068228083743),(1788,6510321694)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404215 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2243c2817d1555 0x1fe41aa835300e6 0x114c0b187d70022 0x165c6a083968467) (w 0xebc2b0856b0d02 0x3694202823307d6 0x16942d585ad04fa 0x409986b70de6)) (q (w 0xd541ab84b11222 0x1f5c1a88453047e 0x25cc0b587e902c6 0x6141a74133847e) (w 0x209c04887fc82c7 0x131c1f8860a82d7 0x11ec2a486ab0666 0x1fec2c5880300f6))) (q (q (w 0x36c08487fd09da 0x1d2415580570faa 0x1fec23d867480f7 0x212432084ed11be) (w 0xd0417a8a1c830b 0x20f434182bf0586 0x91c039824f02aa 0x8ac03e81fd10e6)) (q (w 0xc9c1ff4233838e 0x36fc0b68c6d04e2 0x16ec02d423f8afa 0x7e41b4819c848f) (w 0x328c43142018402 0x77c0e842719886 0x213421f41d190e6 0xafe0fe81df1876)))) (q (q (q (w 0x1e0a0fac1a903e9 0x5f43a4872902ca 0x34c16183d482cb 0x131c5198b4a82fb) (w 0x4064f681008587 0x1ff20b9c1730df1 0x34ac08f42f5988e 0x1dca08fc5ff18c6)) (q (w 0x20a43d8878f014e 0x29e0998823106e 0x78e2ed81e30081 0x29440398129057d) (w 0x59c33342bf96d2 0x782193c2cd01b6 0x22ac5984351883e 0x178c15f4353898e))) (q (q (w 0x24e049814e857f 0xd6a1aac1330d25 0x4cc34b43578266 0xda609988f686b7) (w 0x180a229c1330d31 0x4cc30344a98266 0x132e0998b268963 0x1c82034c13300d1)) (q (w 0x4cc43f44d18266 0x6ee09981ba89b3 0x48219bc133066d 0x4cc01041218266) (w 0x10e609984388043 0xaca054c1330151 0x4cc15442b38266 0xaa617180768267))))) (q (q (q (q (w 0x19202bc01100ad 0x44180406589d6 0x10a622b84288603 0x692226c4eb0899) (w 0x177c44e41a5889e 0xe8e2ff83a2889f 0x204a197c457065d 0x114419d40fd81fa)) (q (w 0x115e4a580268677 0x201c39c840d0f25 0x73c23083cc89c7 0x2942230c15b077e) (w 0xda2272c0ed11c2 0xad44b582810952 0x23604681cc8503 0x237c27583ad16ed))) (q (q (w 0x59c30f81cb0c82 0x1d643c980d30172 0x2c14484f10582 0xdbc0088807000e) (w 0x22c69041cd903a 0x291a144c1ff0b7a 0x17fc1444369838e 0xeb4000839c875b)) (q (w 0x13b41b8811f039a 0x7361678ac6823f 0xdcc02d84451b41 0x2d142dd87ba86e3) (w 0xdcc02d837114be 0x34c5104371874a 0x334c3c985350c1a 0xfa422d80731636)))) (q (q (q (w 0x794685855d083e 0x209c1b885370a7a 0xb7c53f83a513f2 0xdc629084511232) (w 0x13ac202820b0a0d 0xeb606187588417 0xba2042c0850db1 0x1da027c2e7009e)) (q (w 0x652174c0d3047a 0x131421c43e98096 0x13cc27b838b0026 0x18c43638113021e) (w 0xad450f80490cda 0x12606d81691262 0x13dc009813b0265 0x44c0a9888f09e6))) (q (q (w 0x5a431886190d8e 0x168450a401381b6 0x12a41ab813b098a 0x10ec06586270c56) (w 0x43c1c880150156 0x5614b81690226 0x6426283890501 0x223c27984f70276)) (q (w 0x18cc41e86cb02a6 0x174415b80150c5e 0x4c381866d12da 0x12240b480db0092) (w 0x13bc08584288027 0x1e4c0b78806802b 0x1266da82ec8033 0x2ae17588bb1239)))))) (q (q (q (q (q (w 0x32e26085fb0c49 0x32a087cbdb0555 0x169a065c221044a 0x36c50f41138a4a) (w 0x5a613f82d30267 0x86648788910431 0x19ec4438d4f05d9 0x19ec1e342218cda)) (q (w 0x70e0e18620844b 0x2ca140c13d0fcd 0x8bc3c040b38962 0xa5e133801c845f) (w 0xaa04cc0990e9d 0x232c1d0402b89da 0x125422182bb04ea 0x7b40d083450926))) (q (q (w 0x14120d0c4ed080a 0x167a080c4ed0202 0x9e420b832d003e 0x5c40ad84290202) (w 0x4060ad81a0803f 0x40417981e9003d 0x12ec56e8976803f 0x5c600f81ce8203)) (q (w 0x7c0b880390799 0x5c600f83cc8073 0x5c407c84970249 0x7c1df803902b6) (w 0x6600c88268073 0x3e60ad84ed0a11 0x49600f84091109 0x7c0928407039d)))) (q (q (q (w 0x5944ec8884824b 0x5c600f815b09da 0xaaa07cc12501f1 0x3e41df41a18112) (w 0xfe413140f9803e 0x94c07c8497003e 0x126c248805b09da 0xf3407c812502e2)) (q (w 0x1c1c4024125803e 0x7c07a802882e3 0x3d613582aa8053 0x125c01c80290359) (w 0x126c08b801f01f2 0x148427680f90922 0x7e00f83cd024a 0x446438b730bb5))) (q (q (w 0x1ac423d87408053 0x322c58a811b1ad6 0x176201cc4ed09d6 0x13b400d80771aee) (w 0x45e264873a81f3 0x11bc276800d1915 0x1d3c276860d0237 0x1ae40698542824b)) (q (w 0x4f446e830b1236 0x94e2fe8360835b 0x17642d688c10e75 0x322c23780110e92) (w 0x1cf43a6841f024a 0x4c439d427589da 0x4943a784c7050a 0xf5439e874d083e))))) (q (q (q (q (w 0x1d3c0ba84ed04ea 0x4c613082aa824b 0x98627688d100ed 0x9cc1f1850f01a9) (w 0xbe40a18ceb133e 0x6c2ff81f31a76 0x13b403b87a911b2 0x248401c872c81ab)) (q (w 0x354155858b081a 0x2364094840f0632 0x1e1c130860d04a6 0x78c3d487fb0002) (w 0x6c03b80f90022 0x322c237847b002a 0x16a01cc12509da 0x71c2878b2b134e))) (q (q (w 0x17fc59f8a2b070a 0x204c0928c8b08de 0x5cc26d40d589da 0x184435e82d91662) (w 0x1a0c2298355178a 0x212448d883d076a 0x292a02ec0dd00ba 0x20f41838683033e)) (q (w 0x1ff4084884900ba 0x1e2406e881f0f56 0x18fc378805480bb 0x1e2427688131092) (w 0x17400884290fb6 0x11d423f8c8b08de 0x4943c480dd083e 0x15627680391026)))) (q (q (q (w 0x2364094894d0509 0x4246ad811b04a6 0x440f180d50002 0x37420f8c8b08de) (w 0x13b440981250f12 0x35601c80550fda 0x1ba441385470ed9 0x1e2420f8c8b08de)) (q (w 0x1f6c2768813024a 0xcba07cc03901aa 0x7e459d83030646 0xafa08dc7890bfe) (w 0x193464540c18182 0x35408d8d5b09da 0x3e401c80550fda 0x21e463c864e8073))) (q (q (w 0x17fc33285d880ab 0x1394294820881ab 0x1ae03585d881f3 0xe3a01cc4eb0071) (w 0x2ee442f83030b5a 0xb744cc876b0992 0x13b440980110ff6 0x1dd208dc4ed1036)) (q (w 0x20943c880dd105a 0xca2092c0390236 0x2a20a1c5ff083e 0x5ce34586470c66) (w 0x1f9a0cfc2dd0285 0x67c0c2c783030a 0xfc429641e38022 0x2ddc1998a690d4e))))))) (q (q (q (q (q (q (w 0x6140fcc2dd0072 0x78e008803903c6 0x94e20f821f0eb5 0x4940f180dd1ac2) (w 0x78e01c811b09da 0x7944838b490ae5 0xf741f083d90812 0x17fc11f857d1522)) (q (w 0x67e01c819e83cb 0xc04155850f15a9 0xe408d819f00ae 0x201a02bc1e3024a) (w 0x4402b81f9127a 0x15e09280390236 0x2a4428783d9089d 0x217a0cfc57d03ca))) (q (q (w 0xb740cf896f0c4a 0x4402b80dd0f06 0x78c09280390236 0x4ec0b986ae80af) (w 0x37412182dd08aa 0x207c3c487fd083e 0x4409280570f56 0x1dd202bc0390236)) (q (w 0xe43f1879101a2 0x46e27680570036 0x7e427681430035 0xf5400d8039174e) (w 0x9343e9412589da 0x90c355813d098e 0x6c16987190efe 0xa04121417387aa)))) (q (q (q (w 0xb43ce8012833f 0x60425b813d0a26 0x107c355882d0486 0x1e042af8b76805b) (w 0x4a016c02d0efe 0x1e843ea87ff105a 0x20c400941818f06 0x20b453487e50f72)) (q (w 0x1dfc4b785dc8027 0xb40c080910026 0xe41ea812502e6 0x46c27680570036) (w 0x191c054816a8027 0x1abc3f686830c5e 0xbc409e813b0ada 0x17741ea82d301fa))) (q (q (w 0x20943ed841f0486 0x4c3d5881f0f12 0x13b402b801b0072 0x5b4195879a8027) (w 0x5ac17b402d886a 0xb4c66f8a690d5e 0x59c06e801100de 0x543c488250212)) (q (w 0xe4276801311ea 0x5605d8b4a8027 0x443c180dd0309 0x328a02bc4ed00ee) (w 0x12d4621886307c2 0x67c3c140bb8afa 0x1f4c6ae824281fb 0x3f607e80110efe))))) (q (q (q (q (w 0x72a009c4eb0025 0x223439d411b94d2 0x1cea092c0130072 0x107c01c8747043e) (w 0x5ae27680130e9a 0xf4415782011469 0x5ac2888025051a 0x34c2ff817d0582)) (q (w 0x132a012c4ed07aa 0x131c20f85af158a 0x2d2c36087170d4e 0x494012875902d7) (w 0x1cfc01c874f078a 0x1d243ab84ed0e9a 0x9627580130e7a 0x19ac46f81cd08a9))) (q (q (w 0x1cea092c64110a2 0xe4275874f01a2 0x1d14276874d0e7a 0x4e00980250022) (w 0xdbc2dc89031339 0x1fda012c01309da 0x14cc6a140d1927a 0x217444f417397b6)) (q (w 0x2c8c1b9830b0aba 0x100c25783710b2e 0x93c13d84451956 0x152427e8da11652) (w 0x13b40b9801309da 0x47a0b9c0130002 0x3740688013048a 0x94276803900ee)))) (q (q (q (w 0x47c08c82aa823f 0xe401280d102e6 0x13b402b807701ba 0x15542708b90804b) (w 0x15e0d5875d124e 0x9466f869b0fd9 0x13b403b80dd0072 0x96275801300ae)) (q (w 0x1a943f684a70665 0x1dc06e80130072 0x30e41ac405789da 0x6a40d780570a1e) (w 0x4c01281af0526 0x143c631835880af 0x6a40d785ff00ae 0xa7c0684025804a))) (q (q (w 0x9202bc7ed0a1e 0x4ec054402589d6 0x191c31982cd13ca 0x1f9c3ce87ef0d16) (w 0x2ddc35286af0fa6 0x13b403b802501ba 0x35dc6d040258072 0x40c16240a98026)) (q (w 0x13b405481c3001e 0x2962007c0130002 0x3c1d283d90916 0x2292007c0130bfe) (w 0xaac0fe85bd14c6 0x13b42ff88190b16 0x2e430f40a98002 0xa1c1608a490206)))))) (q (q (q (q (q (w 0x2e600984ed0002 0x2e402081bd06dd 0x105435540418026 0x162c4d3882306ce) (w 0x37402080b98556 0x4c01c85ff0152 0x143c113800f0a1e 0x3e2758025001e)) (q (w 0x1a0c33a838d07b5 0xafc320883d11be 0x4c01c806b0006 0x3c6b1801b004a) (w 0xc54594404189da 0xa2c062406b9b42 0x67414a84af088e 0x17fc42680d5172e))) (q (q (w 0x2682054c01309da 0x7f412882b107ca 0x31601280130082 0x4c276837f00d5) (w 0x135411a8b8680d7 0xc03581b700f6 0x4c01c85490bb6 0xaac276800f0036)) (q (w 0x225c2e0837080d7 0xccc35583f1098e 0x1ac08e83830282 0xe406282ab0a92) (w 0x3c6b1801b0026 0x77c21f406b89da 0x10403dc1f707c6 0x2e4035850f004a)))) (q (q (q (w 0xe42ff806b0a1e 0x3c6b1801b0026 0x108452c404189da 0x7240d780131ba6) (w 0x13ac00780250082 0x132c2058624801f 0x14840d787890ef2 0x4b41b340258f0e)) (q (w 0x17fc26586250196 0x13ac3c487790026 0x308401c84ed0f0e 0x10629080130386) (w 0x25e415a820f056d 0x1a2c337833f0686 0x1aac41686af098e 0x1dfc1ea82cd06da))) (q (q (w 0x1e2420f80250082 0x1e2c3bc878309d6 0x4c01c84ed0f0e 0xc2c0eb4025801e) (w 0x23cc0fb84a90f02 0x37c1d380510d16 0x285436586c301ae 0x18945a586ab15f6)) (q (w 0xaac631840b0f26 0x1e0c3c7841f0b16 0x1e243c3878b0ef2 0x17fc012850f09d6) (w 0x3c009803909da 0x4a007c4eb0212 0x17fc01d4025931a 0x1f4a01dc01309da))))) (q (q (q (q (w 0x1fb2020c00301aa 0xdf4054405181a2 0x8ec2a7853f0556 0xae42eb850b036e) (w 0xbec13e807f1452 0x4c2ff80410642 0x2ddc357866f020a 0x4400d83d50072)) (q (w 0x694209404189da 0x279409480510082 0x944218b870d4a 0x2ddc35786470026) (w 0x4400d83d50072 0x1aaa020c4ed001e 0x142035c7891b92 0x1a944f280410ce2))) (q (q (w 0x2ddc357864700d6 0x13b41ea801b0072 0x9600780250022 0x892020c67d1045) (w 0x17646ae80030676 0xc84153894d00a2 0x6c01c890904d2 0x13b41ea803b0026)) (q (w 0x1042c582ab0022 0x4400d803907aa 0x94007803b09da 0x15c352806a8077) (w 0x9a44fa82ff03e6 0x10dc020858b0556 0x6c0098039131a 0x10600884ed07aa)))) (q (q (q (w 0x10202bc25d03e9 0x13ac012800f0076 0x15a007c4eb0852 0x45c26540258022) (w 0xd8c3a7873f0072 0x148400784ed0e9a 0x4f40fb87468077 0x10657d8a15074e)) (q (w 0x269c26383670eb1 0x17fc2c582ab0082 0x107c39e874f0026 0x143c01c84ed0e9a) (w 0x3c1b1803b0eaa 0x1d1c04887588027 0x1d3435586a5098e 0x13b439e817507aa))) (q (q (w 0x44007874f0072 0xafa007c4eb0026 0x173c22f4013824a 0xe600784ed00ee) (w 0x7f411983611501 0xa242668c9f00e2 0x3c00e81c70bfe 0x3b40a187f68077)) (q (w 0x1e7424f87d302d6 0x6c1de87f50fce 0x3b4009404189da 0x190446f86748027) (w 0x44407682bf0026 0x1040fe800508f2 0x6c290800f003a 0x3a002c4ed0076)))))))) (q (q (q (q (q (q (q (w 0x3c00e88770a96 0xee07686a48027 0x99424040578552 0x107c10f876280d7) (w 0x21e419c864080e3 0x23bc076827f083e 0x82203fc4ed0552 0x1fc13f841f0a16)) (q (w 0x3c00e822b11de 0xaa203fc4ed0552 0x1fc01d84ed00e2 0x1400984ed0552) (w 0x1fb403f86a4800b 0x3b4007801d0182 0x191427688130fb6 0x1600287fd0026))) (q (q (w 0x14009c197001d 0x14846fc84ca800b 0x13b43c384790ef2 0x143c880050f12) (w 0xe6a002c3bf0026 0x14342ea40138a92 0x102405b80330c52 0x3c00e808904d6)) (q (w 0x13b401c801a8067 0x1fe43486228073 0x2f7421880f3012d 0x23b2048c00f099a) (w 0x154c123409781da 0x188c054c45b0bb2 0x2de007826d0366 0x9b40d980a905fd)))) (q (q (q (w 0xffa054c00f003a 0x24205cc57d133a 0x17fc2de844f07c6 0x3c266807e8123) (w 0x230c27887ba80ff 0xc2c3d040c1801e 0x11e42d7816b0fa2 0x21dc49380c0818b)) (q (w 0x6b409f40c1801e 0x249c1b784f10d7e 0x3c43b84ed098e 0x1fe01c841f00fe) (w 0x1fc26689271ab5 0x16f443b80910182 0x74002850f18c6 0x2e203fc5ff001e))) (q (q (w 0xd9c2e4829912ae 0x269c2be844f07b2 0x17fc002850f18c6 0x1e02048c00f003a) (w 0x377c3c840418082 0x2e64778479010e 0x4f402b8c451429 0x3060b5879280af)) (q (w 0x2e402b87790f22 0xe42768041083e 0x1428785bd18c6 0x1fc007801d0bfe) (w 0x9fc07c40418122 0x107c41b87e500af 0x10043ea40cb827a 0x91446e80ed116e))))) (q (q (q (q (w 0x7411580cb098e 0x32e20f8005001e 0x308406acb3f00b5 0x269c5a28b2b0196) (w 0x143c2de8c630072 0x3c00e85ff000a 0x1fc266807a8197 0x142878c630b7a)) (q (w 0x1fe2ff800f003a 0x10405b81b30195 0x143c63189a70122 0x17fc007801d000a) (w 0x107c02b404180fe 0x216441187ed0fb6 0xe411580410f12 0x1428785bd18c6))) (q (q (w 0x1fc007801d0bfe 0xf8c21581d08073 0x1fc01c81fd03ee 0x143c2ff800f003a) (w 0x2a40194039800a 0x1a842ff89a704d6 0x2214007801d0112 0x16002850f0072)) (q (w 0xc2c61582190ec5 0xe62d787008067 0x2852002c4eb0009 0x1f6c477802d0b86) (w 0x4400d841f0bfe 0xa12020c4ed000a 0x3b41a580579882 0x4400d841f0082)))) (q (q (q (w 0x1060ed84ed000a 0x6fc134806b0942 0x76c02b406b800a 0x56c01a82f280af) (w 0x13ac002806b006b 0x18e031800480d7 0x1ae007806b12b1 0x269c05481ab0081)) (q (w 0x1413480250bfe 0x3c00e806b0a1e 0x10419889088083 0x944d380a90176) (w 0x9a4035850f0bfe 0x106007801d000a 0x171c17f821d1265 0x3c00e82690022))) (q (q (w 0x74134816280ff 0xbcc0204091801e 0x1ea020c0050122 0x9a41a781450356) (w 0x7403180050a1e 0x13ac0358041001e 0x11e437487908083 0x78410f879308de)) (q (w 0x1d6c20f827f0992 0x6c3c4877f0f02 0x1402084ed0022 0x89452d8c9a80c7) (w 0x11bc23c86b90f22 0x107c6ae821f1b8a 0x1e243bf87810eb6 0x13b400280110036)))))) (q (q (q (q (q (w 0x18c007801d0082 0x1d6c12f879080d7 0x1fc21b87890f02 0x13b400280110036) (w 0x18e03580630082 0x10400282970f11 0xee2031c063001e 0xb8c007801d0082)) (q (w 0x16275800500c6 0x243a007c3090431 0x20143f188390616 0x1060698bda803b) (w 0x28c0614063941a 0x1ae424863f117a 0x1aa03dc30b0431 0x145a140418082))) (q (q (w 0x2c3c15d81b080d7 0x1fe2ef8027091e 0x24620284270635 0x1420f813d0229) (w 0x1466083ec8147 0x1e41d885148153 0x217c189845d05b6 0xb0c26387d1042e)) (q (w 0x9c048846f0fda 0x1d9205bc7f50f3a 0x2dc03b841f1182 0x1f9c3fb87f50b5e) (w 0x10415540b780d6 0x201441c8041977a 0x10240bf8a088177 0x106456d40cb87e2)))) (q (q (q (w 0x1cc0158aab1186 0x232c1f680d9074e 0x12941558bbd0196 0x9c2378379027a) (w 0x104413402b800a 0x204507402b8056 0xbd439484191096 0x1f43fe8807040a)) (q (w 0x9c237813d0056 0xaaa015c091000a 0x34c0548bdb0196 0x28c06286a500e6) (w 0x20620f813d08f2 0x1634031883f03b1 0x1ce409384e30556 0x1ee44188759030e))) (q (q (w 0x4f42908041104e 0x2a6615876680c7 0x90c0408063100e 0x4f40158077083e) (w 0xae03580b70176 0x212443c807305d1 0x7433d86191102 0x2e02031c13d0fc6)) (q (w 0x1e624880790536 0x1d22040c0050eb2 0x5a4040807b00f2 0x1401383790006) (w 0x9fc16788e680f3 0x107c09e80330fca 0x1f5402a88068067 0x1e4019c0770066))))) (q (q (q (q (w 0xac05b813d00c6 0x3743a4402b80d6 0x76c09384f880ab 0x2ccc42985ca80c7) (w 0x166c2cb824f0a82 0x27fc2e540798b5e 0x1c4434588511666 0x1e42bb85eb0e2a)) (q (w 0xaa03cc5af0616 0x572036c00500da 0x206015815b0316 0x6442c830b0071) (w 0x7c47a817b08c6 0x130431e401982de 0x61c28381710e8e 0x56c0b380810032))) (q (q (w 0x73c204801f11ea 0x14015806d00de 0x1cc1b58a948033 0x32441d383eb07ce) (w 0xa043f3880502ee 0x73c204841f0032 0x23d4036806f01da 0x66002802b003e)) (q (w 0xae23780270779 0x11bc23c802700ed 0x1b647780708073 0x12f2038c54b0555) (w 0x1efa040c1db1882 0xa6205bc4c90612 0x2bfc234835f07ae 0x12fc06984c10832)))) (q (q (q (w 0x186435c815314d6 0x116417680770cf6 0xe9c1e081eb027a 0x177c4d3857d02f2) (w 0x2ee13f850f089e 0x213c30c824f0441 0x6e41f440d79102 0x1ebc339888705da)) (q (w 0x14208803681b3 0x333c2d882bc81bb 0x1a9450a80d30982 0x1c03b8479083e) (w 0x4f401b81c501ba 0xb3c06b4007800a 0x177c50d40d7827a 0x41600281fa8207))) (q (q (w 0x2fc0558d4100ed 0xb840f580610292 0x2ccc1278d9b0492 0x30a030c0050616) (w 0x19cc45b88f30322 0x2ae18586830d0a 0x1341c383b307f9 0x29ac5a584f50332)) (q (w 0x19cc35c86c70e16 0x2ac030801d0cf6 0x2bdc09e819b00e6 0x1fd441c830b0032) (w 0x6441a858b0556 0x1dc1de816a803b 0x29d42e6404d8f3a 0x15dc27a86c510a2))))))) (q (q (q (q (q (q (w 0x121424185e90242 0x96a030c4c710be 0x17342a284d107e6 0x1c44363885109ea) (w 0x162c12780610e26 0x186263885f0906 0x23cc363812109e9 0x1841a186850d12)) (q (w 0xc4c18b8483090a 0x37424f895b10be 0x1e743f784c7009a 0x1fcc2c582ab0b5e) (w 0x1ac00e80190fee 0x93c5e18776809b 0xdc06e8d9b010e 0x8c44434061800a))) (q (q (w 0x261433b866b01ae 0x21e13f857503d6 0x221c4c281d507d1 0x191c337861b1102) (w 0x864183830504fe 0x11bc1d18086817f 0x1b2c53584f3074e 0x21e15580bf0d76)) (q (w 0x213c1a180d90d05 0xbc27f40d7859e 0x74c12c87390112 0x1744242835b0346) (w 0x1c1426284c309a2 0x35c12780bf010e 0x287c182830701a6 0x1f9413f82cf0432)))) (q (q (q (w 0x162c15580610066 0x20dc3b088310f72 0x1ac00e80190a1e 0x31403b402f809a) (w 0xce002803701fe 0x81c09c82db0329 0x2ac4ad87dd0096 0x66c331807b0bf2)) (q (w 0xc2c2d7813d098e 0x640178033177a 0x76026806b003a 0x7c4323824f18dd) (w 0x25542fc871503d6 0xbe155830b0b5e 0x208c2c58859129a 0x1fb441288270032))) (q (q (w 0x137400ec06b003a 0x48a026c8390067 0x34c0d380cd02ae 0x1eec1d583af0732) (w 0x2941a483ed1416 0x1a0c0f58073107a 0x10141a0897d06ba 0x61c39c81c1025e)) (q (w 0x34c4f74061800a 0x31c0338123032a 0x19e097814d029e 0x160c17580750329) (w 0x19c31a883d0ce6 0x15fc0ab89ad0982 0x95c486859b03ce 0x61c39c8061049e))))) (q (q (q (q (w 0xb5c16e82db0eb2 0x1ddc09784051062 0x18615581c10fee 0x18b4347810b01e1) (w 0x12c431483a7031a 0x7ac02583490416 0xbac03980170506 0x19cc45b85830972)) (q (w 0xcfc27c8683107a 0x4bc10c87e500c2 0xaac17281270eee 0x1fdc41b87b90b16) (w 0x7402680190066 0x2ae44cd4033800a 0x13641e86731416 0x6342ca808900b1))) (q (q (w 0x93c192890d0b36 0x1dd402686831666 0x1f8c00281c1080a 0xcc1558757064e) (w 0x20d42c5801d0fea 0x24c251404d8032 0x17bc38a86470c76 0x15fc0ab89ad0982)) (q (w 0x2f8c127859b0aee 0x1dd439b812f0be2 0xc2c202804d030e 0x13600e80330fea) (w 0x272c26082ef00ed 0x1a1c47988510bd2 0x358408d40598d0a 0x17a426082ef00ee)))) (q (q (q (w 0x1c1437e864711e6 0x93c48685410b9a 0x133c2bb80590686 0x16bc2f2845d0e8e) (w 0x3ec0414059880a 0x107c2cd80770afe 0x2ad4460824f0832 0x1d9420285af093e)) (q (w 0x1c8a030c1870e4e 0x49c03084cf0aee 0x742f2840500b2 0x166019804d0b5e) (w 0x26b409e84c1005d 0x162c202807908de 0x632017c2dd0eaa 0x13042828503082e))) (q (q (w 0xbc542895b08de 0xbe002830b0b5e 0x18600288a300f1 0x23cc2f684c1080a) (w 0xc2c2d78b330d0a 0x112c5e8855880cf 0x28342738c5101a6 0x15fc2f587150c8e)) (q (w 0x1842ce846f0aee 0x16bc2f280790b36 0x19c202824f0616 0x740198059005e) (w 0x1ff200ec04d0032 0x2ec3ea800709ba 0x6428788610bbe 0x7440388050fce)))))) (q (q (q (q (q (w 0xbe00e8280800f 0x17a4074804b1599 0x54c0aa82ed1422 0x191c30d86b90e16) (w 0x131c37b86f50e2e 0x14c16881948067 0xbb450885cd0097 0x190445e891310a2)) (q (w 0x7ac518404d8c7e 0x119430d837b05da 0xb0c2f4846f0e2a 0x48202cc005098e) (w 0x19e27a84f3070e 0x2f84176804b1421 0x1b04337861b116e 0x4ac187830d0d96))) (q (q (w 0x1362025c4c704fe 0x13d427983bb070e 0x34c03980590096 0x148c026815302aa) (w 0x107401985a70a56 0xc3418784190846 0x1f5413f812b0202 0x131c062807701ba)) (q (w 0x16bc3f387ff0f42 0xbc401858b0556 0x6400e8805000e 0x23cc5578766805f) (w 0xbba019c8bd1226 0x106420f8077079e 0xcc31f404b800a 0xeac02580a88067)))) (q (q (q (w 0x55406980730692 0x1c3f3803302a6 0xbc3fe8281100a 0x17e2003c005003a) (w 0xfc414c401d83d6 0x1401b85b506ea 0xce04682aa805f 0x1b0425d846b1695)) (q (w 0x131c31f883d1226 0x162c351404b800a 0x36ec5ba89ea809b 0x41202cc005098e) (w 0x22405088ad007a 0x162c155826b0812 0x641318109110a 0xf6003801f02b6))) (q (q (w 0x123203cc1610ee5 0x140ad8165080e 0x1e42c582ab0012 0x260038019007a) (w 0xd14050809f0ff9 0xaac044826b0db2 0x200c2c581cf0812 0x1c0ad8009100a)) (q (w 0x1802003c0050032 0x86c0b64009800a 0xf629383c109c2 0x2ca203cc4991655) (w 0x25344f0407b8006 0x1f4a041c4ef141a 0x1dc277801100da 0x21e0ed834a80db))))) (q (q (q (q (w 0x342a046c0ed04d2 0x41c43084730522 0x11e420f80b91236 0x13bc008808d0076) (w 0x23603b806d01da 0xfc41bb899d0c45 0x1a9c26086c109ee 0x3445bb86ab020e)) (q (w 0x1b4076808d0056 0xf2a015c4ef00ee 0x2fb4047841b0aba 0x115c1fb843d0016) (w 0x9c008823d141e 0x20a005c00506f2 0x11bc005806d81a6 0x2e015802700fe))) (q (q (w 0x10f414d83c90965 0x140138949141e 0x2c134806d0107 0x9c23784ef00fe) (w 0x8e4176400b8056 0x62455287448057 0x26b40f680770982 0x1f8c3ed8193004e)) (q (w 0x209a036c0110006 0x26b4487865b0bce 0x18fc26088bd0de2 0xec43c891b08de) (w 0xee076813d083e 0x9e42d38c790edd 0x12ac2fb816d0b5a 0x11cc2ef88610a16)))) (q (q (q (w 0xaac076803b0afa 0xee005806d04fe 0x2094413833d0ed9 0xec03b807f0122) (w 0x158a01dc00b00da 0x1fdc1788747030e 0x17c4ce408d883e 0x41c2be8623134a)) (q (w 0x2441bb8077011a 0xec3fa87ed080a 0xee155800b00da 0x1d1461582550fc9) (w 0x1dc07e8763083e 0x1f4c3f187db004e 0x9e00883350006 0x26202fc0ed010d))) (q (q (w 0x34c06d80831742 0x1dc1bc813d0696 0x9a4005802700be 0x24403b40278076) (w 0x6243a381db0486 0x9c3fa87ed064a 0x2e01d800b04d2 0x9e076841f00ad)) (q (w 0xee3ed82450fc9 0x1dbc31f86f1012a 0x1dc04e845b07aa 0x1409a898d0022) (w 0xd341ea80d080af 0x27402b845b0fda 0x2c74285847d00ee 0x440df82df0556))))))))) (q (q (q (q (q (q (q (w 0x2c21b8549131a 0x57c3b2400b800a 0xac0ac40578e4e 0x19b43348619117a) (w 0x8ec1ca83468057 0x56c0158097046e 0x9fc00f88f501da 0x9e40ed801100de)) (q (w 0x2a02fc00b0556 0x2c01a805f05e6 0x17c11787ec80bf 0x4f4108405f8016) (w 0x7b4283846f0982 0x23d4076815b080a 0x14008806f003e 0x8dc11d804880db))) (q (q (w 0x9fc076802b012e 0x17c036800a8057 0x15c13c83248093 0x17c024805782b6) (w 0xf7c518400b8016 0xa3a024c00507de 0x17e00284090112 0xa600280290c01)) (q (w 0xa44a6857d04e1 0xfc427b84f508de 0x554039824b051e 0x3b430c86c700ee) (w 0x9a4008834b044a 0x20e00281db0016 0x21e04180110541 0x119c48484411681)))) (q (q (q (w 0x44001898d0bb2 0x12240594089800a 0x285400b8075015e 0x12c20c81550202) (w 0x131c069845108ce 0xc3cc87e5000a 0x4406980890fc6 0x310c67b8ca2802f)) (q (w 0x442be85df005a 0x1684176402d84d2 0x22f447980530242 0xfcc31f841d0d3e) (w 0x54c48d89eb07ea 0x1f9400b84c71b76 0x9a402f8725005a 0x143c04380830fba))) (q (q (w 0xc7200bc00b0022 0xa94091803f0046 0x242413489810662 0x4406983d503d2) (w 0x5c03b806b0076 0x2c04180250006 0x162c43240178022 0x162c05340238556)) (q (w 0x143c01e82ab04fe 0x5c1e9800b002e 0x216400bc00b0022 0xc0c064814a804b) (w 0xb4429782c900d2 0xa45f08627104a 0x10b4248866b0376 0x1cbc14d867700ea))))) (q (q (q (q (w 0x6dc02f828f05da 0x924125876d03d6 0x55403b874f00e6 0x3b407180e901b6) (w 0x8941a586390c32 0x1eac40f800b04d2 0x5c00887db04fe 0x208c1fc8005004a)) (q (w 0x8a00bc00b002e 0x5a011c00b04ce 0xac1554025806a 0x7c47a8023004a) (w 0x8e00b801100de 0x208c1fc815b0dc5 0x5e00580170046 0x19a011c5af1311))) (q (q (w 0x113c15987f70b5e 0xe9c1d98387085e 0x20426984bb09e6 0x23cc36081db1882) (w 0x1b7431f883d1226 0x3b428787ed0fde 0x443e980db0eca 0x1fda012c0170016)) (q (w 0x286422783b70046 0x22dc47984bd074e 0x310427a86c10d86 0xa6c24880290fea) (w 0x1d4147824b07e2 0x1d94012807302a2 0x36c07180770e8e 0x1f4c3ce80ed01d2)))) (q (q (q (w 0x17c393850f0fda 0x1fcc2c582ab04d2 0x1400b80110016 0x17bc18189088047) (w 0x113c1d38080804b 0xa6005850f002e 0xfc42cd85770049 0xa43fb84c709ea)) (q (w 0x20f448988f30d82 0xaac13487ed0c7e 0x2c00b87f30b16 0x1fb41178023141a) (w 0x27ec5034017802e 0x10140088269121a 0x961fc8023800a 0xa600580170fe6))) (q (q (w 0x24345db801d140d 0x1f9413480890622 0x13042c584dd0556 0x76c0c187e10ec6) (w 0x4406983d5031e 0x101414e80290016 0x34ca00ec005002e 0xbb415c8303046e)) (q (w 0x1f92015c27f121e 0x4426e8763155e 0x244c479866b0056 0x54c31f8641117a) (w 0xa40ed8017003a 0x9bc0328202803b 0xeac011859b17f2 0x1014005801d0afe)))))) (q (q (q (q (q (w 0x1b402b400b802e 0x252005c00b002e 0x1d6a00bc0ef0446 0x2c3bf401d867a) (w 0x743c940238022 0x1b1c385855a803b 0x7ac173867b0ce6 0x135c188898113ea)) (q (w 0x1e4c3c0827f0eb6 0x162c155826900d6 0x46008800b0f1e 0x1ac3c0801d0f21) (w 0xd4403b401d8016 0x1d6c26b801d08fa 0x1ac3c9801104fe 0x1362008c00b0f02))) (q (q (w 0xe7c3ac4029841a 0xb600285088057 0x24da01ac0050a0d 0x1405e403d800a) (w 0x12e0028a3a807f 0x2bca029c00516e1 0x141ba4057800a 0x1a6002839680cb)) (q (w 0x902036c0050725 0x1401b406f800a 0x2060028652806f 0x272041c0050849) (w 0x140f74087800a 0x1600281c48113 0x1732046c00b0f11 0x9fc2d78be10226)))) (q (q (q (w 0x46008808c811f 0x9600580250f1d 0x23620280870111 0xaaa049c1ff0555) (w 0x2f74155408b8116 0x26662d82aa812f 0xaaa04eccd10555 0x1bc155406980d2)) (q (w 0x20604082aa80df 0xaaa04fc4310555 0xe0415540a1940e 0x1600282aa814b) (w 0xaaa053c2150555 0x118415540a983ea 0x2ce1b482aa815f 0xaaa009c0130555))) (q (q (w 0x17c1554085810a 0x2e649382aa80bf 0xaaa024c0490555 0x277415540bb81ba) (w 0x2fe00f88f4817b 0x440ad8a530be5 0x2e011800b0f12 0x2c00e82df0049)) (q (w 0x840d1400b8046 0x1e2405b875a8023 0x15bc1d381eb0f06 0x1c3c0850f089e) (w 0x762be85df0016 0x18944ad82fd017d 0x1e044b787930616 0xab4236801d0f06))))) (q (q (q (q (w 0x7600580070f22 0x1ebc38b8851011d 0x1e4c25686830d0e 0x1e3c3c0801d09ba) (w 0x2c003846d0f06 0x162c00580af055a 0x7600580070f1e 0x7400580070f21)) (q (w 0x8600580ae803b 0xfa011c10306cd 0xf43cf802586f6 0x22c0498048807f) (w 0x36c0314049875e 0x16c01f8747059a 0xfe3c0800b0fce 0xfec1d5806f0b35))) (q (q (w 0x12401f40638afe 0x143c01182ad00f2 0x743f9858b00c6 0xfc013801a807f) (w 0x230a013c2ad0f02 0x4ca01fc03d004a 0xfc3b08759059a 0xfe00588070f26)) (q (w 0xce3d180b50065 0xeb433984c70801 0x2312037c3270e9e 0x66a047c4d90ce6) (w 0x1eb4185809380e6 0x9401980970d7e 0x2b5c0334025807a 0x18fc41e88f30d82)))) (q (q (q (w 0x1ff43a484c716ba 0x9fc037800b0ffe 0x121c1dd808e8067 0xd4c00a8a2d0d06) (w 0x1cf418582cd15ce 0xcc3c187891b92 0x16c216803f004a 0x8c005807904ee)) (q (w 0x74031802704fe 0xce156850f0092 0x20dc3b0841f01f1 0x1ff201ec27f0f26) (w 0x22fc061403f848a 0x3b401f406790f2 0x4c4054406f8f06 0x19e13f8066811f))) (q (q (w 0x19cc363870b028d 0xfcc01440978cf6 0x1c745d6853b07ea 0x29405080bd049e) (w 0xf54355402983d6 0x28600d846f0366 0x176c02d842d0051 0x25c17380a11656)) (q (w 0xc2c03387890c4a 0xcc00d803d00de 0x8c156800b00c6 0x9c13f801d0a1e) (w 0x162c36b88028053 0x2c01380290067 0x9e00e850f0046 0x1d1c1a680e100a1))))))) (q (q (q (q (q (q (w 0xa63f682ad0036 0x1abc16680e10f65 0x17a015c02b0eb2 0x146442803d81ea) (w 0xab4028858b04c5 0x16a013c0270016 0x4dc4d68b2b13c6 0x14600e802700c6)) (q (w 0x1362c5804d1005 0x8c00580330cb1 0xce028850f003a 0xcc0ad801f0119) (w 0x199a00ec01d004e 0x1d6a013c2cd01c2 0x1e043c18d5d001e 0x2c00e80190f22))) (q (q (w 0x222a019c021001f 0x1a2c337861b045a 0x13c00b40518616 0x1a0c07386f70ce6) (w 0x9fc598866700a2 0x15e429d40178616 0x1a341ad86111776 0x13d2027c6d30daa)) (q (w 0x1b1c3858b33066e 0x1bdc37a87170d16 0xb1c02781b5012a 0x11c423b80170596) (w 0x643c040178996 0x3a027c00b003a 0x5e4226405f82ba 0xc7a046c5df09be)))) (q (q (q (w 0x1e0c3c980510dee 0x2fc13f82ad0866 0x13c3c8815b011a 0x7400c800f00be) (w 0x201a007c0330016 0xea43c9401980de 0xae01588268067 0x2ca200bc4c7002d)) (q (w 0x1ac014804f8366 0x74007847d010e 0x1463128b568053 0x6d401980670f12) (w 0x2c00c86510d22 0x11f400d806b0a42 0x9fc156801d001e 0x2c00988850052))) (q (q (w 0x201a009c00f003a 0x8a42c040198056 0x5a015c7fd0e92 0x9c3a787510e7e) (w 0x9fc02780190056 0x11f404380290036 0x1ac29082ad0016 0x4e009801d001e)) (q (w 0x7c043804f0211 0x3c00e800b0026 0x5e00580308027 0x4c00782df0039) (w 0x2c003896e801f 0x43c07b80708027 0x43459840198426 0x9405580a70e8a))))) (q (q (q (q (w 0x64c02d8059098e 0xd9c3f2830b00f2 0x1f543e9877f000e 0x6e00787db0016) (w 0x12a445b870b03ad 0x3ac03a88dd0156 0x66c20f84c701ca 0x1e6400d80770076)) (q (w 0xc2c01e87250fba 0x1c03183670fca 0x2c3ea87d30efe 0x24c024800f0fb6) (w 0x18c1b387e50616 0x1f543e9877f000e 0x6e00787db0016 0xa8c24e83a70095))) (q (q (w 0x1e6c62884e70b76 0x1f943e987d5011e 0x1d8c058804306ce 0x4dc202802d031a) (w 0x1dfc003803d00c6 0x6e007801b0016 0x6e00d800f00f5 0x2c00d80070efd)) (q (w 0x3574023401b801e 0xc0c26086c30eb6 0x15f41b2899d005e 0x1bbc04c860900ca) (w 0x1401b80850e3a 0x1dc23c80c10f22 0x1e043c8801b0176 0x1600580070ef2)))) (q (q (q (w 0x1e4c0308c510089 0x143c4840500d6 0x1c3c887830f02 0x9dc06a40058016) (w 0xd3457d401d80f2 0x107c3cf83a709e2 0x7403b808100da 0x2e40318001013e)) (q (w 0x6c03587f7098e 0x9dc041805a803f 0x76c3af402580f2 0x1e7c0128077083e) (w 0x131c00f80730116 0x43f687810fee 0x6c002806300d6 0x176c222805a803f))) (q (q (w 0x15840348c090bae 0x27c00e806d0ad6 0x2600480630002 0x22c00080250739) (w 0x33c091401d8036 0x3cc5c885c503ce 0x960d985d909e2 0x11ec26388c30eb2)) (q (w 0x4f420f80a30ebe 0xb5400840278002 0x285412c825701be 0x11ec5a686ab002a) (w 0x27420f80250e7a 0x1e2c3c986250e3a 0x1dc01387830ef2 0x1ac000800b003a)))))) (q (q (q (q (w 0x22c0d0807300c6 0x6c00280b90012 0x11d402e4011803e 0x1d3c20f8b8708fe) (w 0x1eb400e802500ee 0x2c00f80110f12 0x1cc031806b0002 0x2e4004808b0342)) (q (w 0x16a000c01b000a 0x22459589ad0136 0x6840008405026e 0x1403180b90012) (w 0x1892000c01b0016 0x256c23784c1135a 0x643c9830b150a 0x1f43c887810026))) (q (q (w 0x4035800b000e 0x4c452c40058036 0x1405980b9023a 0x6010801b0002) (w 0x16005800703ba 0x168a004c6590001 0x4603f87931b92 0xe4008825300ed)) (q (w 0x1e443c087830f12 0x460058007000a 0x1ac3c98c2b0eb5 0x1e040488077083e) (w 0x2c00380050f22 0x2c1df80058022 0xc2c02980ac8023 0xd43c9846f0982)))) (q (q (q (w 0x44202806b03da 0x1c3c187810f22 0x1405f815b0016 0xc00683c2800b) (w 0x1f4c00587d50002 0x1122001c005001e 0x1f6c002800105be 0x3c3bf800f0006)) (q (w 0x8c6d980008007 0x2402680050a1e 0xd9a003c0010016 0x342004c47d010e) (w 0x1dc3f68d61069a 0x201c02a803e801b 0x18340658370801f 0x1dc00088270ec2))) (q (q (w 0x3c020800508fa 0x1dc0cb8087001a 0xc003800908fa 0x774001c00b000a) (w 0x1443c940018002 0x43c487830012 0x1400580030f02 0x1416f80068003)) (w 0x2b80170002 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h45 h55 h57 h59 h61 h78 h79 h92 h95 h97 h103 h109 h117 h120 h123 h128
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u53 := (R u117 Z2700 117)
  have u119 := (R u55 Z2806 55)
  have u56 := (R u120 Z2859 120)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404215 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4072,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u117 Z1069 117),(R u120 (R u103 Z2043 103) 120),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128)⟩,⟨Z329,(R u57 Z1251 57),Z2233,Z3613⟩,⟨(R Z559 u79 79),(R Z1499 u95 95),Z2476,Z3861⟩,⟨Z796,(R Z1796 u97 97),(R u120 (R u117 Z2783 117) 120),(R Z3965 u79 79)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4134,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1113 82),(R u45 Z2077 45),Z3375⟩,⟨Z404,(R u82 Z1322 82),Z2262,Z3670⟩,⟨(R Z614 u92 92),Z1527,Z2594,Z3899⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1839 98),(R u57 Z2922 57),Z3987⟩⟩,⟨⟨(R Z191 u66 66),Z1158,(R u98 Z2151 98),Z3463⟩,⟨(R u65 Z450 65),(R (R (R Z1390 u92 92) u95 95) u123 123),Z2329,Z3758⟩,⟨(R u45 Z638 45),(R (R Z1630 u31 31) u64 64),Z2647,Z3921⟩,⟨Z951,(R u34 Z1923 34),(R Z3013 u121 121),Z4019⟩⟩,⟨⟨(R u65 Z237 65),(R u120 Z1212 120),Z2211,Z3553⟩,⟨Z522,Z1418,(R (R Z2377 u78 78) u109 109),Z3813⟩,⟨Z780,(R u98 Z1737 98),(R u117 Z2734 117),(R Z3943 u78 78)⟩,⟨(R u82 Z999 82),(R u103 Z1993 103),(R u127 Z3154 127),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4081,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z1081 18),(R u120 (R u103 Z2047 103) 120),Z3321⟩,⟨(R u103 Z336 103),Z1264,Z2242,Z3618⟩,⟨(R Z564 u79 79),Z1503,(R Z2486 u128 128),Z3868⟩,⟨Z822,(R u34 Z1811 34),(R u120 Z2794 120),(R Z3972 u79 79)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4141,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1121 82),(R (R (R Z2115 u97 97) u109 109) u121 121),Z3415⟩,⟨(R u1 Z411 1),(R u82 Z1334 82),Z2268,Z3718⟩,⟨Z618,Z1535,(R u55 Z2606 55),Z3903⟩,⟨(R u82 Z906 82),(R (R Z1875 u39 39) u53 53),(R (R (R u57 Z2935 57) u59 59) u61 61),Z3996⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1179 u95 95) u119 119),(R u98 Z2160 98),Z3488⟩,⟨(R Z483 u2 2),Z1398,(R u45 Z2333 45),Z3763⟩,⟨(R (R Z670 u79 79) u109 109),(R (R (R Z1654 u92 92) u95 95) u128 128),(R u120 Z2678 120),Z3925⟩,⟨Z962,(R u98 Z1937 98),Z3087,Z4026⟩⟩,⟨⟨Z261,(R u120 Z1217 120),(R Z2220 u123 123),Z3574⟩,⟨Z529,(R (R Z1470 u31 31) u61 61),(R u127 Z2414 127),Z3820⟩,⟨Z784,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u117 Z2744 117),(R Z3947 u78 78)⟩,⟨(R Z1021 u92 92),(R (R u103 Z2007 103) u119 119),(R (R Z3198 u61 61) u64 64),Z4051⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4101,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z1088 18),(R u120 Z2054 120),Z3328⟩,⟨Z353,(R Z1286 u121 121),Z2253,Z3633⟩,⟨Z589,Z1510,(R u34 (R u18 Z2551 18) 34),Z3876⟩,⟨(R (R Z827 u78 78) u79 79),(R u34 Z1815 34),(R u120 Z2898 120),(R Z3979 u79 79)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4151,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1135,(R u34 Z2122 34),Z3437⟩,⟨(R u1 Z423 1),Z1349,Z2273,Z3726⟩,⟨(R u45 Z622 45),(R Z1551 u78 78),Z2624,Z3910⟩,⟨(R u82 Z912 82),Z1905,(R u57 Z2968 57),Z4005⟩⟩,⟨⟨(R u1 Z212 1),Z1184,Z2170,Z3495⟩,⟨(R (R Z510 u66 66) u78 78),Z1403,(R u45 Z2339 45),Z3771⟩,⟨Z735,(R u34 (R u1 Z1663 1) 34),Z2682,Z3932⟩,⟨Z967,(R u98 Z1948 98),(R (R Z3096 u59 59) u64 64),Z4033⟩⟩,⟨⟨(R (R Z298 u66 66) u78 78),(R u120 Z1224 120),Z2224,Z3582⟩,⟨Z536,Z1479,(R (R Z2456 u47 47) u64 64),Z3835⟩,⟨Z788,(R u103 Z1777 103),(R (R u117 Z2749 117) u119 119),(R Z3954 u78 78)⟩,⟨(R Z1046 u53 53),Z2011,Z3220,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4118,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1095 18),Z2064,Z3337⟩,⟨Z387,(R u18 Z1299 18),Z2257,Z3641⟩,⟨Z598,Z1516,(R u98 (R u82 Z2577 82) 98),Z3895⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1829 98),(R (R u120 (R Z2907 u119 119) 120) u128 128),Z3983⟩⟩,⟨⟨⟨Z172,Z4167,Z172,Z172⟩,(R u55 Z1145 55),(R u34 Z2135 34),Z3456⟩,⟨(R u65 Z443 65),(R (R Z1367 u31 31) u59 59),(R (R (R u45 Z2297 45) u47 47) u61 61),Z3739⟩,⟨Z632,Z1620,(R (R Z2642 u119 119) u123 123),Z3917⟩,⟨Z926,(R u34 Z1916 34),Z3004,Z4015⟩⟩,⟨⟨(R u65 Z227 65),Z1199,(R (R Z2196 u47 47) u59 59),Z3540⟩,⟨Z517,Z1411,Z2349,Z3793⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 Z1719 34),Z2697,Z3939⟩,⟨(R u18 Z982 18),(R u103 Z1986 103),(R (R (R Z3120 u92 92) u123 123) u128 128),Z4039⟩⟩,⟨⟨Z308,(R u120 Z1228 120),Z2229,Z3594⟩,⟨Z547,(R Z1495 u95 95),(R Z2461 u64 64),Z3854⟩,⟨Z792,(R u103 Z1789 103),Z2773,(R Z3961 u79 79)⟩,⟨(R u117 Z1058 117),(R u103 Z2039 103),(R Z3226 u128 128),Z4065⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4073,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1070,(R u103 Z2044 103),Z3317⟩,⟨(R u103 Z330 103),(R u57 Z1254 57),Z2235,Z3614⟩,⟨(R Z560 u79 79),Z1500,(R Z2482 u128 128),Z3863⟩,⟨Z797,(R u34 Z1800 34),(R u117 Z2787 117),(R Z3966 u79 79)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4135,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1114 82),(R u57 (R u45 Z2083 45) 57),Z3385⟩,⟨Z405,(R u82 Z1323 82),Z2265,Z3691⟩,⟨(R Z615 u92 92),Z1528,(R u55 Z2595 55),Z3900⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1840 98),(R u57 Z2932 57),Z3988⟩⟩,⟨⟨Z194,Z1161,(R u98 Z2154 98),Z3464⟩,⟨(R u65 Z452 65),(R (R (R Z1392 u92 92) u95 95) u123 123),(R u45 Z2330 45),Z3759⟩,⟨(R (R (R Z666 u78 78) u79 79) u109 109),(R (R Z1631 u31 31) u64 64),Z2655,Z3922⟩,⟨Z952,(R u34 Z1924 34),(R Z3015 u121 121),Z4020⟩⟩,⟨⟨(R u65 Z238 65),Z1213,(R Z2217 u123 123),Z3559⟩,⟨Z524,Z1447,(R (R Z2378 u78 78) u109 109),Z3816⟩,⟨Z781,(R u98 Z1739 98),(R u117 Z2735 117),(R Z3944 u78 78)⟩,⟨(R u82 Z1000 82),(R u103 Z1999 103),(R u127 (R u117 Z3165 117) 127),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4085,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1082 18),(R u120 Z2051 120),Z3323⟩,⟨(R u103 Z342 103),Z1267,Z2247,Z3619⟩,⟨Z565,Z1504,Z2488,Z3873⟩,⟨Z823,(R u34 Z1812 34),(R u63 (R u55 Z2824 55) 63),(R Z3973 u79 79)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4142,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1129,(R (R (R Z2116 u97 97) u109 109) u121 121),Z3417⟩,⟨(R u1 Z414 1),(R Z1337 u92 92),Z2269,Z3719⟩,⟨Z619,Z1539,(R u55 Z2607 55),Z3904⟩,⟨(R u82 Z907 82),(R u117 (R u103 Z1881 103) 117),(R (R (R u57 Z2938 57) u59 59) u61 61),Z3999⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1180 u95 95) u119 119),(R u98 Z2161 98),Z3489⟩,⟨(R Z484 u2 2),Z1399,(R u45 Z2335 45),Z3764⟩,⟨Z692,(R (R (R Z1655 u92 92) u95 95) u128 128),(R u120 Z2679 120),Z3926⟩,⟨Z963,(R u98 Z1938 98),(R (R Z3092 u59 59) u64 64),Z4027⟩⟩,⟨⟨Z262,(R u120 Z1218 120),(R Z2221 u123 123),Z3575⟩,⟨Z530,(R (R Z1471 u31 31) u61 61),(R u127 (R u103 Z2416 103) 127),Z3823⟩,⟨Z785,Z1746,(R u117 Z2746 117),(R Z3950 u78 78)⟩,⟨Z1023,(R (R u103 Z2008 103) u119 119),(R (R Z3199 u61 61) u64 64),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4115,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z1089 18),Z2055,Z3331⟩,⟨Z356,Z1288,Z2254,Z3635⟩,⟨Z590,Z1513,(R u34 (R u18 Z2557 18) 34),Z3878⟩,⟨Z830,(R u98 Z1826 98),(R u120 Z2901 120),(R Z3980 u79 79)⟩⟩,⟨⟨⟨Z139,Z4152,Z139,Z139⟩,(R u55 Z1136 55),(R u34 Z2125 34),Z3439⟩,⟨(R u65 Z434 65),(R (R Z1363 u31 31) u59 59),Z2275,Z3733⟩,⟨(R u45 Z628 45),(R Z1552 u78 78),Z2630,Z3911⟩,⟨(R u82 Z914 82),(R u34 Z1906 34),(R u57 Z2969 57),Z4006⟩⟩,⟨⟨(R u1 Z213 1),Z1187,(R (R Z2191 u47 47) u59 59),Z3496⟩,⟨Z512,Z1404,Z2341,Z3773⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 (R u1 Z1666 1) 34),(R u120 Z2690 120),Z3933⟩,⟨Z970,(R u98 Z1949 98),Z3111,Z4034⟩⟩,⟨⟨Z300,Z1225,Z2226,Z3589⟩,⟨Z541,Z1480,(R (R Z2458 u47 47) u64 64),Z3837⟩,⟨Z789,(R u103 Z1778 103),(R (R u117 Z2750 117) u119 119),(R Z3955 u78 78)⟩,⟨Z1051,Z2026,Z3221,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4122,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1103 82),(R u45 Z2065 45),Z3339⟩,⟨Z401,(R u18 Z1303 18),Z2258,Z3644⟩,⟨Z600,Z1519,(R u98 (R u82 Z2583 82) 98),(R Z3896 u78 78)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1836 98),(R (R u120 (R Z2909 u119 119) 120) u128 128),Z3984⟩⟩,⟨⟨Z184,(R u55 Z1148 55),(R u34 Z2137 34),Z3458⟩,⟨(R u65 Z446 65),Z1381,(R (R (R u45 Z2299 45) u47 47) u61 61),Z3741⟩,⟨(R u45 Z633 45),Z1623,(R Z2643 u119 119),(R Z3918 u78 78)⟩,⟨Z934,(R u34 Z1917 34),Z3007,Z4016⟩⟩,⟨⟨(R u65 Z231 65),(R Z1205 u56 56),Z2200,Z3542⟩,⟨Z518,Z1412,Z2355,Z3799⟩,⟨Z777,(R u34 (R Z1729 u2 2) 34),(R u117 Z2731 117),(R (R Z3940 u78 78) u79 79)⟩,⟨(R u18 Z984 18),(R u103 Z1988 103),(R (R (R Z3122 u92 92) u123 123) u128 128),Z4041⟩⟩,⟨⟨Z314,Z1229,Z2230,Z3595⟩,⟨Z548,(R Z1496 u95 95),Z2462,Z3858⟩,⟨Z793,(R u103 Z1790 103),(R (R Z2776 u53 53) u56 56),(R Z3962 u79 79)⟩,⟨Z1063,(R u120 (R u103 Z2040 103) 120),(R Z3227 u128 128),Z4068⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4077,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1076,(R u120 (R u103 Z2045 103) 120),Z3318⟩,⟨Z332,Z1256,Z2240,Z3615⟩,⟨(R Z561 u79 79),Z1501,(R Z2484 u128 128),Z3864⟩,⟨Z820,(R u34 Z1801 34),(R u117 Z2788 117),(R Z3967 u79 79)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4139,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1115 82),Z2094,Z3395⟩,⟨Z406,(R u82 Z1331 82),Z2266,Z3694⟩,⟨(R Z616 u92 92),Z1530,Z2598,Z3901⟩,⟨(R u82 Z902 82),(R u98 Z1841 98),(R (R (R u57 Z2933 57) u59 59) u61 61),Z3991⟩⟩,⟨⟨(R u1 Z195 1),Z1167,(R u98 Z2157 98),Z3465⟩,⟨Z455,(R (R Z1393 u95 95) u123 123),(R u45 Z2331 45),Z3760⟩,⟨(R (R (R Z667 u78 78) u79 79) u109 109),Z1646,Z2656,Z3923⟩,⟨Z960,(R u98 Z1932 98),(R Z3016 u121 121),Z4023⟩⟩,⟨⟨(R u65 Z239 65),(R u120 Z1215 120),Z2218,Z3560⟩,⟨Z525,Z1453,(R (R Z2379 u78 78) u109 109),Z3817⟩,⟨Z782,(R u98 Z1740 98),(R u117 Z2736 117),(R Z3945 u78 78)⟩,⟨(R u82 Z1009 82),(R u103 Z2002 103),Z3177,Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4091,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z1083 18),Z2052,Z3325⟩,⟨(R u103 Z345 103),Z1273,Z2250,Z3620⟩,⟨Z575,Z1507,(R Z2511 u53 53),Z3874⟩,⟨(R (R Z824 u78 78) u79 79),(R u34 Z1813 34),(R (R u55 (R (R Z2829 u39 39) u53 53) 55) u56 56),(R Z3974 u79 79)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4149,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1130,Z2117,Z3424⟩,⟨(R u1 Z417 1),Z1341,Z2270,Z3722⟩,⟨Z620,Z1541,(R Z2618 u59 59),Z3907⟩,⟨(R u82 Z909 82),(R u117 Z1888 117),Z2965,Z4000⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1181 u95 95) u119 119),(R u98 Z2163 98),Z3491⟩,⟨Z488,Z1400,(R u45 Z2337 45),Z3765⟩,⟨Z694,(R (R Z1656 u95 95) u128 128),(R u120 Z2680 120),Z3929⟩,⟨Z964,(R u98 Z1942 98),(R (R Z3093 u59 59) u64 64),Z4028⟩⟩,⟨⟨(R Z270 u2 2),Z1222,(R Z2222 u123 123),Z3578⟩,⟨Z531,(R (R Z1473 u31 31) u61 61),(R u127 (R u103 Z2425 103) 127),Z3830⟩,⟨Z786,Z1754,(R (R u117 Z2747 117) u119 119),(R Z3952 u78 78)⟩,⟨Z1025,(R (R u103 Z2009 103) u119 119),(R (R Z3200 u61 61) u64 64),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4116,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z1093 18),(R u120 Z2056 120),Z3333⟩,⟨Z377,(R u18 Z1293 18),Z2255,Z3637⟩,⟨Z591,Z1514,(R u34 (R u18 Z2560 18) 34),Z3879⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1827 98),(R u120 Z2904 120),Z3981⟩⟩,⟨⟨⟨Z161,Z4156,Z161,Z161⟩,(R u55 Z1139 55),(R u34 Z2128 34),Z3451⟩,⟨(R u65 Z437 65),(R (R Z1364 u31 31) u59 59),(R u45 Z2283 45),Z3735⟩,⟨Z630,Z1606,Z2636,Z3912⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1910 34),(R u57 Z2972 57),Z4013⟩⟩,⟨⟨(R u65 Z221 65),Z1190,(R (R Z2193 u47 47) u59 59),Z3521⟩,⟨Z513,Z1406,Z2343,Z3774⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 (R u1 Z1668 1) 34),(R u120 Z2691 120),Z3934⟩,⟨(R u18 Z971 18),(R u98 Z1950 98),(R (R Z3118 u123 123) u128 128),Z4035⟩⟩,⟨⟨Z302,(R u120 Z1226 120),Z2227,Z3591⟩,⟨Z542,Z1490,(R (R Z2459 u47 47) u64 64),Z3840⟩,⟨Z790,(R u103 Z1779 103),(R (R u117 Z2752 117) u119 119),(R Z3959 u78 78)⟩,⟨(R u117 Z1053 117),Z2029,(R Z3224 u128 128),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4123,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1107 82),(R u57 (R u45 Z2070 45) 57),Z3341⟩,⟨Z402,(R u18 Z1305 18),Z2259,Z3651⟩,⟨Z606,Z1520,(R u98 (R u82 Z2586 82) 98),(R Z3897 u79 79)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1837 98),(R (R u120 (R Z2910 u119 119) 120) u128 128),Z3985⟩⟩,⟨⟨Z185,(R Z1150 u31 31),(R u98 Z2145 98),Z3460⟩,⟨(R u65 Z447 65),(R (R Z1388 u92 92) u95 95),(R (R (R u45 Z2300 45) u47 47) u61 61),Z3745⟩,⟨(R u45 Z634 45),(R (R Z1628 u31 31) u64 64),(R (R Z2645 u119 119) u123 123),(R Z3919 u79 79)⟩,⟨Z948,(R u34 Z1918 34),Z3010,Z4017⟩⟩,⟨⟨(R u65 Z232 65),Z1210,Z2203,Z3543⟩,⟨Z519,Z1413,Z2367,Z3800⟩,⟨Z778,(R u98 Z1735 98),(R u117 Z2732 117),(R Z3941 u78 78)⟩,⟨(R u18 Z985 18),(R u103 Z1989 103),(R (R Z3123 u92 92) u128 128),Z4042⟩⟩,⟨⟨Z317,Z1235,Z2231,Z3596⟩,⟨Z554,(R Z1497 u95 95),Z2463,Z3859⟩,⟨Z794,(R u103 Z1791 103),(R u120 (R u117 Z2781 117) 120),(R Z3963 u79 79)⟩,⟨(R u117 Z1064 117),(R u103 Z2041 103),(R Z3229 u128 128),Z4070⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4078,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1077 18),(R u103 Z2046 103),Z3319⟩,⟨(R u103 Z333 103),Z1262,Z2241,Z3616⟩,⟨(R Z563 u79 79),Z1502,(R Z2485 u128 128),Z3866⟩,⟨Z821,(R u34 Z1810 34),(R u120 Z2793 120),(R Z3970 u79 79)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4140,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1120 82),(R (R (R Z2111 u97 97) u109 109) u121 121),Z3412⟩,⟨(R u1 Z408 1),(R u82 Z1332 82),Z2267,Z3716⟩,⟨(R Z617 u92 92),Z1533,(R u55 Z2600 55),Z3902⟩,⟨(R u82 Z903 82),Z1852,(R (R (R u57 Z2934 57) u59 59) u61 61),Z3995⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z1177 u95 95) u119 119),(R u98 Z2158 98),Z3467⟩,⟨Z459,Z1395,(R u45 Z2332 45),Z3762⟩,⟨(R (R (R Z668 u78 78) u79 79) u109 109),(R (R Z1653 u92 92) u95 95),(R Z2670 u56 56),Z3924⟩,⟨Z961,(R u98 Z1936 98),Z3071,Z4025⟩⟩,⟨⟨Z249,Z1216,(R Z2219 u123 123),Z3572⟩,⟨Z528,(R (R Z1469 u31 31) u61 61),(R (R Z2380 u78 78) u109 109),Z3818⟩,⟨Z783,(R u98 Z1742 98),(R u117 Z2743 117),(R Z3946 u78 78)⟩,⟨(R u82 Z1012 82),(R (R u103 Z2005 103) u119 119),Z3196,Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4099,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z1087 18),(R u120 Z2053 120),Z3327⟩,⟨(R Z347 u79 79),(R Z1285 u121 121),Z2252,Z3632⟩,⟨Z588,Z1509,(R (R Z2538 u97 97) u121 121),Z3875⟩,⟨(R (R Z825 u78 78) u79 79),(R u34 Z1814 34),(R u120 Z2897 120),(R Z3975 u79 79)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4150,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u55 Z1133 55),(R u34 Z2119 34),Z3432⟩,⟨(R u1 Z420 1),Z1343,Z2271,Z3724⟩,⟨Z621,(R Z1547 u78 78),Z2623,Z3909⟩,⟨(R u82 Z910 82),(R u117 (R u103 Z1894 103) 117),(R u57 Z2966 57),Z4004⟩⟩,⟨⟨(R u1 Z211 1),Z1182,Z2166,Z3493⟩,⟨Z489,Z1401,(R u45 Z2338 45),Z3767⟩,⟨Z695,(R (R (R Z1657 u92 92) u95 95) u128 128),Z2681,Z3931⟩,⟨Z966,(R u98 Z1943 98),(R (R Z3094 u59 59) u64 64),Z4032⟩⟩,⟨⟨Z277,(R u120 Z1223 120),Z2223,Z3579⟩,⟨Z532,Z1478,Z2435,Z3833⟩,⟨Z787,(R Z1769 u39 39),(R (R u117 Z2748 117) u119 119),(R Z3953 u78 78)⟩,⟨Z1037,(R (R u103 Z2010 103) u119 119),(R (R Z3201 u61 61) u64 64),Z4057⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4117,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1094 18),(R u120 Z2057 120),Z3335⟩,⟨Z378,(R u18 Z1297 18),Z2256,Z3639⟩,⟨Z596,Z1515,(R u34 (R u18 Z2561 18) 34),Z3881⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1828 98),(R (R u120 (R Z2906 u119 119) 120) u128 128),Z3982⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4157,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u55 Z1142 55),(R u34 Z2132 34),Z3452⟩,⟨(R u65 Z440 65),(R (R Z1366 u31 31) u59 59),(R u45 Z2285 45),Z3737⟩,⟨(R u45 Z631 45),Z1617,(R (R Z2641 u119 119) u123 123),Z3916⟩,⟨Z917,(R u34 Z1911 34),Z3003,Z4014⟩⟩,⟨⟨(R u65 Z225 65),Z1196,(R (R Z2195 u47 47) u59 59),Z3525⟩,⟨Z516,Z1407,Z2345,Z3784⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 (R u1 Z1669 1) 34),Z2693,Z3938⟩,⟨(R u18 Z981 18),(R u103 Z1985 103),(R (R (R Z3119 u92 92) u123 123) u128 128),Z4036⟩⟩,⟨⟨Z305,(R u120 Z1227 120),Z2228,Z3593⟩,⟨Z546,(R Z1494 u95 95),(R (R Z2460 u47 47) u64 64),Z3841⟩,⟨Z791,Z1780,Z2753,(R Z3960 u78 78)⟩,⟨Z1057,(R (R Z2034 u39 39) u56 56),(R Z3225 u128 128),Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4133,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1109 82),(R u57 (R u45 Z2076 45) 57),Z3352⟩,⟨Z403,(R u82 Z1319 82),Z2261,Z3661⟩,⟨(R Z612 u92 92),Z1525,(R u98 (R u82 Z2587 82) 98),Z3898⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1838 98),(R (R u120 Z2911 120) u128 128),Z3986⟩⟩,⟨⟨(R Z190 u66 66),Z1156,(R u98 Z2148 98),Z3462⟩,⟨(R u65 Z449 65),(R (R (R Z1389 u92 92) u95 95) u123 123),(R (R (R u45 Z2302 45) u47 47) u61 61),Z3756⟩,⟨(R u45 Z637 45),(R (R Z1629 u31 31) u64 64),(R (R Z2646 u119 119) u123 123),Z3920⟩,⟨Z950,(R u34 Z1922 34),(R Z3012 u121 121),Z4018⟩⟩,⟨⟨(R u65 Z233 65),Z1211,Z2205,Z3546⟩,⟨Z521,Z1414,Z2369,Z3810⟩,⟨Z779,(R u98 Z1736 98),(R u117 Z2733 117),(R Z3942 u78 78)⟩,⟨(R u82 Z997 82),(R u103 Z1991 103),(R u127 (R u117 Z3152 117) 127),Z4043⟩⟩,⟨⟨(R Z323 u39 39),(R u57 Z1248 57),Z2232,Z3602⟩,⟨Z558,Z1498,Z2468,Z3860⟩,⟨Z795,Z1792,(R u120 (R u117 Z2782 117) 120),(R Z3964 u79 79)⟩,⟨(R u117 Z1065 117),(R u103 Z2042 103),(R u127 Z3255 127),Z4071⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
