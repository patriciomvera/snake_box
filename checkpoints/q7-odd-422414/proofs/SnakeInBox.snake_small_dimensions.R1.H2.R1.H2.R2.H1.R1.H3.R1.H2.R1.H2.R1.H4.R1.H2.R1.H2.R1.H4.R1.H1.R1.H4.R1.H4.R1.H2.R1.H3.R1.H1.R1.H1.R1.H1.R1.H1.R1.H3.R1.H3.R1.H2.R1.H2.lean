import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2577925 : Store4 := (node (node (node (node (node (lf 90119) (lf 1433647) (lf 139103322218653) (lf 3359083)) (node (lf 113809185431691) (lf 1532061) (lf 9150634525732254580904) (lf 100065759117336)) (node (lf 1261025489527685140) (lf 58829174300683) (lf 68727597867093) (lf 15436374118)) (node (lf 1876137) (lf 132506252353681) (lf 3326245) (lf 16644595832))) (node (node (lf 4764917767) (lf 62125695688745) (lf 12987084341976450596896) (lf 3391859)) (node (lf 7600842263877932630150) (lf 680003) (lf 62129722712109) (lf 10940022812)) (node (lf 102815008792731) (lf 14832771277) (lf 1990843) (lf 11677769774)) (node (lf 127005875314855) (lf 5704933397) (lf 3424567) (lf 131956428636256))) (node (node (lf 5033287691) (lf 837769598262853778) (lf 1876195) (lf 3441021)) (node (lf 10403111059) (lf 1026937276964864194) (lf 9298240007367613317292) (lf 10603487262)) (node (lf 86441664369572614550798358) (lf 113813078204559) (lf 8658067569) (lf 128655075131446)) (node (lf 1400875) (lf 1646745) (lf 3211591) (lf 133056342933606))) (node (node (lf 95117487743115) (lf 2039991) (lf 127558852591782) (lf 102264245534736)) (node (lf 30238650327047) (lf 7047028807) (lf 63228563054643) (lf 138549069316126)) (node (lf 53328528777241) (lf 53331750363153) (lf 3383707) (lf 138550948364346)) (node (lf 129204361715851) (lf 6510321749) (lf 3375457) (lf 129204361715851)))) (node (node (node (lf 1204359) (lf 11142112670088899674126) (lf 1135030266232406172) (lf 3244397)) (node (lf 96217938927759) (lf 2072733) (lf 59930564976683) (lf 113259898847256)) (node (lf 1269787) (lf 113813212455051) (lf 2039929) (lf 16241279011)) (node (lf 30239724216359) (lf 1728595) (lf 3326251) (lf 13825253454))) (node (node (lf 10134610055) (lf 32439284441139) (lf 1859683) (lf 3375481)) (node (lf 79724123619464) (lf 1728707) (lf 68727060930605) (lf 10469531676)) (node (lf 837756402579759242) (lf 14832738445) (lf 68727329366109) (lf 131953073193006)) (node (lf 6715398561535624495238) (lf 2007253) (lf 3391803) (lf 15436914790))) (node (node (lf 9597722763) (lf 1499191) (lf 1892455) (lf 3408255)) (node (lf 14161436819) (lf 12027628456416746422278) (lf 13577380161132188991536) (lf 102265185058846)) (node (lf 87421577519247) (lf 114363102445710) (lf 8657969249) (lf 138550679928886)) (node (lf 32438747488267) (lf 16711950537) (lf 3408207) (lf 133056611369066))) (node (node (lf 25840603766799) (lf 136351657033880) (lf 62129454243913) (lf 9664503824)) (node (lf 10671562903) (lf 13490512009) (lf 1666395090623021106) (lf 12215148598)) (node (lf 319523) (lf 114912858316945) (lf 3408153) (lf 1876035)) (node (lf 8633913991695749628042) (lf 8389369941) (lf 3490145) (lf 8633913991695749628042)))) (node (node (node (lf 1335435) (lf 96218677297294) (lf 6510338079) (lf 3285391)) (node (lf 113810124955787) (lf 4228341807) (lf 1630361895557480490) (lf 126454038577176)) (node (lf 3959660571) (lf 7315497035) (lf 206716776947816) (lf 16912449571)) (node (lf 56628540203047) (lf 12470512450370236071954) (lf 3457327) (lf 131955220676686))) (node (node (lf 13355901063) (lf 32439284424723) (lf 8634112179769926238370) (lf 3473785)) (node (lf 1204243) (lf 1679555) (lf 132507057873101) (lf 10469810204)) (node (lf 10478164982626875817996) (lf 44535523106831) (lf 1711438235534458972) (lf 102266795671606)) (node (lf 3288670247) (lf 14094483606) (lf 3522875) (lf 16241279077))) (node (node (lf 13624270987) (lf 1396149973036711958) (lf 1612345848116068390) (lf 3539327)) (node (lf 116558434312338) (lf 13490512007) (lf 132506990739664) (lf 123155906297886)) (node (lf 87421510402190) (lf 62127843434573) (lf 3227907) (lf 123157785346106)) (node (lf 90067113590792198824411146) (lf 6241804315) (lf 3293523) (lf 136355548954736))) (node (node (lf 43432789794827) (lf 1414164371814629402) (lf 66528037642313) (lf 131951059927056)) (node (lf 10671546515) (lf 1908937) (lf 133605898215603) (lf 1335363)) (node (lf 1368227) (lf 123709085573265) (lf 3522845) (lf 15436636262)) (node (lf 7315267629) (lf 53332555767837) (lf 3309923) (lf 7315267629)))) (node (node (node (lf 873787397950750854) (lf 96218677297294) (lf 1843297) (lf 3457393)) (node (lf 113811198697607) (lf 4228243487) (lf 1062978719843958954) (lf 136349643374616)) (node (lf 3959644179) (lf 7315496973) (lf 2072819) (lf 11677491246)) (node (lf 88859811120682653817520134) (lf 1089987672217763986) (lf 3309875) (lf 15033213024))) (node (node (lf 92919001391241) (lf 92487031301390908245950482) (lf 827491) (lf 3219847)) (node (lf 3422773267) (lf 1876169) (lf 139104396091565) (lf 131951865233436)) (node (lf 990878240020267148) (lf 12322848423588720590862) (lf 1056831) (lf 123157516910646)) (node (lf 15637749927) (lf 1843401) (lf 3195205) (lf 16912449637))) (node (node (lf 7453250302387237781643) (lf 12282290327) (lf 127008828350631) (lf 9663963152)) (node (lf 17044108140551) (lf 15503777927) (lf 132506990739664) (lf 128653464518686)) (node (lf 18144022437905) (lf 53331750412305) (lf 3449251) (lf 128655343566906)) (node (lf 129204361732267) (lf 1558297154291384346) (lf 3473755) (lf 138555109113976))) (node (node (lf 43433863536647) (lf 12550758555) (lf 132506789404873) (lf 85772107743256)) (node (lf 12282224791) (lf 5302231115) (lf 66528306159701) (lf 15033172003)) (node (lf 10773348927599370633250) (lf 132505178579089) (lf 3490079) (lf 16107724912)) (node (lf 15906218155) (lf 139103322218709) (lf 3457383) (lf 15906218155))))) (node (node (node (node (lf 286727) (lf 26941189349391) (lf 1135030266232471756) (lf 3391851)) (node (lf 87420906365063) (lf 2072763) (lf 9150666052578913616040) (lf 102264782405656)) (node (lf 1261025489527685128) (lf 7181262859) (lf 68727597867061) (lf 15704342563)) (node (lf 1876141) (lf 8855446076609906966728) (lf 3162407) (lf 16912449603))) (node (node (lf 4765048839) (lf 62125695688721) (lf 12987084341976316379168) (lf 3424627)) (node (lf 7600842271574514024582) (lf 811075) (lf 68726792478797) (lf 95667980976156)) (node (lf 102815008776339) (lf 15906513101) (lf 1925307) (lf 15369355310)) (node (lf 127005875364007) (lf 1745107) (lf 3473719) (lf 133055940280416))) (node (node (lf 2885902347) (lf 1089973376418857106) (lf 1908965) (lf 3539325)) (node (lf 14161207443) (lf 1630279) (lf 1974385) (lf 10940039198)) (node (lf 86441664369572614550798350) (lf 114363102478534) (lf 8658067553) (lf 131953610063926)) (node (lf 32438747504683) (lf 2039961) (lf 3293511) (lf 136354877866086))) (node (node (lf 112710479093899) (lf 1384601) (lf 127008761233574) (lf 13087408144)) (node (lf 87421443301523) (lf 14027399367) (lf 1666395641519816786) (lf 11677319203)) (node (lf 53328528777233) (lf 62128917192721) (lf 3178765) (lf 13825065027)) (node (lf 6862972516324592599178) (lf 6510321741) (lf 3408225) (lf 6862972516324592599178)))) (node (node (node (lf 1335431) (lf 11142112670088899641358) (lf 1135028616360984732) (lf 3260781)) (node (lf 113810124972175) (lf 16979959965) (lf 1630362445917470794) (lf 123155503644696)) (node (lf 32437673631771) (lf 1053954476615417994) (lf 1693423836756607080) (lf 16241680498)) (node (lf 56628003282983) (lf 7718215763) (lf 3359023) (lf 15369617486))) (node (node (lf 11208351879) (lf 63225610018867) (lf 63229100089443) (lf 3408249)) (node (lf 114358941237388) (lf 1859779) (lf 110016382146554406048989228) (lf 13087506460)) (node (lf 837755303000948874) (lf 8707854109071898132620) (lf 14020102025498824900700) (lf 133052584837166)) (node (lf 8486285992611741450374) (lf 1728711) (lf 3440955) (lf 15704342629))) (node (node (lf 10403029131) (lf 34638307680295) (lf 57731273482311) (lf 3441023)) (node (lf 15944596496403) (lf 12027736542807803314182) (lf 13577380161132188794928) (lf 10603749406)) (node (lf 10671571094) (lf 113813011087502) (lf 3162371) (lf 12482797626)) (node (lf 58827831894059) (lf 15101141145) (lf 3457359) (lf 136355146301546))) (node (node (lf 43432789811215) (lf 1531963) (lf 62129454243881) (lf 15369109520)) (node (lf 10268893319) (lf 1712329) (lf 16309313747) (lf 12482723875)) (node (lf 352291) (lf 123709085573321) (lf 3522841) (lf 1597541)) (node (lf 1417261) (lf 8389369933) (lf 3514795) (lf 1417261)))) (node (node (node (lf 1597579) (lf 11745444006) (lf 778319) (lf 3375473)) (node (lf 113811198697611) (lf 4228341791) (lf 15906726059) (lf 128653061865496)) (node (lf 2080595987) (lf 6241787981) (lf 16712114409) (lf 16912769148)) (node (lf 56628003266567) (lf 16309199059) (lf 3506479) (lf 133054732320846))) (node (node (lf 13356032135) (lf 63225878470707) (lf 8929260084949279064226) (lf 3506553)) (node (lf 3422724115) (lf 1745091) (lf 132507057873069) (lf 15369207836)) (node (lf 10537361549) (lf 43435743043599) (lf 16980484317) (lf 12214362166)) (node (lf 7046766631) (lf 1843413) (lf 3350935) (lf 16242221170))) (node (node (lf 11476885643) (lf 1396149973036613654) (lf 1612345298024710182) (lf 83572547584016)) (node (lf 1237015) (lf 15503843527) (lf 16175169768) (lf 10604027934)) (node (lf 18144022470681) (lf 53331750412361) (lf 3293443) (lf 12483076154)) (node (lf 90068884532266470469812234) (lf 6241738779) (lf 3359067) (lf 138554572243056))) (node (node (lf 43433863536651) (lf 1414164371814563866) (lf 66528037642281) (lf 133050571571216)) (node (lf 12282159251) (lf 1646729) (lf 1099011914909499570) (lf 1597603)) (node (lf 1400995) (lf 132505178595473) (lf 3359007) (lf 15704342595)) (node (lf 7315234829) (lf 68725987057741) (lf 3342691) (lf 7315234829)))) (node (node (node (lf 1105927) (lf 26941189365777) (lf 12987084341976450695248) (lf 3482023)) (node (lf 113811198828687) (lf 1597507) (lf 1941613) (lf 138548666662936)) (node (lf 3959644171) (lf 14027432139) (lf 2072811) (lf 13087653934)) (node (lf 100617059377319) (lf 1744981) (lf 3326259) (lf 15369764960))) (node (node (lf 900812294652502150) (lf 102816619585683) (lf 860261) (lf 3375485)) (node (lf 5570256915) (lf 1745101) (lf 9298240007368016167084) (lf 133051376877596)) (node (lf 1302559) (lf 12322848423038629232654) (lf 778303) (lf 12214640694)) (node (lf 1384585) (lf 2040033) (lf 3227973) (lf 16913309820))) (node (node (lf 15944059559947) (lf 100617260679318) (lf 127558852821190) (lf 10939924496)) (node (lf 30238650343447) (lf 8486430125394151096454) (lf 1990771) (lf 131951999451166)) (node (lf 53328528793625) (lf 62127843434513) (lf 3482023) (lf 131953878499386)) (node (lf 129204227498123) (lf 1558297154291318810) (lf 3490139) (lf 129204227498123))) (node (node (lf 43433863667727) (lf 1532075) (lf 132506789404841) (lf 86871619387416)) (node (lf 12282159239) (lf 58829174317131) (lf 66528306159669) (lf 15033720928)) (node (lf 1384611) (lf 132506252353737) (lf 3522847) (lf 16241279043)) (node (lf 1417357) (lf 123709890928797) (lf 3178857) (lf 1417357))))) (node (node (node (node (lf 9518817198302440800262) (lf 25841409253391) (lf 1008927826794610844) (lf 3457387)) (node (lf 96216999387271) (lf 1417373) (lf 1925227) (lf 10201096216)) (node (lf 10268893333) (lf 99740291179273090748661770) (lf 112434528969722038816768052) (lf 15704809578)) (node (lf 125355869667490) (lf 8855378520966094717072) (lf 3211559) (lf 16913031292))) (node (node (lf 9597689991) (lf 62125695672337) (lf 15101305041) (lf 3342709)) (node (lf 1187857) (lf 1630403) (lf 68726792478765) (lf 100066027552796)) (node (lf 102815008776331) (lf 14027432077) (lf 138554707361978) (lf 126455514972206)) (node (lf 127005338427527) (lf 14832804051) (lf 3522871) (lf 136354475212896))) (node (node (lf 5033385995) (lf 7852171315) (lf 1941733) (lf 3359103)) (node (lf 12013756563) (lf 56630151028807) (lf 62129722695729) (lf 95668115193886)) (node (lf 86441664369572614550765582) (lf 936862535504150670) (lf 8658034801) (lf 133053121708086)) (node (lf 58827026571307) (lf 16711950549) (lf 3342667) (lf 138553901154406))) (node (node (lf 112711552868493) (lf 2039977) (lf 1908841) (lf 113259361976336)) (node (lf 10268893331) (lf 1646791) (lf 1666395641519816754) (lf 11678277678)) (node (lf 53328528744465) (lf 123709085573325) (lf 3244301) (lf 13826023502)) (node (lf 8633913991695816810658) (lf 8389402717) (lf 3440993) (lf 8633913991695816810658)))) (node (node (node (lf 1597575) (lf 11142112669538808283150) (lf 794719) (lf 3309933)) (node (lf 113811198713999) (lf 138550948757660) (lf 1630362445917470762) (lf 10201374744)) (node (lf 2080612379) (lf 1679437) (lf 1693423836756607080) (lf 16643981347)) (node (lf 56628540153895) (lf 63227623530515) (lf 3408175) (lf 126457662455886))) (node (node (lf 13355835527) (lf 63225878454323) (lf 106994141352965631956762658) (lf 3424633)) (node (lf 114358941237384) (lf 11953940565911115726914) (lf 110016824881924623227781164) (lf 113260167282716)) (node (lf 1286173) (lf 1695823) (lf 1711438235534524524) (lf 136351119769646)) (node (lf 8486322021408760414342) (lf 1728663) (lf 3473723) (lf 15705350250))) (node (node (lf 10403045515) (lf 30239992635415) (lf 1612345848116297798) (lf 3473791)) (node (lf 29139004497941) (lf 13893181639) (lf 13577380161131920359472) (lf 13087522846)) (node (lf 10671571086) (lf 1712209) (lf 3187075) (lf 13087752250)) (node (lf 58827026554891) (lf 1117015867118911640) (lf 3490127) (lf 138554169589866))) (node (node (lf 43433863553039) (lf 32439015923739) (lf 66527500755017) (lf 126453501706256)) (node (lf 12282175639) (lf 15638077641) (lf 16309313715) (lf 12483584058)) (node (lf 417827) (lf 132505178595529) (lf 3391773) (lf 1876163)) (node (lf 3288703019) (lf 8389369885) (lf 3539297) (lf 3288703019)))) (node (node (node (lf 1335443) (lf 11745443982) (lf 778271) (lf 3408241)) (node (lf 96217938911367) (lf 4228309039) (lf 15772442827) (lf 131951596797976)) (node (lf 2080595979) (lf 7315529805) (lf 2040053) (lf 100067235512366)) (node (lf 56628540137479) (lf 14295916691) (lf 3522863) (lf 136353267253326))) (node (node (lf 13745036271623) (lf 63225610002451) (lf 8929278099347788546210) (lf 3539321)) (node (lf 3422740499) (lf 1679561) (lf 130307900154029) (lf 126454307012636)) (node (lf 14832345243) (lf 12322848423588720623686) (lf 2072813) (lf 13087719478)) (node (lf 7046832169) (lf 2040021) (lf 3547567) (lf 16643981413))) (node (node (lf 13624369291) (lf 11437260579116744491030) (lf 128108608643239) (lf 85771570872336)) (node (lf 17044108140563) (lf 13893165191) (lf 16175169744) (lf 15369224222)) (node (lf 18144022470673) (lf 62127843434569) (lf 3326211) (lf 15369453626)) (node (lf 102816082665643) (lf 5570650139) (lf 3391835) (lf 136355683172466))) (node (node (lf 25840603750407) (lf 11584834533905444192282) (lf 108807751488355205353373736) (lf 136349106503696)) (node (lf 100615985488007) (lf 15638012041) (lf 2007157) (lf 13825064995)) (node (lf 1466531) (lf 132506252353741) (lf 3408159) (lf 15705071722)) (node (lf 1417387) (lf 53332555702301) (lf 3359079) (lf 1417387)))) (node (node (node (lf 2617368583) (lf 62125695688749) (lf 12987084341976450695200) (lf 3506545)) (node (lf 6420178585566483398790) (lf 581699) (lf 68727060930667) (lf 86871887822876)) (node (lf 87421711769747) (lf 14832738507) (lf 2072763) (lf 113261375242286)) (node (lf 96218610196615) (lf 6241820755) (lf 3359031) (lf 126458870415456))) (node (node (lf 1138699) (lf 133603213631667) (lf 893029) (lf 3391869)) (node (lf 5570453523) (lf 1876173) (lf 8855504637150434525356) (lf 136349911810076)) (node (lf 18144022454295) (lf 114912858300615) (lf 210015311609918) (lf 15369420854)) (node (lf 1908905) (lf 1843353) (lf 3293509) (lf 128658296356966))) (node (node (lf 24740957921293) (lf 1499305) (lf 127558852821158) (lf 95667175669776)) (node (lf 30238247673863) (lf 1646665) (lf 64329148555347) (lf 133051511095326)) (node (lf 53328528793617) (lf 62128917192781) (lf 3514795) (lf 133053390143546)) (node (lf 102816082649227) (lf 1558297153620230170) (lf 3539291) (lf 102816082649227))) (node (node (lf 81605370723237347941498886) (lf 12550824091) (lf 136904835915945) (lf 10939990040)) (node (lf 6715326495144419672198) (lf 7181295691) (lf 68727329415253) (lf 1335397)) (node (lf 1417379) (lf 123709085524113) (lf 3178789) (lf 16241942642)) (node (lf 1941677) (lf 139103322218701) (lf 3309929) (lf 1941677))))) (node (node (node (node (lf 1138823) (lf 11142112670088899674150) (lf 1135030266232471708) (lf 3178861)) (node (lf 113809185431687) (lf 2072749) (lf 59930565173323) (lf 13087473688)) (node (lf 1253513) (lf 129206509478091) (lf 1135043461982748884) (lf 16107462768)) (node (lf 1368103) (lf 8855446076609772716176) (lf 3309867) (lf 123159127523406))) (node (node (lf 13355786375) (lf 1466419) (lf 15101296848) (lf 3252619)) (node (lf 114908697059469) (lf 1663171) (lf 68727060930637) (lf 102265050841116)) (node (lf 837756402579759250) (lf 15906611405) (lf 2072701) (lf 128654538260526)) (node (lf 127005875298439) (lf 1810645) (lf 3359035) (lf 138553498501216))) (node (node (lf 5033517067) (lf 7852171285) (lf 2007269) (lf 3383707)) (node (lf 14161240211) (lf 56630151012359) (lf 13577380161132188991568) (lf 100066161770526)) (node (lf 86441664369572064459407374) (lf 114363102478478) (lf 8658034785) (lf 136351656640566)) (node (lf 58827831877675) (lf 15101239449) (lf 3359055) (lf 131957099724906))) (node (node (lf 1171471) (lf 2039961) (lf 66528037642343) (lf 123154966773776)) (node (lf 87421443301511) (lf 15638012103) (lf 1666395641519685682) (lf 12214255651)) (node (lf 1335331) (lf 132505178595533) (lf 3244303) (lf 15033983072)) (node (lf 8633913990596238000266) (lf 6510321693) (lf 3473761) (lf 8633913990596238000266)))) (node (node (node (lf 1204363) (lf 96218744414351) (lf 6510338127) (lf 3342701)) (node (lf 96217938911371) (lf 4228341815) (lf 1630362445917274154) (lf 15369175064)) (node (lf 1946378259) (lf 5436448843) (lf 206716776947828) (lf 16644333688)) (node (lf 30239724199943) (lf 7718199315) (lf 3440943) (lf 128656685744206))) (node (node (lf 11208417415) (lf 63225475784723) (lf 133606435250403) (lf 3449251)) (node (lf 114358941221000) (lf 1646787) (lf 139104396091627) (lf 123155772080156)) (node (lf 10478164982626875818004) (lf 44535523139599) (lf 1711438235534524508) (lf 138550143057966)) (node (lf 1384489) (lf 1630359) (lf 3506491) (lf 16108003440))) (node (node (lf 11476787339) (lf 1396149973036711974) (lf 1612345848116297766) (lf 3506559)) (node (lf 46731190542357) (lf 15503794375) (lf 132507057856721) (lf 113260301500446)) (node (lf 10671538318) (lf 53331750412365) (lf 3195139) (lf 113262180548666)) (node (lf 58827831861259) (lf 6241804363) (lf 3162451) (lf 133057014022256))) (node (node (lf 25840603750411) (lf 1414164371814629418) (lf 66527500754985) (lf 128652524994576)) (node (lf 100615985488019) (lf 14027399305) (lf 16309182643) (lf 1597475)) (node (lf 811043) (lf 132506252353743) (lf 3490077) (lf 15435874371)) (node (lf 7315234859) (lf 68725987057749) (lf 3162467) (lf 7315234859)))) (node (node (node (lf 1597587) (lf 11745411214) (lf 6375989279) (lf 3441009)) (node (lf 113810124955783) (lf 4228309023) (lf 15772442795) (lf 133051108442136)) (node (lf 3959676955) (lf 7315628109) (lf 2040041) (lf 102266258800686)) (node (lf 88859811084653856798556166) (lf 16309182611) (lf 3277107) (lf 138552290541646))) (node (node (lf 40133852274697) (lf 63225878437907) (lf 1876069) (lf 3187075)) (node (lf 5570224147) (lf 1745097) (lf 139104396091597) (lf 128653330300956)) (node (lf 14832345229) (lf 12322848423588720623630) (lf 1056863) (lf 113261912113206)) (node (lf 1384615) (lf 1745049) (lf 3178821) (lf 16644874360))) (node (node (lf 13624500363) (lf 12282388647) (lf 128108608413863) (lf 86871082516496)) (node (lf 30238247673875) (lf 127007486173319) (lf 16175136976) (lf 126454441230366)) (node (lf 53328528793629) (lf 62128917192783) (lf 3350935) (lf 126456320278586)) (node (lf 96218878664843) (lf 1558297154291384394) (lf 3440987) (lf 138554706460786))) (node (node (lf 43432789794823) (lf 1532083) (lf 136905372803303) (lf 138548129792016)) (node (lf 10671546503) (lf 1663051) (lf 68727597867123) (lf 13825761358)) (node (lf 1859747) (lf 123709085556881) (lf 3473695) (lf 16107044931)) (node (lf 11611234445) (lf 68725987057693) (lf 3424615) (lf 11611234445)))) (node (node (node (lf 4764852231) (lf 26941189333009) (lf 106390194929471084095471648) (lf 3359091)) (node (lf 7600770206283894702214) (lf 614467) (lf 62129722712141) (lf 10469269532)) (node (lf 87421711769739) (lf 15906480331) (lf 1990891) (lf 123156980039726)) (node (lf 127005338443943) (lf 7852433491) (lf 3408183) (lf 128657893703776))) (node (node (lf 2885787659) (lf 133602945163411) (lf 958565) (lf 3416479)) (node (lf 10134659219) (lf 1876181) (lf 9298226494919463764140) (lf 138548935098396)) (node (lf 17044242358287) (lf 114912858267791) (lf 8658067577) (lf 126456051843126)) (node (lf 15637749897) (lf 2040009) (lf 3342661) (lf 131956831289446))) (node (node (lf 9887797121270329483274) (lf 1499289) (lf 1044962122311188646) (lf 100065222246416)) (node (lf 30238650327059) (lf 5436416071) (lf 64329148424243) (lf 136350046027806)) (node (lf 18143888220177) (lf 62128917192777) (lf 3547567) (lf 136351925076026)) (node (lf 129205167055019) (lf 1810525) (lf 3318163) (lf 129205167055019))) (node (node (lf 87420906365067) (lf 1532077) (lf 136905372803241) (lf 95667712540696)) (node (lf 1253401) (lf 5302214667) (lf 68727329415221) (lf 1876131)) (node (lf 1417385) (lf 132505178546321) (lf 3309861) (lf 16643981379)) (node (lf 15906218125) (lf 123709890863261) (lf 3342697) (lf 15906218125))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f6e33382230e3d 0x1f761ab840f0669 0xd1a3efc2eb0581 0x17d2171c34b05c6) (w 0x191c2b945f58c8e 0x163e317858e8ae7 0x185a3f0c62f0c59 0x1d4230bc62d0c5e)) (q (w 0x10bc22d47e3822e 0x162e323858a8fcb 0x1f9e316862f0bc9 0x119c28547e98842) (w 0x15ce2b985e08fd7 0x191429e47ed828a 0x191c31447ef8ac2 0x1fce32385e08fe3))) (q (q (w 0x17843fac6470c89 0x1fe621087f78a7a 0x169a3fdc5f50c51 0x177c2bf45a78c8e) (w 0x1ff615681790b7a 0x114c3ffc55b0bf1 0x1fd63fa86289003 0x1fc42ce48038a7a)) (q (w 0x20160dc84828fe3 0xd24403c31b0fbd 0x191432386129013 0x15ee2af857a9017) (w 0x184a406c191040d 0xf9c35c480f8b16 0x193e327853c9023 0x15da409c5790aba)))) (q (q (q (w 0x108240ac5910c36 0x50a40bc36302ca 0x20241a54819822e 0x103420a86d09013) (w 0x20760e582089037 0x120240fc0f902a1 0xd0a410c2e708ae 0x140c29648238612)) (q (w 0x11cc26448258a7e 0x185c26448278442 0x20a624e84670a22 0xa5c0ad80db0289) (w 0x20b60d1845c9057 0x53a417c0e90295 0x20bc362483181d2 0x20d604d814c9067))) (q (q (w 0x20de38a809b0e6d 0x1cd4374808f0031 0x158431d48398e2a 0x20ee14486e08ac3) (w 0x172a41ec5eb0bd1 0x20fe32685cb8c36 0x164c2e6c5eb0b99 0x210e2ac85a09083)) (q (w 0x174a422c28f0d91 0x211e2f085d38c8e 0x16a2424c55d0b5d 0x21362ba884b8c7e) (w 0x18ea424c8490bb5 0x1e1400c484f8ba6 0x1d9c00c48518e26 0x1bb400c48538df6))))) (q (q (q (q (w 0x47408f88558e9a 0x2166169834290af 0x1564325c64b0a79 0xff41fc82c090b7) (w 0x217e131818490bb 0x1642430c1a30425 0x2443c348638ab6 0x162c31d486590a6)) (q (w 0x4a400781268b17 0x4a61b282c0824f 0x167237fc6ff0031 0x1ba400c459d8c8e) (w 0x186c32648678e6a 0x164629e859110d3 0x157c2ca486b8416 0x852436c20b0b2b))) (q (q (w 0x18fc31e486f83ae 0x21ce2ae857890e3 0x49443ac0910299 0x1ba413f885e90ef) (w 0x85242fc7310e7a 0x21dc00c48798136 0x1ba639a86e90e6e 0x15e4105855d0b25)) (q (w 0x15e62db82ac8abb 0x164e3dd87130309 0x1d84389c2870309 0x1bb613186ed0eaa) (w 0x155e0bc85570b01 0x52a2c0c08f0299 0x21f6091887b81c6 0x21fe0b8817504b5)))) (q (q (q (w 0x220615282a90761 0x167a441c09b02a1 0x15842e348859096 0x171e32385c68ac3) (w 0x222619c88878bc2 0x1b82445c63f0ba9 0xb4c1a4488d8a7e 0x22462708452911f)) (q (w 0x224e3cb836f0fa5 0x1e9244ac5cb0aed 0x1e9244bc5430a7e 0x118244cc5450a92) (w 0x1d1a44dc19f08f6 0x1e9a44ec7390a8e 0x1bee37d879b0e26 0x2722c7c58f0b41))) (q (q (w 0x1c4e1a4834300a2 0xd0c153831d0581 0x22861b2889f884e 0x228e36282930e2d) (w 0x228c14c82910d91 0xa9415584629147 0x229e20a86de914b 0x22a6372871b0031)) (q (w 0x21fe440887f0031 0x1bde3b286f70031 0x1b74455c42b0db1 0x22be215879e915b) (w 0x1f0a458c10d0d5d 0x852459c79d0a8e 0x12d424c48b583ba 0x6aa25ac30703b2)))))) (q (q (q (q (q (w 0xbb424041ab82e2 0x51245bc4d509a6 0x151c3e848b99026 0x135a44cc8990f42) (w 0x186245dc2eb05e2 0xfb43d3455b8ab6 0xc8c26046198d5e 0x191c30048bd888a)) (q (w 0x131c30b85108c03 0x22fe16b83488c2f 0x9a2460c1cb04e5 0x18bc31148c382fe) (w 0x134c19084be8c47 0x191c30f48c589ae 0x191e24d84d28c3f 0x135c2698323097d))) (q (q (w 0x1442463c181037a 0x156432048c98c52 0x622acc62d0a5e 0x12fa316c0f701e2) (w 0x119c30b48cb888a 0x18aa30bc537093a 0x163c10648cd90e2 0x233e20987868b1f)) (q (w 0x15f4468c6370a95 0x734469c179000a 0x13e428748d5838a 0x1b24045866091af) (w 0x13dc36f48d98e9e 0x188631f862091b7 0x1b8246ec1cb0419 0x152c00248db91b6)))) (q (q (q (w 0x21c430a454b8a9a 0x94c3f885108a9b 0x16a431f858c8c2b 0x1d7c0e5872c8b1b) (w 0x233e20688ce91bf 0x9d2470c36d0581 0x832471c53b0466 0x157c2d848e58322)) (q (w 0x16c60c884528abf 0x10ce0bb84410865 0x53a473c5a70c75 0xfdc29548e9812e) (w 0x23b607b885291d7 0x1442477c7e70a21 0x221412748f188ce 0x23d611984e891e7))) (q (q (w 0x23de029804f0299 0x9ba472c53b11c9 0x186c3024885910a 0x85230dc5ad0c0b) (w 0x8cc13848f983ea 0x23f60e5848e91f7 0x186e247861b04e5 0x167c301c63f0c05)) (q (w 0x24062af826e91ff 0x2192407c80f0411 0x233c1968097081a 0x24160c8824e9207) (w 0x241e091840d0ea1 0x1e72484c49b09a1 0x18dc2e7490b881a 0x1e5a486c5b70b9f))))) (q (q (q (q (w 0x26c454490f89ee 0x11942884911812e 0x245617980ae9227 0x94a48bc53711e1) (w 0x12742984919830e 0x24761d982c09237 0x132a48fc3b1059a 0x18bc2fb4921893a)) (q (w 0x18be0db81aa8bef 0x532491c2d30695 0xcc1d8492580a6 0xe9c1604927805e) (w 0x24ae04d83469253 0x24b61d983b90581 0xb02497c2d50761 0x1fec22749318792))) (q (q (w 0x21b643686349267 0x172249ac0c70295 0x123a2d4c5a90c7e 0xdac09449378c0a) (w 0x8242c585308253 0x14ec29b81cb093a 0xdc4045834486d7 0x22f60fe88bc8b17)) (q (w 0xd0a49cc09b0695 0x21b448b493b86de 0x6a2436c53b0322 0x1dc4452845b0372) (w 0xeec39a878110da 0xa94379888101f2 0x4c00b88a90556 0x88c1a58067001a)))) (q (q (q (w 0x24e4454893b0ef2 0x5c152858b0cc6 0x96a2c5c00d0026 0x19f400c486d8c5e) (w 0xa9c2c5467d8d0e 0x245e209878a8b17 0x16da49ec07f0155 0x16de156800511a2)) (q (w 0x33c0658037006a 0xd60af81010206 0xde114823111a5 0x62067c4130f29) (w 0x104c37b410182f6 0x5ee1bd82c08207 0x1cda1bdc07f0299 0x104c34448d18826))) (q (q (w 0x2506060814e927f 0xbac2134943829a 0x251e1f68530928b 0x1022218c4410861) (w 0x1082203c4070576 0x2440a7440986c6 0x18762f5861c9293 0x197a4a5c2e50761)) (q (w 0x253e38a894d80d2 0x5042b9c5730839 0x254e22c843292a3 0x109a4aac63f0ae9) (w 0x1fd4287495786ee 0x256627b87f58a7a 0x19224adc7f70839 0x14f41eb895d9116))))))) (q (q (q (q (q (q (w 0x10342a183e512bf 0xbe417f85b692c3 0x12fe19384be85ff 0x258e248826d09d1) (w 0xd5c19b88870835 0x259e24e848a92cb 0x9e01382e90075 0x11dc26b42e98376)) (q (w 0x45c149814092d3 0x25ac4aa85d492d7 0xb022eac11707b6 0x24c24aac3cb078e) (w 0xdd40bd43c5878a 0xbf408683da82f7 0xb0419184989263 0x5024b6c2eb100e))) (q (q (w 0x14424b7c2930216 0x19e23f4c4670fd2 0xea4b8c65302aa 0x9605780ab004a) (w 0xf6a4b9c2d30761 0xac389497587ca 0x1341a347138692 0x211c20e497780aa)) (q (w 0x16cc2e2497987b2 0xc1600283050aaa 0x131a2e2c61d0bd1 0x1682234c46906be) (w 0x5022d0c25110b6 0x47c35145e99026 0x18760ad81610d8a 0x19fa42dc3530841)))) (q (q (q (w 0x192429e497b82b6 0x25fe1f2895a92fb 0x192631e863f0c91 0x260e29589818a7a) (w 0x14b22dfc5bf0559 0xa5c38a49858c76 0x14f443485f8930f 0x17e63948467089a)) (q (w 0x119c22687fb0a21 0x19143f9841a8ff7 0x14f432485308c8b 0x1fce2af86508c93) (w 0x14c2434c53d04ea 0x16d42d2498991ce 0xd1c01683428b4b 0x14c24c6c36f1317))) (q (q (w 0x95231ec63f0c7a 0x200c3f5498f8b4a 0xa5c11e87149007 0xc9c213423d9146) (w 0x202e405853c9323 0xab24c9c4670899 0x153429545bb8b76 0x2014231454d898e)) (q (w 0xb40a7480588b6 0x25ec36249958762 0x6431680e512f7 0x9d2072c71b0dca) (w 0x1464397462d822e 0x265e1a684268dcb 0xf324ccc11707b5 0xab2076c3b101da))))) (q (q (q (q (w 0x6cc23a45bd8b7a 0x14f20d9c44d08a6 0x243415646458c8a 0x266e4448420921b) (w 0x14f22edc5eb0bb5 0x200c39447f38fe6 0x17e62fc8724933b 0x1b124cec99d0e49)) (q (w 0xa3c38b423d847a 0xe1e0458386933f 0x1b123f9c7f304e1 0x5fc45b4987930e) (w 0x268e3fb841e9343 0x257629e895d07b1 0x53a4d2c3a7084d 0x26a60a589a7809a))) (q (q (w 0x1c524d5c06b1171 0x20fc29e49ad84c2 0x10ce1558432907f 0x10c24a9c2a512a5) (w 0x5d4121443182ee 0x6a60b881a88487 0xe6221ac1770869 0x5cc0f143998552)) (q (w 0x7960b981e483c7 0x6b20f3c17303cd 0x110c41041ad82e2 0xb6e15282da9043) (w 0x141a120c1750481 0x5cc0f44447888e 0xc2e153830a83d3 0x201a25ec4450979)))) (q (q (q (w 0x110c2414507854e 0x130622284c08907 0x120225dc4450975 0x240c40d44818886) (w 0x240e0488910900f 0xb2a488c5450fd5 0x5ac0e942cb853a 0x11d621d847483a7)) (q (w 0x8e2282c43f0a09 0x10f4256423982da 0x12ae21e84aa895b 0x7421c8c2a10721) (w 0x5a40cc41d182d6 0x65e0b481968333 0x10b2164c29d0591 0x97c42f442d82de))) (q (q (w 0x1046208882a90bf 0x25aa415c5470a1d 0x10344ba496b882a 0x205e2a4881692eb) (w 0x1022413c545104d 0x15244b244098a92 0xc1614f830492cb 0x235248fc881123d)) (q (w 0xa7c17f48d582d6 0x25fe206897e85ff 0x22824bcc40d12f1 0x151c3f448a1856a) (w 0x154e2a980048fd3 0x122aac5550009 0x1544002454f8a9e 0x15462be8178800b)))))) (q (q (q (q (q (w 0xab20bcc57f02f1 0x194429e42ad8b72 0x14f6326853c8afb 0x15ba2b6c63f0ad9) (w 0x16d42b5456f8bd6 0x15c62da85708ad7 0x160a2bfc6370bdd 0x18e42a745838c6e)) (q (w 0xab631c82ac8a9f 0x16ea002c6270009 0x184430545b58c4e 0x16ee2ef85c28b73) (w 0x154a2e1c5df0ba1 0x177c2de45538bbe 0x16262d985888b7b 0x15522cdc5b30b35))) (q (q (w 0x5c400c45558b66 0x5de0bb801882e3 0x620b3c1670031 0x5d400c417382e6) (w 0x5f60be801882eb 0x622d9c6f10031 0x1b0c00c45d18dfa 0x17ae38080188bbf)) (q (w 0x622f7c70b0031 0x1a8400c460b8e0e 0x189e38780188c23 0x6231bc7050031) (w 0x2c0c240198cb6 0x4600881848017 0x61200ac0150309 0xa8c21641858de6)))) (q (q (q (w 0x1db437f442d8872 0x18e615584308873 0x208221ac4410869 0xaac0bb463f8372) (w 0x59e377816682ef 0x17422d9c29b0b65 0x1db40c245d18ed6 0x177e36685de830b)) (q (w 0x17ba2f5c7710bd5 0x1de430545ef8efa 0x184635586108c17 0x18da313c7810c4d) (w 0x198c00c46378eea 0x193614888c08033 0x1752328c40f12c9 0x150c4bf45d5882a))) (q (q (w 0x1a8615e88a08cb7 0x119c263849d0dc9 0x1722361c51f0e4e 0x120426b45c99116) (w 0x1354378c8cb02fe 0x1bf614789ac8de7 0x1c5237fc11104e1 0x8f4380c28f01f2)) (q (w 0x1c6c391891c8e0b 0x240c01682da8e0f 0x8fc382814f0762 0x8f438b828f0e2a) (w 0x1c6c21884f30a42 0x52c451423d8a3e 0x30e06180c70a42 0x1c54454802b04b5))))) (q (q (q (q (w 0x53c147814b009a 0x148427787171146 0x30e11e80c3075a 0x8f6008800b02e9) (w 0xd341ba86c30e51 0x1a8c1ff84270d87 0x25f42ad884b0dfe 0x31448147058a7a)) (q (w 0x227c1d7814f0296 0x105438e86c506ca 0xaec39187050826 0x13cc2908717044e) (w 0x147c383871b0862 0x1a8a218c7250186 0xf7c1ff83d90222 0x156c2ed86c3084e))) (q (q (w 0xe24396853d0c9e 0x240c1d583488d87 0x1c741cb86c506ca 0x1c5c3618413082a) (w 0x1c9439684310a42 0x30e1dd80c30e0e 0x257a218c88b12f9 0xc9c26a46c385fa)) (q (w 0x1c2e29f86e48e0b 0x1c2c387c3bb0e59 0x111a061c0c30e17 0x30c38382bb0a32) (w 0x170c2cc40c38776 0x14ba2ccc2390722 0x202c26545c387be 0x208625b84d48edb)))) (q (q (q (w 0x53244ac8950285 0xc2a450c0670212 0xd241a188c180a2 0x259c302853c923b) (w 0xf6a4afc7270e52 0xfb40888531109e 0x25fe161880492cb 0x257c2e68429066a)) (q (w 0x5c24d6c7230c9e 0x96c026811d034e 0x5da4d7c14f0296 0x13b44d780f501de) (w 0x24c61f68930935f 0x52c09c80bf01a1 0x20fe41f833681a3 0x1c724d8c3ff12ad))) (q (q (w 0x26ce17b82fd10b2 0x4400a800b1151 0x225644a8336936b 0x2844dbc0090255) (w 0x26e60a7814b1352 0x2256035835b1129 0x1c9a4ddc3fd084d 0xc84061851f1366)) (q (w 0x1f8448984d6937b 0xf6c24e85d70e52 0xc844de86a312ca 0x147c39383df07fe) (w 0x42439685190e5e 0xa3c38a80f90296 0x148445187070e2e 0x4ac4d788049227)))))))) (q (q (q (q (q (q (q (w 0xd940508009005a 0x244c213895706ea 0x3e40a7814b009a 0x1c6c451828f0e2a) (w 0x1c5c38380c30e46 0x127432449138a42 0x26fe3938729135f 0xf6a4dec9bd0e0d)) (q (w 0x244c4de89c18862 0xffc351811107be 0x26f638385210e2e 0xd9438e82fd1359) (w 0x1c1c061834d06ea 0x1464397851f0e4e 0xeec4de84271226 0x26b624e89649227))) (q (q (w 0xec23b6c49d0ed9 0x240c07889bd872e 0x1b141b282d30692 0x240e20984150e3a) (w 0x244a4e1c2d90761 0x30e06187071206 0x30a481c53f0e1d 0x21c429740c38e16)) (q (w 0x244e1c782fe8e17 0xcd24e2c84f07b1 0x127417e852b0ac2 0x1c8c13289b48ac3) (w 0x19043f0850c938f 0x119c4e5c52f1393 0x273639484f70e4a 0x1c9c21a897f0ac1)))) (q (q (q (w 0x1cb427b87230e36 0x14ba2b0c7290e56 0x228a4bfc111138a 0x18ec3f787018e02) (w 0x25f24e2c7170a5e 0x121c295470b8e16 0x121e43883d709c6 0x2712380c7010e2d)) (q (w 0x1bf438b49c589ee 0x1bfc26f83d88dfb 0xac0b849cf8a5e 0x15662ac850e93a3) (w 0x18322fec5bd0bf9 0x53a306c4ab0b7a 0xfb44e249d38106 0x271628d85230e5e))) (q (q (w 0x1ff24eac0d3029d 0x131a253c4a9094e 0x12cc26944a99016 0xfb408889ce8ffb) (w 0x4341f683d89017 0x275e14088a2939f 0x41409c49d98276 0x1f8428741058296)) (q (w 0x13dc2e1c5c30c82 0x277626b872893b7 0x1cb406189db0e55 0xce416183b093b7) (w 0x53c4bf80670712 0x27142e387171146 0x14bc2b0863b0a46 0x13dc38e83ed139a))))) (q (q (q (q (w 0x1c522b0c72d0e56 0x25fe38b828f04be 0x1b144bf81210209 0xb41d8410593b2) (w 0x1c044ca88a892ff 0x474090811f0732 0x1a8c08289d701a2 0xd3419283750ac2)) (q (w 0xaec06189db084e 0xe641d841058e0e 0x1340508009005a 0x1c5407c814b029e) (w 0x1c5c4518377051e 0x1cbc1fe851d084e 0x1c1c15d80c3020a 0x1cac4ac872c820b))) (q (q (w 0x119c46445618186 0xcd416188050e4a 0x1ca432787ef0b9a 0x10d41a6837505fa) (w 0x1c6c28d84270e4e 0xff4061872d0e46 0x4142b0872f0e0e 0x7bc25641058e3a)) (q (w 0x26d22b0c4910916 0x24341c847018e46 0x265600f82ca921b 0x26d61ab83370fba) (w 0x2716232818708b9 0x1fd24e6c3570c89 0x16d4304856109ba 0x180c17e86c30716)))) (q (q (q (w 0xd3426a456192fa 0x13a24ecc41b13af 0x112c26349db8852 0x184c24589b50fba) (w 0x193c3f786030b9a 0x155c307444b92fa 0x193c41e89d88c1f 0x258e4b183dc93b3)) (q (w 0x258c1c5838f0b6d 0x131c248849f039e 0x1c94233842b058a 0xcdc161801f100a) (w 0x1c8c39483570fba 0x1cb437187190e42 0x17044ca449f85fa 0x277e1568337066a))) (q (q (w 0xf9c4f0c2890d45 0x156c24f853513b2 0x180c32785cd0a7a 0x222c38d84350c46) (w 0x146c393864b12fa 0x1464395851d0e2e 0xd4c1a78560893f 0x127c39745618836)) (q (w 0x278e27b870a893f 0x278a4f2c49d0a55 0x1cb424f89e787ca 0x27a628d8726893f) (w 0x279e39689e70e5e 0x133427d81b102f1 0x119c2158911089e 0xd5c22589b50942)))))) (q (q (q (q (q (w 0x156c32587e10bee 0x17044f382fd0a7a 0xf8c1f082ad0b7a 0x173424f82dd139a) (w 0x1b8c38c87210c9e 0x146c39741b18e5a 0x112e27b852e85bb 0x127e4be887105ba)) (q (w 0x128639784af13b1 0x142c29584651211 0x192c3f084a109ee 0x106c1a6897d10e2) (w 0x1582250c64f107a 0x20f4250872712b2 0x1cb438c87210c9e 0x27820d8c1b10e52))) (q (q (w 0xa2439744a182c2 0x6c41f283e70d46 0xcdc4ca83348363 0x158628f872a89f7) (w 0xb0429584b70e5d 0x1c8c38d839b073e 0xf0433f439b8936 0xe6c295872f0942)) (q (w 0xd4c1a7890d073e 0x20f41ed841b0176 0x193c4ad888b10e2 0x1c9c17e86c312fa) (w 0x1c64390849b0ac2 0x15860d885608737 0xe7c285846509b1 0xd341a9834f121a)))) (q (q (q (w 0x20f41ed841b0176 0x25f432787e11116 0x1c9c17e86c30c96 0x1c64390839b0ac2) (w 0x273439481b10e5a 0x1cac1f286e48737 0x25ea0d8c39b0362 0x39607280f701d6)) (q (w 0x17fa075c0fb1385 0x12bc26a439b8aae 0x1b9627b89e48ac3 0x243623182e708b9) (w 0x109a4bdc0d30761 0x26d61d9899582f6 0x4124e1c47909ad 0xee40d8871f065a))) (q (q (w 0x30a082c1b10e3e 0x59432e41b18772 0x534072867f00fe 0x20ce362814b1066) (w 0x6a24ecc0670299 0x278622e845b0066 0x69c121c24304b5 0xe8c28349e581ea)) (q (w 0xefc1da82c08a0f 0xe9c19087de876b 0x1f7e25884d0877f 0x74427f822d09c9) (w 0x1b8c39085890aae 0xfbc27e852a8b13 0x7b423585890b7e 0x11a424684c70996))))) (q (q (q (q (w 0xd5c24e830105f6 0x1c64390872912be 0x1fbc31d86130856 0x25f4301864b0c46) (w 0x188c27142fb8e4e 0x119422843018c96 0xadc15d870688d3 0x127426e854c89fb)) (q (w 0xbf4394895f06ae 0x1c9c39583e50d86 0x10c25185b68a57 0x124424582c7058a) (w 0x11dc392842b089a 0x17dc30189750a56 0x25f41c5838f0bb6 0x1c84361864f0c96))) (q (q (w 0x1cac08286e30e32 0x11941f2872705fa 0x1a8c14587008947 0xe3c2aa428b87ce) (w 0x16fc38b8963039e 0x1c841f183e10a3a 0x73e24886e30e32 0x135a295c38b1225)) (q (w 0x196c0b2865d06f2 0x11dc1da83c30cfe 0x1c8c38d89cd0e52 0xb742a6c3e5020a) (w 0x1b8e42383da8b13 0x2732423c2fd13d1 0x11dc23e87290516 0xa2e082854d0e5e)))) (q (q (q (w 0xcd4394834d09ad 0x173422d82c30fba 0x1c6c2c484350c9e 0x153439788470516) (w 0x12c426a428b8e3e 0x106c394834d076a 0x1c8c38d83e5139a 0x1fbc2f0871f020a)) (q (w 0x1286250841c8a9b 0x128216ec54d05b9 0x113416382c5039e 0x128c17e842b0e5e) (w 0x1c7c23282dd0e4e 0x17dc2ed87ef0bc2 0x25f4301864b0c46 0x1c9432783c30cfe))) (q (q (w 0x128e082872b0516 0x106c2a6c34d09b1 0x178438f83e505f6 0x122c24d84a30fde) (w 0x1cac4be86030856 0x1c9c17e828b0e4a 0x128438f42fb85ba 0xf0c33f87ef0bc2)) (q (w 0x128608282fb0e5e 0xbf416382c5039d 0x740e742c58856 0xcd419d845306a6) (w 0xbec39784a1058a 0xb7439382fd0856 0x176c2fb86230c06 0x193c325897d0b9a))))))) (q (q (q (q (q (q (w 0x1cac38f828b0e4a 0xa2e0bd87de839f 0x73e08283bb039d 0x20ca162c0db0281) (w 0x176c0ad89750212 0x1c9c17e864f0cb6 0x4141e1867f0a3e 0x1464397871f039e)) (q (w 0x4fc1ec42dd839e 0xb741e480c285f7 0x532061c105039e 0xd3432241058116) (w 0xb76169845a839f 0x187404580e5029d 0x59436288330cba 0xf0c33f895b02b6))) (q (q (w 0x128638f80c30e3a 0x128e078811d0295 0x162627f822b09c9 0x1284396849f0e55) (w 0x18760278346893f 0x175c322c7e10a21 0xaec076838907ae 0x144015830b0352)) (q (w 0x21641a489b305e2 0x119439384a10e5a 0xb7416984630372 0x1c7438d849f086a) (w 0x23bc20d40ed8186 0xd34232872d0e3e 0x10d416e80ed0942 0x1c6c061871d093e)))) (q (q (q (w 0x175e079897281db 0xb2232ec7e70839 0x113c15680230b82 0x119c1af835d09f2) (w 0x1c8439485f9133a 0x17dc39280c30e32 0xe241d8435d8c96 0x1441eb80e509f3)) (q (w 0x3961a1834905ee 0xb0c226846509ad 0x106c1ae872501ca 0x10ac061871d12b6) (w 0x193c2ed87ef0bc2 0x1cb4392864b0bee 0xd3420d40e58e56 0x1c9c3f785e101ca))) (q (q (w 0xab615685c081cb 0x1c7c24f80ed01c9 0xa1c38040e58942 0xd7615b840481db) (w 0x636237818d089d 0x11321ebc2f7068d 0xac0d444058586 0x128618e8928893f)) (q (w 0x394397851f137d 0x27022fcc0e50a32 0xc1c1a14721822e 0x1c9e1b388e08e4b) (w 0x17e426a849b0c91 0x216446083488bf3 0x17e4397464985a6 0x5320e7c71f039e))))) (q (q (q (q (w 0x1f761a585f980aa 0x1f7e26a849b0a61 0xad43f3c2cd1239 0x135418f86f09067) (w 0x211e23d84d28de3 0x147c48e82e709ad 0x73a460c36d056a 0x1cba072c0e50a32)) (q (w 0x73e38f80e507ca 0x25ca470c3a30731 0x2012489c0c70182 0x73a494c45b05e2) (w 0x3941f386a30512 0x13dc4ce40e58e3e 0x257e0948426839f 0x30c38e80e509fa))) (q (q (w 0x52a4b1c71b0e46 0x1c8c496499d81de 0x3944b183ff0e36 0x1cb426a81ce92c7) (w 0x13f409483bb05a6 0x1c8c061871d01ca 0x102c35083270e36 0x39427e8129084e)) (q (w 0x1c6c39180c30e3a 0x9ca0e7c9630e5e 0x6c439549639092 0x109a0d8c0e5039e) (w 0x4a40d881cf90ba 0x1c7438d872309fa 0xd12061c0e50186 0xee406141b180ce)))) (q (q (q (w 0x11fc07640c381ca 0x151c396853509a6 0x150c39785490e52 0x240c06140e58e3e) (w 0x3b639780c301ca 0xf2621383c910b9 0x39439485450e1d 0xbc40e744fd8186)) (q (w 0x24b2387c7230e36 0x1c6c38784d1096e 0x3b406180e50e46 0xecc0bd40ed89fa) (w 0x13f407687230e36 0x2172061c0c301ca 0x157c13940e58772 0x13f61b283c481db))) (q (q (w 0x1c3e17881bd0905 0x1c6e29c84f70ab1 0x129a394c08b029d 0x1442481c5030a02) (w 0x219a4d9c53908e6 0x279e02689bf823a 0xc2a444c8890835 0x20221b4c34b06d2)) (q (w 0x27a649782d50746 0x129e2388473094d 0x26fa4f5c0f7029d 0x24c1a349bf823e) (w 0xffc1fd82c093db 0x54008886687f7 0x13dc27149ef8e7a 0x27be00589ee93e3)))))) (q (q (q (q (q (w 0x4a2042c085042d 0x1b8c20d49f38766 0x67c22e46e3822e 0x27de28d874893eb) (w 0x275a4fcc1210299 0x26c1a449fb8936 0xc6e18d830a93fb 0x27fe092812310cd)) (q (w 0x27ba443c887066d 0xdc421349ef8e7a 0x280e14289ee9403 0x2bc0df82f50049) (w 0xbd60dc81ac837f 0x27ba502c19f0425 0x4443264a0784fe 0x282e13189ee9413))) (q (q (w 0x434506c4150285 0x28460b1869c941f 0x284e32688e71235 0x118c23281870c29) (w 0x994005461588b6 0x24840e5880e942b 0x206c04d88ce901f 0x238e0e088e2942f)) (q (w 0x23b250cc8e1125d 0x53c0a68907024a 0x206a50dc7511036 0x5fc0f34a1d81ee) (w 0x14c10b8215035a 0xc6c1a44a1f842a 0xd22510c9390637 0x53c40d45078a0e)))) (q (q (q (w 0x47c0a64a23942e 0x289e0298214944b 0x28740788853029a 0x285e40d8a171446) (w 0xec416dc2e505b5 0x288e1128178943b 0x28a60b981710431 0x24e615282a71271)) (q (w 0x28ae1a380570429 0x1f7250bc40d142d 0x6e40d447dd8122 0x21b20d4c45b08c6) (w 0x52c4038097018a 0xa32516c0f9029e 0x80c1394a2f8966 0x28bc45e42038a76))) (q (q (w 0x9ca517c4990a36 0x10cc517458d8b1a 0x154029851f12ee 0x81c10188e480ab) (w 0x212c02a879f0396 0x94c2d1859f10c6 0x286c08f8109024a 0x3c44328853029a)) (q (w 0x233c196853b01ee 0x1c7c0c884491036 0x1e8202aca17081a 0x11443ed846509ae) (w 0x14ec43187ff0416 0x1e7a101ca170e3e 0x168c12948e58396 0xec4161833f0406))))) (q (q (q (q (w 0x19c403808b018e 0x14ec02a814f0296 0x1c7c0c8881b119e 0x1e7a02aca17081a) (w 0x28be3d18a1b8a3e 0x9c413982330396 0x16b450b871f0a76 0xec4161833f0406)) (q (w 0x22c0848907018e 0x53c0a58067100e 0x233c0c8805501a6 0x206c50b840d0e3e) (w 0x3c4489814a80ab 0x201c4f588528407 0x206c16987dd0406 0x28b2101c40d119e))) (q (q (w 0x206c10188cf142e 0x201c02a8738900f 0x15620682031216 0x1d42101c3a3125d) (w 0x23cc138480791ca 0x233e078814a9037 0x118a472c0f10cf9 0xb4c0d448f385a6)) (q (w 0x242e0c885ea920f 0x262250bc62f0485 0x262629b8a0907da 0x28b60c9818b11a5) (w 0x108e49085c50845 0xb222e2c2230cc1 0x139a156c29d055a 0x165410344e78c42)))) (q (q (q (w 0x28ce119824e9463 0x110422182dd0f51 0x248c2838972946b 0xeac404450785a6) (w 0xb4c2304a378746 0x134617884d09473 0x1596002856500bd 0x1660fc81ff00b1)) (q (w 0xb6e1d8802d05b5 0x285e50b802b0485 0x28ee015802d08c5 0xbae15a82eb0fcd) (w 0x14b251ec34d07ad 0x6443ce4a3f919a 0x135c17383489483 0x16140cc436d86da))) (q (q (w 0x17446941998a9e 0x32c097405b80b6 0x10ac272405d821e 0x1b403d86568b0b) (w 0x1b3c034866491a7 0xd6c26648d391a6 0x16462c8820c9487 0x291614c82950d8d)) (q (w 0x21aa523c07b1171 0x290439c486b8322 0xd5c44384209483 0x241406148878a92) (w 0x1b6c08586b8920b 0xfdc20e4a498eb6 0x29362a084c69497 0x15f2527c357066d))))))))) (q (q (q (q (q (q (q (q (w 0x154c2c349019202 0x2c2f741d183a2 0x79a528c7b30022 0x1b52529c21303ea) (w 0x5cc109487d90fa 0x5c40c280110016 0x215252ac0110016 0x295e3aa80110016)) (q (w 0x215252ac18514a9 0x23c41c8a59851e 0x8040a5814d01ce 0x297604a814e94b7) (w 0x29644334a5f81ce 0x211642286c694b3 0x1c524cfc295133d 0x97c4cf885f0522))) (q (q (w 0xd6c26a874294c3 0x172419b4a63869a 0xec22e4c53b07b6 0x1d0428f849912a6) (w 0x298c2e482f705fa 0x7d410a806703fa 0x26b24a9c3ed0222 0x254c10949ad85fa)) (q (w 0x197c071814b018e 0x1a943a48839106e 0x804143828510be 0x7d452f82150112) (w 0x254e13f8a6104be 0x4410a808f0da9 0x297c36a4a6383ba 0x10e452a4a5f8016)))) (q (q (q (w 0x27bc14b8a5f14c6 0x297c43e801494bf 0x274243ec9ef052e 0x274610a8213009a) (w 0x98c12f827f10f9 0x9fc14a870090fb 0x98c12f887d140e 0x1cc252fca6110fb)) (q (w 0x2112530c2970526 0x296e52d8a6110f6 0x298442289531415 0x1d724a9c25f10fa) (w 0x178c28f88710896 0x58c17e841f0eb2 0x1d3c33083590b92 0x854033809b0112))) (q (q (w 0x2984422853b0a72 0x1a9c52d810907ee 0x2984422828503ea 0x296e00a8a568b93) (w 0x1d44376875f0b92 0x297c4a9828f0eaa 0x99c12f83bd10fa 0x29144c345c984c6)) (q (w 0x211653088448ddb 0xe6243ec01514a9 0x442ef43a5874a 0x1b5400a86d50016) (w 0x135c19188ca92a7 0x1974287498789a6 0xac04d81aa8cbb 0x96c062899c948b))))) (q (q (q (q (w 0x297e217845c94ab 0x118a531c1b70425 0x12e44d04a658586 0x29a60db821094cf) (w 0x29ae1ac83630f21 0x29b61f283e70d7d 0x1d44092812310a5 0x3ae07582da94df)) (q (w 0x29c609187550029 0x53a539c09510fd 0xa445374a7581f2 0x68c050471f8e3e) (w 0x25cc5224a7785b6 0xd5c26b875a948b 0x17842e38339069a 0x1a9c46c83e7083a))) (q (q (w 0x29e6033853b0a72 0xce41a6835713b9 0xf9c20e85e10b8e 0x29e414886a30e3a) (w 0x2776033853b0a72 0x29e635181610cfd 0x29ee34181610d4d 0x2944ee8a790522)) (q (w 0xddc03280ae93bb 0x1d54538892d00cb 0x1c04032870694f3 0x277438f8a790522) (w 0x220409d82610c7e 0xba416182e5023a 0xb6c0d18a770b92 0x96c53a81b7148a)))) (q (q (q (w 0x21fc06383b1018a 0xbf44b2406581f2 0x3e44d380648e0f 0x1c7e178848080cb) (w 0x266a4d3c17b09ad 0x266e29d853906b2 0x27763a786610ea2 0x52a522c3630fd1)) (q (w 0x2912032c0f900ca 0x13bc0754a7982ca 0x96c12188e9029e 0x29f607c80650012) (w 0x3e453e802b029d 0x26a452c406580ca 0x296252ec06514ba 0x27ba53ec095011e))) (q (q (w 0x297252bca57051e 0x8440eb8a5901ee 0x1941328a7d14ae 0x1d441f386a683af) (w 0x27bc14787548423 0x7d41094a5d802a 0x9940eb8a5d14ff 0xb0c4cd41d780ca)) (q (w 0xeec39c899b8762 0x279c06386a502be 0x22441b865f0296 0x24078821500ce) (w 0x53a41bc28f0402 0x29f410a4a81805e 0xa3c2e48681106e 0xa3c4f781f500ca)))))) (q (q (q (q (q (w 0x29ba41bc06504ca 0x31c0af899b0776 0x2974142814b0d4e 0x29f43a7866101e2) (w 0x19c04a809b0112 0x295c4378a589337 0x266c0a780f1005e 0x17240eb88370d06)) (q (w 0x1cc20ebc06504ca 0x75c4cf86fd0522 0x289c52c41d780ca 0x53c0a680f101ee) (w 0xa3c03282910e2a 0x12be25784d28dfb 0xa34531851b03cd 0x3c40a589e704d2))) (q (q (w 0x1bf404a8839011e 0x1c540eb85c91186 0xa3e14780650522 0x25437ec1b70359) (w 0x1d8238ac2150426 0x144427b8465095e 0x10842f287e11056 0x23c3a781e706b2)) (q (w 0x267c29d85390136 0x1c24981e68bcb 0x20de0db81ad116e 0x17940f3851f0eb9) (w 0x1d6c41b8217011e 0x230c29d8757148a 0x267c3af85c90eaa 0x125c23145e58e62)))) (q (q (q (w 0x83c4ee81e70586 0x20de033809b011e 0x85c41cc1b704d1 0x267c46185e5106e) (w 0x106405280650e62 0x17962e4828f03ae 0x84a41bc0dd0069 0x267c2f2899b9072)) (q (w 0xa3c0eb80650e62 0xc3449645e58b92 0x277a4eec7550e9a 0x1d3c233847105fa) (w 0xd341ba83650eb6 0x277e3a9874b0a76 0x24842dec5bd1445 0x26ce29c89b308e2))) (q (q (w 0x24b2462c8c51369 0x26cc30985c713be 0x1d4c3aa874b0e9a 0x10b24d9c34d0dd6) (w 0x26ca2abc5570be6 0x1d7428f875913ba 0x24b41ff828c8be7 0x23143ad85f3084e)) (q (w 0x13dc280875d0a3e 0x1d3446185270a06 0x143c03285c90eaa 0xa3c3af851108ca) (w 0x11722f9c53903ae 0x146428d84351072 0x269a41cc4650e9a 0x1d6c462c9b507f2))))) (q (q (q (q (w 0x20e641c875708ce 0x144423285f30ec2 0x1d543a685c90a72 0x19414781d70ebe) (w 0x1d3423288388be7 0xcd241cc75f0eaa 0x1d3c1ad833585fa 0x10d422d82dd0586)) (q (w 0x14ec28c851b0eb2 0x249410c49a78e9a 0x3c407b8a7d14b2 0x92c27483890762) (w 0x113422782c3030e 0x267c28d87590856 0x92e30f85f50e62 0x1d72492c2fd066d))) (q (q (w 0x1d6c4d387570496 0x171c3a68755118a 0x92c0de82688497 0x75c2e488390a32) (w 0x29f2125c065051e 0x6dc10b828d0946 0x17240eb88c304d2 0x1941478731133e)) (q (w 0x17cc314824b118b 0x179614785e50ea2 0x14e441c824b1191 0x5943a881d70ebe) (w 0xa3c2e486830bca 0x79a0ebc8c500ca 0x92e0a68a6900a6 0x3c407b8a2710a9)))) (q (q (q (w 0x1984044814f029a 0xa3c398899f03ae 0x9e410a406580ca 0x233a0ebc065029a) (w 0x3e443f428f8246 0x3e4539814e8bcb 0x20e613d80648be7 0x28140b8827f0309)) (q (w 0x25441c87150426 0xa3c0eb808f0be6 0x20c43f41d780ca 0x3aa2f9c0f900fe) (w 0x49443f809711c2 0x27bc14a89c681d7 0x54241cc26504c2 0xe62462c0f7005a))) (q (q (w 0x233e1d883a30a42 0xa3c07b814f005a 0x75c13f8838805b 0xa54433483980ca) (w 0x243c3c948a99152 0x19dc27b8672933f 0x14ec29c865c934f 0x22a62f288a88cbb)) (q (w 0x1c6a4d9c51d00c9 0x1cb4395871b87da 0x192351c6a30e5e 0x1c6c3a2402d805a) (w 0xa5435287470e92 0x20e44d982810d46 0x4940a580f90a42 0x194147802d1152))))))) (q (q (q (q (q (q (w 0x10ac39f402d83ae 0x1c6e01686ec8d47 0x27aa397c3a70815 0x9ec5314839812a) (w 0x75e0eb871a9153 0x9e413f8a6310f9 0x102a13cc1250872 0x18624d9c2b5056e)) (q (w 0x26cc4a2461994da 0x271e24e86d89367 0xa5c38d88a9140d 0x6960d2821693bb) (w 0x254a042c19d0109 0x27740cec27f1152 0xb020ebc71b03ae 0x10ca38dc37706fa))) (q (q (w 0x177a4efc4990a3e 0x107a4f3c081010e 0x13c0f34a0786ae 0x6dc0bf8a63042e) (w 0x270e0bd89c29447 0x20fa513c47709a5 0x85241fc41305fa 0xbf41ed4a4580ce)) (q (w 0x29a61bf82c094b3 0x12a62a0849d0951 0x1c3a539c2f10905 0x72c2464a7d8a2e) (w 0x98c0b0867a9507 0x20ec14389530d3a 0xb943f24a858a4e 0x11f422e42f185e2)))) (q (q (q (w 0x1e9c2a387d888fb 0x200429e47e5912e 0x4444e048018856 0x19442242918522) (w 0xbb4241406584d6 0x225e0fe88b685db 0x3bc52a49c18306 0xadc15d838494ab)) (q (w 0x2a1e17e87cc870b 0x84a544c0f30bbd 0xa144a94a8b809e 0x28ae0498a2a951b) (w 0x234a545ca8b042d 0x254a547c36f0702 0x147c36e4a9184ca 0xad418582e29527))) (q (q (w 0xc2e23f898685c7 0x18da162c1530589 0x1eb450a8011002a 0xd5c39b4a1584ca) (w 0x119c39f4a958e86 0x2a664f98426952f 0x1cda54dc3bd0d01 0xaac21a4a9d80f6)) (q (w 0x27764ee8a60886b 0x1521d2c0c70749 0x111425f458b8b16 0x282e12f8a0a897f) (w 0x279a250c2a70941 0x10544cc49e78116 0x24862a089209333 0x112a11ec0150479))))) (q (q (q (q (w 0x150448d444b8a7e 0x29860c18a669237 0x295a533c1d90429 0x10544e74a5794ba) (w 0x24c62098930939f 0x281a40cc4151031 0xaec3504a078a92 0x279600489e48d43)) (q (w 0x742509c5411425 0xaa451b41d182d6 0xc2e0bf830a946f 0x2562401c5451005) (w 0x15244e649598a7e 0x225620b8894939b 0x240a253c43b094d 0x344f44903887a))) (q (q (w 0x28b60b48a2c93d3 0x29da211c5410845 0x15144644a5d8056 0x8f60c2823c94ef) (w 0x293a40cc2931031 0x103c5034a4f881e 0x1b962a286e4940f 0x2682443c40f110d)) (q (w 0x103c4e649a18306 0x1b0e20986c2939b 0x203a510c09b1441 0x7e425e480f8a82) (w 0x142b3807c897b 0x1e9c0ab86be953f 0x296e3aa8a5a9543 0x26fa4bfc02912fd)))) (q (q (q (w 0x10ac2274aa381ee 0x2a9e00389b6954b 0xce019845705e9 0x2aa63cb83590ced) (w 0x84c54581f903cd 0x2ab612e887c9557 0x85a557c2b51195 0x9743804ab1830e)) (q (w 0x110c22284d29567 0x2ade0d18a7e956b 0x97436a88971559 0xa4c032802d1146) (w 0x1b545568ab704d6 0x9ac01688a30526 0x21844d04ab780ca 0x1202430c1fd03ea))) (q (q (w 0x98455b4aaf955e 0x9840324ab780ca 0x178c438891a9573 0x267608e899c9577) (w 0x120a55ec4970869 0x10d2486c45d121a 0x110455681d909da 0x2adc12d825d121a)) (q (w 0x2afe10980651572 0x2afc01480f302e5 0x229410b82131516 0x25421c4abf80ca) (w 0x10e612e8aad12a6 0x2b06032829303ea 0x96c07781f512a5 0xa4c12e8ac1047e)))))) (q (q (q (q (q (w 0x1945458213042e 0x1940148a889583 0x3241d84a898526 0xb0c544825b0486) (w 0x1b7c36b88ad0ff6 0xa4c13585390db6 0xb455c8ab700ca 0x85c5458abf03b2)) (q (w 0x10e2064cac10426 0x974064895314aa 0x2a2c10b80650526 0x10e61ef89968193) (w 0x195c0fd83b90049 0xd341ab835b0da2 0x22b625084268ff7 0x127436c896d0932))) (q (q (w 0xa1c1dc83b30dc2 0x126c36a888103ea 0x584546869c9513 0x131c54486d10842) (w 0x156c29d85390ff6 0x10a4319883d0c62 0x61c31485f5089e 0x1b6c55c86df08ce)) (q (w 0x9640d186d7156e 0x66c4a985c90cf6 0x1fee14980650192 0x85424e81d90db1) (w 0x195c542808d0dc2 0x14ec29c88170842 0x2a161498ab70db6 0x131c5428a890da1)))) (q (q (q (w 0x18cc41e86310ab6 0x18a42fa844f0852 0x172433d8259030e 0x1fec367819b12a6) (w 0x2adc36d84670a22 0x19406481a30dae 0xa4c55c86df0a72 0xa1c4d984a0950b)) (q (w 0x1b542138343151a 0x8540fb80aa9513 0x1b4440b8657011a 0x1b3c542834d1512) (w 0x172433d89530ff6 0x18cc41e819b0a76 0x18a42fa84510586 0x119c0c385390a22))) (q (q (w 0x2adc36d8ab90dbe 0x19406481a30dae 0x119c3ec40658526 0x23c51240c98f8a) (w 0x19601680648337 0x228a0fbc3ed1235 0x1941358293805a 0x199c1ad878680cb)) (q (w 0x18ce044814e8b93 0x1fee3e084670fa9 0x189a542c0151451 0x1edc0058011002a) (w 0x2ade07c88809513 0x14c255cc08f029d 0xbf42484abf9206 0x207e047881e9583))))) (q (q (q (q (w 0x2ad40eb827f1559 0x2182561c0650d92 0x2ad44ee8aad04c2 0x9fc43e48619586) (w 0x2acc14c895293bb 0x1bb4451827f04ba 0xfdc32e486190c2 0x2b0e1ff892c8cbb)) (q (w 0x228c376827f1565 0x138c1e786e48ddb 0x1ecc27b87ba879f 0x13dc5284ab38f6e) (w 0x4400a862710a2 0x9fc562cab30016 0x2b1e290825d04c2 0x2b2613087b71559))) (q (q (w 0x187c43883cf12cd 0x1434314862b0c02 0x1ea43d684670856 0x14e43d787b30f76) (w 0x14844308523155a 0x1bb413f8ac9158e 0x4400a8176879f 0x2432300c4410016)) (q (w 0x21841e78ac78346 0x9fc30082610dda 0x540b843cf84ba 0x19cc1ad87928ddb) (w 0x1f4c27b87ce9593 0x2b361f686bc9597 0x190a567c3ed0d75 0x13dc3a346438ae2)))) (q (q (q (w 0x2b4e0eb884495a3 0x4bc06580cd00b5 0x3642aa405b8262 0x1b2413f89528197) (w 0x1b240eb825d00ca 0x88c32b40cd80ca 0x2abe557898695ab 0x1b624f1c53f13c5)) (q (w 0x2b6636e8ad78a3e 0xcea56dc23304a1 0x1a0a56ec64f0b9a 0x82256fc06503ae) (w 0x277c0e0858d8b1a 0x1a0c088836b0d26 0x19f4329828f0446 0x19c048808b0d2a))) (q (q (w 0x14ec4c5834709aa 0x19ec495867f10b2 0xc9c1ff8679082a 0x24fc1dc892d0942) (w 0x10941ef86870d1e 0xee402a436b80aa 0xdac34d885d15c3 0xdae02a86870d1e)) (q (w 0x2b8e349851f0d2d 0x19f2472c0f711c9 0x2c3478011002a 0x2c31b4ae58d1e) (w 0x2b9e3d680150022 0x2ba600a800b02e5 0x54008800b0ded 0x19438b4aeb8f16)))))))) (q (q (q (q (q (q (q (w 0x157440c47178186 0x2bb623b89e08abb 0x186e03281cb0c35 0x93a577c2fd0f0d) (w 0x23fe0c88a8311fe 0x23fa578c2fd0ba9 0x23fe11982950856 0x11d4188839f0bf9)) (q (w 0x13a427282e1036a 0x81c22784530922 0x218c21581cb11fe 0x18842d186050ffe) (w 0x644119824f0b3e 0x146c50a4207852a 0x147452d85a3840e 0x17ac2fec51914a2))) (q (q (w 0x142426185d10b66 0x16ce132826113de 0x130c28c85a314a1 0x99413089ef0a12) (w 0x168c28e87548b47 0x2c21b87690f52 0x1ea22d1c2650b66 0x4421b87690bfa)) (q (w 0x27bc28484c30b46 0x2b9a2d1c26504c2 0x14643d9851b040e 0x1da43d4851d14b6) (w 0x130c2d18015086e 0x98413289ef0a12 0x1804130820115da 0x2ad443e420784ca)))) (q (q (q (w 0x9941038701086f 0x61c0e08212840f 0x81e14382068b47 0x16ce39881cb0e81) (w 0x1d442fec54712b5 0x17f43d1476980aa 0xf9c42945fd80aa 0x2c42948ff8c22)) (q (w 0x194a579c011002a 0x1fe257ac16302c2 0x1945194af78a8e 0x44408b869c9467) (w 0x104c20a86ce95f3 0x2bf608686a695f7 0x24963a089250e6d 0x199a57fc53509a5))) (q (q (w 0x62580c15902b6 0x151c20d4b038022 0x2bce3cd8af2960b 0x4400a800b0bd5) (w 0x2942584c7a9160f 0x210419b4a51802a 0x28c42be48418412 0x1d1c0c887c29463)) (q (w 0x2c361b984d69617 0x2c3e03285410a79 0x1fca588c10b0589 0xea422347f380ca) (w 0x534014814a9627 0x2c5e14c80cc962b 0x8e4282859b0c49 0x6443de4245848a))))) (q (q (q (q (w 0x166e24e8a828a0b 0x18962a0835b0ed9 0x2aa4b1c96307b5 0x1a40a14b1983fe) (w 0xfbc2df4b1b822e 0x17c421643ef87e6 0x13dc281855687e7 0x2c7609081048aaf)) (q (w 0x22fa58fc11d10f5 0x2240a648bf810e 0x2c8e0f082149643 0x107a592c6050919) (w 0x24c10a4b2787ca 0x2cae08f837a9653 0x261a23ec19f08f9 0x1352596ca2703f2))) (q (q (w 0x3b42be4b2f8702 0x191e232864681db 0x1226298848907b5 0x51a598c1c10429) (w 0x21360328273109a 0x2c9e2a08363164d 0xbd2599c0e10a95 0x1943f742f58056)) (q (w 0x23ee03288fa966b 0x2cde21383c70e35 0x12be0de84af1445 0x11d230dc2fd0c35) (w 0x114e227845305c2 0x135445d83270581 0x194442824e9177 0x2cce06f8b32910b)))) (q (q (q (w 0x7240c78189006d 0xf942974b398386 0x1940e589009677 0x2cf611089029203) (w 0xf1240dc0651035 0x154a59fc42707fe 0x109a5a0c07500de 0xe9c45d4b438702)) (q (w 0x29a61bc8a689177 0x84a5a2c1cb04dd 0x12b25a3ca8b03ce 0xdfc26b460f8c1e) (w 0x17fc229437f88f2 0x2d2603d881888a7 0xf1247ec2fd11f9 0x21725a5c42706ee))) (q (q (w 0xdf61e48b4b06fa 0x15922c6c1cb0b19 0x36418c803f03e6 0x4c4139853101aa) (w 0x15c42af887112de 0x1942f685e30af6 0xf943ec403f8216 0x51440a820c83e7)) (q (w 0x69604c81a48acb 0x289a2b8c3630fa5 0xd5c33845e383fa 0x254240aca6b0cca) (w 0x15043d04951821a 0x1c2e1f2870a92df 0x29ae1b9847f09ad 0x51254eca9d0d8d)))))) (q (q (q (q (q (w 0x445744b4b80f6 0xf9c4ad4ae9830a 0x25461f38950969b 0x19da528c7b314a1) (w 0xf943704b4f87ca 0x2d4e08686b896a3 0xfc61fa83f10b7d 0xfd615086c30ee5)) (q (w 0x142a5aac1170bd1 0x19ba5abc43f0876 0x21cc5074b5985fa 0xaac152845a96b7) (w 0x222c18783da96bb 0x2d7e1f1897d1346 0x2c0e00580151605 0x1f2a5b0c1170e61))) (q (q (w 0xa940d448df91be 0x13325b1c2ab001a 0x8cc3f94b65894e 0x2da61a9841a96cf) (w 0x14ae1ed852b07b1 0x2dae3c7849d0f21 0x184209cc3bf0271 0x2db6008800b002a)) (q (w 0x4400580150c15 0x134c0fe898696df 0x46408d855296e3 0x6c61a681b08233) (w 0x18b2532c18714c9 0x7f4269462d8396 0x2dd60ab86a696e7 0x50a5bbc1911549)))) (q (q (q (w 0x81c3e54b798216 0x22525bdc7cd0f8e 0x19ba44ac2fd021a 0x2df63ac86d91636) (w 0x2dfe3678b1b0cc9 0x1d5c3ad87eb0ebd 0x55c0ae86549703 0x2b5656a86da9707)) (q (w 0x2e162a485430fa5 0x1f1a550caa10dc1 0x1b825c3c75b0396 0x195a5c4c7611032) (w 0x1b22508cb831422 0x1d6a5c1c74f00f6 0x204c40c45c58b8a 0x2e2e50786a69027))) (q (q (w 0x173c1c84b8d9032 0x173e0aa86ae8723 0x88c330810b0ca9 0x61c2304b8f9492) (w 0x2cc1d082449723 0x1bfc4e7880b0a5e 0x212c4458871025e 0x55450785750ada)) (q (w 0x254435e40b380d2 0x56c0ab8678848b 0x19ec0b0869c8743 0x1ebc5b74b938742) (w 0x2e5658b8b8c96df 0x19825cbc3570ff1 0x5a40cc4b999692 0x88c266820b08e6))))) (q (q (q (q (w 0x2e6e5a4875a8333 0x1d7a0ccc7e90331 0x19ac58147e9822e 0x19e40b286549607) (w 0x5845b64af595ea 0x2e0c5c54b9d95ca 0x18644ad4b8b8d92 0x2aa25d0c419173f)) (q (w 0x2aa6210841d07ca 0x1ab43cb86f5007d 0xfe2f6857b1692 0x2e8e0ae81650cf5) (w 0x2e8c32b815b0ca5 0x1f4421187ca9747 0x2e965b587968847 0x2e9e34481610d59))) (q (q (w 0x2d3c0b283e50d35 0x2eae4ac8a509753 0x2eb634a81610d71 0x2e7457281610d65) (w 0x1e4453c878c973b 0x29e634487950cca 0xf945d7c57312d5 0x25ac5c54bb18e9e)) (q (w 0x17525d9c5ed0af6 0x17562c98a5b07ca 0x106430c8bb30839 0xbec5ca4bb3962e) (w 0x17b42f0857b0ba6 0x106430c8bb3083a 0x2b9c17e85d485f7 0x18642b945d595d6)))) (q (q (q (w 0x45c4bc45738832 0xbee0ad82fa92f3 0x164c52d83e512f1 0x1fb4554497982b6) (w 0x1e5a3f6cb1711a6 0x6642114bb19762 0xf94111829d008a 0x2e6c5cc8339066e)) (q (w 0x171c2ad81431712 0x35406c85950af6 0x29e42f685e10bce 0x234c40a8aa90fda) (w 0x3660ad80ff162e 0x2e545c58069007d 0xa144bc403f8542 0x15ca0ccc38905f6))) (q (q (w 0x175403d8145050a 0x108e0ad8b171762 0x11641e683a909e5 0x96c167c3b1059e) (w 0x34c07f84190332 0xea628f82610846 0x15cc17d803f0839 0x110c11e82850c32)) (q (w 0xea4276825708ba 0xfe0ad8b170832 0x96c4368199124d 0x108c069803f0402) (w 0xe0c05641998a3e 0xaec11e889701b2 0x9c16883cd057e 0x13bc1d88a1d05b6))))))) (q (q (q (q (q (q (w 0x98421180d30332 0x1064124851f007e 0x2eba013c25d01fe 0x15c201fc3e502b6) (w 0x108420e8b4f07ca 0x1984316866e815b 0x45c3b040d980d2 0x95e18f84d48333)) (q (w 0xdcc168c64910b2 0xe0e277897285f7 0xe4c4bc81830e4d 0x296a1d4c2a90712) (w 0x2e8201fc593007e 0xfa211c15b162e 0xfe0698423050a 0xbec1d4871304b5))) (q (q (w 0x147c4b9838305a6 0xb541d487128707 0xea612d886d125e 0x15ec2af80d90285) (w 0x108402c85ed0212 0xd3419f833d116e 0xf3415f823d09ae 0x13bc1d8892f10fe)) (q (w 0x2c341d48227047e 0x80446083830e3e 0x56c07f8b170832 0x98401f80270a3e) (w 0xbac275880480b3 0x11244b982d3146a 0x2c5c5be40d98a3e 0x2c5c3fb80ac867b)))) (q (q (q (w 0xb8c1e640ad82b6 0x21b40038203010e 0xb8e1428b9e810f 0xbac1e682bf047a) (w 0xbae28f8b170832 0x21a179c2f30075 0x16406c80ad05d6 0x1064100851f007e)) (q (w 0x984013815b01fe 0x1a408b8660804f 0x9a01fc1450282 0x3ec0bb402784ba) (w 0x1484013405981e6 0x21e40587d4804f 0x2a22056c8d31171 0xb8c175c5931756))) (q (q (w 0x9c0ad8b170832 0xa14008402784c2 0x1c4c1d1872685c7 0x11244b982d3146a) (w 0x14424c43839102 0x12cc26984550152 0x2ad4008806103b6 0xb041ca83b080c3)) (q (w 0x135426983790c7e 0x1840b880150966 0x22040d3837f05e6 0x25643e74061956a) (w 0x1ec44341db8fa6 0x1e4c4ac879686f3 0xb4c51a8928872b 0x1d840e587cc8753))))) (q (q (q (q (w 0xea622483a88847 0x90e12181a710fd 0x13e2013c25d004d 0x1e5222ac0d30586) (w 0x110c22d4395872a 0x76e0ed87d089d7 0x21b227cc39506ae 0x1bb211ec23d0016)) (q (w 0x15c600881850016 0x1e522b9c7ef1191 0x2c6c5a4867506e6 0xd3421085ed0af6) (w 0x1d7c54484b909aa 0xbec1c14421840e 0x15cc210438391e6 0x2c5c12e8aff08ca))) (q (q (w 0x9c28e815b004e 0xde617e83788843 0x5140a081171705 0x254435a44b9962e) (w 0xec417283cc8bab 0x18fe23385728bcf 0x2022376c519004d 0xb4c4918713854e)) (q (w 0x2dbc1bc8ae68fdb 0x97428d828715d6 0xde6013842102b6 0x10d41bc82610751) (w 0x1084013851b0dda 0x204431f85d486f3 0x56c144895b048a 0x8f45a686b2848b)))) (q (q (q (w 0x9140698289050e 0x98412e820102b6 0x10840138b1706f2 0x1b8458b865a804f) (w 0x974546423d804e 0xde61328a8c848b 0x8f45c980270489 0xde45c9423d81fe)) (q (w 0x5fc23d8986848b 0x97414389528843 0x1632013c027047a 0x1f1c524867100d2) (w 0x2c0a11ecb170eb6 0x1c4c1a5458d82ba 0x132e5b284ca8bab 0x19d435e810b0165))) (q (q (w 0x2b92059c7d90ebe 0x1c4e12e86ed850a 0x19e2404c49d1305 0x2b9458b8285169a) (w 0xe82443c02704ba 0xe8601388870e26 0xe82389c6b316d9 0x97c33d43a184be)) (q (w 0x52a013c3a1004e 0x47c43a43a181f2 0x221e47b81e290eb 0x274a2fcc07f0bf1) (w 0x17cc53a489781ea 0x2eb44e68ba68be7 0x26742f248c192b6 0x47c1d048c9804e)))))) (q (q (q (q (q (w 0xae4142800a8743 0x10644bf8393079a 0x53c12e826104be 0x9c1d088c901ea) (w 0xae63b4875e81eb 0x21fa1d0c4f108bd 0x13c602680a11226 0x52c0a7804d136e)) (q (w 0x3d4013820101f2 0x240d58a548ed3 0x53c026812a8357 0x23260d580f90296) (w 0x9c10080f50ed2 0xbbc01d40f584ba 0x295201dc0a90156 0x17cc11f8397059e))) (q (q (w 0x98412f841901f2 0x15ca167c02701ea 0x182c177c46700ca 0x1da62f5862710aa) (w 0x3d416781ab0be5 0x3d612e80270402 0x1d7c35384f70cb9 0xb3e03287610eba)) (q (w 0x1d7c3ec80870d79 0x90c08f814a810f 0x53a32ec99d01f2 0x13c607c814b09e2) (w 0x9c10088f793ca 0x285c0a7497981ea 0x25e40d5c0f90356 0x3d412e80270402)))) (q (q (q (w 0x964452817c92f3 0x29ec16740ef81de 0x18429242cf80ca 0x1fc07785f314aa) (w 0x197414681fb0076 0x3d412e826104be 0x6ac4bc8027112e 0x9c07a825d0402)) (q (w 0x225e4ce85f281df 0xb0c1ca84f91111 0x6ac06389130762 0x52c0a780670c32) (w 0x225c16780f90be6 0x97407a897901de 0x1064100825f04c2 0x9f40a840ef804e))) (q (q (w 0x3d60d38a3b04b6 0x9c213ec0e911c9 0x194139427180ca 0x9d6032827484e7) (w 0x1bfa137c06504dd 0x19440e42cf80ca 0xcd62098334872b 0xb12145c2bd0515)) (q (w 0xa5c58842c5852e 0x1bfe207885a89f3 0x2c9a40ec54311d5 0x151c5b4485b881a) (w 0x22de55a88b69113 0x203a1e7cb17079d 0x10f4306480f80ca 0x155e0b785568c1b))))) (q (q (q (q (w 0x2c6a472c06512c5 0x5b459c48eb8532 0x21ae14a886a9227 0x2b5244ac1551129) (w 0x10f43074963971e 0x183e0328868887b 0x1c2a01bc16d006d 0x10344a8470b8a86)) (q (w 0x105e20b8a4690d3 0x202a076c06501d9 0x5fc125480b80ca 0x25462098adc8497) (w 0x132a4bcc54312b5 0x57c02d44cb8a7e 0xa2e158828a80b7 0x1bfa50bc06515b5))) (q (q (w 0x103c44446ff8a8e 0x22262a18b3a881f 0x2d12523c41314b1 0x10fc2ab4a5980ca) (w 0x23ae20a88ea8aaf 0x1db2316c0650c59 0x2ad445d476d8a82 0x1036206870a9177)) (q (w 0x105a385c15710d1 0x104c29548698532 0x3d4092887e8a57 0x3d607c828f0296) (w 0x136253cc359066d 0x53a53dc3270642 0x3ae147814b01d6 0x3ba56dc8e112fd)))) (q (q (q (w 0x148401380f901d6 0x7e457440eb81de 0x4244ec839481df 0x1c7e12e871e93b3) (w 0x520d5c25d0355 0x97412f85e7057e 0x6ac12180c7050e 0x52c0a7804d0a3a)) (q (w 0x3ac130851901f2 0x9e1008419004e 0x121a075c49d0f3d 0x199a243c88b0c42) (w 0x1ec0348787161a 0x148450486c88bcf 0x2e1c111866e95bb 0x212c1398b118396))) (q (q (w 0x2cac4294b1b8aea 0x2ce61f689e2964f 0x1a9a59dc1110d7d 0x1340504b4587da) (w 0x15cc4ac80c8969b 0x2da60ac865496cb 0x1e8c3d3861913c5 0x5545074b6d8f4a)) (q (w 0x1b7433986bb00d2 0x25c433d4b7d962e 0x1b840a986be92e3 0x1b6c0a986b89717) (w 0x2e5613f8a88971f 0x2a225ccc27f14a1 0x54c5b44b9b850a 0xf1c4ca4b6992e2)))))))))) (q (q (q (q (q (w 0x53c5a6814a878f 0x2e7e1ad880e969b 0x925d0c1111425 0x44435a4915922a) (w 0x15cc5b287fa974f 0x1c5c13f87008ff7 0x2abe55788b68e03 0x284433385cf0da1)) (q (w 0x28463fd81da8b9f 0x1c0612e84370e01 0x156c48d8439098d 0x1444315863110e2) (w 0x294a263c467093a 0x294e0d186319516 0x1a525d5c1b9168d 0x2e2c34d4b8f971e))) (q (q (w 0x1f6e3ed87a0975f 0x8e22780230559 0x1fbc156c02d162d 0x2b1424e852d0c76) (w 0x9745b7859315ce 0xb41e74bb184fe 0x1aba5d8cbb10186 0x56433a4bb382a6)) (q (w 0xa3c47082da976b 0x2ec216dc0f9029e 0x2ede2908bb18a46 0x3e40a7809b05b5) (w 0x2c2216dc3cf176e 0x2dbc562850d08ce 0x1fbc314827f079f 0x9745ca825d05b6)))) (q (q (q (w 0x2d1429842db8a42 0x97452d849d050a 0x19143204bb785b6 0x2bca320c467176e) (w 0xbbc3204645850a 0x190417787588c83 0xbbc3b0464185b6 0x2c1a320c2db0c82)) (q (w 0x18ec4a386b5050a 0x1ef4032849d0fde 0x19043e287a90eae 0x3b2320c25d05b6) (w 0x1f4c1f681110912 0x222c3f7863b0f8e 0x1ae2583c06512fa 0x1d6c5b78b07050a))) (q (q (w 0x190616d825d0c82 0x2e6a566cacd0a61 0x18ec5668b0784ba 0x12743af80650fde) (w 0x2b363ec87d10f96 0x19c0348a750dbd 0xb6c3208acc94eb 0x21c45a2844a8c83)) (q (w 0x1d7427b8b810c56 0x2e061ef89e2959b 0xb6c56680651421 0x1f5c0328b64959b) (w 0xb6c56687d30ec2 0x296a566c6410a3e 0x1943fd4b65850a 0x97416d8acd16ca))))) (q (q (q (q (w 0x9741428b6e8ff7 0x190428f8acd0ff6 0x15f42af80868ff7 0x25f444587ef0c76) (w 0x1fec16d875f00ca 0x190428f87fb160e 0x19061118b9e85b7 0x15f42bd895916f9)) (q (w 0x42c30c8a128ff7 0x1abc3a886d10f3e 0x2c1e0858270959b 0x1b6434e83ed1741) (w 0x2ce434e4b658d92 0x19da5bec6e10dba 0x24b25cfc797112a 0x925d0c3771102))) (q (q (w 0x60c5d08bb783f6 0x13c45b689b305d6 0x97412f89e501f2 0x2ec438b80270526) (w 0xaac49649e585b6 0xb4c51a83a90d42 0x204c3b04bb98892 0x234c5be8b690ff6)) (q (w 0x29423fdcb6d1772 0x118259cc7131672 0x24545d08259075e 0x97c59c818303f6) (w 0x1ec4094bbb84ba 0x1e5c34d8bbd82a6 0x2ee45dd87610d7e 0x2df43fd89b30906)))) (w 0xa4c01389e516da 0x97c12e8bb10e2e 0x7fb85b6 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14647012050793696149510),(5,125355869667463),(8,125355869667467),(10,125355869667475),(12,657604719695413264),(17,59485062437019639940388342522091995207),(18,7674746346957826039948),(19,824229107063308335),(22,1302591),(25,128106460790951),(26,46525008281619255220586300147805331466),(27,2028404386284037923462673126735878),(29,6198790635633893277830),(31,5801229703863789675972701595099158),(42,1835103),(44,124806851911818),(45,386577386038278509654456906192164514570246),(46,10478164982626875809811),(48,41210956511948512795066691728195109009),(50,516155),(66,96218610016391),(67,4237612590693947591594694375207864830324883518),(86,34230825868744381099884337647424102422),(89,23021416333562342615057541067760187212083895853087),(97,95663820357678),(100,9298276032309361516649),(101,1012654900665982928595003260938),(102,10603716638),(103,136353267253343),(104,66498742214450520209424524),(108,9150679567226287808662),(114,1139536065151606978),(117,8634085101539662078048),(118,576512433309696026),(119,130307430113448),(122,1040455771287380127),(128,873791246241448070),(129,927821796849270879),(130,113810125045905),(140,14942159969718018203654),(147,102265185861787),(148,8412728724089973891266),(156,68916483330841323259461772),(179,80273610948643),(184,873790146729820294),(185,873792345753075846),(186,873796743799586950),(187,124804368777350),(188,14905419600110310195234),(189,8892357587952331268290),(190,873793445264703622),(194,13087637672),(198,13208413748962376736809),(203,10847144907794660253702),(204,1135009369000501275),(205,96217939026059),(206,102816082542622),(210,127007485976711),(212,8523413684433464967302),(213,8929260061856581927071),(214,1035927981128999046),(216,932356186828316687),(217,7302553858654636807934968194465862),(223,1049453072588349580),(231,9335079445721091997890),(232,163425616307353245215308726278),(233,10994736881380184383498),(235,12550848575),(237,76171477310785256680046654),(241,837765199746654346),(242,1053944579064430763),(243,1053944578930204810),(244,1053944579064422538),(249,1135043453593067613),(251,1711436585461702685),(257,117111881121927),(259,16980582641),(264,1008908581582118970),(284,11289920813158069854226),(286,39881586417956183618062386499680591903),(288,102266796662930),(289,73148535320217264954949770),(290,9187190201017874784286),(293,8633913992245371199630),(299,132505111470283),(311,172627285393450),(312,172627285393434),(313,172627285327898),(314,1414162721943142426),(316,6899870500923739619462),(318,87421308977176),(325,8892389116998885998797),(327,12550660243),(328,38689094629925842594422813),(329,12483674175),(342,516143),(348,74961665795172143097921568),(354,86441664338046867269173273),(356,1468216364308684806),(357,1468229558448218118),(359,172627285393437),(360,1085496168560591055),(365,76171477301772564632174686),(366,127558852821199),(369,125355601141899),(372,13355909257),(373,76171477310747877042798654),(374,1117024664621293736),(375,4722911480553876996155),(376,133606435250377),(377,92369178402950),(378,1049465169229701263),(381,1085496168560582801),(383,247613398214211335395356065798),(384,38689906390261073732845630),(386,262466865186225991416331452422),(389,1135044011470176425),(397,8634008583232654786698),(410,1504261104783188038),(414,5801348558803643731001742266327072),(430,1008927826257715356),(436,70729872118832601561677962),(437,121506236194840),(438,132505044328590),(444,136899802144798),(445,87421510361227),(446,9335174022963675021457),(447,132506654941329),(449,596757829619414437688828477590),(450,1080981022584717456),(451,594278926414552331282430550159),(456,1751962932847730706),(458,11142315338119512449038),(460,133055135768722),(461,13318999609771288756258),(464,73450803871286449283686566),(466,133055739748507),(468,1117024664487215311),(474,136904500150466),(479,125359158337730),(482,1121521666641985730),(483,8892357587952868016281),(484,9335174022963675136194),(487,62478827583202574600534145819690926201),(491,114363101986891),(503,123315045737123898500644930),(504,123314123386407213708361757),(505,222109000056931),(506,8633652737831210606654),(509,8412728729037172129949),(514,1612398074985767010),(515,138553499295900),(516,12987016787982039646225),(518,68727262158910),(519,12987052816778924777545),(520,10551974489564368805902),(523,38688541092480797267714070),(528,1135039612953878697),(529,9298212957725321977899),(534,194621209362531),(536,190773858123838),(537,16242229475),(538,16242262243),(539,132502896607400),(540,15100256337),(542,307042983687456028022492430370),(547,138555110105300),(549,1711436585998639196),(553,1010267275345448851108805279782),(554,5570617367),(564,1612416766616059942),(570,13282196226605859799080),(574,1121523315976298665),(576,1117020816129196200),(577,1117024664621220008),(579,8458081755156015649691427616292946),(580,7708172342585058639873590010667034),(591,819750800968704143),(592,125359158288584),(593,10671595667),(595,2535600816102142132265419658395682),(596,37783101309060161110409278),(597,13429734148749316948012),(598,13429788193594314162220),(599,1139543209359564969),(602,8670987641972487217325),(604,5801279234161443524493926792945686),(605,1135039063399415980),(606,1080994218401956011),(607,1135037413930541228),(608,1135039063399170220),(611,68006800282822242181406823),(613,61147023406922231373257586619848196130),(616,132506990543049),(627,1878064824006098994),(629,127008962789574),(632,8523220016453804753030),(636,86441664356074460052430873),(637,827042477460491789297842208840),(638,9187505493131482751170),(642,8634112112688173015079),(643,1040456872140914830),(661,7017998479299053651248222931468294),(670,233105055793214),(677,14351864145614343323654),(678,132506990739537),(679,14499438098204019736582),(680,14315123789751604543522),(681,14942159955973048975366),(682,15089733908562725388294),(683,37783396502000237560561704),(684,576529479901282396),(685,3481969),(686,153522398298325591019290353678),(687,3547451),(688,139104396075216),(690,1906700021514556485133593624100878),(693,3547417),(694,3416349),(695,3514653),(696,125355869667495),(697,576527279736995902),(700,14315123807345938333762),(701,3547423),(702,237503102304318),(703,3187043),(704,96217939001483),(705,3186983),(706,13651113095330943262770),(708,13651153627726985224245),(709,113812541005919),(710,6346436645264831029279),(711,11474154062865580212238),(712,38689094494803009225408526),(713,138550009200764),(714,3547439),(716,34457485285849774059577362),(717,109412398870107956040917039),(718,3383607),(720,4722789855323169898518),(721,11744403495),(722,3547447),(723,3383611),(724,2744635),(728,13208332681418425950255),(729,8633913996085943459883),(730,14647165200672710262850),(731,2028448957264014187361744988487686),(732,3285357),(733,3318087),(734,153824246902122092289668271055942659096593),(735,15052993570294320398402),(737,995365894782656628),(738,8855274904080005603375),(739,3383631),(740,8265069165717538734161),(741,3481935),(742,3514703),(743,1008893188419747873),(744,80273610948709),(745,3383643),(746,1026937277166174350),(747,1040446976536535187),(749,3514715),(751,711649014735487006),(753,136905372786861),(754,824246152782233734),(755,72846340929890705251491855),(756,38689094494794762149904406),(757,1035908187906162790),(759,1089951383434608754),(761,100615985447057),(762,3383655),(763,3449191),(764,111611101716619),(766,73148276773028320197984288),(768,15235121320),(769,3416427),(770,3481963),(773,1080944184179867760),(774,277331515939597768003812868140),(775,4722789853673566847002),(776,702641815480746012),(778,571996609764141094017666834454),(779,37783396483988588099002448),(780,138553498763357),(781,3984978648516060897306),(782,936862535503929483),(783,3383667),(784,3416435),(785,3449203),(786,309519165923775795572653817873),(787,1116972981198831736),(790,11585037195888675905567),(791,126455515504774),(792,128655344132262),(793,96217938968721),(795,1053922586415644778),(796,15705358563),(798,1878071421747167324),(799,4722911480553876996158),(800,309519165923708230582120095758),(801,3121437),(802,123156577886304),(803,16174129257),(804,1053969320358043852),(805,230906032537662),(806,1414189110826229786),(807,235304079048766),(808,4169401060405050687502),(813,68725986803744),(814,8929264565456209174685),(830,684627416971264024),(848,123708951339206),(849,8486321992267675230262),(865,4722848418612812308542),(881,316941969976585266140207865887),(882,114852565094406983399596124),(884,56523997397979358288265270),(886,92369514070040),(888,623996742093032377856596467912),(889,623996742093032377856596476104),(891,927821796849270862),(893,123156577615968),(894,126456052375686),(895,12987052816778052313120),(896,1085468127053725742),(898,132505983910093),(899,316950432973898964299625750557),(901,4722803366120441225238),(903,16644964585),(905,94569275555868),(906,1035927981598785695),(907,102266259095598),(909,8412728724089973784721),(911,136355080093879),(912,38689094629925842795847711),(914,1058460275534569670),(915,8892357580805304344770),(916,113810125013137),(919,138553297830044),(948,5030631862444568721908888289411166),(950,37783101309054662612598832),(1005,8855446057364291846193),(1006,113812742332555),(1007,14020610977887255765084),(1008,3449209),(1009,1008908577555079195),(1010,138555109933185),(1011,1053956675907190985),(1012,1116994970222583835),(1013,13872528070710125273191),(1014,1040456872476926094),(1015,227057741840446),(1016,3088695),(1017,576512433309761562),(1018,576527280542302270),(1019,194072393007166),(1020,4722803383715915874336),(1021,41875712504042076926328035202164531294),(1022,132506923630765),(1023,3481959),(1024,316947410622438425180156444710),(1025,4464634545523806421054),(1026,74962256293719262832951494),(1027,8634085135073625366571),(1028,316950433269073898224575283262),(1029,7708172398800220013494627190923293),(1030,91277699689437103546294314),(1031,309519165923712734181814820878),(1032,1080949679992873053),(1033,38689094494809605624029198),(1034,1080977169931051089),(1035,12987016787982039588881),(1036,1288061931168718862),(1037,265742617940377626),(1038,14020088509751603503133),(1039,824254949747802251),(1040,139104395854029),(1041,936862535705477259),(1042,1711436585998581813),(1043,13577348635934796931113),(1044,38690238458684245478793264),(1045,206716307144801),(1046,1044962122311065775),(1047,10671571097),(1048,10671562894),(1049,128656820789449),(1050,113811198828698),(1051,381132867843024945114088009244409315016711),(1052,11745353863),(1053,86871955701790),(1054,3514721),(1055,4722848412015541075982),(1056,1906744597028558015456429025345550),(1057,3449143),(1058,102266796490815),(1059,132506990731433),(1060,2842939),(1061,3416379),(1062,28411933665912711857487886),(1063,3121499),(1064,1134987379708313724),(1065,1008886590141939808),(1066,837749804301860922),(1067,6862904954082770862138),(1068,127007553347786),(1069,12987070839973862440977),(1070,9335079445721964413122),(1071,10268131382),(1072,16174530623),(1073,3481903),(1074,67705712620638843091812430),(1075,819735405792378934),(1076,4722722293080878473238),(1077,38689426680315922522431502),(1078,8486326530506415587462),(1079,96218878427275),(1080,3416445),(1081,3514655),(1082,113810125070475),(1083,113812004135051),(1084,113811198918815),(1085,87421510426771),(1086,125356071026856),(1087,824241204979908742),(1088,1597590),(1089,932341340804694166),(1090,265742617940410406),(1091,837765199746654367),(1092,208915598835809),(1093,3416411),(1094,1134993976173994014),(1095,127007553347726),(1096,108203104070562660382826534),(1097,9298172437973059895374),(1098,34156102363163505532837905),(1099,100615985537169),(1100,136355549806721),(1101,1085494517078286505),(1102,1117015865105063990),(1103,68917073707744516361486534),(1104,10670530575),(1105,102266259619903),(1106,15503745190),(1107,136350046027871),(1108,12550791337),(1109,8633787858466026315806),(1110,1026944424058904776),(1111,8634085096041432768608),(1112,1008892084880662555),(1113,1117019166458519654),(1114,102816082411659),(1115,1117025214578606248),(1116,38689094494794762149871630),(1117,132505983910082),(1118,138554573168849),(1119,1040445877024596103),(1120,4868288383326301830103629191413822),(1121,136351657074840),(1122,109412078534791),(1123,1135039612953395369),(1124,69520097640890998094815388),(1125,1135037413930401964),(1126,3121529),(1127,108864201736338),(1128,113261912252470),(1129,927828394320977935),(1130,2170465435547780508135207559380998),(1131,1693423836756598869),(1132,6862832853051513225232),(1133,9298275992726473170974),(1134,91277847263391892178780174),(1135,9150639005139001606187),(1136,16242073746),(1137,94906986144187786790887450),(1138,3468402257709003784218),(1139,3121467),(1140,113810125013127),(1141,10551803348380549373969),(1142,8264857500385557954656),(1143,194072393228392),(1144,1693423836756582503),(1145,127008761307302),(1146,13651108582383788974135),(1147,73148535320217266565669008),(1148,11745468558),(1149,1414193508872806426),(1150,13355929156954645553199),(1151,8264843986837359870045),(1152,4722848419710780194863),(1153,2535600817311215543840439949131810),(1154,93698170950993854790557746),(1155,8523413689381267292294),(1156,132506722107501),(1157,69518621698681120282239015),(1158,9150666051479267508390),(1159,9298086821201158496334),(1160,1693419988130340967),(1161,247607957310063223079140941863),(1162,936841091671531660),(1163,15369617503),(1164,1396207697866973206),(1165,1711436585461702748),(1166,1053956675907190982),(1167,8412728722990328021142),(1168,13577366650333239574576),(1169,127007486197902),(1170,827014676003959744622267645966),(1171,14094229639),(1172,9150666051479402201286),(1173,936862535503962271),(1174,125359426732226),(1175,115462613680263),(1176,12765709907789604970525),(1177,1697914241036337190),(1178,116009148268691),(1179,1914089222441615402),(1180,113812541137055),(1181,1085491219147604166),(1182,936836143399403659),(1183,113259898986520),(1184,87421577486478),(1185,10671513742),(1186,15101296841),(1187,1711438235534458909),(1188,113810125013131),(1189,14094508182),(1190,6715263390866586460175),(1191,6715398548333900587023),(1192,4722722307926835838990),(1193,94569275572254),(1194,1026944423790395545),(1195,123709823754385),(1196,563016481593081918),(1197,4722803383716721180704),(1198,4722789871817656352794),(1199,8412728728488221728962),(1200,563003285238792254),(1201,594267439737468380210417491995),(1202,38690238400127002747559965),(1203,13356005721448725102666),(1204,136905372786896),(1205,1288061931168718870),(1206,71032804635587153615143082),(1207,1080987064529297504),(1208,5829873772406635765784),(1209,127007687565462),(1210,1558314197057093658),(1211,114363102093451),(1212,4612122919274463871008),(1213,14094483479),(1214,228707009282110),(1215,14094033031),(1216,209465555796030),(1217,38690238436163497690366014),(1218,1855553423610380396),(1219,1135039612953886892),(1220,37782916841614473863487517),(1221,114363102478471),(1222,1085491219147604103),(1223,15975159621249294188566),(1224,130307229089997),(1225,13208413754460270772294),(1226,8892357587952868163778),(1227,15101296721),(1228,1558296053571608607),(1229,1116992774891454616),(1230,100615985537171),(1231,9298248997517256466510),(1232,1117025214578606253),(1233,38689205319407381120532512),(1234,15101239504),(1235,9298248963432396005392),(1236,10671538315),(1237,316941062728683098577054122001),(1238,316950433158366405036721266717),(1239,38690238422652149052440638),(1240,123708816728209),(1241,138553566240924),(1242,1085492869623152834),(1243,837755303000883335),(1244,62266542682662579257655440),(1245,139103322112205),(1246,133603951558803),(1247,6715331001493094449206),(1248,1117025214175486120),(1249,72846304054487885916217538),(1250,127008760471591),(1251,8633787863964255625246),(1252,1715941834893459560),(1253,4722929499351305486428),(1254,508960090381475902),(1255,1558314196050108445),(1256,873794546387083410),(1257,87421241925767),(1258,10671472663),(1259,16175169617),(1260,91279765927437541271003163),(1261,1666456664415027250),(1262,125356876357800),(1263,1062978720112394410),(1264,8560329705972183711912),(1265,4612231017210527318078),(1267,932325396946477086),(1268,1026934524561440903),(1269,10671472775),(1270,936862535503962251),(1271,100067102228534),(1272,13651153631026661310546),(1273,1026944424126046402),(1274,1044962122311000233),(1275,129204831092790),(1276,102815008792718),(1277,16174129233),(1278,936862535235526815),(1279,6899902026121131114550),(1280,123709823770769),(1281,100066833702966),(1282,127005338452137),(1283,12987016787981905813536),(1284,1414189110826229789),(1285,11543978038),(1286,10551816850933027127310),(1287,10551816850933027151886),(1288,5111781311528574055189794104524862),(1289,37783101309053561691562010),(1290,136904902541418),(1291,1396179110363324438),(1292,1089984919344660615),(1293,133605696028768),(1294,1035943376841785478),(1295,579425458483194356600140841094),(1296,8634008580482332352650),(1297,128655344132265),(1298,87421711663243),(1299,136905372827879),(1300,7158124910807975280774),(1301,114363102257291),(1302,2089335797133173826439968242941962),(1303,123152953589856),(1304,38689094494803559316799526),(1305,1396179110363324454),(1306,15369625702),(1307,125358487232654),(1308,127558852665510),(1309,127008760782983),(1310,113808983597131),(1311,1697927436652413036),(1312,8486511180284925698087),(1313,111225898279992691517685777),(1314,11745443855),(1315,1558304301116940314),(1316,8855274911783164182555),(1317,106390195055573523063111709),(1318,13577366650333306880080),(1319,12322934001327489499150),(1320,133052451061874),(1321,1053969318881452207),(1322,100616455315603),(1323,837769597793140799),(1324,1414189110826254383),(1325,102266125484090),(1326,519997082931830383448633237642),(1327,1094503917638443174),(1328,1139547061341700269),(1329,11745444009),(1330,127008760193063),(1331,129204361732238),(1332,8892357580805304238225),(1333,1121528812259319953),(1334,138548934877277),(1335,8264857502583775559738),(1336,6346436653515061485626),(1337,136355549880488),(1338,9150409285265598324751),(1339,226507516420200),(1340,100948885029553636389298190),(1341,132506722214093),(1342,1966313),(1343,11745468582),(1344,91819892392071),(1345,13355929156955920621615),(1346,564559297273519852171732009094),(1347,1135035757279961163),(1348,136350985945208),(1349,11745411211),(1350,92369581219870),(1351,8892344068353730928655),(1352,136900741677086),(1353,129203220398110),(1354,8855364996965891448886),(1355,8486321995566612815926),(1356,1026944424864243906),(1357,123707272380440),(1358,7600878300365559554063),(1359,1582191371073917348503010435743750),(1360,9298167906338033598497),(1361,6715331001493094588470),(1362,13208386729564038815782),(1363,102265051635847),(1364,871585957584250582256921067552),(1365,1067481767030939814),(1366,125356607922348),(1367,76171477306278366437277864),(1368,11745214503),(1369,1135043461781430389),(1370,1974501),(1371,13087727775),(1372,96217938968715),(1373,1589839395522699356),(1374,16242204843),(1375,517250467903359840429511331488498450759714),(1376,1630361895557521450),(1377,1026944424931246237),(1378,9298276038909652959349),(1379,74962256293718160435437736),(1380,8929151952371149840465),(1381,9298249016208954138736),(1382,41875428505725462967685327028212203567),(1383,1089956880120168541),(1384,9150404784419448447030),(1385,12215107647),(1386,8855148803289835233310),(1387,133601266843678),(1388,86869069873182),(1389,133050706026631),(1390,94909642668995781207506973),(1391,100065759191064),(1392,1646687),(1393,83570534989848),(1394,94569275523096),(1395,128654404550762),(1396,125355869692072),(1397,113261241761870),(1398,75264524642109965081100456),(1399,1008919573410086987),(1400,32342160231417701283913750),(1401,123156846411872),(1402,702645114417979425),(1403,4464548966683982151712),(1404,86871888060443),(1405,13825720415),(1406,837755296490446875),(1407,16980517096),(1408,1008885483583037465),(1409,94569275457552),(1410,12987052816779059101776),(1411,1414162721943052317),(1412,126455381295206),(1413,9150620988537844391975),(1414,132506722099345),(1415,1909594969065898043),(1416,594281947880267333963476230187),(1417,16913465589),(1418,10671571079),(1419,10603716655),(1420,1067467472507117710),(1421,5821645838195909679006824595316762),(1422,932347937874485393),(1423,87421711753363),(1424,96217939001489),(1425,129204361478283),(1426,1914089222441812010),(1427,67705712670180088998838368),(1428,113811198918795),(1429,87421711687819),(1430,76171514199766513991082155),(1431,132506990682257),(1432,11745214507),(1433,117570471175457090184601610),(1434,227057741840443),(1435,8412728728487013326993),(1436,599214969023176121141565308990),(1437,1134992876326314011),(1438,20771641895413477735140884063891873826),(1439,9187505493131415535773),(1440,122406174417886809864421391),(1441,132506252443793),(1442,837755300987248698),(1443,1053944579131539622),(1444,10551893426971173191711),(1445,708130115142863273691581767702),(1446,7600842272124739649670),(1447,1134986277444886544),(1448,1134993974026280990),(1449,1080949679992332315),(1450,38689094494809605624029206),(1451,206716776947813),(1452,1053921482944110608),(1453,15827585656013958914062),(1454,15571148995),(1455,38689205319399133575118874),(1456,837769589873172507),(1457,127006680727726),(1458,579412159266043806470562504734),(1459,4722884448507799199770),(1460,5829873772406635765791),(1461,8855491110951476633678),(1462,623996742129880789318294552638),(1463,131952939434096),(1464,138554640253160),(1465,16175136941),(1466,6862891410292029530143),(1467,108203104088588605979025455),(1468,708130114515660456140170567694),(1469,1053910490579599466),(1471,47524079416921671912443929774350786592),(1472,8154023897061214896190),(1473,7600896314764337471503),(1474,138554572284001),(1475,8855491099955487432747),(1476,86447494099215536036773902),(1477,9297870667660967288857),(1478,86445058993837034822688782),(1479,8855148809893817745441),(1480,127558852591655),(1481,711654513232846881),(1482,136351992578168),(1483,38689795628729638152814624),(1484,133053457694834),(1485,136350717419640),(1486,6346436651865592307745),(1487,5111677294942311331130481947435037),(1488,1026944424125579409),(1489,711652313672720417),(1490,9298240005716868702286),(1491,1035913683047768091),(1492,9297843639464321851425),(1493,8634125667475574325417),(1494,8855139800492855271457),(1495,9297870667662847082529),(1497,8264843959342521901081),(1498,9150233644879191466009),(1499,7674746349707678908561),(1502,2596381185873372065149214003535897)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577925,get4 s2577925 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577925 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cba4f2cb650db5 0x1e82397ca010d42 0x1cba566c7a7159a 0x1344db472f85a6) (w 0x116458984f2936f 0xe5c52a823f0762 0x53c02689b710fe 0x3624dbc0f90296)) (q (w 0x366169846104b2 0x1982056c0ad13c9 0x9663ac874f0c4a 0x34c12d84ed1219) (w 0x2c6c40c40ad815a 0x1572276c5c512c6 0x8f40568259030e 0x234c4f28b6909da))) (q (q (w 0x1afc5cf86e0815b 0x2b605687d30f9a 0xec05180131259 0x24541bb8ba101f6) (w 0x97c14681fb0306 0x1c5c0138acd04ba 0x26cc24180d9015a 0x97414989b7159a)) (q (w 0x148438b802704be 0xb6c3fd80a38a3e 0x9ec0fa828c815b 0xb6c05681a30426) (w 0x180211ec281015b 0x1fd212cc90d050a 0x197458b8285158a 0x1c5c05682db04ba)))) (q (q (q (w 0xe8412d4293847a 0x25fc0d382d914fa 0x52c08f814f10fe 0x19220d3c0f9133a) (w 0x36424182ed056a 0x45c30d40d98a3e 0x97406c43a1893a 0x2b9c1d08aea81b3)) (q (w 0x36452d8b6f0b26 0x69c12e8285151a 0x8f438b82930a3e 0x84a056c0ad05b6) (w 0x9745638435092e 0x2b416d80d98346 0x10bc2908a52847b 0x974563823d0527))) (q (q (w 0x2e52056c2db015a 0x61c12c423d84ba 0x21c443180870416 0x15d42bb884b1116) (w 0x1b7c08b81590286 0x88c53a869911ee 0x9743e8867504be 0x1cb411e875f00ca)) (q (w 0xa3212cc0ad05b6 0x97c5d089b3176e 0xe8612e80f90cba 0x1a62217c0651025) (w 0x1ec217815304be 0x1d7c35e872f0f2a 0x9c3d283a10dbe 0x2e6c05682db0f6e))))) (q (q (q (q (w 0x1cb411e825d04b2 0x69c4db4259815a 0xb6c0518258834f 0x28e056825d1736) (w 0x243414982db01b2 0xb6c05181a304ba 0x2b615682ea8147 0x1c0206cc86105d5)) (q (w 0x28c12e827f015a 0x50c38f85e6815b 0x9663a8810b02a6 0x1a2c12c86450d5d) (w 0x1b44327825f10e6 0x28c430825d004e 0x1b845c089b484b3 0xa4e36a86cd0dba))) (q (q (w 0x1204156cb731671 0x28c430825d1366 0x2b438b81ab04b2 0x19dc586879685b7) (w 0x50c034807b0e3e 0x1afc34d810b1716 0x21cc14982db0ec2 0x97c05188610c9e)) (q (w 0x2b438b81ab04b2 0x2b40d580d884b3 0x28c12e8259050a 0x1d7c0328086815b) (w 0x18ec2ed855f1736 0x19459a864f0afa 0x2b412e823d0ebe 0x2a3c44788d2810f)))) (q (q (q (w 0xb4c49d40ad80ce 0x2db20d5c2f701b3 0x1b8212cc717004e 0xb6e3b086bf16f2) (w 0x14bc28085030b31 0x2c1c1f6805d139e 0x15b4425888b10e2 0x1b7408581430aea)) (q (w 0x1f5c34b86bb0eba 0xbae1f6844a8287 0x3d6291843501e9 0x23dc121806114a9) (w 0x97c02680f50a4a 0x97407c814b029e 0xfb443089e280c3 0x9fc52887130b26))) (q (q (w 0x218412c424384ba 0x143423282ac84b3 0x18a443982db09ee 0x2da40a187ef0c9e) (w 0x97c12e8249015a 0x50e43082430526 0x9426a81ff0519 0x50c012c37f0702)) (q (w 0x974121825904be 0x50e051808700c2 0x2a3c0ffc8bb084d 0x164c43089588487) (w 0x9740a1828514a2 0x50e051808700c2 0x92412f80250165 0x1e044da83df047a)))))) (q (q (q (q (q (w 0x28c01387a50f6e 0x30c0a186df1736 0x21c12e806110c2 0x44407640618146) (w 0x1d44357879f0396 0x3b2043c717004e 0x1b2436c81cb15f2 0x19840348a0e8167)) (q (w 0x4fc32641438d4e 0xcf401f81431032 0x193c2be88730abe 0xa3201fc0b316d2) (w 0xe04059c4d503fa 0x1c5c043825f007e 0x147c12e88c910c2 0xfe03080a30a42))) (q (q (w 0x3e40a5810901d9 0x45c07640878396 0x2b9c0438a8d0396 0x97401f828514b6) (w 0x18428f85210e2e 0xbf406c8b7e807f 0x16bc472887305ee 0x72c56e8af907da)) (q (w 0x1b2434e86e10db2 0xf6c0d5874e81b3 0x4342ba888b1262 0x2d1435387590286) (w 0x16e42cb41438ec2 0xc6412382390956 0x174298852f0386 0xfb41398131025e)))) (q (q (q (w 0x1f3435b8693160e 0x212c43881170c9a 0x50c40c85750ada 0x15d4425864c80bb) (w 0x21fc3008a3a825f 0x26dc08e804d050a 0x108407c814b029e 0x173c47541438a3e)) (q (w 0x2bbc43982fb0cce 0x28240e588e50b5e 0x1abc3cf86191162 0x1c5c01387510da2) (w 0x195c0af80d88357 0x17206cc69d0cf6 0x9405680d916d2 0x130c12481ab04be))) (q (q (w 0x1c5c28f842109b6 0x45c097402590c2 0x2b608b864c80bb 0x172c1068a650675) (w 0xbf405685ad10c6 0x51c069838315d6 0x72c121811700ba 0x1804573818515e6)) (q (w 0x941428a5b151a 0x1c5c013814310c2 0x147c01f85210842 0x1c02012c0a300c2) (w 0x80412e88b703fa 0x175a01fc0a3004a 0x7d443e405d872e 0xfc0d1821304ba))))) (q (q (q (q (w 0x960518025156a 0x2ef4389403f8a3a 0x1865728aeb12a6 0x195a051c3b9039d) (w 0x2da44b8869d02be 0x2a241778b6e815b 0xa1c12e8a5b1612 0x2bca06cc025007e)) (q (w 0x9c012825d050e 0x21b2097c03f0e2e 0x2bac49d898d075e 0xbdc31682fd044e) (w 0x2c24528842b0922 0x146428d8ae70396 0x21c2af860312a6 0x296c032857d12fa))) (q (q (w 0x4bc12e828715ce 0xfc01287170a36 0x2ad4556403f81b2 0x9406c803f14c2) (w 0x29c40438ae6807f 0x23dc0a585f3050e 0x9428d871701f2 0x296a043c03f04ba)) (q (w 0xa1c03040d9850e 0x228c06c828904be 0x10d412e83a9010e 0xfc28d851d0e2e) (w 0x1860128519004a 0x146421a825d158d 0x9401f851b00c2 0x61442e89b480c3)))) (q (q (q (w 0x1c5c013828715e6 0x11e4221825d0a3a 0xfc030802515fe 0x9c143887c804f) (w 0x18457f825d0886 0x5742044025804a 0xfe1618992804f 0x21b2030c62f14a9)) (q (w 0x2ca2043c23b01e6 0x24e451440d983c2 0x48c0908610825f 0x13cc28c8b128287) (w 0x78659586268357 0x5be0b6816f09d1 0x287211cc0570c39 0x2084160423b91c2))) (q (q (w 0x247412b8342847b 0xaec1b3823c8487 0x95e25989a0848f 0x20a212cc42b1581) (w 0x1b6436286e115aa 0x97e20a85370db6 0x96a149c4150dad 0x3ec497825b89de)) (q (w 0xb6e20a86e0855b 0x24bc156802b146d 0x24497839901f6 0x80e07d8afb0406) (w 0x80c156c4150da9 0xac12d897e8407 0x1e3212dc0fb029e 0x96c10142ef8826))))))) (q (q (q (q (q (q (w 0xbee0048a1884b7 0x53c18cc00915b5 0x3ee10180fb04b6 0x267a101c4130f21) (w 0x26c097425b8826 0xcf620a85de825f 0xd0a1bfc4150db5 0x1541d983af0252)) (q (w 0xebc411892c8707 0xcf415680550026 0x3e457d80fb01e6 0xe8643780108733) (w 0x4c15689f30731 0x3cc07c8afb067a 0x247a079c0fb00aa 0xe661b281290726))) (q (q (w 0x13cc1dd83b3088d 0x102602a823f072e 0xb04436830913d9 0xe4e440839309de) (w 0xd1c049808104bd 0x247c1dd8309114e 0x18e4204833d0726 0xab41cc85190a3e)) (q (w 0xee444080fb0526 0x21fa040c05501e6 0x147c31c84091292 0x3cc07d80810a32) (w 0x13bc55c886c8103 0x2bec50e839710fe 0x20607d80f30102 0x3ce23385371391)))) (q (q (q (w 0x1b9212fc4150db1 0x1b72079c4f701e6 0xa9c1a14309882a 0x257c57d4393854a) (w 0xe6602a83b3055a 0xcf600980170679 0x27425a825d0029 0xe6204ec00f01f6)) (q (w 0x272217c0fb067a 0x13c0b982e9015e 0xc9c194834713be 0x109449684a10d42) (w 0x97c07d8055077a 0xf7c42e82db01e6 0xdfc1498433085e 0x2bec1dc8309055a))) (q (q (w 0x3ec19e80550102 0x27413088a6813b 0x53c04d8060813b 0x3e407d887f01f6) (w 0x27407c8949013a 0x287449a823a80c3 0x20404e806101f2 0xee411e406181f6)) (q (w 0x110c26b40818766 0x2061b78080813b 0xb3426a83270de5 0x264426a423d8486) (w 0x18402a892d06de 0xb3607d833d055a 0xba61b7809d0101 0x1024292442f80aa))))) (q (q (q (q (w 0x21b40488175010e 0xc7c31c892b068e 0x3ec49684d50962 0x3e4217836f013a) (w 0x1841668ab700aa 0xb362138054810f 0x1d3a18fc08715f5 0x104c3cb44098826)) (q (w 0x120e4a386ac88f3 0x15442e853309a1 0xb34382892c892f 0x18418f8ab7122e) (w 0x24b2255c08700aa 0xdd418f8ab7122e 0x15403080870956 0x21e275892880c3))) (q (q (w 0x10d40bb80591379 0x1644da880480b3 0xee449684a10e4a 0xd2415380510776) (w 0x15451a885905a6 0x146030844901f6 0x199202cc4130e39 0x2dac241431f8826)) (q (w 0x68448a8a5c8907 0x134194887f14aa 0x53c1de892d074a 0x245c07d80550296) (w 0x14457d8ab701f2 0x69a0d0c2cd00c2 0x13442e887f051e 0x52c0a783bb0772)))) (q (q (q (w 0x245c07d80550342 0x14457d8ab701f2 0x1ab20d0c2cd00c2 0x2744da41a78826) (w 0x12ae0d08055156e 0x21fc145845714a9 0xe9402685250762 0x52c0a780f5125a)) (q (w 0x3e424b80fb134a 0x68402a809d0956 0x26da07ac061156e 0x14844b4892d07fe) (w 0x2adc255849701ea 0x6840308055013a 0x24b2028c05115f6 0x112407d8a35067a))) (q (q (w 0x14457d836500c2 0x295408140f580aa 0x53c278804d0346 0x1541d9871b0296) (w 0x2adc07c805101f6 0x3e648b806101ea 0x3e41b28a351259 0x1842248055156e)) (q (w 0x152028c0f500a2 0x34c50b4061936a 0x14420a86c681eb 0xa9c183892c81f3) (w 0x68602a885901f7 0xea2145c4150d91 0xcf2168c43505a2 0x27cc1664307801a)))))) (q (q (q (q (q (w 0xc1c1cc433d80aa 0x1edc3c082c08733 0x1b9220ac3bb0772 0x1edc3d683cf119a) (w 0x60c3d787bb0f66 0xc7432443cf8302 0x8f611e845790b2 0x2bec1cc805506de)) (q (w 0xea40798292892f 0x97c21a849706fe 0xb6c18488a707be 0xc1c57d83b910ba) (w 0x12ae02a8399055a 0xdbc38289a50581 0x1541cc82ad060e 0x2be413a44b195f6))) (q (q (w 0x8cc48886350abe 0x148c4ef828b0382 0x3e418e832707fe 0xc1c42e82db09ee) (w 0xa4c02a8399055a 0x269402a40f986fe 0xc1c0d080f90582 0x12ac25888a7055a)) (q (w 0xc2402a8afb0772 0x3e61cc8055084a 0x125c42e83fd0fcd 0xab457d839900aa) (w 0x131c14941a1860e 0x2bec29b84a110b2 0x6841bf825f114e 0xab4183885d05b6)))) (q (q (q (w 0x2bec41980550732 0x6861cc8055084a 0xeec0d0851f01f1 0x1b432040f980aa) (w 0x4c00b81028343 0x441b425f801a 0xa2e07b89d28003 0x18c068429381f2)) (q (w 0x1182156c0f9023e 0x3dc16c814f0056 0x14446842db81f2 0x96c2e18478860f) (w 0x33c48b825f10ba 0xc2602a82cd0a6e 0x272a1bfc41316d5 0xfd43b143998a6e))) (q (q (w 0xd21fac53b0a6e 0x94c0b48399087e 0x1c01e8b4d01a6 0x16942b580f90a76) (w 0xd629b85110c6a 0x3e400480f11699 0xe6612f88ba807b 0x125e43884130905)) (q (w 0x11840c382530b3e 0x118629d853708ca 0x18d410c85a51231 0x14ec29b8511006a) (w 0x119c23082ee8433 0x34c1d7821908c3 0xc34029804d029e 0x15448b825f125a))))) (q (q (q (q (w 0x80c1fa80f9034e 0x118401a4219863e 0x52c2c080d3075e 0x97c496830d0432) (w 0x3e40d38055122e 0xd618f820307ea 0x143c10cc4970c55 0x221437544618a6e)) (q (w 0x16a0b6c16b02da 0x5b448185310c86 0x16e21f8537032e 0x4481863d0ad1) (w 0x15e42c1805b0006 0x10fc29b847308e2 0x86428840018a02 0x42400040038a6e))) (q (q (w 0x3c401e814b0402 0x119c17782db0206 0xc7c01a800308ca 0x245c12f892d061a) (w 0xfd407c81a700aa 0x1d3a000c4610406 0x164209878f1426 0x3c40a586330212)) (q (w 0x449e82930206 0xc2429083990406 0x33c1de836b07be 0xffc194885d08f2) (w 0x15448b825f125a 0xe07c82cd060e 0xc28f825b0ab1 0x11e406783df0a6e)))) (q (q (q (w 0x15448b825f10ba 0x246c3814003859a 0x104c3c74035894e 0x1660748632807b) (w 0x24409580c50355 0xd1c1d586390296 0x128444f88590706 0x2694001839307f6)) (q (w 0x16e07c852100aa 0x2745b784c70f75 0x6040c18a350f5a 0xc02a853700b6) (w 0x65e2c580f882db 0x14640b687b700b5 0x18da02dc055084e 0x17ac428860b01e6))) (q (q (w 0x244292828f0bde 0x8f425083471316 0x15421382d107be 0x3ce02d800301f2) (w 0xd1c4c580910c4d 0x1cb44c4875f051e 0x1f4449586bd093a 0x109c11e84a107f6)) (q (w 0x15407987d90f96 0x3ce001819701f2 0x109c1ef809d079d 0x14dc07982bd0c92) (w 0x27602d800300aa 0x28a44418123143d 0x27f451582d5075e 0x65c07c80510136)))))))) (q (q (q (q (q (q (q (w 0x65c0e7805481e7 0x14420b6c09d0006 0x3cc39181911266 0x1ea43d7842b08ce) (w 0x1eb43d98649085e 0x5b415e87b70e7a 0x14429b805b013a 0x221a02dc003032e)) (q (w 0x109c19384991186 0x216449584330a46 0x3e402880fb125a 0xef428f8003032e) (w 0x604134400380aa 0x1541de8003013b 0x23a2001c05b00a2 0x404486405b81ce))) (q (q (w 0x104c3c940f382e2 0xe570800282db 0xa0e7c30b15d9 0x152001c0550776) (w 0x18210cc003084a 0x2030c25f122e 0x144468812d07da 0x97c48b83b30e36)) (q (w 0xb6a000c0550006 0x34408e81030e1e 0xbbc00081a7055a 0xecc4968617064a) (w 0x3e402a80ff0a42 0x97c48b8003069a 0x8640308203019e 0xef449f4001807a)))) (q (q (q (w 0x623c80550002 0x96c29b8a3f0a1d 0x33c23c837f0002 0xbb2000c21900c2) (w 0x67c43e40ff940a 0xa1c0f380ff08ba 0x53c0a58b4d009a 0x3e404383af05b2)) (q (w 0x115427440ff8006 0x17d430f8a171326 0x119c2158a770b3a 0x102411980ff05de) (w 0x5b41d9871b0a3a 0x245c0018519086a 0x33c02888d104be 0xf410c80610406))) (q (q (w 0x1541dd80550002 0x8640cb833c8003 0x185c3d7403d8002 0x1edc51a87ad0f76) (w 0x41b7834d007a 0xb3a01ec00300aa 0x29dc11986b30b4e 0x1ecc3aa828908ce)) (q (w 0x105439e8a350f5e 0x146428e83b3125a 0xd940288197007a 0xc02a800106de) (w 0x48c092860a8003 0x1541dd8000807b 0x186461828c8003 0x3fe3d787790581))))) (q (q (q (q (w 0x40e1118067101d 0x238a0cfc51f0001 0x10a40a5896d0212 0x187c50b84e501a6) (w 0x18d431485a50abe 0x96c11983b30a1e 0x14dc067819f02da 0x400180f900aa)) (q (w 0x144468825f122e 0x33e02a83bb0812 0x3e60e481c3006d 0x33e0008523019d) (w 0xd940cb809d1259 0x1440018055019e 0x3dc04b81508007 0x1541dd800280a3))) (q (q (w 0x27607b88e88007 0xe02a83bd0005 0x6001851b0001 0xe029800f13a1) (w 0x1f4a02ac0010fdd 0x1e5a067c5450a7e 0x291a0b6c7cd148e 0x2aac26a41978862)) (q (w 0x24c42a08430833f 0x1d643b086a70eb6 0x442286c90e9e 0x12742a08706834f) (w 0x1b3c36c869d0db6 0x15043e842038002 0x401282198a7e 0x120c2a08790847b)))) (q (q (q (w 0x1a4c4d6868884b7 0x41018153171e 0x8644c0825a84bf 0x2bc43d6425b8002) (w 0x45aa42938f16 0x1cf406d868e855b 0x408b83d8859b 0x1a2c58086d085a3)) (q (w 0x163457942d99746 0x1c5c033864085b7 0x2cac2c08a250cce 0x1e843cf8853023e) (w 0x2cc438b42ed8002 0x20645a4848f00ce 0x17742ec857b0c0a 0x2bbc368849d1332))) (q (q (w 0xbbe00087a10f3e 0x174c183c63b1235 0x2bbc36889990613 0x1b6a185c7a10f3e) (w 0xc7e00080650e42 0x174c19b88a1148d 0xcf600082fd0b8e 0x160407880f70c21)) (q (w 0xdae08481110296 0x291c1bfc0010861 0x408888e48707 0x22ea1d5c2fd0733) (w 0xc8445d43cf884a 0x14641e783d98806 0x96c3cb43f5874e 0x864032837e84b7)))))) (q (q (q (q (q (w 0xdae1b58a4686ff 0x72c24e8937161d 0xdac08887170d72 0x41bf82fd148e) (w 0x2cec067819686d7 0x4032836b0fb2 0x140401a853086d7 0x15cc3fa863b0452)) (q (w 0x4443a087ef0fe6 0x1f2c35b8219047a 0xdac3b987cd0f8e 0xd6000806504b6) (w 0x6043dd823d04d1 0xef41dc803507f6 0x26ba01ac3df0776 0xdae000854100ca))) (q (q (w 0x52c07880f705d9 0x1e841848a470212 0x101c3d387870f3e 0x14641ef83f5006a) (w 0x291a01ac5210a3e 0x80e101811706fe 0x33c06d80250e91 0x1f6434d86e115e2)) (q (w 0x2d52176c0010406 0x86411e874101b6 0xbb436c87cd0d26 0xbb6000806504b6) (w 0x1eec149823d0599 0xee417683fb0daa 0xa4e1ef83bb077a 0xa4c3d382ef0f0d)))) (q (q (q (w 0x147c28c83df07ea 0x1ada149c0350a42 0x2ebc10c820304be 0x1eea101c06504b6) (w 0xfec07f87ad06d6 0xef41dc820307fe 0x3fe1d383df0776 0xfd407f830b0f4d)) (q (w 0x14641ef80350526 0xd5c37140358a3e 0x1f343e986e105fa 0x10641d383d881ff) (w 0x2e144ad42038a32 0x994575425b8002 0x4d40a5425f850a 0xe9c12f83cd01d2))) (q (q (w 0x98c5b741358832 0x9945b7425f850a 0xd5c142825f079a 0x1943fb425f8832) (w 0x4d4000825f0836 0x101c1ef8203170a 0xd420c8403056a 0xf6209ac3a70a32)) (q (w 0xe9c28c80350832 0x1941ef825a8407 0x2bac01c80ae84b7 0x56c3328689050a) (w 0x101c367825b02ba 0x106420183290642 0xbf418f4039874e 0xd5c55d841a82bb))))) (q (q (q (q (w 0x1f1a0aec00102ba 0x1941ef815d139a 0x80c5c2803901fe 0x14641ef8035026a) (w 0x22ea01ac0010a3e 0x14843aa8039877e 0x4d619e830681ff 0xee41fd823d00c1)) (q (w 0x1d843aa83bb077a 0x1d441ab813482bb 0xf7c07f875b02ba 0x14843ac85190ec2) (w 0x8f40d340ff8a3e 0x1d541dd83b907f6 0x2ac33041358ec2 0xca4328806700d6))) (q (q (w 0x1d6c09a84030ea2 0xbf407f86c907ea 0x1d543a78759077e 0x14641ef83a7006a) (w 0x9201ac5210a3e 0x1bcc3b440258002 0x14fc01288670c2a 0x34c03284250776)) (q (w 0x22043a68403082a 0x4c00b82b10f0a 0x3415782a50566 0x147c29080350556) (w 0xeaa01ac0010a32 0x6442c840ff8396 0x12cc4a941358002 0x57626b84d508fe)))) (q (q (q (w 0x45c168884904e5 0x1e1c0cb879e834f 0x99432241978002 0x8f60fa88868407) (w 0x96e48d884f148d 0x6fa12fc0011669 0x1b6a0dfc3210652 0x33c3ec4293938e)) (q (w 0xbbe00089a285db 0x62075c0eb0f41 0x127447e430780da 0xc2e1428b088613) (w 0x1b4218fc2fd12cd 0x110c4f043219692 0xd7219ec4410302 0xd5c36d435d856a))) (q (q (w 0x15143c8437f8d9e 0x15143e343cd8f2a 0x151c3ca43d98f96 0x151c54443f58f0e) (w 0x151436d43ff95e6 0x151c3cf44038dbe 0x9ac38b81cb11be 0x15143df44098002)) (q (w 0x10a418f44138f86 0x86610c82ec885f 0x1b7c3a3810d0589 0xbb600086990d7a) (w 0x10c633681910cbd 0x10ce3c385430f2d 0xce417e83570f8d 0x1e9a21fc0010676))))))) (q (q (q (q (q (q (w 0x7740b9445581d6 0x1efc0c8874283bb 0x2e144b787a688c3 0x11fe000864a88f3) (w 0x2572241c00112b5 0xbf436c448f8002 0x129e4cf8794892f 0x12ae13888e70895)) (q (w 0x5120a0c0010281 0x420e41458002 0x51e0008146883b 0xf6a258c001102d) (w 0x420f43db8002 0x106e000841a883f 0xcda1eec00107b9 0x419c43378002))) (q (q (w 0xcee000833a8673 0x256225ac0011171 0x42d044c78002 0x13ae00087f489a3) (w 0x25f2276c0010af9 0x432744ef8002 0x1436000853c89e3 0x183a27dc00109f5)) (q (w 0x42f445338002 0x14ee000880a8a6f 0x30a29ec00112c9 0x43fc40c38002) (w 0x157600089048ab3 0x12a2148c0010521 0x440044a98002 0xc0600083008ad3)))) (q (q (q (w 0xb122b5c0011005 0x449242c58002 0x15d600088408adb 0x1c5a2bbc0011305) (w 0x44f1457d8002 0x162e00087f28b07 0x2c1227cc00109f1 0x457b458d8002)) (q (w 0x122600084888b23 0x1db22cbc0011201 0x442645998002 0x167e00089788b3b) (w 0x21aa2d0c0011461 0x45af45a78002 0x3b600080ec8b73 0x2d9a2e1c0011355))) (q (q (w 0x431f45d38002 0x17660008a108baf 0x20220edc00103b5 0x42b245e78002) (w 0x17a600088128acb 0x292a2f9c00114f1 0x455445f58002 0x185600087008c1f)) (q (w 0x12e22b9c0010ae5 0x446044b98002 0x121e00084868c2f 0x2d2a30dc001172d) (w 0x4013461d8002 0x9e5ad84f08003 0x150c3e782070fad 0x854061461f8a92))))) (q (q (q (q (w 0x5fc25f84d88c4b 0xae01581ac897f 0x8520d6c26510f9 0x2bf217ac21305ea) (w 0x512315c14112d6 0x3c42f7462d80d6 0x18be512814f01ee 0x15d617e81cb0ae9)) (q (w 0xd3e1a783e3083d 0x2ee1ce80bb0b6d 0xe76041807f0bdd 0x59431ac0e90d2d) (w 0x17ba31ecb2b0ce6 0x18ba073c0e701c6 0x1a5c0b28673073a 0x39e078863d01ce))) (q (q (w 0x39c35d81610c69 0x18d61318a5081cf 0x18fe35d863d850a 0x1b740ad81570d2e) (w 0x55c31f40e781ce 0x39c0a586dd0c7f 0x82c59e860c8c83 0x244c1cf840f0a62)) (q (w 0x165431d82f905fa 0x3b42c5840d107a 0x15424782910e8a 0x1f5401284f109da) (w 0xa1c13387d70fca 0x1c243bd87b103d6 0xf9c032872b0832 0x1e4c091875d0c6a)))) (q (q (q (w 0x19cc319808b073a 0x19c31e86bb02c6 0x42431f86dd029e 0x53a306c0e70c82) (w 0x18f60a5811d073a 0x58436e86730d76 0x183434b815b02ca 0x4dc05740e781ce)) (q (w 0x18362bd84ec826f 0x26c4496463f828e 0x1e8c3be87b30c83 0x2b0c213464381ce) (w 0x39c3d1877d0f66 0x192e1328a508c93 0x47c326c3190bdd 0xc94068864f823a))) (q (q (w 0x1e8c317892d0766 0x1a5c0ac86dd01ce 0x1ecc3be8649077e 0x92317c6430ce6) (w 0x75c3ae464384c2 0xecc38d464980ca 0x1e8c3be87b30ca3 0x1aec0af867301ce)) (q (w 0x2afa32ec6970c5e 0x13ac31d847308e2 0x9432480550ae6 0xeec384877b0faa) (w 0x1e8c32e842707be 0x1ecc051465d81ce 0x194407387a30efa 0x39c3d1877d0f66)))))) (q (q (q (q (q (w 0x18bc35d815f0ce6 0x28e32e87d70d2e 0x15043ea837d0fad 0x1e8c3be87b30a8a) (w 0x57c33980a301ce 0x28e34b862f0d76 0xdf61c088bb1685 0x57c33980a30f9e)) (q (w 0x1df434b862f0d76 0x1e8c1de80e70f46 0x63c01b40a381ce 0x18be0e5853281cf) (w 0x187e2a3861f0fa9 0x2ba18dc31b0695 0x10ac3e5465183f6 0x440058a848cbb))) (q (q (w 0x291a362ca670d43 0x11dc5ae46e38bb6 0x1c1e0f782728e03 0x1dd2384c2331035) (w 0x5c00c470f8a36 0xd3419b47178026 0x1c760348a0c8e37 0x143238fc34d05dd)) (q (w 0x139c277455b8ab6 0x1c8608682c489cf 0x2772391c37309a9 0x24dc286472d84c6) (w 0xe161c280d08e5f 0x17ca3b4c3e50839 0x29c09c476d85fa 0x4e6302850c814f)))) (q (q (q (w 0x12742a080551309 0x85401582128f53 0xd8e1b1841e8057 0xf2e59b83cb10b9) (w 0x270a3ddc3e707b5 0x13c21fcc85d07f2 0x4241ed47e78b9a 0x1cbe17e872e8fdf)) (q (w 0x1b7a2fac8ef0be9 0x75c39847f3911a 0x2c442e247f580ca 0x1cfa3fbc20b041a) (w 0x1fe63a3854511e2 0xd461aa83510b7d 0xd562a183f705dd 0x15da3ddc1110f75))) (q (q (w 0xb94250457789ee 0x1ada3fdc3470692 0x1242400c7cd07da 0x263c27641398272) (w 0x14ce11985328923 0x14fc401c3bb0fa9 0xa5e14b80cc9013 0x1c6e2e5871b084d)) (q (w 0x202e03280db0559 0x1e5a407c07b0675 0x1a42409c7a7149e 0x205e36b879d02b6) (w 0xf1240dc8af0f39 0x13f41e443c59362 0x13f65a886d08793 0x208e40a85c90f41))))) (q (q (q (q (w 0x1e7c3c380ff0d5d 0x1d4207fc6190ea2 0x102646f84090a8e 0xfd61fa82070865) (w 0x1d92414c5430dc1 0xd6c19c48338726 0x4ec14b863e906f 0x26c4a088348c7f)) (q (w 0xb601680cc9083 0x20d2424c5390c85 0x2b4a001c9390006 0xb6016813b1092) (w 0x212615282a70695 0x21365b785451511 0x86412e884f850e 0x21ae321826110c3))) (q (q (w 0x974321884f0431 0x21be29f859290db 0x20cc0ff487f9512 0x9843f2888586de) (w 0x1f5a321c64310d6 0x1f9401248099012 0xffe14383fe910f 0x94103888d84ba)) (q (w 0x223e4358643040e 0x223c1b7883305d1 0x2baa321c86b0c86 0x20ce321825d050e) (w 0x94435c53f0f29 0x190c419879704c2 0x20ce4378b948c87 0x1052077c44501dd)))) (q (q (q (w 0x4940a144158766 0x111614c861c8287 0xd8a30ec2951019 0x150c3b443638a92) (w 0xeae1f683aa8ed3 0x20ca01ccab50071 0xa642b2480d8506 0xbce0dd82f28533)) (q (w 0xab225cc13b0971 0x6f425f42ad80ca 0x15960328574897f 0x179a2bac1850d41) (w 0xa8405d45e78a82 0x17d62a385f48177 0x53a067c0cf0bb1 0xdc40458345075e))) (q (q (w 0x175e2a285d68bb3 0x15da09ac2950269 0x152430d45778a7e 0x91e15882468c37) (w 0x33a350c0650bd1 0x98c00540cf8a12 0x241c51d87ec8017 0x21be08886ae9067)) (q (w 0x221e443888d0049 0x1d7a446c7851369 0x29242a286bd0216 0x1514338488f8276) (w 0x14fc33a48a18cea 0x23e430a48a38cee 0x190c03d80c310c2 0x4aa453c53900ce))))))))) (q (q (q (q (q (q (q (q (w 0xa240a689430096 0x7ec43f880d12a6 0x218412e83810156 0x1b458148af910e) (w 0x229c45786430c2a 0x1892458c25d00ce 0xa1c451806d03ea 0x22bc29c86431162)) (q (w 0x944308067114e 0x21860fe84d48c4b 0x229e3af853f0ec1 0x1096443842510c1) (w 0x44459d853f0d79 0xdd429f8414915f 0x2234012888710c2 0x221c1438183084a))) (q (q (w 0x97443f802486eb 0xf7c38d442586ea 0x72c13983990b5a 0x146c0888ae705fa) (w 0x1094389851d14b6 0x185412e8625110e 0x21fa1ccc64306ea 0x9741cc80250512)) (q (w 0x151435c402586ea 0x15143af425d8d7a 0x9443643758eb6 0xdac50d402584c2) (w 0x18643d087a70ea2 0x2e4c5d9868a84c3 0xe660d1846286d7 0x1096368865b0dc1)))) (q (q (q (w 0x1b4434580db09a1 0x45c3a746158e72 0x76401546258d9e 0x1c6e40586888c87) (w 0x27e004800f013d 0xbba306c60d1419 0x1b42436cad309fa 0x36c29b48299052)) (q (w 0x1cba443c7390d16 0x11e43c3879f08aa 0x1f4c543881288ab 0x36c25a48138f2e) (w 0x1b5c3f586de911b 0x22c657c80ec8fd7 0x1d3a422c0251089 0x293c2e4471b8e36))) (q (q (w 0x1c6c39b45c9866e 0x21b4368471b8d9e 0x22de1f2879690db 0x26cc1b888ad0bb1) (w 0x11461618450915b 0x1d6a45ccacf0fad 0x145427948bb86ae 0x17431c81ab047e)) (q (w 0x1fca02ec23f072e 0x3342c1423f8776 0x18ec44584888a2b 0x2be402a84ef1162) (w 0x8fc29086c90fe7 0x217437083df019a 0x2b5c36a86cd07f6 0xf7c28a86de819b))))) (q (q (q (q (w 0x1b3436e885d0dc2 0x33606683bb0daa 0x1a9432f88950e81 0xbf419b423f8e86) (w 0x225624e8a4c8a2b 0x22c60868af90d4d 0x285a460c1cb01d9 0x940eb48c99086)) (q (w 0x8e011844c91a3 0xc3e18783150915 0xc56513832312d1 0x238e3ac842b0ead) (w 0x1872351c6a30e81 0xfec21348e58396 0x17fe2ff847491cf 0x16da0e9c58703a5))) (q (q (w 0xe2c5608043058e 0xcec18782df071e 0x1454361842b148e 0x143430285cb05fa) (w 0x3b21c5c4f10bb6 0x15622c3c58b1226 0x10122dbc35902ca 0x156c266440588ca)) (q (w 0x156e46d87ea899b 0x2dea121c7270485 0x22d23f5c5470a86 0x6f448640938126) (w 0x131c35e48b588ba 0x18745a083f291d7 0x10b21cac1cb072a 0x5e42bf8b41026a)))) (q (q (q (w 0xe5410e82210aa2 0x1b6a10ec1cb0b36 0x1452110c6e10952 0x621cac35b00da) (w 0x3c407b827d02ca 0x2ad418a83b484fb 0xbc4f443158e02 0xbe4798907093e)) (q (w 0xd0c22b82f10941 0x25ca178c03505a6 0x1b4337434381e2 0xe5c1a143f38f1e) (w 0x1fb404b809102ee 0xa1400a43438882 0x127e0638a1c88af 0xbd60fa85e305e9))) (q (q (w 0x21f2250c27f130d 0x128455a827f037a 0xbba2bfc5270943 0x2a2230ec54307ca) (w 0x4942f74701837a 0x23be0a7814d01ee 0x1932478c1bd16e1 0xa3c477814b024a)) (q (w 0x109c38287ce8c9b 0x14541a68ac9125a 0x147440484f10b9a 0x148c04887c90f26) (w 0xe7432680290bde 0x1ecc14788ef00ce 0x17be01286490efa 0x1d722dec4710b79)))))) (q (q (q (q (q (w 0x1d12324c06511a2 0x17f43ea464d804a 0x1c162f787a28bfb 0x150447bc51d0fad) (w 0x241613f86349203 0x22320aac1550e39 0x1a5c01287450c92 0x22c14788ee911b)) (q (w 0x281c1b187930ce6 0x244e32484f1107a 0x19cc147839d11dd 0x1924278883d0962) (w 0x1c1444686dd0d2e 0x24143e7888d0dba 0x12c605187cf1202 0x244c1f389f90d75))) (q (q (w 0x2236033861f0146 0x1c12477c51d1171 0x1c1625887cf111a 0x15ec39082810d75) (w 0x943a2864909da 0x241434b87050dba 0x1e8c1e487d68e43 0x151430f85410faa)) (q (w 0x1f3c390877d0f66 0x1c1436e807b0f26 0x1f5a258c72b0962 0x13bc438851d0fbe) (w 0x1e8c324871f0c92 0xf9447b47058962 0x7fa382c7a30e0a 0x12c43be81ff86de)))) (q (q (q (w 0x12c405187048963 0x105e06d84168963 0x23bc5cc82650bf9 0x105c36e85ef0502) (w 0x192425887930146 0x1a5c01287450e56 0x14744044417920a 0x105e20b861f0f46)) (q (w 0x2944258c1bd15fd 0x187c3d18809050e 0x1f54143864a8bdf 0x20242f787cf0a8a) (w 0x1b722f7c61f0f46 0x17f60848117029a 0x1b7403480a30bd1 0x94a325c6730c92))) (q (q (w 0x1c1627685a50b0e 0x34c0a5864f029d 0x1d143d8877b0e0a 0x1d74324864b004a) (w 0x82413684d08c9f 0x94a38fc4ed0b2a 0x87c10d84d101ce 0x52c03380d30e3e)) (q (w 0x193c084811b0bfa 0x1ec43bd84ed0b4a 0x19cc01287450c92 0x105c3ae85ef0c96) (w 0xdbc05940e78e56 0x82c11187cf05d2 0x94c069814f00ce 0x1df43d8877b0b0e))))) (q (q (q (q (w 0x1aec08880250e8a 0x13b42d285950eba 0x17bc32586730c92 0x39c39584170eba) (w 0x1c1406989b88167 0x39c35d81110166 0x19243d8877b0c96 0x17bc3ae80250e8a)) (q (w 0xda059c72b082e 0x18d40d7869701ba 0x1d143d8877b14a2 0xe442b140e7804a) (w 0x14bc1cf82f900be 0x22e424782910262 0x70c07382870fae 0x2c4076858b0392))) (q (q (w 0x52c0a7804d0256 0x13c42b780a501a6 0x44432484ef10e2 0x1c14051875d0d76) (w 0x1d1432487b10ef6 0x1d7435d8111004a 0x2c60518b4880bf 0x21cc3ae805f0dba)) (q (w 0x1b7202fc64909e2 0x2c606980b10c7a 0x1d143d8877b0e09 0x13c443980b1004a) (w 0x4dc21340b18c92 0x2fc13480a70376 0xe740a58b1f078a 0x42408b85fd0dba)))) (q (q (q (w 0x1df43d9805f0162 0x1b7202fc75d004a 0x1fec033808b0bd2 0x1e4c1b88a010146) (w 0x19243d980b300be 0x17bc20b875d0e56 0xf9c14486ba80bf 0x192432d84830fae)) (q (w 0x1e8c053c5ef0146 0x36c222405f80be 0xf841a985be8163 0x20f41a784830ab2) (w 0x2dc1ee40b389e2 0x13c42ed81130a6e 0x187c40487a2817f 0x4c60bf8baa81cf))) (q (q (w 0x4de1a580570635 0xd2210dc4771659 0xce26b82170066 0x1c9210fc3fb1369) (w 0x18cc56442f986ca 0x202c2e586dd066a 0x1a5c3ea85450a1a 0xb0c1de83bb075e)) (q (w 0xb7422d87450f26 0x10d40518649105a 0x1f243e7851d0eba 0x17c05387a30a36) (w 0x4c41dd8a728147 0x28c02f851b0a3a 0x26d2051c0a70f46 0x1df43d980a307f2))))))) (q (q (q (q (q (q (w 0x26d2051c0a70f46 0x29c3d1877d0f66 0x27d21a7c77d0072 0x294453e8a63157a) (w 0xd3e02f834f050a 0x9403088a904d1 0x28c02f834f0723 0x29c3d183bd0776)) (q (w 0x1f542eb87ce8147 0xa0c5288265095e 0x28c3e08649050e 0x11945b8434f80be) (w 0x19244018573019e 0x39c05387a30146 0xad449640e7869e 0x1ecc3be80a70f46))) (q (q (w 0x1f0432485d6869f 0x87c030439d8146 0x1df43d986350a46 0x1e8c12b834f0492) (w 0x146c07380a3014e 0x1424073839d0f9e 0xac0ec81ac814f 0x99402f80a30f66)) (q (w 0x29c3ea80e70492 0x564316405f8c9a 0x8bc1c684e88147 0x181c304854b0b6a) (w 0x6d426284ad087a 0xb84020801f03e2 0x1654552820d0b42 0x188428687ff09da)))) (q (q (q (w 0x10ac09c831109de 0x39e28f805e814f 0x76626a83271369 0x1a1c3448129125a) (w 0x1a5210fc3b30d1e 0x1a44016821f0bae 0x1a6a10fc3bb0d32 0xee444f422f898e)) (q (w 0xecc094821f05a6 0x87e34786870d12 0xeec34c84c700bd 0x146c34d42578a3e) (w 0x148c341425784ae 0x17a12bc25700ca 0x1a64290851d045e 0xcd2188c02d0776))) (q (q (w 0x201428682c30b96 0xc9e261854506b6 0x10d419389b50d29 0x24b44ab86530a32) (w 0x87c34983bb0d32 0x1a1c42e8257005a 0x26d21a7c3b90d1e 0x17a1c6c68f0d0e)) (q (w 0xe341ef82f10b06 0xecc343868f02f6 0x1a6c01683bb0d32 0x10d419342f1869e) (w 0xc9c302842e871b 0x1904329853f0a1a 0x1a5424e853d0cf2 0xd3c34d853f05e2))))) (q (q (q (q (w 0x1a3c188868305fa 0xeec34c83b90d0e 0xb410f82570d26 0xc4627b87a885e3) (w 0xd6c329803512ad 0x1a3c343892d0952 0x95c10f8693065a 0x1a441dd869908ce)) (q (w 0x146434d425785e2 0x95e016869504ae 0x15ac27b851d0d35 0xeec34c8695005a) (w 0xbc4348825700be 0x1a0c032857284af 0x1a542a2846704ae 0xeec34c82f10d22))) (q (q (w 0x17c410822e84af 0x26d2117c0650d32 0x8bc1968327806a 0x95c1d9817b0d06) (w 0x1a3c343892d043e 0xd3e28e822f8776 0x14fc11788d109d5 0xeec34c834f0d36)) (q (w 0x13dc193805e845f 0x95c1a7869b045e 0xeec34c821f065a 0xcd210fc6870d1e) (w 0x148402f422f8fce 0xc9e2a0858a84af 0x160c2e983d109cd 0x9ba19ac4f70466)))) (q (q (q (w 0x15e21a7ca330b46 0x19f21cec3e107c6 0xe7e595828b0946 0x8cc11482310439) (w 0x14342cb85950c0a 0x81c34a421d89da 0x8a62a385490d32 0x1a6a118c26515c9)) (q (w 0x19fa114c5430452 0xe0c34480031182 0x17a1c1c51f0d26 0x2b7c34083830ba6) (w 0x4240928683004a 0x8a433e807f029a 0xe0e145868b07ce 0xa4417e85d315c5))) (q (q (w 0x1a2408880250d02 0x53c044808b0cfe 0xe0c14780f10d06 0x8a433c8b9307ce) (w 0x6bc07c42918d16 0x384572858b01da 0x1a3434282850e0a 0x1a04345822915be)) (q (w 0xe7c33d8117004a 0x70453140f98522 0x45c1428ae501da 0x8a4148839f0cf6) (w 0x3e607c867f0d16 0x1cda1c1c21f0d15 0x1a2a1e2c65f00d6 0x152440342298452)))))) (q (q (q (q (q (w 0x15f42048207170e 0xfe62a487ea87bb 0x10261fc83bb0f3d 0x1dd420bc0e51369) (w 0x10be1fc879f0f5a 0x102446f853f0846 0x1f1a204c7c70402 0x9fc573442f885e)) (q (w 0x1f3429f87cb04ca 0x2852204c409085e 0x1f3426183d9050e 0x108a1ecc4090a82) (w 0x8041ee87510a86 0xdd21eec3d90396 0x72c3aa874d082e 0x102628e83bb07b2))) (q (q (w 0x108e3c2853f0f01 0x762217c18110fd 0x108c217892d02f6 0xeec1d9821904fe) (w 0x21ac3cb417b8812 0x111626d852483b3 0x10240bd83bb114d 0x164a0bdc3d90396)) (q (w 0x9941eccaf30a86 0x116e13f8409840e 0x116e22d851d0fc9 0xf7422d851d08f1) (w 0x36c10f417b82f6 0x1d0c2a2874687bb 0x150c3e2445b804a 0x150c33344778f3a)))) (q (q (q (w 0x9fc1ec44ad8cee 0xfe61fc879e895f 0x9439c85430e91 0x1c8c0fe83d8898b) (w 0x1a421984ad14d6 0x10ce3f2882900f6 0x12b63a885470ebd 0x139e3a885430ec1)) (q (w 0x1f9421085e307b1 0x147e13287e487b3 0x9bc2d588431465 0x2752290c1910466) (w 0x210c106825300ce 0x14e42d685ab10c6 0x19c2c782528a4b 0x4240a5814d01a6))) (q (q (w 0x64429c852504e6 0x131428f84af09ce 0xf6423b44af82f6 0x56c10143d9895e) (w 0x644219829906d6 0x5ec3f2831508ee 0x20a4262822901b6 0x8a63f2826707b2)) (q (w 0x98c13389c110fd 0x230c46342998892 0x8a41dd802504d2 0x14fc3e142998532) (w 0x203421083d98f8a 0x18040e7443384fe 0x9fc21982651612 0xeec1144433804a))))) (q (q (q (q (w 0xa141d586bc88ef 0x229c0bd81d90e02 0xa645b882010866 0x7fc23b853f0f96) (w 0x76623b84230452 0x9cc03685a9066d 0x22bc1a6889305fa 0x229c261887f10c2)) (q (w 0x1b4142887e80db 0xf6421081d90f9a 0xa6421984771146 0x1b6114817b0402) (w 0x76611484bf1369 0xa6611483bb10fd 0x1b414c81fd165d 0x108c0ec42998452))) (q (q (w 0x8a4036838104ca 0xd1a036c2990302 0x24ec3b241d986de 0x2bfa114c2a5054e) (w 0x8a420b42998886 0x105a1c0c06d0532 0x151c3c043ab8532 0x146402f43d98ece)) (q (w 0x10ce258806c882f 0x120415b82e70485 0x146457f8435005e 0x80401282990866) (w 0x81c1c083d907ea 0x1464036424380da 0x80419e802e8533 0x94290889c805f)))) (q (q (q (w 0x12b442388b3082e 0x1b4103817b0506 0x16b430288fc856f 0xa0c256823304de) (w 0x17c0128207113a 0x5ec15b849b0532 0x90e03683f90486 0x1b4121820707fd)) (q (w 0xa1c0c283aa8487 0x1b4258824300da 0x2dbc2a48af280db 0x1b41dd818584ca) (w 0x60c4264243850e 0x22041e542998302 0x14e40a380d3043e 0x1b412182991132))) (q (q (w 0xdc43fd8a00828f 0x51c033807b079a 0x21cc27c81551142 0x14e444782750b5e) (w 0x8cc14c889902f6 0x97422d841706ea 0x16aa0a3c06d0486 0x42406982751192)) (q (w 0x5ec033814d029e 0x105c28e83750466 0x556036824308b6 0x61c0c888b50825) (w 0x14e42d68863041a 0x136c21a845b02f6 0x5540368243082e 0x554088827482ab)))))))) (q (q (q (q (q (q (q (w 0x5ec12e81470806 0x105c28e83750466 0xa24036824308b6 0x5561dd8478828f) (w 0x1b603681470432 0x51e4a1812b0299 0x9a20bdc51b00d9 0x255c4964243804a)) (q (w 0x1214387842284bb 0x1b428d821884eb 0xade1dd82428533 0x9d4173c0391369) (w 0xeec10c806d0302 0xade036851b056e 0x1b413a8299078e 0xa6403682750072))) (q (q (w 0x9d60c1842e8073 0xadc133817b0072 0x1ff214cc4090073 0xa6603682990a2e) (w 0xe414c851b08f1 0x5ec3f2406d80da 0x213a01cc03900da 0x14e401c80c3086e)) (q (w 0xa0c511406d850e 0x30c1dd806d0a36 0x2bfa036c5390072 0x146c14188990262) (w 0xffc29c80390186 0x81c0c2413180da 0x1b6143806d0262 0x1f9413a842305cd)))) (q (q (q (w 0x1282098c06d0432 0x1b40aa417b8a46 0x178c015406d8262 0x4c40128265035a) (w 0xe4061806d156a 0x7d40d641558a72 0x30c55a81550262 0xe603685390072)) (q (w 0x280415e82bf0815 0x298c5ca406d915a 0x1b0c29483008263 0xb428686050916) (w 0x1a620aac03905fa 0x19d436f815904c6 0xe403d860c830b 0x4ec142836a8433))) (q (q (w 0xa660b2867c84eb 0x1bda15bc0390999 0x81424842bd860e 0xe414a85330466) (w 0x5340a7810901a6 0x13cc02f420580ce 0xb9e26d8434857f 0x143a183c0390839)) (q (w 0xe4288433d8072 0xe0601c850a86eb 0x14c21cbc39700bd 0xe426443c78072) (w 0xf6601c852c879b 0x106a1fac039083d 0xe429743f98072 0x100e01c84b487ff))))) (q (q (q (q (w 0x120a204c03911ad 0xe4268440b8072 0x15601c80548827 0x13b220dc03909d5) (w 0xe423f441d8072 0x108e01c84ee883f 0x1432217c03909e1 0xe436144338072)) (q (w 0x10de01c8536886b 0x97a22dc0390a75 0xe42ac425f8072 0xe9626d83a488ef) (w 0x15a223cc039107d 0xe4180447f8072 0x120601c8a428603 0xbba241c4db134d))) (q (q (w 0x136c55942ef8072 0x12b626d8aca8923 0x162a257c4db1589 0xe44a844b18072) (w 0x122601c8488896b 0x2d5a25fc0390b41 0xe438544c58072 0x133601c85a68993)) (q (w 0x16e2268c03910d1 0xe407644e78072 0x13ae01c85c281db 0x33a276c0390ba5) (w 0x136c0ed40cf89b6 0x13be01c86a083b7 0x15ca278c0390c1d 0xe430b44f38072)))) (q (q (q (w 0x121e01c848689f3 0xab20d5c1ab00bd 0x136c18c42ad8072 0xbee26d82fa8633) (w 0x17a11dc4db0475 0xe409a4035806a 0x123e01c848e826b 0x14ca253c4db094d)) (q (w 0x297c02f450b8072 0x9e01c80268a1b 0x1cba09cc0390271 0xe431f450f8072) (w 0x145e26d88e08a23 0x1fca130c26100bd 0xe431745198072 0x148601c86148a3f))) (q (q (w 0x1c6a292c0390bd1 0xe4436452d8072 0x14c601c88868a5f 0x1c1202ec05d00bd) (w 0xe446045338072 0x14e601c85868a6f 0x65a02fc34300bd 0xe41c541978072)) (q (w 0x2ce01c80b28687 0x16da1c5c0390ab5 0xe405f453b8072 0x29e01c80a6817f) (w 0x8ba1c6c4db0719 0xe419a422f8072 0xe601c821c866b 0x98210ec09b0a0d)))))) (q (q (q (q (q (w 0x212c3a8812d08b6 0xb421188711116 0x70428542618f4e 0x5ee28e817a89b7) (w 0x10bc1ad85cd0a29 0x6431b86f70c16 0x23c04d81d7051e 0x20e40a68b2100ce)) (q (w 0x5ee0bd8523004a 0x10ba0ebc0550c75 0x14f601683ed0dc6 0x5ec091883904f1) (w 0x9e62f2886682f7 0x4441f6848904e5 0x23e0478b2284e7 0x248c097805710f1))) (q (q (w 0x8cc20940578136 0x10cc2158b248a7f 0xb43c6878f0a83 0x211402985808a87) (w 0x7e424981e703ca 0x70424d850f04f6 0x126c0e084930a86 0x142c01287408a87)) (q (w 0x1d02285c6d9022e 0x34c285881f142e 0x19420e85a50476 0x1d64003800f00a6) (w 0x150c13d81e703ca 0x8ee0fc84930382 0x79402781a3042d 0x28ca0d1c49303f2)))) (q (q (q (w 0x1d24032841d0b4a 0xe043a3450b8ec2 0x16943f08a3315a2 0xe022a1c41d083e) (w 0x1d7c20f84f70fc2 0x53442245438a86 0x2a2c0c3850b0a86 0x68c10d898708ca)) (q (w 0x13c029823b0976 0x13e24981f903ca 0x13a0d1c50f0e9d 0x79a027c27b0a6a) (w 0x124c027821b84f6 0x288c077404f83f2 0x95c0fc849303ca 0x8e410d404f809e))) (q (q (w 0x124c02788cb06ce 0x11fc3ab40ef83f2 0x133c57f41e58eb2 0x3bc28e81e70472) (w 0x3be02781f90926 0xc8c28e823903cd 0x13c07784bd0976 0x2a0a027c49303f2)) (q (w 0x3be36b86d91156 0x10742af822d14b1 0x146c28e8b4683f3 0x8b62338aa48437) (w 0x1cc210dca7f0435 0x8e63ac875716ee 0x102a11dc28b164d 0x1d3a191c7510422))))) (q (q (q (q (w 0xd9e3ad87510c36 0x124e35b81570db1 0x219a25dc2330a3d 0x12f62518b2b0516) (w 0x56c0b286c70cbe 0x26fc145865e899f 0x1ce43fa835d0a76 0x142e0b0840a86bb)) (q (w 0xee41e0835d0d01 0x291c2b0874086bb 0x10bc4e685db0e86 0x1cdc0848739080e) (w 0x1cf439a83bf07be 0x14d626387488783 0xeec1fe85438e8e 0x103c29545458fea))) (q (q (w 0x103e21785db107a 0xc64055853b0cbd 0x103c3a383c30d02 0x1ce41e089bf0036) (w 0x1cec16083290a8a 0x1cdc08487f50dce 0x1cf439a83bf07be 0x2ae39b835d074e)) (q (w 0x49a194c0e50e71 0xebc1a440ab8156 0x13742b541498292 0x91c3a1848f1326) (w 0x1cf416182e50582 0x1d1c1d383df0e6a 0x91e39f841f0bee 0xefc0a483a50761)))) (q (q (q (w 0x91a0a4c73d0e6a 0x49c055814905a6 0x1d1c2c187490212 0x1a02055c7f507be) (w 0x55c0b086c7105e 0x1d2407287390816 0x1cf43a380ab0b06 0x1a943fa83df0e6a)) (q (w 0x1a0428587388157 0x2ac093c3c30776 0x2ae35287f507be 0x49e35283df024d) (w 0x1d1c0a4c2830a69 0x1fd40a44127824e 0xf9c20541498e8e 0xb963fa86a5048f))) (q (q (w 0x5ec36383c306d6 0x5260a483bb0e72 0x197c14589ff105d 0x5840b186c70d02) (w 0xb9635282e502ae 0xd760af89570cbd 0x1ba429184790e81 0x109c1478067069a)) (q (w 0x9a1d2c9ff029a 0xe9436383a7929e 0xc640a743a592ae 0xe9c36383c181ee) (w 0x87c1ae8957074a 0xb9439c892d077a 0x49c35287350e7a 0x2ac093c1490fea))))))) (q (q (q (q (w 0x1d1c3fa84c68157 0x29dc1c68a968293 0x5243a4851b0e82 0x109c3a181290e6e) (w 0xecc1dc87f5132a 0x1cc41dd825f0e8e 0x2ac4ab865f024e 0x2ae39a873d125a)) (q (w 0x1ce40b087f5048d 0x160a093c6a50156 0xa1c505414987ee 0x1d1c0a48749043f) (w 0x1ce409386810786 0x2ae3fa86a50156 0x1d1a093cad3098d 0x1d0a093c1270776))) (q (q (w 0xd2439f86a3007e 0xf143f683650102 0x107c29285f700ce 0x56428e8731108a) (w 0xecc320851b0cbe 0x1a041dd8747125a 0x1b1c05587350e7a 0xfe1de81270e92)) (q (w 0x206160832501a1 0xfc05583c1137d 0x251421383b30102 0x2ac01f87350e7a) (w 0x2cfc2a1403f877a 0x1cf401f83bf0802 0xfe05587f50e6a 0x1a92093c089042d)))) (q (q (q (w 0x584363865f097a 0x1a04194815b02ca 0x91e10f87350e7a 0x1ce2172c2890d49) (w 0x1a9412ec16104ba 0x1a0412387350e7a 0x1ce210fc289043e 0x57c0b18681077a)) (q (w 0x87c32f82890d4a 0x1a941ae8a9a843f 0x1a040838650848f 0x1a940b1865f02c2) (w 0x1ce40b086811416 0x39a194c2470d4a 0x1fd413387470292 0x584340821f0e92))) (q (q (w 0x246c3a0835d8e72 0x29a43a180550c76 0x58c1fb865f0652 0x1cf415d82470e72) (w 0x87c3a487f50e6a 0x17841fc42478d4a 0x176c24487408653 0x10bc076835d0c76)) (w 0x1fd442f811100aa 0x87c3a4873907ee 0x1cd439e8b370d4a 0x6bb)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1585329197751197713),(1,113811198828683),(2,14647012050793696149510),(5,125355869544583),(8,125355869667467),(10,125355869667475),(12,657604719695413264),(17,7261360160768999016160686343028808),(18,183),(19,279240771163627534),(21,1035927981598785704),(22,63),(23,8523413689381267243055),(25,8892267506062165663886),(26,14832746610),(27,2028404386284037923462673126735878),(28,170159960976375129216541567057085384114207),(29,6198790635633893277830),(30,8855279415932480438384),(31,123707272880182),(39,1941675),(40,113810125045895),(42,3383358),(43,8523328103394617475206),(44,96217938993297),(45,113810125037703),(46,1053956124540297330),(47,8523418195731351330930),(48,9298276008123998371992),(50,516155),(54,9298172436875897438353),(64,37887460534932656155899285778122096792),(66,96218610016391),(67,1117024664487215302),(71,129204361617547),(73,113812004266123),(78,13892837511),(79,927828394523099279),(81,86441110967249853105750033),(83,11327920130544305618217787722030965290764719144994),(85,100066028052534),(86,711654513233231905),(88,86441110935733452277014553),(89,123314123386399516724281376),(93,2028471242300489109506482273075206),(95,333300459433615379),(97,11677450286),(100,9298276032309361516649),(101,1012654900665982928595003260938),(102,1013431425616298014),(103,9298240003512141242430),(104,66498742214450520209424524),(108,129206509232267),(114,1139536065151606978),(115,1925234),(117,8855491120847081283680),(118,3959767066),(119,7342811701979354568379362254905374),(121,614090803558139176332473483398),(122,1396198905330753591),(124,8264825971883792146456),(125,1058471271858823371),(127,623992510225348303166047518767),(128,873791246241448070),(129,354088634336927805585771323409),(130,113810125045905),(140,14942159969718018203654),(147,96218408804497),(148,8412728724089973891266),(151,7637740263871517638790),(152,1116995523670524024),(154,463901001343385614),(155,1053956125547126926),(156,481939041164967978),(160,10551816850933027127318),(161,842260551895662620),(162,10551816850933027094542),(163,837756952335466634),(164,4612231017210728398877),(170,4612203991214984937551),(174,9187564045424129196062),(179,80273610948643),(182,104581381609634144050708506),(183,203417369329699),(184,873790146729820294),(185,873792345753075846),(186,873796743799586950),(187,124804368777350),(188,14905419600110310195234),(189,12550791327),(190,873793445264703622),(194,9150346255768046469153),(198,13208413748962376736809),(203,70730425516595134570414106),(204,1135009369000501275),(205,96217939026059),(206,102816082542622),(207,8892384600202501546150),(208,37783101309046414865981457),(209,62266542385396410239893546),(210,127007485976711),(211,414376249654591519),(212,8523413684433464967302),(213,1117016966496141426),(214,136904499912876),(216,932356186828316687),(217,7302553858654636807934968194465862),(223,1049460222970757265),(231,623997044324487282064853745838),(232,163425616307353245215308726278),(233,14905446625006609326090),(235,3121214),(236,1085491219147604110),(237,9298276037806315667518),(238,7158178969948368552070),(240,74959267587867864047075448),(241,837765199746654346),(242,579425458482892557694504747046),(243,1053944578930204810),(244,1053944579064422538),(249,1135043453593067613),(251,1711436585461702685),(252,4243233056202145833007),(255,132506252337346),(257,136904231329888),(258,5866582561836069412879),(259,16980582641),(264,1008908581582118970),(268,2914864812663677116442),(269,16979976358),(270,8523422696580052148374),(271,139100435169313),(272,623994321178661605931961794590),(276,132506252238926),(278,108203325485551235583762470),(279,481929145895927870),(280,136900741627928),(284,7261682063565781206096727329161263),(285,8264857503684092895328),(286,102266259726495),(287,4868357715826667284894399139856415),(288,102266796662930),(289,16644374680),(290,9187190201017874784286),(291,8117490730421841215521),(293,8633913992245371199630),(299,1532018),(300,13355960682153647923242),(301,4612194984015327518746),(302,4624934141889483943184909155409945),(303,3383355),(304,9298240000217968279581),(311,172627285393450),(312,172627285393434),(313,114860719424487788259008541),(314,1008901434487611423),(316,716152614362857526),(318,5866744738157469376545),(325,10671497351),(327,12550660243),(328,8264843990136363687960),(329,8855491084563197567006),(331,10603716663),(332,45944568216195854193926161),(342,32437740757014),(347,508963937866727472),(348,74961665795172143097921568),(350,62265066808017147323080719),(351,1099002567986659442),(354,10551785325185745502233),(356,1468216364308684806),(357,1468229558448218118),(358,1031424380426772503),(359,172627285393437),(360,1558296054108479519),(364,1008893188151312417),(365,8264916056526427529247),(366,127558852821199),(369,125355601141899),(370,139100435169308),(371,15705333875),(372,1139543211977072834),(373,1711436585998639133),(374,86447346507248549999345784),(375,436899746759032864),(376,127008693747736),(377,10201669766),(378,9187564044322872877229),(380,1058469621383405766),(381,113809520910451),(383,247613398214211335395356065798),(384,522480785270915134),(386,262466865186225991416331452422),(387,193520556802080),(388,109412398870107954765848623),(389,126455112769638),(391,1630361895557537869),(392,4612231017211802509374),(394,16712081639),(396,9597673587),(397,1053956125546889354),(399,13356005721448725102671),(400,708169408146739452767197585440),(401,8264979100318638227488),(403,563012079788113946),(404,226505905635408),(410,4612231017208379564087),(411,1504246261309063182),(412,1504246261309030414),(413,1504245711217672206),(414,25233924212),(417,19109822912281631034563021427169312782),(423,94912114609267250804744242),(424,123314603015258981840576578),(426,4612122911575868964893),(430,66497635396293099126177825),(433,12987016787981905428497),(435,72543814246066554342424608),(436,70729872118832601561677962),(437,8264852999535111446559),(438,132505044328590),(442,25233924200),(444,136899802144798),(445,87421510361227),(446,132506252230801),(447,8855364983771751915550),(448,206716307144808),(449,10201333784),(450,39881302521181481522378353767756202124),(451,594278926414552331282430550159),(453,931007081019862663705517760542),(456,1135043457284538520),(457,13960339651),(458,12322934006825047416849),(459,14161174642),(460,1040455772025577647),(461,13318999609771288756258),(462,14315123814493904764994),(463,716158662616424472),(464,1026916933583356043),(468,1117024664487215311),(469,139104395993282),(474,136904500150466),(480,10671415411),(482,7600878292668978028559),(483,208915598770268),(484,9335174022963675128002),(485,9335079445720152088721),(486,1657386792527921200),(487,132506252452034),(491,114363101986891),(492,208915598835820),(493,190221686226970),(494,1013393482733314071),(503,123315045737123898500644930),(504,123314123386407213708361757),(505,8634004047191259602959),(506,1585320401323032608),(508,193520556802128),(509,8412728729037172129949),(511,208915598835804),(513,279240771163570190),(514,1612416773058781282),(515,138553499295900),(516,206716307136597),(517,53332488470560),(518,68727262158910),(520,10551974489564368805902),(521,34088551858198),(522,15101165688),(523,2072690),(525,8121122878),(526,3539006),(527,3440702),(528,1135039612953878697),(529,3407934),(530,9298167906331724611614),(534,194621209362531),(535,3506238),(536,8486322008206566809616),(537,3473470),(538,481935743167094846),(539,279240771163602966),(540,15100256337),(542,307042983687456028022492430370),(543,100954161428872561093558286),(546,138554170097779),(547,138555110105300),(549,1711436585998639196),(552,1612398074985766950),(553,1010267275345448851108805279782),(554,623994323983093682368382746666),(555,125355601141907),(557,114860719424487788795879453),(560,8855473083357954695207),(564,1612416766616059942),(570,13282196226605859799080),(571,53331683164192),(574,1121523315976298665),(575,4243233078742872473638),(576,13577312602188029493265),(577,9297807598024261525520),(579,126035128903324304725999698),(583,50583038312474),(584,1135043460908097651),(585,8633787881006215995425),(587,1053929179525505054),(591,8486430100651850752134),(592,1135039612953518255),(593,10671595667),(595,9298276019114752237646),(596,4612194984016132833342),(597,37783396492987538063376410),(598,9298239943588489093232),(599,9298276000426477133939),(600,3959832602),(602,355825057190625294),(604,86445796998699725688659990),(605,4243233054552609906714),(607,279249568330498086),(608,1135039063399170220),(610,25233924197),(611,68727597850686),(612,436883250796011542),(613,61147023406922231373257586619848196130),(614,463901001410535438),(615,6715321961301712052249),(616,355810211233259542),(621,770178762158825498),(627,436891499213619226),(629,2914864804417272725521),(630,63225878470682),(631,32437740757006),(632,12987642848256983834656),(633,8121024574),(636,72543149938081230081458238),(637,100957333674368742474727496),(638,1135030262003638302),(642,8634112112688173015079),(643,1040456872140914830),(646,1058473471284396146),(647,486447588930207786),(648,247715023680618510),(650,1504261104783187982),(651,14161166451),(652,47758325821937633248919611),(655,481917599077490714),(656,67706561224914374511542322),(662,62266542718690826251780128),(663,76170591596808658854608926),(664,554652149332885406841196240922),(665,247607957420761704118930849814),(667,58827831894042),(668,30225580726326076767526938),(670,563008782595235866),(671,517948045967941654),(672,4243237584543737692202),(677,14351864145614343323654),(678,132506990739537),(679,14499438098204019736582),(680,14315123789751604543522),(681,14942159955973048975366),(682,15089733908562725388294),(683,37783396502000237560561704),(686,11437765008664094498866),(687,3547451),(690,32341717509559933328547854),(694,100953939941889616323723278),(696,125355869667495),(698,1026916933852004494),(699,4612231017211466842174),(700,14315123807345938333762),(701,3547423),(702,12483674158),(703,1085496165607530621),(704,96217939001483),(705,563016481593065534),(706,13651113095330943262770),(708,13651153627726985224245),(710,1585333595798208592),(712,544988886594994208),(713,138550009200764),(714,3547439),(716,4612194984014522073136),(717,109412398870107956040917039),(718,2176904968926251892750),(719,563003285909782560),(722,3547447),(728,13208332681418425950255),(729,8633913996085943459883),(733,3318087),(734,1349348909589096857882681025443643410027397137),(738,8855274904080005603375),(739,3383631),(740,827011653689239581708784320526),(742,3514703),(743,1008893188419747873),(744,80273610948709),(746,1026937277166174350),(747,66528037625918),(748,1013423729169129617),(749,3514715),(751,711649014735487006),(753,136905372786861),(754,824246152782233734),(755,4612208498113751253054),(757,1035908187906162790),(761,12322861933837510909966),(762,4612231011163414200349),(763,3449191),(764,111611101716619),(767,15053083657681976754216),(768,15235121320),(769,3416427),(770,3481963),(773,1080944184179867760),(776,702641815480746012),(780,138553498763357),(781,508960089508921376),(782,563003285104476192),(784,3416435),(785,3449203),(786,927843788423544859),(787,1116972981198831736),(789,86445058993837034822688790),(790,86441110967250403264217105),(792,128655344132262),(793,96217938968721),(795,1053922586415644778),(796,15705358563),(800,1026944423119003793),(801,8671005642625088069800),(802,123156577886304),(803,16174129257),(808,114360820310152),(813,68725986803744),(814,9150638968851158327395),(849,8634112154473641828406),(866,8670996642022903054478),(882,114852565094406983399596124),(886,92369514070040),(888,623996742093032377856596467912),(889,623996742093032377856596476104),(891,927821796849270862),(893,123156577615968),(894,126456052375686),(895,12987052816778052313120),(899,1414190210337841178),(900,517946396431925274),(905,94569275555868),(906,1035927981598785695),(907,107212048482320),(910,86440483710397902728937489),(915,8892357580805304344770),(916,113810125013137),(918,125356876357785),(948,193522435891232),(950,12322906979729724809230),(989,1558298802350678045),(1005,8855446057364291846193),(1006,113812742332555),(1009,1008908577555079195),(1012,1116994970222583835),(1015,190225914232906),(1016,3088695),(1018,12214329398),(1019,6125881982250684735367682497757198),(1020,13873068562593222631478),(1021,1026942225035681934),(1023,3481959),(1024,1135035759427666013),(1026,74962256293719262832951494),(1031,12322780866295170981919),(1032,1080949679992873053),(1033,827020117424760866123138695182),(1034,1080977169931051089),(1035,8486511167094544711713),(1036,1288061931168718862),(1037,8634112177563386011744),(1038,14020088509751603503133),(1041,1080987069696835665),(1042,1711436585998581813),(1043,13577348635934796931113),(1045,206716307144801),(1047,10671571097),(1048,10671562894),(1049,69823878815972524306120878),(1050,113811198828698),(1051,12322933991431280402446),(1052,11745353863),(1053,86871955701790),(1054,3514721),(1056,113811198828691),(1057,3449143),(1060,13893132430),(1061,3416379),(1064,1134987379708313724),(1065,1008886590141939808),(1066,837749804301860922),(1067,6862904954082770862138),(1068,127007553347786),(1069,12987070839973862440977),(1070,9335079445721964413122),(1073,3481903),(1074,67705712620638843091812430),(1075,819735405792378934),(1079,1008892084880891931),(1080,3416445),(1081,3514655),(1082,113810125070475),(1083,113812004135051),(1084,113811198918815),(1085,87421510426771),(1086,125356071026856),(1088,1597590),(1089,932341340804694166),(1090,132506252337230),(1092,208915598835809),(1093,3416411),(1096,108203104070562660382826534),(1098,13577366650333239771216),(1099,100615985537169),(1101,1085494517078286505),(1106,15503745190),(1108,12550791337),(1109,8633787858466026315806),(1112,837756402578743323),(1115,1135020362305347662),(1117,8855274878243026100282),(1118,138554573168849),(1119,1040445877024596103),(1121,136351657074840),(1122,109412078534791),(1125,1135037413930401964),(1126,3121529),(1127,108864201736338),(1129,927828394320977935),(1130,2170465435547780508135207559380998),(1132,6862832853051513225232),(1133,9298275992726473170974),(1134,91277847263391892178780174),(1137,8634112156672665083962),(1138,91277847448039477437923375),(1139,8412728721890346549405),(1140,113810125013127),(1141,9150287690829002162204),(1142,8264857500385557954656),(1144,138554640253097),(1145,127008761307302),(1146,13651108582383788974135),(1148,11745468558),(1149,1414193508872806426),(1151,8264843986837359870045),(1153,2535600817311215543840439949131810),(1155,8523413689381267292294),(1156,132506722107501),(1157,69518621698681120282239015),(1158,9150666051479267508390),(1159,9298086821201158496334),(1160,1693419988130340967),(1165,1711436585461702748),(1168,13577366650333239574576),(1169,127007486197902),(1171,14094229639),(1174,125359426732226),(1180,113812541137055),(1181,1085491219147604166),(1182,936836143399403659),(1186,15101296841),(1189,14094508182),(1190,6715263390866586460175),(1191,6715398548333900587023),(1193,94569275572254),(1194,1026944423790395545),(1195,123709823754385),(1200,563003285238792254),(1203,13356005721448725102666),(1209,127007687565462),(1210,1558314197057093658),(1211,114363102093451),(1213,14094483479),(1219,1135039612953886892),(1226,8892357587952868163778),(1227,15101296721),(1229,1116992774891454616),(1236,10671538315),(1240,123708816728209),(1242,1085492869623152834),(1245,139103322112205),(1247,6715331001493094449206),(1250,127008760471591),(1254,508960090381475902),(1258,10671472663),(1259,16175169617),(1260,91279765927437541271003163),(1261,1666456664415027250),(1262,125356876357800),(1264,8560329705972183711912),(1267,932325396946477086),(1269,10671472775),(1271,100067102228534),(1272,13651153631026661310546),(1275,129204831092790),(1277,16174129233),(1280,123709823770769),(1281,100066833702966),(1282,127005338452137),(1283,12987016787981905813536),(1284,1414189110826229789),(1286,10551816850933027127310),(1291,1396179110363324438),(1296,8634008580482332352650),(1297,128655344132265),(1298,87421711663243),(1299,136905372827879),(1302,2089335797133173826439968242941962),(1303,123152953589856),(1305,1396179110363324454),(1307,125358487232654),(1308,127558852665510),(1310,113808983597131),(1312,8486511180284925698087),(1314,11745443855),(1315,1558304301116940314),(1319,12322934001327489499150),(1323,837769597793140799),(1324,1414189110826254383),(1325,102266125484090),(1329,11745444009),(1332,8892357580805304238225),(1333,1121528812259319953),(1334,138548934877277),(1335,8264857502583775559738),(1339,226507516420200),(1341,132506722214093),(1343,11745468582),(1344,91819892392071),(1345,13355929156955920621615),(1347,1135035757279961163),(1348,136350985945208),(1350,92369581219870),(1351,8892344068353730928655),(1352,136900741677086),(1353,129203220398110),(1354,8855364996965891448886),(1356,1026944424864243906),(1357,123707272380440),(1358,7600878300365559554063),(1359,1582191371073917348503010435743750),(1360,9298167906338033598497),(1361,6715331001493094588470),(1362,13208386729564038815782),(1363,102265051635847),(1367,76171477306278366437277864),(1368,11745214503),(1370,1974501),(1376,1630361895557521450),(1377,1026944424931246237),(1384,9150404784419448447030),(1386,8855148803289835233310),(1388,86869069873182),(1395,128654404550762),(1396,125355869692072),(1397,113261241761870),(1398,75264524642109965081100456),(1399,1008919573410086987),(1401,123156846411872),(1402,702645114417979425),(1404,86871888060443),(1407,16980517096),(1409,94569275457552),(1412,126455381295206),(1413,9150620988537844391975),(1414,132506722099345),(1417,16913465589),(1418,10671571079),(1420,1067467472507117710),(1422,932347937874485393),(1423,87421711753363),(1424,96217939001489),(1429,87421711687819),(1433,117570471175457090184601610),(1440,122406174417886809864421391),(1441,132506252443793),(1443,1053944579131539622),(1447,1134986277444886544),(1448,1134993974026280990),(1449,1080949679992332315),(1452,1053921482944110608),(1454,15571148995),(1456,837769589873172507),(1457,127006680727726),(1464,138554640253160),(1465,16175136941),(1466,6862891410292029530143),(1467,108203104088588605979025455),(1473,7600896314764337471503),(1476,86447494099215536036773902),(1477,9297870667660967288857),(1478,86445058993837034822688782),(1479,8855148809893817745441),(1480,127558852591655),(1481,711654513232846881),(1482,136351992578168),(1486,6346436651865592307745),(1490,9298240005716868702286),(1491,1035913683047768091),(1492,9297843639464321851425),(1494,8855139800492855271457),(1498,9150233644879191466009)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577925 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cf41ae825d0d01 0x1ce212ec6a50e6a 0x57c0b1868112aa 0x1cd439e825d0cbe) (w 0x101a123c2470d4a 0x2ba12ec247043e 0xfc01a40af820e 0x974123821f00da)) (q (w 0x197c0af8a9a820f 0x41e352825d020e 0x1a9412e81531535 0x219a083c1070d8e) (w 0x280a041c07f0106 0x1902123c10704c6 0x41c12ec7350e7a 0x1cd439e8ac286bb))) (q (q (w 0x14343a0438d820e 0x87c3a4891b0ff2 0x1d0a1d2c63b0c52 0x1cd439e83a5136a) (w 0xe344da43a5807e 0x16f21d3c73d0e6a 0x127444a8921104a 0xfa43fc850d0e82)) (q (w 0x18a431d83a507d6 0x1ccc373873b0c26 0x6bc10f8749007e 0x87e213834d0e8e) (w 0x15b44df806713d5 0x14341d98a390102 0x175c10f873f0b8e 0x109c1a683a70e86)))) (q (q (q (w 0x9943a3838d128a 0x1fd450181b7037a 0x197c0ac86c7007e 0x1cd408382470d02) (w 0x1ce210fc35d0e7a 0x1a04083821f099e 0x10a44024107848e 0x87e117831f0586)) (q (w 0x1cf4123cac31531 0xfc073435d8e6a 0x15b45618996871b 0x1cf41c6842f0b9a) (w 0xe363fa835d0e6a 0x1b1c0a78aa30299 0x197c1c6806700d6 0x1ae1ae873704ba))) (q (q (w 0xbba12ec52905dd 0xfe21aec7510422 0x42c276438d869a 0xe9e472879c874b) (w 0xefe0bf81d50055 0xfae42981570c21 0x27ac0a7827d10a5 0x1a3c0b2866a8803)) (q (w 0x3c4476440f8f36 0x12265c986d088f3 0x12c611981090961 0x6ec05444bd8296) (w 0x1a9c0b186608153 0x117e173845e8377 0x4c00b83eb0d99 0x4f427643eb801a))))) (q (q (q (q (w 0xa24055413d8a7e 0x1ce43fa865b0e92 0x1aba055c107007e 0x14f431b426184c2) (w 0x11560168454899f 0x107a26ec34d0651 0x8cc1a7450b8c46 0x7ce0f987a4869f)) (q (w 0x15020ebc1d71235 0x45c2764525893a 0x13b408886b28a53 0x9439e84170512) (w 0x75a295c51d0eaa 0x295c07387ad07ca 0x6042958593004a 0x2ad43d745358306))) (q (q (w 0x164a29ac5350a77 0x6040c1852b07ca 0x103c394878a8a87 0xb3432d89cd0daa) (w 0x150c069841904ce 0x10742d2873d142e 0x1d540128a570a6a 0x60c0c0852b0b26)) (q (w 0x1edc2488910859b 0x61c22e8b09059a 0x1cf422184411466 0x1d5412f86290a56) (w 0x295c20e85a50a6a 0xb360c080250306 0x14ea220c1911465 0x2c7436a42cd859a)))) (q (q (q (w 0x56c2078b9d0f16 0x99c347865b139a 0x2ad43d785e7095e 0x148c3d6802d07ca) (w 0x164c20c82cd04ae 0x60e0c181810a56 0x39a166c3bd07b9 0x13b420b440f89da)) (q (w 0x12463ee8a208887 0x9a40c183bd0f35 0x1e6c1dd80250302 0x19c1a541818306) (w 0x199c5a783f48307 0xe860c083a087eb 0x18da257c28106d5 0x18e415f452b81ce))) (q (q (w 0x604171453581ce 0x14ee0c0864085c7 0x150e0c0828510f9 0x2172160c1810581) (w 0x60409445458302 0x151e0c0892c8253 0x522a4c1810ba9 0x60400840158302)) (q (w 0xed60c083b48023 0x26522acc1811369 0x604283455b8302 0x15860c08a368a0f) (w 0x21f22b1c1810e4d 0x6044ee45698302 0x15b60c08ae88ad7 0x39207dc18101f5)))))) (q (q (q (q (q (w 0x60456140e58302 0xfee0c083fa8adf 0x29a22b9c1810d89 0x6042ba45878302) (w 0x6b60c081ac8aeb 0x15c21e5c1810795 0x60441945718302 0xf260c083c88b17)) (q (w 0x1fea005c1810015 0x604396458f8302 0x115e0c084568b2f 0x8722d0c18111cd) (w 0x604040421d8302 0x87e0c0821e8103 0x156a0c0c181048d 0xac415d82b507f6))) (q (q (w 0x18ec2af8272848f 0x15420e82b58bb6 0x1abc032879f085e 0x156e504879e87f7) (w 0x30a2d1c1090a6d 0x19420e855f0ab6 0xa244788af28ab7 0x156e2ad86af050a)) (q (w 0xa142d3ca230ad1 0x288c1fd86fa8b53 0xfee3a8855b0b52 0x19c0448aef0b91) (w 0x1943cf842f0b9a 0x79a2adc7870ea2 0x94a2d5c21511f2 0x210c10b818713aa)))) (q (q (q (w 0x1ce43a88065083e 0x26c2ad45ad804a 0x5ec1fd85ad0f42 0x1d4408585308ab7) (w 0xa1413a86af04fe 0x94133826515e6 0x9d61d287508217 0x9439c82970215)) (q (w 0x982085c55b0da2 0x2bcc1438257050a 0x2bcc14387a70622 0x1e8439c855b052e) (w 0x42c3d280250f3e 0xa5c25784028217 0x12be0338216874b 0x14841198751074a))) (q (q (w 0x1a2c06d81b7052e 0x156c368810b04c6 0x288c12b80250e72 0x186428c410b8216) (w 0x14860c38a38874b 0xe92250c2830941 0x1ce414b879f0a86 0x149c3a8855b004a)) (q (w 0x42c2508a230df6 0xe964788aae8217 0x95c15082a313e1 0x4e431181cb0e96) (w 0xa54151829f083e 0x14c425087188a63 0x14c6242851d0f06 0x95c173857f15d9))))) (q (q (q (q (w 0x1e0c24284210492 0x14c6298877f040e 0xa7c2be81cb0271 0x156e3a580650546) (w 0x15e10e80f100ad 0x1e0c3bf84650be9 0x1aa414385e316e6 0x7fc08585a90ad2)) (q (w 0x87614d82d31136 0x42c2d481570d51 0x15c365821d03fe 0xcea02bc29b034a) (w 0x4e42e681c1148a 0x156c02b8763085e 0xa74298874b00ca 0x15e24282a3053e))) (q (q (w 0x23d20d2c2630a85 0x1dca10ec2a10546 0x87214dc05701ce 0x19414d821d8a16) (w 0xa6c291874a8537 0x1d2a02bc0570ee6 0xa6e0738523043a 0xa543a5817b0e31)) (q (w 0xa6c14ac065052e 0x1134323848a852f 0x107c21985f70c0a 0xa8c14f829d005a) (w 0x15c3b782970ee6 0x196032821c80af 0x18144b3851d0f05 0xa7c29187730866)))) (q (q (q (w 0xa5402b87770546 0x874032874a843b 0x87617c854680cb 0x18144b384170f05) (w 0x19414b87730866 0x15c3bb82a3053e 0x943994057852a 0xecc2a4405780ae)) (q (w 0x3ec42c406585a6 0x1c408a8a0c81f7 0x15c06a80ca852b 0x95c29182e68197) (w 0x3dc078885081ab 0x128c14581e0852f 0xa6e0fa856c83c3 0x151a0bfc17f0c85))) (q (q (w 0x14ec33b429d92ae 0x2e2c0ad81590f4e 0x94214fc7850dc2 0x122c0f781d101c2) (w 0x10ac26f83d50272 0x107c42184230c06 0xa8602b8113022a 0xe72151c46d0701)) (q (w 0x21cc1a982951666 0x15c21784770816 0xb421742f9805a 0x1136016896086a7) (w 0x532236c0250e85 0xb402a44df8142 0x20441de87a08a17 0x19c2298c87b023a))))))) (q (q (q (q (q (q (w 0x1e8435c81630e52 0x102e016840a82c7 0xef40b187a10a62 0x47643d80e3023a) (w 0x10bc16185cd087d 0x1e4406383b101ce 0x53c03384ed005a 0xf43ad810901c6)) (q (w 0x943a1887b0012 0x38e08e83bd0f42 0x4764088bad060d 0x25cc483838913b5) (w 0x58c2308a3282c7 0x169411980090186 0x1d0c2118621083a 0x136c10a4163805a))) (q (q (w 0x58c441809b0212 0x1720b1c0250e86 0x220c2ae405d81ce 0x1d0c3df8227018a) (w 0x25cc02e841d0b4a 0x1760168163072e 0xeec3d084a30239 0x14d427a841b0fa2)) (q (w 0x1542f080e300ba 0xb40b1839712e6 0x4743d0405d81e2 0xd41fe81da823b) (w 0xb0c19c834d084e 0x1e441d883bb0a8e 0x51c0638067005a 0x3c421785cd0296)))) (q (q (q (w 0x174135800f002e 0x472007c02d0946 0x3c01680550bc2 0x1d6a007c0e30946) (w 0x1e42007c00f051e 0x15bc213836509d6 0x5c01681590a8e 0x19c4012874307ba)) (q (w 0x3c36d83bd0d2a 0x10da02ac0170a76 0x3c36d805516a6 0xef45c7405d805a) (w 0xb34007805500ba 0x151a02ac00f0db6 0x154236405d9376 0x476016843681c7))) (q (q (w 0x8220b1c02d0415 0xb410641db805a 0x50601681408413 0x28320a2c02d0289) (w 0xb4128420b805a 0x9460168252841b 0x952127c02d049d 0xb42014253805a)) (q (w 0xc1e02b88d484ab 0x196a1b2c02d098d 0xb420943fd805a 0x104e016841a8807) (w 0x107220dc02d1399 0xb420f441d805a 0x108e0168422883f 0x10d2217c02d0865))))) (q (q (q (q (w 0x15c0024433805a 0x10d602b8552800b 0x15e221bc0570aa9 0x15c2a5443f80ae) (w 0x131e02b854e88db 0x240a061c02d0185 0xb423b44db80ae 0x74602b81d088ef)) (q (w 0x12a2275c0571459 0xb423f44a9805a 0xc06016830088ff 0x160a177c02d05dd) (w 0x15c1f74531805a 0x12d601684b487df 0x16622a1c02d0b21 0x15c5a04549805a))) (q (q (w 0x153e02b8b328a97 0x167a01bc057006d 0xb425f4553805a 0x1036016840c897f) (w 0x13221f8c05707e1 0xb427344c9805a 0x46602b811889cf 0x33a2aac02d0bad)) (q (w 0x15c26540cf805a 0x13ce01684f28997 0x186a27cc02d09f1 0xb4247455b805a) (w 0x1576016862a891f 0x1fda2bcc02d0c59 0xb42bb457d805a 0x9e01680268aef)))) (q (q (q (w 0x4e21a8c05706a1 0xb42874139805a 0xd5601683548a1f 0x8fa2bfc057153d) (w 0xb428c423f805a 0x109601684248a33 0xae22c1c02d1719 0xb429942b9805a)) (q (w 0x15c29c453380ae 0x65e01681968a73 0xd0e01680570685 0x2ca2c8c02d0e39) (w 0xada059c057005a 0xb411042b7805a 0x166601688ea8443 0xe205fc02d017d))) (q (q (w 0xcd201cc057005a 0xb40534335805a 0xb410c40a780ae 0x15e02b839c8433) (w 0x28a117c02d045d 0xb418840a3805a 0x52601681488623 0x87a1cec02d0a49)) (q (w 0xb429f421f805a 0xc8e01683228a4b 0x18721b3c02d06cd 0xb40eb453f805a) (w 0x1506016854083af 0x7922cfc02d11b9 0xb40d141e5805a 0x7e601681f88347)))))) (q (q (q (q (q (w 0xd7209ec02d0279 0xb412e435d805a 0xa56016829484bb 0x942016c02d0541) (w 0xdaa150c41d0b4a 0x4ec458436b8276 0xdae1b584888b5b 0x182244c0250481)) (q (w 0x8dc28f4061804a 0x16be2d4828c846f 0x19822dac34d05dd 0x16444a7866f0976) (w 0x30c1a988730416 0x10fe236843e8977 0x164640985cd06a5 0x2b0424581ef03a1))) (q (q (w 0x1ffc21741d185fa 0xa6400c41ef954a 0xd3448483c68533 0xf1c0de89088b6f) (w 0x11b42a845b984d2 0xfe41a685b88aa3 0xd4c285883d0c76 0x1a6c1f2841b0d2a)) (q (w 0x16f6540812e8b73 0x6a22dfc2851605 0x144c22345c383be 0x105c5ae8241057e) (w 0x5cc15982a902ee 0x94c06988808a27 0x8cc20f88430b8f 0xa94231818710aa)))) (q (q (q (w 0x1cd22e4c17702e6 0x5cc2e485cb804a 0xe6407381e88b93 0xa940bb85c90a26) (w 0x8a43bc439982e6 0x144e28e83988453 0x4e442184e10b8d 0xbf412b8433083e)) (q (w 0x61c10788490dee 0x170c0d484630c6e 0x5cc15281770382 0xf9401288670732) (w 0x83e289885110a6 0x2204219c3bd01f9 0x4ec0b9802509c3 0x5ec0d4420f841e))) (q (q (w 0xa940bb820f0d9a 0x83e012839902e6 0x18da1ccc0a70a81 0x172a289c52304b2) (w 0x170e4248067026a 0x1bdc28981f503c5 0x70421786050b86 0x83c2f580c302e6)) (q (w 0x39c12b81e883c7 0x70407641e383c6 0x2154289c11703d3 0x78c0b989390bbe) (w 0x5642cb86868b87 0x95c2e145c78cc6 0x9722e1c1730eca 0x24ec243885313ae))))) (q (q (q (q (w 0x4e43bc83d507a6 0x82c2158541073a 0x7542e386371196 0x21cc289874d0a46) (w 0x70442883530846 0x177c15882a7054a 0x83c2f585c31272 0x78c0b98765011a)) (q (w 0x144c28e874c84bb 0x78c3b289390bbe 0xa941a5825d02e6 0x60c0b98765054e) (w 0x5cc15382a50eca 0x9437e821682e7 0x4e421582568307 0x83c2f582fd0382))) (q (q (w 0x5ce291863702e6 0x3b20f1c23304dd 0x5cc42a86110222 0x7040f1420f8382) (w 0xa140f380e703c7 0x215420e855f041e 0x5ce0b9802510ce 0xa5437f854f00ad)) (q (w 0x1c443dc8873107a 0x10dc05941e787ca 0x1dc0898436841f 0x2cc0658255023a) (w 0x21cc14a86e70e76 0xf942bb40cb86a6 0x9be5ba86c884bb 0xf5634c815b0dbd)))) (q (q (q (w 0x1b6c3678b510835 0x16dc2c6448782b6 0x178431d846509fa 0x20ec28584f3090e) (w 0x10645c983d50512 0xa144c3448782b6 0x13cc33a451381ce 0x15dc27981e08aef)) (q (w 0x594030851308ca 0x13e2289c48704ae 0x182a27cc4190c32 0x2cac14586f70836) (w 0xfe625183f9102a 0x2cac14583e510a1 0xfe420dc4a3169e 0x121c0b2851309f2))) (q (q (w 0xfe620b850b0bc2 0x120e33a84830825 0x2cac0f0836510a1 0x128c14484830516) (w 0x120e1fc848702ca 0x1a9c50b80d30979 0x107435f85a50a3a 0xfe424186bd06ca)) (q (w 0x940838161090e 0x120e0c8825087f3 0x248c20e86b50b4a 0x184400185f90186) (w 0xa2c39480d301e2 0x10641b58af50116 0xfe4012810702c2 0x13d411385348007)))))))) (q (q (q (q (q (q (q (w 0x14942098403120e 0x4bc0bb80d3075a 0xa2c39481e110aa 0x21d42518025163a) (w 0x6413e88e883c3 0x128c43a81e1044f 0x121e012810702ca 0x25cc1cb83651075)) (q (w 0x2c3436d8555102e 0x106416c84f308ca 0xc24383d502b6 0x2c3436d44bd87f2) (w 0x13e6279855508ca 0x12f44f385070dae 0xf540ad841905b2 0x12f61fc8003090e))) (q (q (w 0x119440b852104a1 0x107427984f90b4a 0x106416c84bd01a6 0xc24383d502b6) (w 0xe012810707f2 0xf56001815b0489 0xec0fd81330519 0x42413284ed082e)) (q (w 0x9ac045828b029a 0x128c43a82268267 0x215c353422795ea 0xa2c099814d0286) (w 0x41c1ea82270116 0xc0b08165004a 0x1a9c13f8b9c844f 0xa0452d43d584ca)))) (q (q (q (w 0x9940b083d5050a 0x7c401b43d58006 0x9440ed818f0312 0x169408d826d078e) (w 0x100c299863b0b2a 0x214420d850b083a 0x34c03380c30512 0x17440a5814d1642)) (q (w 0x46e14584a31656 0x41c523840f0c6d 0x2cac251828b004a 0x18da0c4c3530bb6) (w 0x106a0edc51f0a36 0x46c08481890512 0x94083828515d6 0xf54132822702ca))) (q (q (w 0xe3432841898006 0x1c4c143861905e6 0xa2c20c850b0bc2 0x6240b0800304ca) (w 0x53c512827c82c3 0xa141328b028313 0x594001816115ea 0xe0ad8003048a)) (q (w 0x56e5c982850462 0x1a0a0b0c389091d 0xc20c82d901f2 0xf9425540f984ae) (w 0x1a0c34d81170466 0x1a6407c82810512 0x56c01281070cf6 0x2bd207cc0031726))))) (q (q (q (q (w 0x14c20adc4190522 0x1a64144869b1752 0xa6413282e282cb 0x62425181650632) (w 0x3e4001815b073e 0x56c13286ec82cb 0x25c14c42278006 0x105c2dc423190ea)) (q (w 0x5941188689044e 0x56c251839f0312 0xe012800301f2 0x214a07cc4a30475) (w 0x128c43a847911d2 0x59618c841682b7 0x1e7c1fd81a10f41 0xc6407341898ea2))) (q (q (w 0x30c0b287a70312 0x47c4298401012a 0x3e433384a30242 0x256001815b0f0e) (w 0x1d440c4852501cd 0x3e43338025020e 0x30c14487a701a6 0x2540a584790336)) (q (w 0xa04001815b0f0e 0x29bc1bd8852812b 0x596145826b051e 0x53402580a90075) (w 0x57c333828b00fe 0xc1c180950d5e 0x39c20b80fe8077 0x1ca404480c309da)))) (q (q (q (w 0x21bc01d8479029e 0x57c33381650ea2 0x9408380950d5e 0xa7201dc0030706) (w 0xd943b0409581ca 0x25403040a98ebe 0x39609580170776 0xafc27a84130829)) (q (w 0x5dc24482a909da 0x128c29d89b110ae 0x94083810901ca 0x6aa072c28b0076) (w 0x14940d0c3ad0776 0xa2c42a817701a6 0x3940a580f10912 0x39601d8025020e))) (q (q (w 0x182c313849b144d 0x75c22583c70bd6 0x18dc1f6863b0686 0xa0429186110a16) (w 0x214437b82770342 0x53428e80670116 0x5dc0b385d10296 0x133a0d0c28b051e)) (q (w 0x214403686f70a46 0x484084828f0a3a 0x39414581a10286 0xddc2a3406d8076) (w 0x4c1bd804b127a 0x1a9a025c03b00da 0x14ca036c66102be 0x3960a780d30d62)))))) (q (q (q (q (q (w 0x68633480d30a65 0x53c03680e502be 0x41c084811f009a 0x12c0018383004a) (w 0x41c08881a081cb 0x57c072814b004a 0xe0c025812d00da 0xecc068412d8006)) (q (w 0x198432a8525006a 0x1ada0d0c14b01a6 0x1ae4111856501ce 0xd34040806d0d5a) (w 0x251421385590766 0x4c0018383006a 0x12409681a100ce 0x12c072814d0122))) (q (q (w 0x24601281070076 0x94083852500d9 0xecc2b780d0825b 0xe0c048812d01a3) (w 0x34c009804b0006 0x534024803b0296 0x57c35c404981ca 0x155433640918ce2)) (q (w 0xc741dd88590cea 0x4a2072c547084e 0x396072812d8766 0x216435e85550d69) (w 0x151c213831d0776 0x244072815f025a 0xec001838303fe 0x2a9c58a40918096)))) (q (q (q (w 0x80404881470142 0x1aaa048c0490096 0x244072c66302be 0x24602580030706) (w 0x6ac14483650f09 0xaa415883bb082a 0xec25184890556 0x140c28084ca825b)) (q (w 0x72401b41478eb6 0x157c13880ed0386 0x17140a34037883a 0x6c01b87610dd6) (w 0x104c13481af0202 0x18a43098025098a 0x6bc01b41478a16 0x1d7c3da8a890036))) (q (q (w 0xa2414281470c4e 0x91c1a680810212 0xeec2a3856f0b42 0x4b425183b30772) (w 0x9408380490122 0x1afa00dc04b0076 0x166201bc67702be 0x126284853107da)) (q (w 0xa04141803704ae 0xc1c1804b0036 0x20658a84de806f 0x19d2048c32d1109) (w 0xe0c1dd86bd02be 0xdc01d804b0006 0x105200dc01b0502 0x22410a40378562))))) (q (q (q (q (w 0x4c00b800d02e6 0x12c09680e48097 0x30c0bd80030706 0x404134404b8036) (w 0x128c01283bb1072 0x36409740e58336 0x52c07a841681b3 0x110c20e81090b4a)) (q (w 0x1b41dd806101eb 0xe0c012810701ca 0x30c0bd803b0006 0xa32036c04b0036) (w 0x22429d809511f2 0x30c0bd804b00da 0x18200dc03b0036 0x1c4a01dc53b0776))) (q (q (w 0x67413f81531152 0x6c00183830076 0x266a01dc0950a76 0x5c01b81730a12) (w 0x9401d800d0026 0x1b340ac86628077 0x19c08b859c8097 0x198410982170382)) (q (w 0x36c2df81b70502 0xe0c012810702b2 0x6c01d80ad0006 0x1b5c10f8ad880db) (w 0x15641a686db0aaa 0x181401a8945084e 0x9940c2842f06ca 0x1b4367883b151a)))) (q (q (q (w 0xec056804b0302 0xee00d80030706 0x1494036c0e70215 0x42c06d85230ea2) (w 0x94083803b0da2 0xee00d80030706 0x1e82096c0030c89 0x1d443d3803916e2)) (q (w 0x30c0de82810512 0x1e7c36887990df2 0x6c0018025020e 0x5e2097c12d0076) (w 0x290415041478a96 0x57e01285250a1a 0x6dc0af82810ea1 0x36c096812f037a))) (q (q (w 0xe0c01281070da2 0xec061801b0006 0x3400b84e0825b 0x6c012812d0a76) (w 0x9409e8106825b 0x148c353412f81ce 0xc1c18153025e 0x3344ab412f825a)) (q (w 0x1b34066c3b90a8e 0x4b41b5812f027b 0x95c353412f8036 0x151414f85990072) (w 0x1aac358869f020e 0x1adc012803b0186 0x6c1b5813d02a6 0x4b409780030706))))))) (q (q (q (q (q (q (w 0x54c355829d0776 0x4b41b583b9027a 0x4be00d80030706 0x2e3c2a381bf14f5) (w 0x54c355829d025e 0xe0c096836b027a 0x15ba096c01b0006 0x2b400183830096)) (q (w 0x4be00d812d05b2 0x17020a9cbb50dbd 0xb2c022815f898e 0xcdc2aa8471031e) (w 0x83412880b90672 0x144432c86650ce2 0x1734279815901b6 0x2e620e85a506a6))) (q (q (w 0x58c1618b910dad 0x2b5436788370aaa 0x165405c86570db6 0xd4c20e84650b9a) (w 0xd340a988d309e6 0x4bc21385590776 0x2b416c804b0302 0x6c01d80c3025a)) (q (w 0x9408380030706 0x6e2cc86be8007 0xa01dc3bd0005 0xa142c9404b84c6) (w 0x2e60258289015b 0xec05c83e50c89 0x72c06140b98096 0x23ec07385af15ce)))) (q (q (q (w 0xb440d385dd0abe 0xafa096ca5b022e 0xf0c5898a890a62 0x2b4300812d0712) (w 0xa1454684570482 0x9408380b90512 0x2b6140804b0006 0x1c4c4a9815715e5)) (q (w 0x4b606982508173 0x9bc07385190925 0x2a840a4869d07ee 0x2e436f828704fe) (w 0x1b44001826304ce 0x4be056869d0076 0xec056804b0171 0x526249879e8097))) (q (q (w 0x13b20a9c2750d5d 0x4bc0a9826f0b5a 0xec13f8025020e 0x28ba025c04b015a) (w 0x41c1438aa10072 0x1d443cc86f9004a 0x12c03680c3025e 0x2e201cc03b015a)) (q (w 0xc01c806d84c6 0xec3d080ad0076 0x52430c81d68073 0xec1438aa101ce) (w 0xe403681570d72 0x4bc01d80ad0006 0x9fc03640398096 0xec05680030072))))) (q (q (q (q (w 0x13541db85868073 0x7f4001803907d6 0xc03680ad0076 0x2a3201cc03b015a) (w 0x173c142826305b6 0xe6001803b0072 0xee28e84ed10a9 0xea025c2630029)) (q (w 0x424418804d00b6 0x2c050403b905e 0x20c4026804b0076 0x940838287105e) (w 0xee20b80030072 0xa1c02582890255 0x20c4026803b02f6 0xee0018039105e))) (q (q (w 0x215420b823303b5 0xa0c14380c30096 0x41c01d86330516 0x20c402680e9004a) (w 0xc01c882f0212 0x176c523852a8077 0x214c1f2805b86a6 0x13402586f710a2)) (q (w 0xef4145882f0212 0x3fa036c8310116 0x186428580af09ba 0x9fc0fd828501ce) (w 0x20c404583bd00da 0x1b607486330186 0x24142827f0255 0x2c418882f009a)))) (q (q (q (w 0x111c0b082be8017 0x5d442983e504ce 0x134025817710a2 0xedc41781091062) (w 0x2c0748881077a 0x12e00180390076 0x116402f8a7f0141 0xf0c58981ab0a6a)) (q (w 0x5f41cb80c50762 0x134036800b0096 0xedc01d882f1062 0xc01c80e91102) (w 0xd0419f832a8017 0x98428583288097 0x284057834d0b0e 0x6ec53740ad8c32))) (q (q (w 0x16410981870e12 0x7d40fd804b015a 0x424418804d03fa 0x2c1318015051e) (w 0xb041d88025020e 0x3a44a58881076e 0x20bc06383bd080e 0xe401d8003163e)) (q (w 0x2224466833c802b 0x13dc02683bd10a6 0x99c00a88510c4e 0xe44178831009a) (w 0x56005803b0006 0x20c400a83190015 0xec2001c0030072 0xe2c36d400b8a2e)))))) (q (q (q (q (q (w 0x47c03180d0802b 0x15641c24039877a 0x154305403b905e 0x13604680c28097) (w 0x15641b8b590675 0x225c43380a50235 0x2cac14584a310aa 0x128c084805a80b3)) (q (w 0x78202dc28b1656 0x106c02d86f70266 0x219c05284ed082e 0xa2c2518855112e) (w 0x1640848b2b01d2 0x10dc0e480ec80b3 0x16e05980dd01ae 0xe7c14484ed00d9))) (q (q (w 0x219c001853300b6 0x2cac0b385d1112e 0x1bdc061828b0946 0x53c39481090112) (w 0x2cac42a80590296 0x3e402cc28b0946 0x15841d8405b8502 0x22fc16b836880c7)) (q (w 0x13dc2064007800e 0x2b61ab82ee80db 0x1f341f382890d6d 0x2be00183fd0816) (w 0x11fa05cc1130239 0x4e200ec01d003e 0x30a00fc043008a 0x2bc3cf40c583aa)))) (q (q (q (w 0x346012817e815f 0x1982074c3fd0d35 0x1fc451940ed8af2 0x11da08dc46506ea) (w 0x5a4104411f86be 0x10dc1a8412b82d6 0x4ce10a80c2825f 0xf6a0a4c4c50f69)) (q (w 0x1cc20a9c2ef065e 0x1d220abc75305f2 0x54c0f983e503ce 0xd4c439820b023a) (w 0x55e0ab875082b3 0x5863f187690331 0x23ca07dc36f01f5 0x61c08d416782e2))) (q (q (w 0x157208dc8f305ba 0x1d341e583dd0a76 0x5c6169821c82d7 0x22220bac0e10289) (w 0x18ec3af876109ee 0x45c0ac417f8a16 0x12320acc3530bb6 0x285a0c2c1c703e2)) (q (w 0x158c1a4418f87ba 0x176c1f381528333 0x1bc40ec415386a6 0x1d820cdc36f06da) (w 0x22ec3a7419d8a7e 0x1de03b81748343 0x5d620b83fd0f2d 0x1d820d3c4170ec1))))) (q (q (q (q (w 0x6be20b81ab87fa 0x5c44083c301f9 0xef40c740fd801a 0x19820c7c41f1086) (w 0xbc41ee80a302d6 0xd4c43983bd031e 0x5ae0c780a88147 0x5ac051818f0e9d)) (q (w 0x16ba051c025007e 0x15740618285082e 0xbc429683dd0162 0x941a98873077a) (w 0x2c605180e70276 0x1a9420b853d0e91 0x1cdc5b0806b0e82 0x9405180e70162))) (q (q (w 0x9cc35640a38776 0x16a406140b18f1e 0x17b42bd84b902d7 0x1d8426487690d4e) (w 0x39c0518751082e 0x36c1e18682831f 0x1a2a0c7c18f036f 0xab406d83c301d2)) (q (w 0x3a60518417031e 0x4742f0841702c1 0x30a0b0c0a30a16 0x6ee190818f8216) (w 0x6ec0acc41702b1 0x21cc073813b004a 0x5d43c341bb86a6 0x3a607480a30376)))) (q (q (q (w 0x3a437581570e9d 0x3a6051802502c2 0x32c340826702b1 0x3a439c87370e62) (w 0x14a4065c0a3004a 0x1d4c05c820e81d3 0xd4c43982950dd6 0x1d443a78077036e)) (q (w 0xd4c43980a301d2 0x11b402b840a82b3 0x1dc14a81570172 0x1d7c3a8874f0dfe) (w 0x56407487530dd6 0x142c1a985e110e6 0x2aa02bc0a3004a 0x32c02b80a3804a))) (q (q (w 0x1e9c0758a8280af 0x19c27740cb8ea2 0x10fa074c0d30a0e 0x198408a83e106c2) (w 0x38406f808d01d2 0xe2420f862302de 0x11dc205831312e6 0x22042c181810fc6)) (q (w 0x19c1a988730416 0x55e02b80d30a0e 0x138c14484f71711 0x1fa40ab858b0852) (w 0x188c0a4820b0b06 0xd4c20f862910e6 0xe2409d80250a16 0x141c03389730746))))))))) (q (q (q (q (q (q (q (q (w 0x59a0a4c05701a6 0xd3423b415782ee 0xb4c03283490fc6 0x56612a811d00ce) (w 0x1a0a0a4c14900ae 0x141c1e180671032 0x15c0ac80d301b6 0x2ac0a4835310e6)) (q (w 0x3a40ac4149804a 0x5240d740e980ae 0x19c2c1414981d2 0x5243a880650302) (w 0x3a43a6835310e6 0x7d45a3405780ae 0x222c42580b080cb 0xc02b40b190e2))) (q (q (w 0x3a61fe874880af 0x1f120a4c3fd0fa5 0xd8c03e415987fa 0x10dc2b383ef140e) (w 0x14a40734005800a 0x5860c3825080fb 0x8520b3c067042e 0x21cc105806703d2)) (q (w 0x15020b7c11706a6 0xb0c03141758c8e 0x30c08b853680c7 0x1f40b7c0af02de) (w 0xc0b780e70146 0x2a9417082c880fb 0x28e3ac875703ca 0x934272802d09d1)))) (q (q (q (w 0x17041b3832d0146 0x1bac07080df098e 0x188c2fb87310eae 0x1d64471801f083e) (w 0x28e03e8366805b 0xcb405c80010afd 0xb412a801d0146 0x1d5c37588e3003e)) (q (w 0x142c2f087590ea2 0x1f43ad8057004a 0xf941e340018402 0x69c285863b093a) (w 0x1d6c3ac87510002 0x18c0f2400180fa 0x47406980a31562 0x21cc000820b00ce))) (q (q (w 0x6bc02b807d06a6 0xb22000c07d0ea2 0xb607080df02be 0xc1a031c39d0731) (w 0x94c03a82350456 0x6dc20f884304aa 0x8b4235875f00c6 0x1bac3a9823903ca)) (q (w 0x64420f85f70eb2 0x15c3ab80250e62 0x28e0d7875080c7 0x1d6c00080c300c6) (w 0x28a000c00300fa 0x45425d406380fa 0x1bac1968b0d005a 0x1d3a051c0250e62))))) (q (q (q (q (w 0x1bac3a980a305f2 0x119410080010ea2 0x1cc40c881e505c2 0x107c2fb82390eae) (w 0x1f402b8063004a 0xa1c1aa87608147 0x2e60cf8b47069a 0x122c1f88047086d)) (q (w 0xd3424d82ef0a82 0xb8423284d709a6 0x2e40c381e5154a 0x28c06181a50d4e) (w 0x38406d80df0d06 0x1cc43ab86eb0ea6 0x107c2fb87590ea2 0x401284230c06))) (q (q (w 0x1f402b806311c6 0x11945868660808f 0x9411c8b8300d2 0x2a92051c0570276) (w 0x8540c381c102ea 0x19c05180c3042e 0x1d5c031804704aa 0x1f420f85f70eb2)) (q (w 0x6001800100ae 0x10c0f6843503a5 0x38409f8135099a 0x15543af404381be) (w 0x1d6c3ab83c3008f 0x1cc406d868300ae 0x293a031c02500fa 0x116038820b008a)))) (q (q (q (w 0x107c42181670e61 0x9403e807184aa 0x120c06140a380c6 0x210c39887570146) (w 0x9403e8063083e 0xbba031c00300ae 0xcc051c34d0422 0x1d440d2858300ce)) (q (w 0x1a0c1a9887300c6 0x1f4012873101b6 0x25d403783048067 0x10c3b0820b09ce) (w 0xcb401980c30a36 0x12143a887570dd6 0xd4c2ed88730002 0x1cc406f80e100ae))) (q (q (w 0x15ca019c02500fa 0x6942c1806704c6 0xd4c43980010e9a 0x9439880db0d06) (w 0x10c10c40b980fa 0x1d3c05c81678186 0x15c3ab86eb0066 0x1214012807d0e62)) (q (w 0x1f403880018002 0x11441a44033804a 0x1984586837308ca 0x30c0c88b8300d2) (w 0x412a80670066 0x1d5c09d841f0bee 0x9403e873100ae 0xb34000c00300c6)))))) (q (q (q (q (q (w 0x18e01287310067 0x403181810ab9 0x1c61a988730e9a 0x15c13180d114b5) (w 0x4012873107ba 0x1d5c375848502ce 0x1f6012873100ae 0x60c06880850ad1)) (q (w 0x15e403380c30cc2 0x1d3c03e825509a2 0x15c1a9887300e2 0x157c22d89f680af) (w 0xd4c20e863b0bb6 0xcc03586a50a16 0xab401280570002 0x9401f405780ae))) (q (q (w 0xce019811c80e3 0x15e001805701cd 0x1d6a03ec1810001 0x105a023c757008e) (w 0x1a941398749007e 0x18ec03180330e82 0x142c08e85db0abe 0x9402b8353083a)) (q (w 0xc03e85ad0002 0x1f629d800080c7 0x401282cd00d5 0xab40768624810b) (w 0x4ec03e80850282 0xc1a9887300c6 0x216166811c80fb 0xce03e85ad0065)))) (q (q (q (w 0x176c52383df0539 0xcc3a0873706a6 0x18c02b8001004a 0x1cda05cc07d0b5a) (w 0x9405c8033047e 0x15e03e806300ae 0x15a031c0b10f2d 0xf1427740578006)) (q (w 0x9405c80330e62 0xc00080570122 0x1d3408b80848067 0x401987350006) (w 0xa242124001804a 0xce0848001020a 0x436488d90299 0x15c0198af880af))) (q (q (w 0x424082832d014a 0x15e04685aa8067 0x1b2424284ed15b1 0x25d203ec0330002) (w 0x146c3b0819d147a 0xcc1a985db0ea2 0xcc207807d0116 0x1d841f282b880fb)) (q (w 0x6ac3a840858ea2 0x15c51183a08123 0x1b2202bc0c3011a 0x15c05780010a6e) (w 0x215c0518976811b 0x6443ab800710aa 0x10742d2875104a2 0x304069808b00ae))))) (q (q (q (q (w 0x23429b8729020a 0x1f4057803300ae 0x1b7c46d882a800f 0x21042de82168067) (w 0x1f6c1d340578136 0x296203ec75107f6 0xd340ae408d8466 0xcc42d853f0db6)) (q (w 0xd4c41e851b0dc2 0x432b850b0c52 0x39c00380010da2 0x29614484448147) (w 0x644053c0a70b61 0x17dc36b80ef0856 0x1b4c2118603083e 0x2be2058c1cb0d82))) (q (q (w 0x436484ed014a 0x105c27e840a814b 0x436880a3014a 0x15c43a83228147) (w 0x29641a810909da 0x1f1205cc7690ec1 0x644218846110b6 0x940368b0a8183)) (q (w 0x169451981910f8a 0xc2c35a40ed883a 0x3b422d80ef84ca 0x6ac51981910f8a) (w 0x157c2d283530bb6 0x30c285863b083a 0x128c14b800a81db 0x29b41f2887505a6)))) (q (q (q (w 0x146c05280ed0816 0x56c35740ed8146 0x3b43a887a708b6 0x157c1a985db0a36) (w 0x28c285863b083a 0x234144832281db 0x157c05280c3015e 0x2bc0468091083a)) (q (w 0x157c05280c301da 0x39c048c0a3083a 0x3b60488416814b 0x20d443c805300ad) (w 0x5342d1808480a7 0x94060857d00ce 0x10742ca8353107a 0xe92060c0c3015e))) (q (q (w 0x167c03388311186 0x1f12082c0250322 0x30404281050ed2 0x10742ca8353107a) (w 0x21602980c3015e 0x1f6061807d015d 0x10742d2812d029d 0x19c2cf80b88183)) (q (w 0xd4c41e81910182 0x3ba05cc41d0b2a 0x2e43ab87c504e6 0x14c061807d010a) (w 0x157c2ca83530bb6 0x2bc285863b083a 0x25dc53685b480fb 0x15e41a805710ea))))))) (q (q (q (q (q (q (w 0x1f741d880f102ad 0x274483805f0746 0x53202fc02505a6 0x16542cf80670b46) (w 0x15c02f4085883a 0x10a44e283cc80af 0x1e8406587db010a 0x42c1fd80eb0186)) (q (w 0x1f402b87510f4e 0x24405280af01da 0x180c28586130146 0x1b82003c0070846) (w 0x15e32b86db10b6 0x248a03ec84101b1 0x24604d83a9092a 0x23e404882650ae9))) (q (q (w 0x46411b40918136 0x17a04dc17909d6 0x27ba02fc2d30922 0x1d1c14280a384ca) (w 0x1d2422d806d0d4a 0x18ec28d85db0abe 0x1cc42858353083a 0x9439c80e7004a)) (q (w 0x6144ec870680db 0x180c18181f90136 0x62c0c985950abe 0x21420e84230272) (w 0x1b9c39d86a30a82 0x3a204dc0250e7e 0x16cc04d8739082e 0x1b405780530186)))) (q (q (q (w 0x9400086c70e62 0x1c0554053800e 0x39c02f409b804a 0x1c36380530136) (w 0x2152003c001004a 0xca029c5eb0882 0x6b2019c25f0c52 0x127c0a5409b81a2)) (q (w 0x16941e0805301e2 0x14fc42840a5883a 0x29b420d84a306b2 0x29406140b9916e) (w 0x3060d0819c814b 0x23e047883910a5 0x18ec22d83790d39 0x142c01985db0abe))) (q (q (w 0x1b243708353083a 0xd3c0bf40cb8002 0x157c2d2851b0136 0x6445d3409b883a) (w 0x13c451984ed00b2 0x16941a9883d02fe 0x1d5a068c0c3083a 0x36620e85a50906)) (q (w 0x13b40c882e3174d 0x34413280d91466 0x30c05289a901a6 0x146c20e85a50136) (w 0x30a04dc51b0196 0x1abc52084a3011e 0x16942af845b1466 0xd4c20e863b0bb6))))) (q (q (q (q (w 0x1b443a887a704be 0x146c00080250136 0xbba04dc007011f 0x102a065c37f09fa) (w 0x34c20140b98172 0x8cc05cc0b91352 0xf0400080cb0182 0x1c28d80010196)) (q (w 0xcd410187a48183 0x10742af82cf0d5e 0x3043a887a70466 0xf0405c40c18a36) (w 0x146c0bf80330466 0x1e9205cc0070002 0x2e43a887a7066a 0x26c060851b062a))) (q (q (w 0x1b3c2ad86da8137 0xf8408f80228173 0x1e54215846707c6 0x17dc3c687890f22) (w 0x3c3054023883e 0x405c88390ab6 0x34625885808183 0x30c20580230182)) (q (w 0x10742af8367011a 0x1c00080af0172 0x243c2c240238136 0x30a060c78d0f2a) (w 0x7c05d40d9811a 0x102c18684ed06be 0x65427483b508ee 0x1e441198a330856)))) (q (q (q (w 0x1d3c3c687890dea 0x107c311841d0b4a 0x3c068860a81d7 0x23406188390ab6) (w 0x10742af80eb06ce 0x26c05780230172 0x2a0a007c001000e 0x29040e5859b014e)) (q (w 0x42c3ce881b0186 0x1e643a886f90f42 0x107c2fb80af004a 0x26c00784230c06) (w 0x8e00080b8801f 0x1e44254821b0f2d 0x29c2578338814f 0x49c23282c31046))) (q (q (w 0x30c0c3845d08c6 0xb9c057808d1466 0x157c2d283530b9a 0x1c1b38023083a) (w 0x362007c00f0136 0x157c00787510216 0x3e04d80af083a 0x2c4011c5a70185)) (q (w 0x1b440198527050e 0xce05780010d92 0x672053c0250e29 0x15341fd835d0512) (w 0x29c061823908ca 0x96424581c10936 0x17dc057802505fa 0xcc2118603083e)))))) (q (q (q (q (q (w 0x2c647187570e9e 0x30c0c38065014d 0xcc058808d1466 0x10742af85a5015e) (w 0x2dc417a8a908067 0x30a032c207004a 0x1b24119806514b2 0xa6c05340658002)) (q (w 0xf9419883428163 0x238c3b085b1033a 0x1d4c375874f0eae 0x2c406182070bee) (w 0x10742af841f00ca 0x2c4061808d04ca 0xcc132806507f6 0xce057841d0abe))) (q (q (w 0xa1c57f847b14b5 0x18c2019c033088a 0x23451980c3030e 0x10742d2855f0066) (w 0x26c0038033815e 0x196073800f801e 0x208a04dc00f082d 0x1e5c031853f00b2)) (q (w 0x522031c4230e9e 0x405c80630ab6 0x18e04d8065000e 0x62433380f901fd) (w 0x42c3c387a70186 0x404d80630da2 0x212031c065000e 0xff4370409b8322)))) (q (q (q (w 0x16427840b18002 0x164536840a80b3 0x105c0588353107a 0x194031805987f6) (w 0x1d22007c00f000e 0x3c03640638a7e 0xbf43dd82e480cb 0x1ce439883530bb6)) (q (w 0x3c03280af0e6e 0x1ce40748025000e 0x2122003c025001e 0xac41578393070e) (w 0x3c2ad8764801f 0x1de400086cd0ece 0x14fc3c2400f800e 0xe4c1a687670a36))) (q (q (w 0x2d8c3b84065800e 0x19405781cb026a 0x24e41a580c300ce 0x1d3415382a5004a) (w 0x19600380010d9a 0x2d8c452889b0ae1 0x9424c84b3011e 0x5cc15382a50556)) (q (w 0x1c00b800d0026 0x3c0198065001e 0x39c02c403380ca 0x3e00780650066) (w 0x1b7c00085550dad 0x28ca019c0010db6 0x157c2d2808d0a0a 0x11a02cc047083a))))) (q (q (q (q (w 0x15f2019c03301ea 0x10742ca808507e6 0x3c1dd803280cb 0x142c31480148067) (w 0x1d7a00ac0e70002 0x64451987610092 0x1f0c17587c480db 0x142c2d2863b00da)) (q (w 0x1f400d80c3083a 0x1b600a809d0302 0xdc4500808b0b1d 0x3c03680e680fb) (w 0x116c3ec406d8066 0x39403040858ebe 0x23e00a808b877a 0x1f1204ec8bd0931))) (q (q (w 0x6445858757066a 0x2944d480d304a2 0x54012808f0186 0x1b4073841d0b4a) (w 0x130200ac033001e 0xac40b9849903fa 0x340098017054e 0x5601980150556)) (q (w 0x1b61de818100c1 0x8841ad813d0cad 0x1b7c36c86cf08ce 0x12a2047c6db0dae) (w 0x64403240a586b6 0x1d3c05286608163 0x33c04240a58ec2 0xd4c2ed80e50036)))) (q (q (q (w 0x142c31d841d0abe 0x1b404780590186 0x23a02cc3bd0002 0x22e000806d0116) (w 0xa7404580b10185 0x23c02c8035008e 0x155a023c00100da 0xc7c2a48473044a)) (q (w 0x1f143368a770826 0x1efc3e1878d0f7a 0xa74213834d008e 0x108c301850b006a) (w 0x1dc2023c05900da 0x11c3bc87810aaa 0xeec019800f002a 0xf3c2ac4015801e))) (q (q (w 0x156200ac015001e 0x15bc2ac4033806a 0x26c0738774808f 0x107406185a500a6) (w 0x1d343b88173014e 0x3400980170d9a 0x1b8200ac001002a 0x1b7c364851b066a)) (q (w 0x172029c0011526 0x1a7202cc3b30252 0x16437082730302 0x105c173808680b3) (w 0x1741a6822f0586 0x18ec02c86cf0db2 0x176c20e855f0a16 0x436486d906a6)))))))) (q (q (q (q (q (q (w 0x7045028a8c80bb 0x9cc28780c30d3a 0x17437082930612 0x1b6c36480590d9e) (w 0x157c1a985db0db2 0x180c285863b083a 0x2a202cc0010846 0x3ca02ec0e70a36)) (q (w 0x151c01c806d82ee 0x11c417f40878946 0xb0c20484f3096a 0xc9c1d887b90f2e) (w 0x424036804b018e 0x53c0a589a900ce 0x285c06980dd01ae 0x5a4043801b010a))) (q (q (w 0xe0c02e82331466 0x5c420c83bd0782 0x16941a985db0a36 0x18ec314841d0abe) (w 0x30a025c0e70a16 0x264061405d83be 0x21610080a080db 0x30a043c2130185)) (q (w 0x224061408b842e 0x23e10081a88113 0x30a04cc201120d 0x92c061409b9272) (w 0x29e53180c28143 0x2782054c56b0185 0x8040e740b18402 0x31e23e80c28173)))) (q (q (q (w 0x30a068c1ad0185 0x2814061402b8056 0x3662cb80c281af 0x30a049c0930185) (w 0x4c406140dd8722 0x3a60ee80c281cb 0x30a075c3bf0185 0x128406140ed82f6)) (q (w 0x3ce10087da81df 0x20207ac1830185 0x80411e40818402 0x24604880c281f3) (w 0x28414d80890265 0xc00740898112 0x1cd40838006801f 0x5c2003c025001e))) (q (q (w 0x5400380010d9a 0x1c0b88014801f 0xa9c04e83928143 0x24407c80a10556) (w 0x3ec00a800f0a36 0x1b7a007c015000e 0x105c17383bb0236 0x107415a869c8123)) (q (w 0x1b840c0850b06a6 0x1b2436686d90122 0x1c00a800f0002 0xf2417483a88123) (w 0x54007841705ce 0x2343ba409d800e 0x157c04e809b0e9a 0x2440078417083a))))) (q (q (q (q (w 0x17c0078445013b 0x28600a8091001e 0x1e143ba834d0205 0x8a404d874d0e2e) (w 0x28400683931092 0x3c048807d013a 0x3e001832d000e 0x14c03ec3bb000d)) (q (w 0x56001801480a7 0x182048c3bd000d 0x1c025851b008e 0x1f40488053002a) (w 0x146c19a8784808f 0x11c3a6878101ce 0x1a023c0070776 0x34c0b0404b80b2))) (q (q (w 0x1454033814f0116 0x1734044866106b6 0x1d6420e85a506a6 0x14e007874f008e) (w 0x14c1ca80950cc1 0x1d6400383530b9a 0x1d6c007874f008e 0x14e02380150096)) (q (w 0x5402cc0d71219 0x117a04dc04705ce 0x88c24082c308ca 0x1f1c04a866f00aa) (w 0x26c102808d0f1e 0x3c51981e3030e 0xd4c2e6850b0c26 0x12c20e855f0b4a)))) (q (q (q (w 0x14c0038047002a 0xeac0034053882e 0xa1c011405380a6 0x1d343ba8417011a) (w 0x11c20e855f00a6 0xd6c23884fa8047 0x17340448661014a 0x3c3a7844906a6)) (q (w 0x8c3af80470eb2 0x155c2094053802a 0x16ec0298827038a 0xbf418f842d0be2) (w 0x1d3c24e83650346 0x1d843ac875f0eb6 0x180c2858613001e 0x12c01184490846))) (q (q (w 0x1f32029c047002a 0x16404687cb066a 0xb9c0f18a33030e 0x8c20e855f0b4a) (w 0x1560298047002a 0x5ac011809101b9 0x42429c4059808e 0x14ec19280650076)) (q (w 0x1eac02c80530a8e 0x3c02a8035084e 0x1c02380150096 0x200426d83c68077) (w 0x104c01d847108e6 0x1f2c3e387cd09e6 0x8c285863b0e06 0xe42a3403b808e)))))) (q (q (q (q (q (w 0x14ec29b81090102 0x16401d809100c2 0x11c007804b00a6 0x560118015000e) (w 0x5400784450065 0x3e0238023000e 0x23400ac187010d 0x157c2d281e31466)) (q (w 0x111c15f4039883a 0x1d343ba84890072 0xaac15482b3002e 0x1f40238023001e) (w 0x1c03880e6801f 0x1c420b4023801e 0x246a01cc007001e 0xe43a484a90872))) (q (q (w 0x1cfc003874308ce 0x142c31d87410e8e 0xee00780250046 0x9400387350755) (w 0x9cc3a44047801e 0x176c2af803b008e 0x142c1a9841d0c76 0x1a9439880230e82)) (q (w 0x94007800700d6 0xfb412d403b80fa 0x75a023c7370222 0x1cd402f404b87da) (w 0x1b1c01180710076 0x3c01280070002 0xe43a480470003 0x1ac35287310e86)))) (q (q (q (w 0x3c0118741000e 0x40194023804a 0x3c39a802300e2 0x1b42000c007004a) (w 0xe6c23a40078196 0x289c25b83b4801f 0xb0c23484d68047 0x2019c5630332)) (q (w 0x95c000403984d6 0x11e28e80008077 0x1b8200ac0150459 0x148c0004053873a) (w 0x16602e800080ab 0x202ec1250001 0x48c000405f8242 0x196140800080c3))) (q (q (w 0x2035c27b0001 0x9fc0004071818a 0x20601c8a6e80fb 0x2043c8cf0001) (w 0x2a40004089851e 0x2465ca8000811b 0x204ac1430001 0x364000403d807a)) (q (w 0x24e04980008137 0x204ec0e50001 0x3ac00040a181d2 0x2a60768000814b) (w 0x2061c8770001 0x35400040c581de 0x36601c81d081ab 0x10a000c1650001))))) (q (q (q (w 0x1a8c27440398072 0x10e06f80b5016e 0x1a8c3a48ad109c5 0x2de32e87c2816b) (w 0xc640458517124d 0x127412e408b8012 0x1f4a00ac0150f8a 0x63c00a84ad1112)) (q (w 0x18ec04e8055015e 0x1ac21787ff0a16 0x1341a34015808e 0x18e54a8062813b) (w 0x63a00ac0150075 0xf0c34d40dd80aa 0x15ec20883fd01cb 0xf4c1b140e7883a))) (q (q (w 0x10ac00e81390afe 0x142c2f087110f9a 0x1134448825281d3 0xd1c00282f7032a) (w 0xd341af87030f56 0x704074853f073a 0x4fc18d82c30266 0x24c19680e700ce)) (w 0x142c2f0841d0b4a 0x44c02a842f0ffe 0x5822a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,123155973808224),(1,33),(2,2810232850648418918387810474214549608068276251),(3,76171182081796595423379486),(5,108861718675571),(7,2434166482744992814041768730624034),(8,11544101003),(10,1117024664420089902),(12,657604719695413264),(13,1135043456009134108),(14,517972787932028935),(15,58830448975883),(17,1139547611097522370),(18,183),(19,17594266656782),(21,1035927981263224878),(22,193140409412957761349448032266),(23,8523413689381267243055),(25,886437913731315897273422766118),(26,14832746610),(27,15101091960),(28,262474420197709230964178378775),(29,114),(30,1080951332146298992),(31,123707272880182),(33,916146359717950851494646571027),(34,827030388608137522873677111307),(35,253),(36,85770296565875),(37,68727060914205),(38,113809185431598),(39,1941675),(40,113810125045895),(41,623969536612966538943433883678),(42,235),(43,871585958838692238460046278686),(44,15771983918),(45,123155973906577),(46,10671579275),(47,10671595675),(48,10671579283),(49,76171182000718603897716768),(50,157),(53,171),(54,113809051148334),(56,11611234350),(59,10551893424771143294983),(62,173),(64,1008893738108371040),(65,6715330995445109481526),(66,7600707155339020124207),(67,13288784018),(68,1302675),(69,9060638766),(70,1376302),(71,8523413684433464639535),(72,16644374648),(74,87421577379868),(76,8523413689381266964527),(77,1253422),(78,936862535503716398),(79,927828394523099279),(80,873792345753042990),(81,136901412880438),(82,126456052424750),(83,11409891374),(84,1302574),(85,12214755382),(86,508960090381475872),(87,15705309290),(88,8560329705972183662639),(89,1837523630058758176),(90,7505115550092952816780514607906870),(91,9150639029324633497699),(92,623997044324487282064853745711),(93,2028471242300489109506482273075206),(95,40684077965331),(96,7505115550092805134704699698167858),(97,13892837515),(98,16175153198),(99,1121523315976249390),(100,9298276032309361516649),(101,623994323614077709712686841886),(102,1013416579390644254),(103,1135039062928728179),(104,16711516206),(106,227),(107,127005002899502),(108,896300930824207658464999194630),(110,15033172014),(113,131956496031856),(114,138555176222744),(121,8855446040868395819055),(122,126453367750702),(126,136902285377694),(128,873791246241448070),(142,17594266632214),(149,166029410197518),(150,170434436194342),(151,2292159898610926774211236304338950),(153,11409670190),(154,463901001343385614),(155,1053956125547126926),(156,58830449360938),(160,1288047087694594070),(162,1288047087694561294),(163,2028369720335754596056372753874959),(164,1135039055009685536),(169,3579024152264347697167),(170,4612203991214984937551),(172,1135033556780458016),(175,1472695771055865862),(177,1360113478899384334),(182,104581381609634144050708506),(188,14905419600110310195234),(190,873793445264703622),(192,123708951249053),(198,13208413748962376736809),(203,8634085146068742012954),(205,623996742093032377857737351310),(216,932356186828316687),(217,7302553858654636807934968194465862),(247,517972787999858726),(249,1135043460572577885),(251,1711436585461702685),(255,132506252337346),(261,1288047087694594062),(276,123708145270862),(289,16644374680),(295,170427993702438),(296,170427993604118),(298,17594266599438),(300,13355960682153647923242),(316,716152614362857526),(329,8855491084563197567006),(330,1288072926284996619),(331,1134994527406342268),(337,1693419988130259017),(347,62129386946608),(350,62265066808017147323080719),(354,10551785325185745502233),(357,1468229558448218118),(358,123698749366295),(366,127558852821199),(371,15705333875),(374,86447346507248549999345784),(381,113809520910451),(384,63779392733266),(387,264949393471234821048244518918),(391,1630361895557537869),(392,563016481593237611),(397,1053956125546889354),(411,1504246261309063182),(413,1504245711217672206),(425,428),(426,563003285104230429),(434,8389599347),(438,132505044328590),(445,87421510361227),(446,132506252230801),(448,206716307144808),(449,10201333784),(457,13960339651),(458,12322934006825047416849),(466,9298276038364058402988),(474,16711778498),(480,10671415411),(491,114363101986891),(492,208915598835820),(494,1013393482733314071),(503,15053106169082507141192),(506,106394770293986003725320208),(510,8389402656),(511,208915598835804),(514,1612416773058781282),(517,6510313504),(526,432),(527,420),(528,1135039612953878697),(529,416),(535,424),(537,8301854575173032886406),(538,1823976541990764550),(539,1841990940500246534),(542,307042983687456028022492430370),(553,1010267275345448851108805279782),(554,76171182126842490523484202),(571,6510215200),(575,517972787932479526),(587,1053929179525505054),(595,9298276019114752237646),(607,26391433527334),(614,463901001410535438),(616,355810211233259542),(629,255045873156951779398740230154),(632,12987642848256983834656),(645,413),(650,1504261104783187982),(663,76170591596808658854608926),(664,68727597850716),(669,123708078530705),(670,563008782595235866),(671,68725986951200),(672,517973337956999210),(673,66526963695648),(679,14351814606019314769930),(680,247603725516224686323537100806),(681,68725987049504),(682,8121098343),(685,62128917176352),(694,11544125608),(696,11544101031),(701,3547423),(708,13651153627726985224245),(712,76171182126842490523713550),(713,138550009200764),(714,3547439),(722,3547447),(728,13208332681418425950255),(741,1597494),(742,3514703),(748,1013423729169129617),(749,3514715),(754,824246152782233734),(761,12322861933837510909966),(763,3449191),(767,15053083657681976754216),(769,3416427),(770,3481963),(773,1080944184179867760),(776,702641815480746012),(780,138553498763357),(785,3449203),(795,1053922586415644778),(849,8634112154473641828406),(882,114852565094406983399596124),(889,623996742093032377856596476104),(891,927821796849270862),(905,94569275555868),(907,107212048482320),(950,12322906979729724809230),(1015,190225914232906),(1023,3481959),(1031,12322780866295170981919),(1037,8634112177563386011744),(1038,14020088509751603503133),(1041,1080987069696835665),(1047,10671571097),(1054,3514721),(1057,3449143),(1064,1134987379708313724),(1065,1008886590141939808),(1069,12987070839973862440977),(1073,3481903),(1074,67705712620638843091812430),(1081,3514655),(1109,8633787858466026315806),(1122,109412078534791),(1129,927828394320977935),(1133,9298275992726473170974),(1140,113810125013127),(1144,138554640253097),(1145,127008761307302),(1151,8264843986837359870045),(1157,69518621698681120282239015),(1158,9150666051479267508390),(1168,13577366650333239574576),(1190,6715263390866586460175),(1203,13356005721448725102666),(1213,14094483479),(1277,16174129233),(1312,8486511180284925698087),(1319,12322934001327489499150),(1333,1121528812259319953),(1347,1135035757279961163),(1351,8892344068353730928655),(1358,7600878300365559554063),(1362,13208386729564038815782),(1384,9150404784419448447030),(1395,128654404550762),(1397,113261241761870),(1399,1008919573410086987),(1412,126455381295206),(1413,9150620988537844391975),(1414,132506722099345),(1420,1067467472507117710),(1441,132506252443793),(1449,1080949679992332315),(1467,108203104088588605979025455),(1490,9298240005716868702286)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577925 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0xbdc1a6809d0cbd 0x1d244b3853f10b6 0x56400287410d46 0x10bc302850b0bc2) (w 0x17ec0d9400580aa 0x522016c54f005a 0x36c0724005800a 0x140a083fd0e92)) (q (w 0xf5a002c41d0af6 0x22ac1a6848b009a 0x14bc36c829300ae 0x142c2f086d70dc2) (w 0x1402a842f0c0a 0x1601d8047002a 0x11403b80bf01b1 0x1f343cb8a870856))) (q (q (w 0x15ec02a87d30f8a 0x18141a985cd083a 0x32c03183fd085e 0xc02380050076) (w 0x2941d2400581ba 0x1602a8047000a 0x9400280a501a1 0x135c2028348800b)) (q (w 0x14f437b40158856 0x18402e8109012a 0x160548004808b 0x13603682d5026d) (w 0x14e36b80530db1 0x43408e82cd007d 0x14c00281810036 0x11c0e080a101c6)))) (q (q (q (w 0x154026800500aa 0xdbc02784d4807f 0x1a9201fc005007e 0x9c29d809b07ba) (w 0x3d4033809f028a 0x14c01f835310e6 0x70402380a101c6 0x154062800500aa)) (q (w 0x29c01540278116 0x1d0a013c03b004e 0x1d1c3a087490622 0xfe03381328057) (w 0x141dd8003004d 0x14c2002c0250152 0x1f42b8402787da 0x1ac06a80d7121a))) (q (q (w 0x13602a80c5000a 0x16417380c70ad9 0x1360268071000a 0x13400280d70119) (w 0x3245bb40058076 0x242026c7c50f9a 0x13e03282ed04c6 0x1f4a024c0490099)) (q (w 0x6c0278049004e 0xd4c43980650056 0x154023842f0ffe 0x7dc389401b800a) (w 0x994013cae70b26 0x1a52024c07d00ca 0x1ae4162804d84ce 0x12436d874316a6))))) (q (q (q (q (w 0xd4c439804700ca 0x6c02a850b0c76 0x95401c820a8037 0x218c1a988730256) (w 0x8ac1274039885e 0x63421d81788093 0x7142158b77086a 0xe402180e1039a)) (q (w 0x218c12a812b026a 0x124311842f0ffe 0x13e20f88430322 0x1bcc1a6837307e9) (w 0xcc1b6819b0576 0x10bc3ff8353107a 0x7c437a814680a7 0x6341838541097e))) (q (q (w 0x3043c4842b046a 0x1ec03480530f1e 0x124027806700ea 0x188c421842f0ffe) (w 0x13e0028191083e 0x6d40e6843708a5 0x133409a804301c2 0x113c20f862304aa)) (q (w 0x14e21787ff0322 0x1a43ca8b0d0ce9 0x113c232805300f6 0x13c38680b70f96) (w 0x10bc3ff84c30322 0xd943e2404f800a 0x1542027c04f0f86 0x4e400e84a50082)))) (q (q (q (w 0x94200ec1350a82 0x8d400e83070042 0x6342d884e50092 0x1b6437088ab0322) (w 0x1b4c36b88db0dbe 0x10bc3ff804f0d82 0x1420f86231086 0xf6418b80ba803b)) (q (w 0x8423f40418a62 0x82c00f80410326 0x18ec1a9887304aa 0x10628586290546) (w 0x10dc39c83ef0a61 0x1d40378a9d0336 0xa8c05e804100ce 0x1d1c568874109ca))) (q (q (w 0x1b1c05a87490d46 0x74373873b0e7e 0x142c20f86290c46 0x11c00d800500aa) (w 0x1e34535866c803b 0x14ba020c07b00d2 0x10ac029404f951e 0x10bc431812b0072)) (q (w 0xcc15d83b48073 0x19c0c8842f0ffe 0xb41284033800a 0x10ac5bb847f05c2) (w 0xcc3c787890dea 0x64401c807b00de 0x10bc3ff85090986 0xb6002841f1086)))))) (q (q (q (q (q (w 0x95406d82670d21 0x2c6426a4033805a 0x1e343368b0906e6 0x19c03d80690082) (w 0xb6002802d0066 0x4d40da81c5001d 0xd34027400f899a 0x1421787ff002a)) (q (w 0xce03386d70db2 0x122c24d804f09b1 0xcc36783330662 0x11941708589001e) (w 0x1b844558b770b62 0x1b0436986d70db2 0x1ffc3028623005a 0x1402a842f083e))) (q (q (w 0x7428480470986 0xf441ff402d8036 0x7ac27584ff0602 0xce285863b0e76) (w 0xb840da84370bfd 0x11fc0f781630042 0x8401980a28043 0x9541058043003e)) (q (w 0x1d2437385090986 0x10bc431835310e6 0x1a8c39f841f0c46 0xdcc00a401f8e82) (w 0x7c0338a9d129a 0x10bc3ff80550e82 0x74016873f0d8e 0xc00d8005008e)))) (q (q (q (w 0x99403e8aea802b 0x7606686d08037 0x6342728235060d 0x162409a800f09ee) (w 0x11fc170841f0c46 0x10bc3ff8b770322 0x99c2ad8382801f 0x7e12a80db009a)) (q (w 0x36c00f82670d11 0x1ec00d401f84aa 0x164200dc005003e 0xfa4097401f859a) (w 0x1e6437281cd066e 0x2bc3d2845515de 0x18ec2e6855b059a 0x10742ca812b0a16))) (q (q (w 0xd4c12a80e101be 0xd943e84021800a 0x7e12a801f0042 0x2e94010c4a707b1) (w 0x142c31d801f0f2e 0x142c31d8020803f 0x7c03d8797174a 0x1402a80470036)) (q (w 0xb7c0af82ca8037 0x2a1c4078337052a 0x1409585cd0892 0x38406f841d0b2a) (w 0x7e1a9887304aa 0x860f9840b0f49 0xb3401084f70701 0x7c21080b108ca))))) (q (q (q (q (w 0x1405c850b0c52 0x1e5200fc2e704aa 0x2e400f879706ca 0xe0200fc00505ce) (w 0x18a4010c0b108ca 0x129c3ca84210a16 0x6c05c801f00f6 0x141738047002a)) (q (w 0x7432b401b80aa 0x1424b8395149e 0x1b6c1a985cd0db2 0x7e00d80550d9e) (w 0x236c36f84210041 0xb9c00a801f0172 0x154002850b0c52 0x1a00fc01b008e))) (q (q (w 0x234c023801d0832 0x1e002801b003e 0x18ec40e89fb06a9 0xdf4368401d8a16) (w 0x236c032869d003a 0x7c46980070172 0x154173801b0dc2 0x1e0238015000a)) (q (w 0x23cc16e81b9005d 0x1402a82e70037 0x940558015000e 0x56071860a800f) (w 0xc6a003c003000d 0x3dc17d401d80aa 0x1401180b8803f 0x3dc462800a8043)))) (q (q (q (w 0x3cc49040098012 0x1bda005c7a10f4e 0x186403f860b015a 0x602d8001029a) (w 0x8e132807d0021 0x20f430984f10015 0x441183530a16 0x1540578005008e)) (q (w 0x10841214001800e 0x940008021008e 0x1c417805505ce 0x1fc48582508003) (w 0x52c0a680d30106 0x1db400c400b804a 0x8c37b8853057a 0x2c1a985cd015e))) (q (q (w 0x402a841d0b4a 0xc1a00cc005000e 0x6340aa82c7071e 0x1e9c23f804904b2) (w 0x29043ce881b0f4a 0x13c43cc87870e72 0x180c023800b0032 0x108c41e85a50bee)) (q (w 0x41a9841d083e 0x1540578005004a 0x60038089000e 0x60008009000d) (w 0x18640b68553032d 0xd4c2ed8055008e 0x1c000805f0212 0x290409681508003))))))) (q (q (q (q (q (w 0x1864205873910ca 0x10742d2832d00ca 0x141738099008e 0x402a8051004a) (w 0x260038089000e 0x204005c8ff0815 0x7c030805f00ba 0xc00080070012)) (q (w 0x18dc02586108003 0xdf400a80f1052e 0xa41bd804700ca 0x4003814b029a) (w 0x33c585400980aa 0x23c20e85a504a2 0xb9c069802b075e 0x1f400888f1004a))) (q (q (w 0x11c01480850046 0x9a2008c14d0296 0x4406181010776 0xa4012800501e2) (w 0x4003814b029a 0x1c417800900aa 0x18dc0228850800b 0x1541e0806100ba)) (q (w 0x260038005008e 0x5f408080270079 0x18ec030805f00ba 0x4600380050a16) (w 0x25c47480310039 0x2402e80550022 0x40ff8007000a 0x601d80470012)))) (q (q (q (w 0xaa40004005801a 0x261528000800f 0x2006c0130001 0xa9c0004011802e) (w 0x5637780008027 0x1e0200bc76b0001 0x92400180fd0a86 0x1d9c2e5800106ae)) (q (w 0x44000860b0eca 0xec200cc005001a 0x1c00280110866 0x642e582490012) (w 0x92404740198002 0x7606a8009000a 0x182c3b380030ab5 0x44002800d0002))) (q (q (w 0x9e200fc0010eca 0x440028019003a 0x6600c80a9001a 0x7c3058555006d) (w 0x1400080190ee2 0x134200cc011001a 0x1c3b2800312f6 0x436680010012)) (q (w 0x1b344bd8254803b 0x400480070006 0x1c035803e800f 0x16c005401d803a) (w 0x17342f987170006 0x1dd400e82fd06a6 0x343b3876500aa 0x2e0008011000a))))) (q (q (q (q (w 0x2cc0a9810f086d 0x1d94001805b0d56 0x5c00a8767003a 0xaf403980790002) (w 0x1400687650016 0x23a005c0010022 0x7e00480d5000a 0x3c245830f0879)) (q (w 0x2a94215804908de 0x17dc20e85a50986 0x14542118603083e 0xcec163800b006e) (w 0x1d941a985cd05fa 0x1dc409a81c50322 0x7413c85e5003e 0x5400c80550eea))) (q (q (w 0x440068001002e 0xd4213400f800a 0x14541a6800b001e 0x1dd43b283530b9a) (w 0x1fba007c00100aa 0xaf45a1814d07be 0x176c005800f00ce 0x1d9400e82fd06a6)) (q (w 0x3400c80550eea 0x2a40008011000a 0x3e196800b803a 0xdc43b3800308ed) (w 0x1a41a28717069a 0x4366800700ce 0x4c00480050016 0x423b8766800f)))) (q (q (w 0x541a68392802b 0xada00ac0010016 0x1c5c11184cd0362 0x8a401b85d908ce) (w 0x9e400d8771002a 0x2c00380030bca 0x1400080130012 0x3400880d5001e)) (q (w 0xd2c00540058152 0x2003c0130012 0x1a000c0050d9a 0x34c043400580ce) (w 0x14008800304aa 0x10012 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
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
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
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
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h45 h55 h59 h61 h80 h88 h95 h96 h107 h108 h109 h111 h123 h125 h128
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u94 := (R (R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96) u128 128)
  have u92 := (R (R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96) u128 128)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u44 := (R u108 Z2223 108)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u90 := (R u94 (R u92 (R u82 Z1325 82) 92) 94)
  have u28 := (R u92 Z1394 92)
  have u30 := (R u94 Z1500 94)
  have good : Claims4 f s2577925 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1129,Z2371,Z3801⟩,⟨Z330,(R u96 (R u94 Z1529 94) 96),Z2697,Z3923⟩,⟨(R (R Z588 u28 28) u44 44),Z1868,Z2977,Z4006⟩,⟨(R u82 Z909 82),Z2057,Z3496,Z4100⟩⟩,⟨⟨(R u1 Z103 1),Z1189,(R Z2460 u44 44),Z3835⟩,⟨Z349,(R u34 (R u1 Z1668 1) 34),Z2757,Z3942⟩,⟨Z647,(R u98 Z1942 98),(R u127 (R u125 Z3163 125) 127),Z4026⟩,⟨Z952,(R u34 Z2126 34),Z3575,Z4137⟩⟩,⟨⟨(R u1 Z207 1),(R Z1282 u90 90),(R u98 (R u82 Z2577 82) 98),Z3876⟩,⟨(R u65 Z443 65),(R u98 (R Z1745 u66 66) 98),Z2805,Z3961⟩,⟨Z747,Z1997,(R u63 Z3266 63),Z4045⟩,⟨Z1023,(R u108 (R u107 Z2258 107) 108),Z3644,Z4155⟩⟩,⟨⟨Z276,(R u96 (R u92 Z1427 92) 96),(R (R Z2645 u119 119) u123 123),Z3902⟩,⟨Z529,(R u34 Z1802 34),Z2932,Z3980⟩,⟨Z790,Z2029,Z3341,Z4064⟩,⟨Z1065,(R u45 Z2330 45),Z3758,Z1065⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1153 u55 55),(R Z2379 u109 109),Z3813⟩,⟨Z334,(R u96 (R u94 Z1542 94) 96),Z2710,Z3928⟩,⟨Z618,Z1882,Z3071,Z4011⟩,⟨Z922,Z2064,Z3525,Z4106⟩⟩,⟨⟨(R u65 Z125 65),Z1236,Z2488,Z3858⟩,⟨(R (R Z400 u80 80) u88 88),(R u98 (R u65 Z1694 65) 98),Z2768,Z3947⟩,⟨(R Z668 u109 109),(R u98 Z1949 98),Z3194,Z4030⟩,⟨Z964,(R u108 (R u98 Z2157 98) 108),Z3591,Z4142⟩⟩,⟨⟨(R u65 Z221 65),Z1341,Z2594,Z3882⟩,⟨(R u65 Z452 65),(R Z1768 u43 43),(R Z2881 u55 55),Z3965⟩,⟨Z761,(R (R Z2009 u111 111) u119 119),(R u63 Z3272 63),Z4049⟩,⟨Z1037,(R u108 Z2266 108),Z3682,Z4159⟩⟩,⟨⟨Z308,(R u92 (R Z1444 u90 90) 92),Z2653,Z3910⟩,⟨(R u107 Z545 107),(R u98 Z1829 98),(R (R Z2938 u59 59) u61 61),Z3984⟩,⟨(R u18 (R u1 Z833 1) 18),Z2041,Z3433,Z4088⟩,⟨Z1075,(R u45 Z2335 45),Z3762,Z1075⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1176 u88 88) u95 95),(R u63 Z2392 63),Z3823⟩,⟨Z341,(R u63 Z1568 63),(R (R Z2726 u55 55) u61 61),Z3934⟩,⟨(R u45 Z628 45),(R u34 Z1911 34),(R (R (R Z3096 u28 28) u44 44) u59 59),Z4015⟩,⟨Z935,(R Z2088 u43 43),Z3540,Z4110⟩⟩,⟨⟨(R u65 Z129 65),Z1247,Z2537,Z3862⟩,⟨Z406,(R u98 Z1731 98),Z2782,Z3953⟩,⟨(R Z695 u30 30),Z1965,(R (R Z3201 u30 30) u61 61),Z4034⟩,⟨(R u18 Z971 18),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3596,Z4147⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1364 u28 28) u59 59),(R (R Z2619 u55 55) u59 59),Z3886⟩,⟨(R (R Z509 u66 66) u90 90),(R u107 Z1781 107),(R (R Z2906 u119 119) u128 128),Z3972⟩,⟨(R (R Z776 u95 95) u111 111),Z2014,Z3321,Z4056⟩,⟨Z1044,(R u45 Z2283 45),Z3704,Z4163⟩⟩,⟨⟨Z315,(R (R Z1470 u30 30) u61 61),Z2664,Z3914⟩,⟨(R u107 Z551 107),(R u108 (R u98 Z1839 98) 108),Z2958,Z3991⟩,⟨(R u82 (R u65 Z859 65) 82),Z2046,Z3458,Z4092⟩,⟨(R u18 Z1089 18),Z2342,Z3773,(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R (R Z1181 u95 95) u119 119),Z2435,Z3829⟩,⟨Z345,(R u63 Z1573 63),(R Z2749 u119 119),Z3938⟩,⟨(R u45 Z637 45),(R u34 Z1924 34),(R u127 (R u125 Z3151 125) 127),Z4020⟩,⟨Z941,(R Z2115 u109 109),Z3560,Z4133⟩⟩,⟨⟨Z184,Z1259,(R u34 (R u18 Z2551 18) 34),Z3868⟩,⟨(R u1 Z423 1),(R u98 Z1737 98),Z2794,Z3957⟩,⟨(R Z719 u80 80),(R Z1983 u55 55),(R u63 Z3236 63),Z4041⟩,⟨(R u82 Z1000 82),(R u108 (R u107 Z2254 107) 108),Z3633,Z4151⟩⟩,⟨⟨Z244,(R u92 Z1375 92),Z2636,Z3898⟩,⟨Z517,(R u107 Z1792 107),(R (R Z2911 u88 88) u128 128),Z3976⟩,⟨Z782,Z2020,Z3333,Z4060⟩,⟨Z1053,(R (R u45 Z2299 45) u61 61),Z3738,Z4167⟩⟩,⟨⟨Z319,(R u94 Z1481 94),Z2679,Z3918⟩,⟨(R u107 Z557 107),(R u45 Z1854 45),Z2968,Z3999⟩,⟨(R u18 (R Z900 u2 2) 18),Z2053,Z3465,Z4096⟩,⟨(R u82 Z1109 82),Z2367,Z3789,(R u82 Z1109 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z1132,(R Z2376 u109 109),Z3803⟩,⟨Z331,(R u96 (R u94 Z1530 94) 96),Z2699,Z3924⟩,⟨(R (R Z590 u28 28) u44 44),(R u45 Z1872 45),Z2978,Z4007⟩,⟨(R u82 Z912 82),Z2058,Z3498,Z4101⟩⟩,⟨⟨(R u1 Z104 1),Z1192,(R Z2461 u44 44),Z3837⟩,⟨Z352,(R u34 (R u1 Z1669 1) 34),Z2761,Z3943⟩,⟨Z656,(R u98 Z1943 98),(R u127 (R u125 Z3165 125) 127),Z4027⟩,⟨Z961,(R u108 (R u98 Z2145 98) 108),Z3577,Z4138⟩⟩,⟨⟨(R u1 Z211 1),(R Z1286 u90 90),(R u98 (R u82 Z2583 82) 98),Z3879⟩,⟨(R u65 Z447 65),Z1746,Z2859,Z3962⟩,⟨Z748,(R (R Z2005 u111 111) u119 119),(R u63 Z3267 63),Z4046⟩,⟨Z1025,(R u108 (R u107 Z2259 107) 108),Z3649,Z4156⟩⟩,⟨⟨Z282,(R u96 (R u92 Z1437 92) 96),(R (R Z2646 u119 119) u123 123),Z3905⟩,⟨Z539,(R u98 Z1826 98),(R (R Z2933 u59 59) u61 61),Z3981⟩,⟨Z792,Z2031,Z3372,Z4079⟩,⟨Z1070,(R u45 Z2331 45),Z3759,Z1070⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1154 u55 55),(R Z2380 u109 109),Z3814⟩,⟨Z335,(R u94 Z1546 94),(R (R Z2721 u55 55) u61 61),Z3931⟩,⟨Z621,(R Z1903 u109 109),(R (R Z3092 u44 44) u59 59),Z4012⟩,⟨Z924,(R u45 Z2070 45),Z3536,Z4107⟩⟩,⟨⟨(R u65 Z126 65),Z1239,Z2499,Z3859⟩,⟨(R (R Z403 u80 80) u88 88),(R u98 (R u65 Z1695 65) 98),Z2776,Z3948⟩,⟨(R Z669 u109 109),Z1955,(R Z3198 u61 61),Z4031⟩,⟨Z966,(R u108 (R u107 Z2198 107) 108),Z3593,Z4143⟩⟩,⟨⟨(R u65 Z225 65),Z1352,Z2597,Z3883⟩,⟨Z460,(R Z1770 u43 43),(R Z2883 u55 55),Z3967⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R (R Z2010 u111 111) u119 119),Z3317,Z4051⟩,⟨Z1038,(R u108 Z2267 108),Z3684,Z4160⟩⟩,⟨⟨Z309,Z1447,Z2654,Z3911⟩,⟨(R u107 Z547 107),(R u108 (R u98 Z1836 98) 108),(R u125 Z2955 125),Z3985⟩,⟨(R u18 (R u1 Z836 1) 18),Z2042,Z3439,Z4089⟩,⟨Z1076,(R u45 Z2337 45),Z3763,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z1177 u88 88) u95 95) u119 119),(R u63 (R u45 Z2396 45) 63),Z3826⟩,⟨Z342,(R u63 Z1569 63),(R u125 Z2735 125),Z3935⟩,⟨(R u45 Z631 45),(R u34 Z1916 34),(R u108 Z3111 108),Z4016⟩,⟨Z936,(R u107 Z2093 107),Z3542,Z4111⟩⟩,⟨⟨(R u65 Z130 65),Z1248,Z2538,Z3863⟩,⟨(R u1 Z414 1),(R u98 Z1732 98),Z2783,Z3954⟩,⟨(R u94 Z705 94),Z1971,(R u125 Z3211 125),Z4036⟩,⟨(R u18 Z974 18),(R u108 (R u107 Z2250 107) 108),Z3613,Z4148⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1366 u28 28) u59 59),(R (R Z2620 u55 55) u59 59),Z3895⟩,⟨Z512,(R u107 Z1789 107),(R (R (R Z2907 u88 88) u119 119) u128 128),Z3973⟩,⟨Z778,Z2016,Z3325,Z4057⟩,⟨Z1048,(R u45 Z2285 45),Z3733,Z4164⟩⟩,⟨⟨Z316,(R (R Z1471 u30 30) u61 61),Z2665,Z3915⟩,⟨(R u107 Z554 107),(R u108 (R u98 Z1840 98) 108),(R Z2962 u123 123),Z3992⟩,⟨(R u82 (R u65 Z862 65) 82),Z2047,Z3460,Z4093⟩,⟨(R u18 Z1095 18),Z2343,Z3774,(R u18 Z1095 18)⟩⟩⟩,⟨⟨⟨Z88,Z1185,(R Z2456 u44 44),Z3830⟩,⟨Z346,Z1659,Z2753,Z3939⟩,⟨(R u45 Z638 45),(R u98 Z1932 98),(R u127 (R u125 Z3152 125) 127),Z4021⟩,⟨Z948,Z2117,Z3561,Z4134⟩⟩,⟨⟨(R Z191 u66 66),Z1273,(R u34 (R u18 Z2557 18) 34),Z3873⟩,⟨(R u1 Z424 1),(R u98 Z1739 98),Z2801,Z3958⟩,⟨Z724,(R Z1984 u55 55),(R u63 Z3246 63),Z4042⟩,⟨(R u92 (R u82 Z1010 82) 92),(R u108 (R u107 Z2255 107) 108),Z3635,Z4152⟩⟩,⟨⟨Z249,(R (R Z1393 u95 95) u123 123),(R (R Z2641 u119 119) u123 123),Z3899⟩,⟨Z518,Z1795,Z2912,Z3977⟩,⟨Z784,Z2021,Z3335,Z4061⟩,⟨Z1059,(R (R u45 Z2300 45) u61 61),Z3739,Z1059⟩⟩,⟨⟨Z320,(R u125 (R u94 Z1482 94) 125),Z2680,Z3919⟩,⟨(R u107 Z558 107),Z1855,Z2969,Z4000⟩,⟨(R u82 Z901 82),Z2054,Z3467,Z4097⟩,⟨(R u94 (R u82 Z1119 82) 94),Z2368,Z3793,(R u94 (R u82 Z1119 82) 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1141,(R Z2377 u109 109),Z3806⟩,⟨Z332,(R u96 (R u94 Z1540 94) 96),Z2700,Z3926⟩,⟨(R u108 Z595 108),Z1875,Z2989,Z4008⟩,⟨(R (R u82 (R Z916 u66 66) 82) u90 90),Z2060,Z3500,Z4102⟩⟩,⟨⟨(R u65 Z115 65),Z1198,(R u108 Z2472 108),Z3849⟩,⟨Z353,(R u98 (R u65 Z1689 65) 98),Z2762,Z3944⟩,⟨Z658,(R u98 Z1944 98),(R u125 (R Z3175 u109 109) 125),Z4028⟩,⟨Z962,(R u98 Z2148 98),Z3579,Z4139⟩⟩,⟨⟨(R u1 Z212 1),(R u18 Z1297 18),(R u98 (R u82 Z2586 82) 98),Z3880⟩,⟨(R u65 Z449 65),Z1752,Z2872,Z3963⟩,⟨Z749,(R Z2006 u111 111),(R u63 Z3269 63),Z4047⟩,⟨Z1027,(R u108 Z2261 108),Z3670,Z4157⟩⟩,⟨⟨Z289,(R u96 (R u92 Z1438 92) 96),Z2647,Z3906⟩,⟨(R u107 Z542 107),(R u108 (R u98 Z1827 98) 108),(R (R Z2934 u59 59) u61 61),Z3982⟩,⟨Z795,Z2039,Z3375,Z4080⟩,⟨Z1071,(R u45 Z2332 45),Z3760,Z1071⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1155 u55 55),(R u63 (R u45 Z2385 45) 63),Z3816⟩,⟨Z336,(R u94 (R Z1551 u90 90) 94),(R (R Z2722 u55 55) u61 61),Z3932⟩,⟨(R u45 Z622 45),Z1905,(R (R Z3093 u28 28) u59 59),Z4013⟩,⟨Z926,Z2074,Z3538,Z4108⟩⟩,⟨⟨(R u65 Z127 65),Z1242,Z2512,Z3860⟩,⟨(R (R Z404 u80 80) u88 88),(R u34 (R Z1729 u2 2) 34),Z2779,Z3949⟩,⟨Z671,Z1958,(R (R Z3199 u30 30) u61 61),Z4032⟩,⟨Z967,(R u108 (R u107 Z2200 107) 108),Z3594,Z4144⟩⟩,⟨⟨(R u65 Z231 65),Z1355,(R (R Z2615 u55 55) u59 59),Z3884⟩,⟨Z471,(R u107 Z1777 107),(R Z2884 u55 55),Z3968⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),Z2011,Z3318,Z4052⟩,⟨Z1039,(R u108 Z2275 108),Z3686,Z4161⟩⟩,⟨⟨Z310,Z1464,Z2655,Z3912⟩,⟨(R u107 Z548 107),(R u98 Z1837 98),(R u125 Z2956 125),Z3986⟩,⟨(R u18 (R u1 Z838 1) 18),Z2043,Z3452,Z4090⟩,⟨(R u18 Z1077 18),(R u45 Z2339 45),Z3764,(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z1179 u88 88) u95 95) u119 119),(R u63 (R u45 Z2398 45) 63),Z3827⟩,⟨Z343,(R u63 Z1571 63),(R u125 Z2743 125),Z3936⟩,⟨(R u45 Z633 45),(R u34 Z1917 34),(R u108 (R u92 Z3113 92) 108),Z4017⟩,⟨Z937,(R u107 Z2094 107),Z3543,Z4112⟩⟩,⟨⟨Z146,Z1251,Z2539,Z3864⟩,⟨(R u1 Z420 1),(R u98 Z1735 98),Z2789,Z3955⟩,⟨(R u94 Z707 94),(R Z1979 u55 55),(R u125 (R u94 Z3212 94) 125),Z4037⟩,⟨(R u18 Z983 18),(R u108 (R u107 Z2252 107) 108),Z3620,Z4149⟩⟩,⟨⟨(R u65 Z238 65),(R Z1367 u59 59),Z2624,Z3896⟩,⟨Z513,(R u107 Z1790 107),(R (R (R Z2909 u88 88) u119 119) u128 128),Z3974⟩,⟨Z779,Z2017,Z3327,Z4058⟩,⟨Z1051,(R u45 Z2294 45),Z3735,Z4165⟩⟩,⟨⟨Z317,(R Z1473 u61 61),Z2673,Z3916⟩,⟨Z555,(R u98 Z1841 98),Z2965,Z3993⟩,⟨(R u82 (R u65 Z864 65) 82),Z2051,Z3462,Z4094⟩,⟨(R u94 (R u82 Z1107 82) 94),Z2344,Z3784,(R u94 (R u82 Z1107 82) 94)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1186,(R Z2458 u44 44),Z3831⟩,⟨Z347,(R u34 (R u1 Z1663 1) 34),Z2755,Z3940⟩,⟨Z645,(R u98 Z1936 98),(R u127 (R u125 Z3154 125) 127),Z4022⟩,⟨Z949,(R u34 Z2122 34),Z3572,Z4135⟩⟩,⟨⟨Z194,Z1274,(R u34 (R u18 Z2560 18) 34),Z3874⟩,⟨(R u1 Z426 1),(R u98 Z1740 98),Z2802,Z3959⟩,⟨Z725,Z1985,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4043⟩,⟨(R u92 (R u82 Z1011 82) 92),(R u108 (R u107 Z2256 107) 108),Z3639,Z4153⟩⟩,⟨⟨Z261,(R u96 (R u92 Z1425 92) 96),(R (R Z2642 u119 119) u123 123),Z3900⟩,⟨Z520,Z1799,Z2920,Z3978⟩,⟨Z786,Z2025,Z3337,Z4062⟩,⟨Z1063,(R (R u45 Z2302 45) u61 61),Z3741,Z1063⟩⟩,⟨⟨Z323,(R u125 Z1492 125),Z2682,Z3921⟩,⟨Z559,(R u45 Z1866 45),Z2971,Z4003⟩,⟨(R u82 Z902 82),Z2055,Z3488,Z4098⟩,⟨(R u94 (R u82 Z1120 82) 94),Z2369,Z3799,(R u94 (R u82 Z1120 82) 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1151 u55 55),(R Z2378 u109 109),Z3810⟩,⟨Z333,(R u96 (R u94 Z1541 94) 96),Z2706,Z3927⟩,⟨(R u108 (R u92 Z611 92) 108),Z1881,(R Z3017 u90 90),Z4010⟩,⟨Z917,Z2063,Z3524,Z4105⟩⟩,⟨⟨(R u65 Z118 65),Z1235,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3854⟩,⟨Z383,(R u98 (R u65 Z1692 65) 98),Z2767,Z3945⟩,⟨(R Z667 u109 109),(R u98 Z1948 98),Z3177,Z4029⟩,⟨Z963,(R u108 (R u98 Z2154 98) 108),Z3589,Z4140⟩⟩,⟨⟨(R u1 Z213 1),(R u18 Z1308 18),(R u98 (R u82 Z2587 82) 98),Z3881⟩,⟨(R u65 Z450 65),Z1765,(R Z2880 u55 55),Z3964⟩,⟨Z750,(R (R Z2008 u111 111) u119 119),(R u63 Z3270 63),Z4048⟩,⟨Z1032,(R u108 Z2262 108),Z3680,Z4158⟩⟩,⟨⟨Z300,(R u96 (R u92 Z1439 92) 96),Z2652,Z3909⟩,⟨Z543,(R u98 Z1828 98),(R (R Z2935 u59 59) u61 61),Z3983⟩,⟨Z830,Z2040,Z3385,Z4086⟩,⟨Z1074,(R u45 Z2333 45),Z3761,Z1074⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1167,(R u63 Z2390 63),Z3817⟩,⟨Z340,(R u63 Z1566 63),(R (R Z2724 u55 55) u61 61),Z3933⟩,⟨(R u45 Z625 45),(R u34 Z1906 34),(R (R (R Z3094 u28 28) u44 44) u59 59),Z4014⟩,⟨Z934,(R u45 Z2083 45),Z3539,Z4109⟩⟩,⟨⟨(R u65 Z128 65),Z1245,Z2525,Z3861⟩,⟨(R (R Z405 u80 80) u88 88),(R u98 Z1730 98),Z2781,Z3952⟩,⟨(R Z694 u30 30),Z1962,(R (R Z3200 u30 30) u61 61),Z4033⟩,⟨Z970,(R u108 (R u107 Z2205 107) 108),Z3595,Z4146⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1363 u28 28) u59 59),(R (R Z2616 u55 55) u59 59),Z3885⟩,⟨Z472,(R u107 Z1780 107),Z2897,Z3969⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),Z2013,Z3319,Z4053⟩,⟨Z1043,(R u45 Z2281 45),Z3697,Z4162⟩⟩,⟨⟨Z314,(R (R Z1469 u30 30) u61 61),Z2656,Z3913⟩,⟨Z550,(R u98 Z1838 98),(R u125 Z2957 125),Z3990⟩,⟨(R u18 (R u1 Z840 1) 18),Z2045,Z3456,Z4091⟩,⟨(R u18 Z1083 18),Z2341,Z3765,(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z1180 u88 88) u95 95) u119 119),(R u63 Z2402 63),Z3828⟩,⟨Z344,(R u63 Z1572 63),(R u125 Z2744 125),Z3937⟩,⟨(R u45 Z634 45),(R u34 Z1922 34),(R u108 (R u92 Z3117 92) 108),Z4018⟩,⟨Z940,(R u107 Z2106 107),Z3559,Z4113⟩⟩,⟨⟨Z159,Z1254,Z2541,Z3866⟩,⟨(R u1 Z421 1),(R u98 Z1736 98),Z2793,Z3956⟩,⟨(R u94 Z717 94),(R Z1982 u55 55),(R u63 Z3235 63),Z4038⟩,⟨(R u92 (R u82 Z998 82) 92),(R u108 (R u107 Z2253 107) 108),Z3632,Z4150⟩⟩,⟨⟨(R u65 Z239 65),(R u92 Z1369 92),Z2630,Z3897⟩,⟨Z515,Z1791,(R (R (R Z2910 u88 88) u119 119) u128 128),Z3975⟩,⟨Z781,Z2019,Z3328,Z4059⟩,⟨Z1052,(R (R u45 Z2297 45) u61 61),Z3737,Z4166⟩⟩,⟨⟨Z318,(R u125 (R u94 Z1480 94) 125),Z2678,Z3917⟩,⟨(R u107 Z556 107),Z1852,Z2966,Z3994⟩,⟨(R u82 (R u65 Z866 65) 82),Z2052,Z3464,Z4095⟩,⟨(R u82 Z1108 82),Z2345,Z3787,(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1188,Z2459,Z3833⟩,⟨Z348,(R u34 (R u1 Z1666 1) 34),Z2756,Z3941⟩,⟨Z646,(R u98 Z1937 98),(R u127 (R u125 Z3161 125) 127),Z4025⟩,⟨Z950,(R u34 Z2125 34),Z3574,Z4136⟩⟩,⟨⟨(R u1 Z200 1),Z1277,(R u34 (R u18 Z2561 18) 34),Z3875⟩,⟨(R u65 Z434 65),(R u98 Z1742 98),Z2804,Z3960⟩,⟨Z735,Z1991,(R u63 Z3265 63),Z4044⟩,⟨(R u82 Z1012 82),(R u108 (R u107 Z2257 107) 108),Z3641,Z4154⟩⟩,⟨⟨(R Z270 u2 2),(R u96 (R u92 Z1426 92) 96),(R Z2644 u123 123),Z3901⟩,⟨Z524,(R u34 Z1800 34),Z2922,Z3979⟩,⟨Z788,Z2028,Z3339,Z4063⟩,⟨Z1064,Z2329,Z3756,Z1064⟩⟩,⟨⟨Z328,(R u96 (R u94 Z1528 94) 96),Z2691,Z3922⟩,⟨Z565,(R u45 Z1867 45),Z2972,Z4004⟩,⟨(R u82 Z906 82),Z2056,Z3495,Z4099⟩,⟨(R u82 Z1121 82),Z2370,Z3800,(R u82 Z1121 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
