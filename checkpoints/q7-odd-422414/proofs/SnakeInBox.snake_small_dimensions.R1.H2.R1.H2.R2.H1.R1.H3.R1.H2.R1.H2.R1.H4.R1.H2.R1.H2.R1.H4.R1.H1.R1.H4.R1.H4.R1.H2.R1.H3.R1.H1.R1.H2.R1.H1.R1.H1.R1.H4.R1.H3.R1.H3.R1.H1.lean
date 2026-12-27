import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s2460996 : Store4 := (node (node (node (node (node (lf 548871) (lf 401425) (lf 121510263619740) (lf 128652524994576)) (node (lf 99516339658901) (lf 32439015923739) (lf 7315742765) (lf 119858981978166)) (node (lf 10551960965571011592206) (lf 120410416455883) (lf 3277077) (lf 10551960965571011592206)) (node (lf 3825606697) (lf 5973385299) (lf 3342685) (lf 3825606697))) (node (node (lf 1400975) (lf 102816619602099) (lf 133056343867619) (lf 10469269532)) (node (lf 48932092846101) (lf 3825606689) (lf 64329148424243) (lf 14630469699)) (node (lf 2214846481) (lf 14027432139) (lf 3162411) (lf 2214846481)) (node (lf 58827831894059) (lf 9003002018649834406036) (lf 3342697) (lf 58827831894059))) (node (node (lf 25840603750407) (lf 12685058197) (lf 1612345298024710182) (lf 10603749406)) (node (lf 102815008792731) (lf 56630151028807) (lf 13724904574675183108148) (lf 15369715802)) (node (lf 88521156264080) (lf 114363102478534) (lf 3391803) (lf 88521156264080)) (node (lf 7315267629) (lf 1777817) (lf 3539315) (lf 7315267629))) (node (node (lf 114910844559497) (lf 101167352037526) (lf 1925227) (lf 15704342563)) (node (lf 121508719730829) (lf 14027399367) (lf 3129438) (lf 121508719730829)) (node (lf 30239724199943) (lf 6510223377) (lf 3342663) (lf 30239724199943)) (node (lf 96218744414351) (lf 1810525) (lf 3441023) (lf 96218744414351)))) (node (node (node (lf 4764852231) (lf 97318457409680) (lf 6376087631) (lf 95667712540696)) (node (lf 1237015) (lf 1414162721943142426) (lf 130307833233612) (lf 126456051843126)) (node (lf 720663361889681550) (lf 14698520779) (lf 3359007) (lf 720663361889681550)) (node (lf 12416524455) (lf 7852466261) (lf 3473761) (lf 12416524455))) (node (node (lf 1663147) (lf 102266796671155) (lf 860261) (lf 10469531676)) (node (lf 7969822190145161576596) (lf 175925618933792) (lf 1666395090623021106) (lf 15435874371)) (node (lf 2214830097) (lf 15906513101) (lf 3359023) (lf 2214830097)) (node (lf 11745468587) (lf 14497235142) (lf 3506539) (lf 11745468587))) (node (node (lf 10671497359) (lf 31339772796967) (lf 127558852821190) (lf 10604027934)) (node (lf 120409073885339) (lf 12027736542807803314182) (lf 2007257) (lf 827488)) (node (lf 811043) (lf 113813011087502) (lf 3522875) (lf 811043)) (node (lf 12685025453) (lf 12765570287955625001034) (lf 3449251) (lf 12685025453))) (node (node (lf 7674638247921714299016) (lf 3825655849) (lf 1630361895557480490) (lf 11677491246)) (node (lf 8117414157133615939724) (lf 14564335817) (lf 3227907) (lf 8117414157133615939724)) (node (lf 88859811120682653817520134) (lf 114912791199888) (lf 3359055) (lf 88859811120682653817520134)) (node (lf 96768768688270) (lf 53332555816989) (lf 83572547584016) (lf 96768768688270)))) (node (node (node (lf 110511187435657) (lf 32439284441139) (lf 12986944728738600517712) (lf 113259898847256)) (node (lf 30238650327059) (lf 103366643826858) (lf 7315529777) (lf 113262180548666)) (node (lf 87971601760398) (lf 15772278987) (lf 3522847) (lf 87971601760398)) (node (lf 11879653513) (lf 14564368595) (lf 3359079) (lf 11879653513))) (node (node (lf 13758505101) (lf 7852171315) (lf 1908965) (lf 15369207836)) (node (lf 32437673631771) (lf 811075) (lf 133605898215603) (lf 13825212494)) (node (lf 6509830169) (lf 1695823) (lf 3522863) (lf 6509830169)) (node (lf 15772000427) (lf 1777753) (lf 3408241) (lf 15772000427))) (node (node (lf 113810124972175) (lf 1396146674501828630) (lf 127008761233574) (lf 133051511095326)) (node (lf 14698373275) (lf 15503843527) (lf 1777849) (lf 16241279072)) (node (lf 1876137) (lf 53331750412361) (lf 3473729) (lf 1876137)) (node (lf 1433647) (lf 121510733439179) (lf 3391869) (lf 1433647))) (node (node (lf 5570207763) (lf 12416639157) (lf 129758144512202) (lf 11677769774)) (node (lf 18144022454295) (lf 8560262142083443769480) (lf 3416479) (lf 18144022454295)) (node (lf 127005875364007) (lf 63228026200147) (lf 3539279) (lf 127005875364007)) (node (lf 3288719405) (lf 6510321741) (lf 100065222246416) (lf 3288719405)))) (node (node (node (lf 1269901) (lf 63225878470707) (lf 1859683) (lf 126454038577176)) (node (lf 12282224791) (lf 103916399665309) (lf 202317387923504) (lf 15369453626)) (node (lf 2214846493) (lf 5436448843) (lf 3309861) (lf 2214846493)) (node (lf 1400875) (lf 14832836821) (lf 3539303) (lf 1400875))) (node (node (lf 43431850270727) (lf 12685058227) (lf 57731273482279) (lf 10603487262)) (node (lf 50029859659795) (lf 1745101) (lf 133605831098546) (lf 128656685744206)) (node (lf 88521357598865) (lf 12322848423038629232654) (lf 3424567) (lf 88521357598865)) (node (lf 15772115115) (lf 1777877) (lf 3539313) (lf 15772115115))) (node (node (lf 13892968591) (lf 101717107859607) (lf 13282128667113555558440) (lf 13825064995)) (node (lf 10478164982626875817996) (lf 7047028807) (lf 208914994790492) (lf 16241279077)) (node (lf 125356406571176) (lf 5436465169) (lf 3178821) (lf 125356406571176)) (node (lf 1360113478899417126) (lf 120960977617050) (lf 3539325) (lf 1360113478899417126))) (node (node (lf 3422773267) (lf 12416622745) (lf 129207784521898) (lf 133052584837166)) (node (lf 10551681742394114621454) (lf 58829979639883) (lf 3547567) (lf 10551681742394114621454)) (node (lf 126456052433063) (lf 133605361361107) (lf 3359067) (lf 126456052433063)) (node (lf 401455) (lf 121510733389981) (lf 119856431841296) (lf 401455))))) (node (node (node (node (lf 1161964990027153414) (lf 97318524526737) (lf 6510338139) (lf 133050571571216)) (node (lf 117108525703317) (lf 172627285393450) (lf 893005) (lf 12214599734)) (node (lf 88521357615255) (lf 129206509478091) (lf 3244315) (lf 88521357615255)) (node (lf 7046832169) (lf 6241820755) (lf 3318163) (lf 7046832169))) (node (node (lf 1663119) (lf 133602945179827) (lf 133056612303075) (lf 95667980976156)) (node (lf 84122774184073) (lf 21475295280) (lf 1666395641519816786) (lf 786499)) (node (lf 53328528793617) (lf 14832738507) (lf 3244331) (lf 53328528793617)) (node (lf 10994520702001000833058) (lf 14564352151) (lf 3359083) (lf 10994520702001000833058))) (node (node (lf 43432789794823) (lf 16443220149) (lf 128108608643271) (lf 113260301500446)) (node (lf 120407194837147) (lf 56629748359175) (lf 16443662549) (lf 126458467762266)) (node (lf 319523) (lf 936862535504150670) (lf 3440955) (lf 319523)) (node (lf 11879686315) (lf 14564368537) (lf 3309941) (lf 11879686315))) (node (node (lf 114910844690577) (lf 100617260679318) (lf 1630362445917470794) (lf 16241279011)) (node (lf 6936696433977169445004) (lf 14564270279) (lf 3162371) (lf 6936696433977169445004)) (node (lf 56628540203047) (lf 114912858316945) (lf 3162443) (lf 56628540203047)) (node (lf 792729753094504590) (lf 53332555817045) (lf 3473791) (lf 792729753094504590)))) (node (node (node (lf 2617434119) (lf 97318457376912) (lf 6376087583) (lf 100065759117336)) (node (lf 17044108140563) (lf 103916399648939) (lf 130307833233580) (lf 128655075131446)) (node (lf 720663361889681550) (lf 15772262603) (lf 3408159) (lf 720663361889681550)) (node (lf 11342766217) (lf 5973385237) (lf 3490145) (lf 11342766217))) (node (node (lf 909820593553129612) (lf 133053122248883) (lf 893029) (lf 113260167282716)) (node (lf 7969822190145161576584) (lf 581699) (lf 134706483716307) (lf 15704342595)) (node (lf 6509830173) (lf 15906611405) (lf 3408175) (lf 6509830173)) (node (lf 129204361732267) (lf 14497235094) (lf 3539307) (lf 129204361732267))) (node (node (lf 11745239183) (lf 31339772796951) (lf 127558852821158) (lf 15369224222)) (node (lf 12550660251) (lf 13893181639) (lf 2007225) (lf 1876064)) (node (lf 10773348927599370633250) (lf 1712209) (lf 3350935) (lf 10773348927599370633250)) (node (lf 15906250925) (lf 12765570287955625000986) (lf 3187075) (lf 15906250925))) (node (node (lf 7674638256168252850316) (lf 3825655833) (lf 130307900334283) (lf 113261375242286)) (node (lf 8117414155484147122316) (lf 15638077641) (lf 3293443) (lf 8117414155484147122316)) (node (lf 100617059377319) (lf 114912791167120) (lf 3408207) (lf 100617059377319)) (node (lf 96768768655502) (lf 6241869909) (lf 85771570872336) (lf 96768768655502)))) (node (node (node (lf 109961364504713) (lf 63225610018867) (lf 12986944728738600517664) (lf 119856968712216)) (node (lf 30238650327047) (lf 103366643826842) (lf 7047094321) (lf 119859250413626)) (node (lf 87421510402190) (lf 15772377291) (lf 3178789) (lf 87421510402190)) (node (lf 15637815465) (lf 14832804051) (lf 3408231) (lf 15637815465))) (node (node (lf 13758603405) (lf 3825639445) (lf 1941733) (lf 126454307012636)) (node (lf 50029859676187) (lf 11953940565911115726914) (lf 134156727894226) (lf 13825253454)) (node (lf 6509830161) (lf 12322848423588720623686) (lf 3162419) (lf 6509830161)) (node (lf 12550791339) (lf 53332287332377) (lf 3457393) (lf 12550791339))) (node (node (lf 113811198713999) (lf 1396146674501730326) (lf 1908841) (lf 11677319203)) (node (lf 981886983952629915) (lf 126457663258823) (lf 15638143161) (lf 15436914790)) (node (lf 1482925) (lf 5436465225) (lf 3506497) (lf 1482925)) (node (lf 26941189349391) (lf 121510733373595) (lf 3416479) (lf 26941189349391))) (node (node (lf 1812127763) (lf 101717107875993) (lf 129758144512170) (lf 15369355310)) (node (lf 18144022454287) (lf 1663051) (lf 3449251) (lf 18144022454287)) (node (lf 100067236446375) (lf 12470404363979179180050) (lf 3162451) (lf 100067236446375)) (node (lf 3288719401) (lf 6510321693) (lf 102264245534736) (lf 3288719401)))) (node (node (node (lf 1400973) (lf 63225610002451) (lf 63229100089443) (lf 128653061865496)) (node (lf 100066162573463) (lf 103916399599773) (lf 202317119488048) (lf 126456320278586)) (node (lf 53328528793629) (lf 7315497035) (lf 3326245) (lf 53328528793629)) (node (lf 32438747504683) (lf 16443449557) (lf 3178857) (lf 32438747504683))) (node (node (lf 25840603766799) (lf 12148170901) (lf 1612345848116297798) (lf 95668115193886)) (node (lf 50031738740763) (lf 1876173) (lf 2007157) (lf 133054732320846)) (node (lf 88521223381137) (lf 114912858300615) (lf 3473719) (lf 88521223381137)) (node (lf 3288703019) (lf 14564368537) (lf 3359091) (lf 3288703019))) (node (node (lf 113811198828687) (lf 100617327796375) (lf 15638257865) (lf 14630469667)) (node (lf 121508719730843) (lf 5973352521) (lf 25502318700) (lf 128658296356966)) (node (lf 1368103) (lf 6510223437) (lf 3195205) (lf 1368103)) (node (lf 1360113478899417102) (lf 120960977551514) (lf 3359103) (lf 1360113478899417102))) (node (node (lf 5570256915) (lf 12416524441) (lf 1941613) (lf 102266795671606)) (node (lf 10551960966121102983190) (lf 12175256455500821782594) (lf 3383707) (lf 10551960966121102983190)) (node (lf 1384489) (lf 16309248211) (lf 3391835) (lf 1384489)) (node (lf 3288719377) (lf 121510666338508) (lf 9664462864) (lf 3288719377))))) (node (node (node (node (lf 1543626759) (lf 97318524493969) (lf 6510338127) (lf 85772107743256)) (node (lf 116560313385109) (lf 172627285393434) (lf 892973) (lf 12214640694)) (node (lf 88521357615247) (lf 13893214411) (lf 3490077) (lf 88521357615247)) (node (lf 7046897705) (lf 7852433491) (lf 3375457) (lf 7046897705))) (node (node (lf 1400987) (lf 133603213615283) (lf 1876069) (lf 100066027552796)) (node (lf 101715631349911) (lf 21475295264) (lf 1666395641519816754) (lf 827459)) (node (lf 6509830175) (lf 15906480331) (lf 3309867) (lf 6509830175)) (node (lf 10994736874783114616866) (lf 14564253847) (lf 3391851) (lf 10994736874783114616866))) (node (node (lf 43433863667727) (lf 9002857885867424759956) (lf 128108608413863) (lf 119857371365406)) (node (lf 12550643867) (lf 56630151012359) (lf 16443662517) (lf 128657491050586)) (node (lf 352291) (lf 114363102478478) (lf 3473723) (lf 352291)) (node (lf 12684992683) (lf 1794139) (lf 3342709) (lf 12684992683))) (node (node (lf 6493974569610265067656) (lf 1515577) (lf 1630362445917470762) (lf 100067235512366)) (node (lf 8117288054694580748428) (lf 15638012103) (lf 3187075) (lf 8117288054694580748428)) (node (lf 56628003266567) (lf 114912858284177) (lf 3195211) (lf 56628003266567)) (node (lf 96768768688294) (lf 53332555817037) (lf 3506559) (lf 96768768688294)))) (node (node (node (lf 4764917767) (lf 97318323159184) (lf 6375989279) (lf 102264782405656)) (node (lf 17044108140551) (lf 103916399583387) (lf 130307430383788) (lf 133053121708086)) (node (lf 87971601793174) (lf 129207314800843) (lf 3473695) (lf 87971601793174)) (node (lf 15637749927) (lf 7852499029) (lf 3514795) (lf 15637749927))) (node (node (lf 10537279629) (lf 133053390684339) (lf 958565) (lf 119857237147676)) (node (lf 7969822190145161560200) (lf 614467) (lf 134706483716275) (lf 16241279043)) (node (lf 2214797329) (lf 14832738445) (lf 3457327) (lf 2214797329)) (node (lf 12550774955) (lf 14497136790) (lf 3285391) (lf 12550774955))) (node (node (lf 13892722831) (lf 31339772698647) (lf 1044962122311188646) (lf 126454441230366)) (node (lf 14698143899) (lf 127007486189767) (lf 16443449529) (lf 15435874400)) (node (lf 1417385) (lf 53331750412365) (lf 3375425) (lf 1417385)) (node (lf 15906349229) (lf 12765570287955624935450) (lf 3219847) (lf 15906349229))) (node (node (lf 7674638256168252833928) (lf 3825639449) (lf 130307900334251) (lf 119858445107246)) (node (lf 8117414157133615890572) (lf 14027399305) (lf 3326211) (lf 8117414157133615890572)) (node (lf 127005338443943) (lf 114912656949392) (lf 3457359) (lf 127005338443943)) (node (lf 96218677297294) (lf 6241869853) (lf 86871082516496) (lf 96218677297294)))) (node (node (node (lf 109962438312073) (lf 63225878454323) (lf 12986944728738600452128) (lf 10201333784)) (node (lf 10671562903) (lf 103366643761306) (lf 202317388120144) (lf 12483035194)) (node (lf 1318945) (lf 1053962173398221003) (lf 3227941) (lf 1318945)) (node (lf 12416524425) (lf 16443416787) (lf 3424615) (lf 12416524425))) (node (node (lf 1171471) (lf 7852204085) (lf 2007269) (lf 128653330300956)) (node (lf 50031738724379) (lf 1679561) (lf 134156727894194) (lf 15369617486)) (node (lf 88521357631641) (lf 12322848423588720623630) (lf 3309875) (lf 88521357631641)) (node (lf 129205167055019) (lf 53332287234073) (lf 3482023) (lf 129205167055019))) (node (node (lf 11745353871) (lf 1396146124410372118) (lf 7047274569) (lf 12214255651)) (node (lf 1286173) (lf 1646665) (lf 134155989614776) (lf 15704342629)) (node (lf 1876141) (lf 6510223439) (lf 3522881) (lf 1876141)) (node (lf 26941189316623) (lf 120960977617098) (lf 3473789) (lf 26941189316623))) (node (node (lf 3422740499) (lf 12416639145) (lf 129758144315562) (lf 126455514972206)) (node (lf 18144022421519) (lf 50033081294923) (lf 3482023) (lf 18144022421519)) (node (lf 126455515512999) (lf 14698586323) (lf 3342675) (lf 126455515512999)) (node (lf 3288719401) (lf 105180088500219139439820828) (lf 9664225296) (lf 3288719401)))) (node (node (node (lf 1663117) (lf 92487031301390908245950482) (lf 133606435250403) (lf 133051108442136)) (node (lf 1253401) (lf 103916332548268) (lf 1990771) (lf 128655343566906)) (node (lf 2214846489) (lf 6241787981) (lf 3162407) (lf 2214846489)) (node (lf 58827026571307) (lf 16443482325) (lf 3211625) (lf 58827026571307))) (node (node (lf 43432789811215) (lf 16443154611) (lf 1612345848116297766) (lf 100066161770526)) (node (lf 10404224882845128286226) (lf 125358554317000) (lf 7852679253) (lf 14630518874)) (node (lf 88521290514584) (lf 114912858267791) (lf 3522871) (lf 88521290514584)) (node (lf 7315234859) (lf 1777865) (lf 3391859) (lf 7315234859))) (node (node (lf 927837191354318991) (lf 101167352135846) (lf 15638257833) (lf 786467)) (node (lf 121508719763613) (lf 7047094345) (lf 25502318684) (lf 133056342933606)) (node (lf 30239724216359) (lf 6510223433) (lf 3293509) (lf 30239724216359)) (node (lf 1360113478899384334) (lf 990912328639266970) (lf 3383707) (lf 1360113478899384334))) (node (node (lf 5570453523) (lf 833265998702641304) (lf 893035) (lf 12214362166)) (node (lf 10551960966121102983182) (lf 12175328513094859710530) (lf 3211535) (lf 10551960966121102983182)) (node (lf 3825541159) (lf 133055538430163) (lf 3473755) (lf 3825541159)) (node (lf 401453) (lf 121510666338460) (lf 9664503824) (lf 401453))))) (node (node (node (node (lf 2617368583) (lf 97318457409704) (lf 6510338079) (lf 86871619387416)) (node (lf 116560313417877) (lf 172627285327898) (lf 130307900154029) (lf 15369420854)) (node (lf 88521357582479) (lf 129207314784459) (lf 3522845) (lf 88521357582479)) (node (lf 11879653543) (lf 6241853525) (lf 3408225) (lf 11879653543))) (node (node (lf 1663131) (lf 133603213631667) (lf 827491) (lf 102265050841116)) (node (lf 101715094462601) (lf 21475229728) (lf 1666395641519685682) (lf 1876035)) (node (lf 2214830105) (lf 14832771277) (lf 3326251) (lf 2214830105)) (node (lf 102816082665643) (lf 14161600663) (lf 3457387) (lf 102816082665643))) (node (node (lf 9961593105863934074886) (lf 1499191) (lf 127008828350631) (lf 10603986974)) (node (lf 14698127515) (lf 12027628456416746422278) (lf 1103514964915290292) (lf 133055537627226)) (node (lf 417827) (lf 114363102445710) (lf 3506491) (lf 417827)) (node (lf 15906218155) (lf 51133398212635) (lf 3252619) (lf 15906218155))) (node (node (lf 7674566190327676371080) (lf 3825655861) (lf 1630362445917274154) (lf 102266258800686)) (node (lf 8117414157133615939732) (lf 13490512009) (lf 3219847) (lf 8117414157133615939732)) (node (lf 56628540137479) (lf 114912791199944) (lf 3342667) (lf 56628540137479)) (node (lf 792729753094504590) (lf 6510321755) (lf 3539327) (lf 792729753094504590)))) (node (node (node (lf 92919001391241) (lf 1466419) (lf 53332287299617) (lf 10201096216)) (node (lf 30238650343447) (lf 846779546229620890) (lf 7315726385) (lf 12482797626)) (node (lf 87971601793166) (lf 14698537163) (lf 3490079) (lf 87971601793166)) (node (lf 12416589993) (lf 7852433429) (lf 3539297) (lf 12416589993))) (node (node (lf 11611021453) (lf 3825639475) (lf 1876195) (lf 10469769244)) (node (lf 1269787) (lf 680003) (lf 134706483585203) (lf 119860592590926)) (node (lf 53328528744465) (lf 8707854109071898132620) (lf 3506479) (lf 53328528744465)) (node (lf 129205167038635) (lf 14094483606) (lf 3375473) (lf 129205167038635))) (node (node (lf 96217938927759) (lf 1396146674501828646) (lf 127558852591782) (lf 128653464518686)) (node (lf 120409073901723) (lf 15503794375) (lf 1908921) (lf 15704342624)) (node (lf 1482921) (lf 5436465229) (lf 3408193) (lf 1482921)) (node (lf 15906218125) (lf 12765570287405265141786) (lf 3375485) (lf 15906218125))) (node (node (lf 1543675923) (lf 3825541145) (lf 129207851638955) (lf 11677728814)) (node (lf 1302559) (lf 15638143177) (lf 3350935) (lf 1302559)) (node (lf 127005875314855) (lf 1728595) (lf 3490127) (lf 127005875314855)) (node (lf 1450033) (lf 6510321749) (lf 95667175669776) (lf 1450033)))) (node (node (node (lf 1171597) (lf 32439284424723) (lf 12986944728738332016672) (lf 15369175064)) (node (lf 12282175639) (lf 102816283967642) (lf 202317388120112) (lf 12483076154)) (node (lf 18144022470673) (lf 1679437) (lf 3260709) (lf 18144022470673)) (node (lf 8560118009301034123400) (lf 14295916693) (lf 3457383) (lf 8560118009301034123400))) (node (node (lf 17043571204103) (lf 12416622771) (lf 1892455) (lf 133051376877596)) (node (lf 32437673615379) (lf 1745097) (lf 134156727763122) (lf 126457662455886)) (node (lf 88521357631633) (lf 12322848423588720590862) (lf 3359031) (lf 88521357631633)) (node (lf 15772016811) (lf 1549287205720621080) (lf 3506545) (lf 15772016811))) (node (node (lf 13892837519) (lf 101717107957911) (lf 7047274537) (lf 12482723875)) (node (lf 10478164982626875818004) (lf 5973286983) (lf 7852630109) (lf 15705350250)) (node (lf 1876149) (lf 53331750412305) (lf 3547567) (lf 1876149)) (node (lf 25841409253391) (lf 990912328639266970) (lf 3506557) (lf 25841409253391))) (node (node (lf 5570224147) (lf 12416639129) (lf 1062978719843958954) (lf 128654538260526)) (node (lf 17044242358287) (lf 58829174317131) (lf 3514795) (lf 17044242358287)) (node (lf 126456052383911) (lf 16309199059) (lf 3211609) (lf 126456052383911)) (node (lf 3288719377) (lf 121510733455517) (lf 113259361976336) (lf 3288719377)))) (node (node (node (lf 1269903) (lf 92487031319405306755432466) (lf 128658297356515) (lf 86871887822876)) (node (lf 48932092846103) (lf 103915929829532) (lf 64329148555315) (lf 13825065027)) (node (lf 53328528793625) (lf 5436448781) (lf 3309863) (lf 53328528793625)) (node (lf 58827831877675) (lf 14832803989) (lf 3309929) (lf 58827831877675))) (node (node (lf 43433863553039) (lf 12685090997) (lf 1612345848116068390) (lf 102265185058846)) (node (lf 10671595675) (lf 1630279) (lf 7852679221) (lf 14630559834)) (node (lf 88521290481808) (lf 113813078204559) (lf 3359035) (lf 88521290481808)) (node (lf 3288702989) (lf 14564270233) (lf 3424627) (lf 3288702989))) (node (node (lf 1187857) (lf 101167352135830) (lf 1049465172316979368) (lf 1876003)) (node (lf 121508719730837) (lf 7047159881) (lf 25502253148) (lf 133056611369066)) (node (lf 56628003282983) (lf 5436416017) (lf 3342661) (lf 56628003282983)) (node (lf 1360112928808026126) (lf 120410617757850) (lf 3408255) (lf 1360112928808026126))) (node (node (lf 10182981059645284720658) (lf 1531963) (lf 7315742765) (lf 113261912113206)) (node (lf 10551960966121102950414) (lf 12175328519691929477186) (lf 3244303) (lf 10551960966121102950414)) (node (lf 7046766631) (lf 1744981) (lf 3490139) (lf 7046766631)) (node (lf 401449) (lf 121510666272924) (lf 126453501706256) (lf 401449))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19ba370c37b0751 0x17ba371c5fb03f6 0xcca372c20103f2 0xaf2373c355080a) (w 0xb841a246e985d2 0x17742c846eb8692 0x1bbe220854d0ddb 0x1534284c5dd0a11)) (q (w 0x1bce2ee854c8de3 0xd1237ac0bb01f5 0x155237bc05306c6 0x13dc2a9455589f2) (w 0xaa237cc50f0552 0x2ec34a46fb8402 0x1bfe20e84488dfb 0x14a21dfc3bf0579))) (q (q (w 0x101c20b47018bba 0x2ec34d4703824a 0x14242c247058d86 0x1c262f284e08e0f) (w 0x3fc385c50f09ee 0x13ec2ed84e08e1b 0x1c4638387028e1f 0x1c4e2c285dd0bb5)) (q (w 0x1c5e20b871589c2 0x161438cc5dd0a7d 0x1c761b085ec8e37 0x52c2ae85830a31) (w 0x13d42cb471f8566 0x97a391c4410e43 0x1c4407d47258312 0x14a637985288e23)))) (q (q (q (w 0x97a393c30d07a9 0xdec1ea472984ca 0x1cb619086e88e57 0x176c397c5dd0b5d) (w 0x1cce01183468e63 0x1cd61b183650579 0x144239bc32f0579 0x6d40f6451189f2)) (q (w 0x1cee38085ae8e73 0x97a39ec1f90551 0x56c131473f8112 0x2ec07e47418882) (w 0xf6a3a2c1250e87 0xc3c3a3c349003e 0x100c20386448e93 0x1af420586468e97))) (q (q (w 0x6840ed474d8e96 0x49409085fa8e9f 0x1d4e16886c28ea3 0x87428985cb0a65) (w 0x264089421d8296 0xb8417483ac8a67 0x125439785908eab 0x7a401184748b23)) (q (w 0x47c04780fe8eaf 0x1d6e11b82288eb3 0x7723aec7190a99 0x14343afc4f50a5a) (w 0x5c4225476181fe 0x17442e985868ec7 0x139c2bb83b68ecb 0x1d9e04a810c89cf))))) (q (q (q (q (w 0x18ea3b4c0950221 0x154332476b8ece 0x1dbe2c6858a8edb 0x1dce20a87718aa6) (w 0x15ba3bac5b50ad9 0x14be297856f8b1a 0x1052279c4f30a71 0x174c2a745398e0e)) (q (w 0x17742bc47778ba2 0x15023bdc5850ef3 0x4d43b3477d8ba6 0x1e063bc85ce8eff) (w 0x145a3b9c773054d 0x1fc0a585010b5a 0x1406168834080ff 0xefa28bc5e109c1))) (q (q (w 0x16c35743bf8776 0x15c35745ad8cda 0x1e0e27a852c8bc3 0x1ac23afc75f0aa1) (w 0x994129478580ae 0x1b2c20186c08f0f 0x1e2e2ee85368f13 0x1e3e129878d8a9a)) (q (w 0x178a3c8c20f0509 0x774270852d0b6a 0x14c627c85308a5b 0x5c4131479383ba) (w 0x1e5e2e985d08f2b 0xa1227bc4f70a1d 0x143e2a684fb0a7e 0x16c0894799854e)))) (q (q (q (w 0x1e7602b810e8f37 0xaca3cfc05b03d1 0x13bc28d47a18ab2 0x1640f644ef8296) (w 0xc3c1ed451b8366 0x1e9602a810e8f47 0x10bc3d3c4350969 0x1eae1d383488f53)) (q (w 0x9414847ad87be 0x1c5420a47af8526 0x1ece01082968f63 0x19ba3dac771054d) (w 0x15408947b78366 0x13ec2b483368f73 0x107423947bb8b0a 0x1efe3af82a68f7b))) (q (q (w 0x16143e0c5dd0ad1 0x1f162e9857a8f87 0x14323e3c2cb068d 0x139c2ad450d8eea) (w 0x37c04344e78566 0xd02043c241073e 0xf52120c3470046 0x5c40f647c9861e)) (q (w 0xa9c37985da8f97 0x146c31f47cd89c2 0x1be637c80fe8a37 0x1f3e36684070c99) (w 0x1f46328841b0c9d 0x1b443e9c41b0d9d 0x1b2a3e8c7d1080e 0x12ca3eac64b080e)))))) (q (q (q (q (q (w 0x7a23ebc42f086a 0x1f6e02c87d98366 0x108a3eec4f50b65 0x1af23efc02708ea) (w 0x12323f0c62f07da 0xdb23f1c4330652 0x168a3f2c2b70572 0x68414347e78bba)) (q (w 0x7dc3af82a88fd3 0x1fae1b783de8ebf 0x1922dfc5c90b7d 0x16ea3f6c01b0042) (w 0x1bcc2d145bb8bba 0x170627c85c08fdf 0x1440b1875f0bf1 0x101420186af0b5a))) (q (q (w 0x1ddc15245ad806a 0x173a3f8c4dd0ebf 0x8fc14947f38fce 0x143c15247f5846e) (w 0x1ac420486bc8a1f 0x1fe62e584e28fef 0x1fee0a580030a26 0x174c2de419d833a)) (q (w 0x1ff62a682a68b7b 0x1ffe0ed8529054d 0x138e27284e30005 0x1192272c77d0b25) (w 0x16c22c9c4fb0b46 0x174c29545a38f2e 0xa1a401c5411003 0x101435d475d8eba)))) (q (q (q (w 0x101433f48058da2 0x101435748078d06 0xa223fbc7f70806 0x58c0ef48098432) (w 0x13e627c85489017 0x11022a4c30d08e1 0x10bc210480d82c6 0x203e38c85ce8843)) (q (w 0x13d429d4811850a 0x86414b86949027 0x9c23c4815841e 0xc341a44817804a) (w 0x206e01184789033 0x1cbc2b4481d8042 0x1cbe27a85508ad3 0x207e20284070c85))) (q (q (w 0x207c358840d0c8d 0x20863a6830d103f 0x76a2d9c72f0b65 0x101c31e472f806a) (w 0x86425448238d06 0xa943c68250904b 0x20a622982f0904f 0x20ae33784070c75)) (q (w 0x20b636784070c9d 0x1514417c5b50b4d 0x7140e481e89063 0x20d60c381e89067) (w 0x20222cbc8130b2d 0x1692272c44109ca 0x20c423248098ba6 0x13e41414813850e))))) (q (q (q (q (w 0x1cee39d81da9063 0x201a2d2c8010b49 0x101434a480180ae 0x100c2f048378d22) (w 0x17863fb83310f0a 0x1a5241cc163049d 0x1b0a41dc6930806 0x1b1241ec6cd0806)) (q (w 0x1ada41fc6cf0806 0x15ca420c6cd080a 0x172c2b145738b96 0xacc17d85590ac7) (w 0x210e23e84de85f7 0xf7a422c2cb0759 0x11f424c484786f6 0x16562e485949093))) (q (q (w 0xd222e4c72502e9 0x7c1a2472585a2 0x21361cc82bc9097 0x213e19387550756) (w 0x12a2428c05b0689 0x95420d853d0b82 0x214e19183d88b83 0x119242ac1530419)) (q (w 0x169c24b81d90872 0x13c427a85af0a56 0x14fc2a0854509f6 0x10e60d0847d050e) (w 0x826105814d0411 0x7b2105c0570f55 0x1cec24c44f1836e 0x169e02d834889eb)))) (q (q (q (w 0x98a39dc18902e9 0x173c26f45c98b92 0x156242bc4fb0f57 0x156615980030ff2) (w 0x1fe610882170ff5 0x204a42cc049021d 0x89c13148138342 0x2176113829690b7)) (q (w 0x86436e81630cf1 0x13ec29b825104a6 0x107a27dc2a90a9a 0x1014367441f885e) (w 0x101433745378d72 0x1ed4209485f8cd6 0xff415c83fe8f6b 0xffe1b0841687fb))) (q (q (w 0x16da430c0270691 0xdec1d545b78b1a 0x21961ce84b290c7 0xd02433c37907b2) (w 0x1e341544869861a 0xec2f8478d84a2 0xcb4034486b8cca 0x214c1ef486d864e)) (q (w 0x21be11384b890a7 0x142a438c4470841 0x1c5420948738ba6 0x21de3e285de90eb) (w 0x100c1f384e10792 0xbac170844e90f3 0xf6401383d490f7 0xf2442b857890fb))))))) (q (q (q (q (q (q (w 0xe9c1d283a090af 0x220623e846290ff 0x1bd42bdc8730af5 0x3ea439c0bb079a) (w 0xc9c1ed48838162 0x7a41a28025110b 0xeba443c30f00b2 0xf9c1e6488985a2)) (q (w 0x20d641a81ec9117 0x162a425c0271095 0x89c25a45b78b6e 0x136c11a82a4911b) (w 0x11541ae8494911f 0x224e061810e9123 0x42244ac37b0cd9 0xcca084c0490272))) (q (q (w 0x125244bc4170f86 0xfa443a489986aa 0x18ec05f86229137 0x227e016802a913b) (w 0x105a450c1b910b9 0x176c2ee858506aa 0x61c0ba48a389c2 0x1c2e38586f4914b)) (q (w 0x21d2453c5df09c1 0xf9c43a48a987e6 0x17442e985de9157 0x13642efc4e10ba3) (w 0x157e2af82b2915b 0x1354246814d08bd 0xee425b83ab04ae 0x22be33982b90986)))) (q (q (q (w 0x1d6c0a7845f09a9 0x29c03248b18452 0x7c13e836d014a 0x117c14a84d51096) (w 0x5340e581cd039e 0x11b44588225091a 0xee425984b70756 0x44a052c2b90986)) (q (w 0x1ddc26f446d80ae 0x22d62f184e09167 0x2922c8c5910875 0x228a052c673115e) (w 0x19bc30484090262 0x22be1d483b10776 0x22de27085d109bd 0x138414484f90bcd))) (q (q (w 0x19ac16988ae9173 0x1052052c66d014a 0x199c1a582850e36 0xb4c10780d11096) (w 0x46c05783a9096e 0x33431d80c70c46 0xa1440784de8e37 0x19bc415871a915f)) (q (w 0xf541f08399073a 0x29605283df019a 0x1c6e1d4831105a5 0x29423584b30736) (w 0x11ae2aa82a4814b 0x155c29e48bb8b1e 0x138412885e70a7b 0x13842e884da917b))))) (q (q (q (q (w 0x22fe26184b28ba3 0x952052c0a5083a 0x8423c48c18a7a 0xb4c1d448c3868a) (w 0x105438380fc918b 0x17bc05d83610246 0xd402b804d0c76 0x1c1e3338403068a)) (q (w 0x231e1f38403116d 0x231a2e9c5d3114d 0xd5424c48c788f6 0x232e0ba825c9193) (w 0x19b2463c8c70cdd 0xcac19288c707aa 0x29633980a5057a 0x29605288c71129))) (q (q (w 0xeb2398c73109c1 0x231e04c889585a6 0x233622e816f0895 0x233e26282230969) (w 0x1502468c4530929 0x174e14385418ba6 0xf9c469c7150821 0x841a2834b11ab)) (q (w 0x235e18184750806 0x18ea46cc5850829 0x17bc01a80510e1a 0xd2c1b0840f068a) (w 0xd8c09985ee881f 0x103c20a81b90e0e 0x13842ed85dd0b0a 0x224181840307ce)))) (q (q (q (w 0x11d446b83b10756 0x2352207c0a50606 0xec433583550806 0x19cc15e840f118a) (w 0x179442f84e0881f 0xec4208858b0b1a 0x19ac42f88c506aa 0xf541f083271096)) (q (w 0x103c3368853060e 0x103e3378673057a 0x117a266c4cd04bd 0x88c25b458b831a) (w 0x106421d4223898a 0x179605d83cc8bb7 0x13822aec55d0565 0x106425947078816))) (q (q (w 0x4ac44e876a91ab 0x105a44ec115024a 0x177446c47bb8f76 0x19bc29f83e7023e) (w 0x182420580bb0512 0x26404b834b0c76 0x66433388b1068a 0x1c6c23a81b90042)) (q (w 0x19cc1dc83ab118a 0x16342bf411f841e 0x12dc052811e8513 0xf7a08fc40f0986) (w 0x941ef453f81a2 0xee438d84750aff 0x103c052811f0cda 0x103e3798578823f)))))) (q (q (q (q (q (w 0x104a1d0c0830741 0xa423845799176 0xa12333c4730bbb 0x1c4c20a45418a82) (w 0xf2a379c3e70e0e 0xea2383c4e110ee 0x10742ee471385a2 0x29408f85dd8f7a)) (q (w 0x47e01e80fc814b 0x15b438dc2bf066d 0x178c04485b5075a 0xaa22b6c4e10e1a) (w 0x10d426345b584d6 0x117e218845e898f 0x1222246c4330919 0x10cc24544898866))) (q (q (w 0x17862f0874c8917 0xb220d2c1450349 0xab417f42c98556 0xbf615682fc85ff) (w 0x130222cc42908b1 0x51c10f44c1885a 0xdce1578372843f 0x5a20d1c1450345)) (q (w 0xaac16341438286 0xb1e203875882d3 0x1bd22f1c8011045 0x15427846f58816) (w 0x2006201888a8eb3 0x8723a2c4070e89 0x16b43a5421d828e 0x6760a2819c8b5b)))) (q (q (q (w 0x22aa3a5c405112d 0x101c38848778806 0x1bce20386f28e23 0xa275c4eb0005) (w 0x13a400144ed89da 0x13a6289814a8007 0x52a289c5150295 0x156c159414b8a32)) (q (w 0x13862f384e08567 0x141a282c58d0a09 0x172c28e45078aae 0x14662e585208a2b) (w 0xaca28ec5cd0ac9 0x171c00142b38b9a 0x144e2e385128007 0x1572275c58309d5))) (q (q (w 0x152c29345218b06 0x13b62a584ec8a4f 0x21ca211c42f0845 0x943ef454b8816) (w 0x156e05a82848aaf 0x136a12bc2570eb5 0x1c3c2a6455d901e 0x160e39884988acb)) (q (w 0xeaa2c6c5b30931 0x13ac29a45c78112 0x172e1c988648a6b 0x22d22e6c0af021d) (w 0x179e33b8881105e 0x2d426f87810799 0xdbc46a47df87da 0x21963ee8498901f))))) (q (q (q (q (w 0xa9a439c2d10481 0x106425c488b9166 0x16362c682a6912f 0x15d2455c1ef054d) (w 0xdbc25b457589da 0x113e0ad844e9163 0x225e107836f112d 0x22da459c19f0e3d)) (q (w 0x22ee33b88b788fa 0x160a394c20f0e51 0x13dc07d458388fa 0x177c26e48d58e12) (w 0x11f417c885691af 0x15962b282a490af 0x137246cc7750671 0x71c24648db8942))) (q (q (w 0x1084238847911bb 0xcee1d487130676 0x1cfa46fc0890759 0x14842cf473f841e) (w 0x23861ba887c8b3f 0x121624284830e3d 0x1252398c7310929 0xdbc1d548e388fa)) (q (w 0xa9c2d9849a91cb 0x23a63b7841091cf 0xa92475c35511a5 0x227430448ed8262) (w 0xdbc1d4489d8262 0x23be37383c9057e 0x1122478c37d0751 0x2541d648f3859e)))) (q (q (q (w 0x23de44e887491eb 0xeb247cc0950215 0xddc25948fb859e 0x25c1d6439b8736) (w 0xcdc00284ec91fb 0x43c01183da91ff 0x128c03e83729203 0x31c1ed4903894a)) (q (w 0x241e1bd887c920b 0x241a484c2ff0665 0xc4c482490b87c2 0x168627785a0921b) (w 0x243e42380c70801 0x1374488c7650825 0x24563b884129227 0x245e23d831308e1))) (q (q (w 0xc4c15a82b7121d 0x15d2487c37b014a 0x128c252890300fa 0x15d644e841480fb) (w 0x211a481c7090ede 0xc4c1ed4919818e 0xa5411c822a9237 0x14e407d491d852e)) (q (w 0x247e06282948a73 0x1372490c54d0551 0x89c3d749238f2e 0x239604488e4924b) (w 0xaf2493c22704b9 0x2162494c3f907ee 0x4cc31185ef0186 0x24ae08a863b0256)))))))) (q (q (q (q (q (q (q (w 0x11c423c832b11b9 0x144c29181a491bb 0x18ec066891a8a27 0x246e1aa87b08a47) (w 0x148e337852307c2 0x1824024812f0bdd 0x45431d876b021e 0x19bc49585228ed7)) (q (w 0x167c22c45238cda 0x60c16f83ef07e2 0x125424c8415082e 0x22d438487dd0ede) (w 0x10dc1aa847d0307 0x167e33b86690ce2 0xbcc25184d708c5 0x30c1ec83db06de))) (q (q (w 0x1052495c3f30c46 0x1dbc495892d86aa 0x229c38485bf1012 0x167c33a841b0a2e) (w 0x167e33b863b0cda 0x10543b2c76509bd 0x167c33c492b87e6 0x2402291c5230cde)) (q (w 0x4ac311459f8186 0x148c08a863b0b3e 0x112a291c66f0cda 0x8dc116459f82e6) (w 0x1daa480c26304c2 0xf8431d891b019a 0xb3c1de83ac8c77 0x19bc31d8522925f)))) (q (q (q (w 0xd438d45238cda 0x1cb231dc113075a 0xee415e471b8722 0x116c224472d877a) (w 0x1b9c15e82bf1263 0x24ce23882f3060e 0x135c499841900f9 0x11ec021841507de)) (q (w 0x15b42df87750ede 0x145c45a87090306 0x23ca03ec355086e 0x238403e445b88b6) (w 0x194c33486710ce6 0x19bc33685230cf2 0x52c0fe82a680fb 0x9b4045808d09d6))) (q (q (w 0x2bc15280fb04de 0x163c1ed85550a22 0xf0438183070c12 0x49403e83b10e5a) (w 0x19a4338867306aa 0x19b4291866f0ca6 0x115c0fe84ee80fb 0x223c24a84990abe)) (q (w 0x194c33486711122 0x10541f783f1122e 0x1f744538797024a 0x1554384876f116a) (w 0x148c337835509c2 0x1f433a84210cda 0xe6419386e880fb 0xf8409287b089af))))) (q (q (q (q (w 0x148c03e866f06aa 0x19c4092818280fb 0x9820c1c4370cd2 0x24122b6c3ad088a) (w 0x11f40c146098612 0x12920c1c67706aa 0x13bc0d184bf042a 0x194e32986710a4e)) (q (w 0x157c1f784bd09b1 0x12640dd84570ca6 0xbdc4488465092a 0x19c42f3835508fa) (w 0x173c2d7841b0cd2 0x202428b85bf0e1e 0x60c33a8677114e 0x1f4291866f0cf2))) (q (q (w 0x60e24884de80fb 0x125627485190345 0x136628b85bf0945 0x240a291c4530891) (w 0x1f4329c3e706aa 0x90c263407d8cde 0x223e00780aa8dd3 0x23ba266c4cd0969)) (q (w 0xf52477c7c10ef2 0xaf2479c32b064a 0xd544714903864e 0x131411284b6922f) (w 0x15d61aa85749267 0x19ba329c6530cdd 0x242c38785850aea 0x1f603e86530cda)))) (q (q (q (w 0x11222bac2271195 0x144087465385a2 0x24d61c887269197 0x24de33783b111ed) (w 0x13449cc3110691 0xb4447887e51277 0x158c17e493d878a 0xe5439345638f42)) (q (w 0x1ccc280493f873a 0x194c3ee88d08e67 0x19dc211858908fa 0x21cc1a5893d082a) (w 0x19da2c4c66d0cde 0x1eac23d847d0cce 0x22742c484210e1e 0x24dc337807d0cd6))) (q (q (w 0x234613284d48b13 0x152433b49378976 0x1c3c3d5847b08fa 0x152603e866b0842) (w 0x1524439834b0f61 0x162403e866b113a 0x90c14945498cde 0x1eae49483da8b13)) (q (w 0x227615b82cb11e1 0x24d2461c3111185 0x212c1ed49358732 0x7f40ff84ee927b) (w 0x876117821c9283 0x1344a1c2f30689 0xb2c052836f10f2 0xb2c05249458482)))))) (q (q (q (q (q (w 0x251e3cb84de814b 0x13023b2c47d0ec9 0x1c9a2e1c5210b86 0x19ba487c37b121e) (w 0x34445048f791ee 0x252e18883449293 0xd842f7894d809a 0xddc45f494f8696)) (q (w 0x29605283a892a3 0x251633987351289 0x25142f781230ed5 0xf2c057894f082a) (w 0xa24052836f06ee 0x19ac487866d0e12 0xec42a4866f00fa 0x29645d871511ee))) (q (q (w 0xd242a4c027021d 0x1dae16582408bdf 0xbea45dc2390451 0x22d42f387dd1122) (w 0x1f433486710836 0x241217dc67708fa 0x182415e45e7861a 0x194c470887305d6)) (q (w 0x179c21182fb0cea 0xfc41f783e10ce6 0xf9c33683f30c46 0x1f4335866f014a) (w 0x864413407d8cf2 0x19b4485807c85f7 0x1f633780a507ce 0xd22052c39106f9)))) (q (q (q (w 0xb3449845e7803e 0x188e19482bc8c13 0x19c616883bf11e9 0x1b82339c3d10751) (w 0x2d41e546778596 0x23d605f810e91c3 0x334312889b0d01 0x228c33f489b817e)) (q (w 0x226c1f083db061e 0x1db40f448f790ea 0x242e0f781f90cca 0x1242f8871507fd) (w 0x189409b85f08e2b 0x21d42c283e907fe 0x1a0438a810f0e1e 0x44a38ac89b11ee))) (q (q (w 0x1a04066830f0f5a 0x226e2f188070806 0x11d247bc3e70f69 0x226c38a490f836e) (w 0x8cc038807e8e2b 0x6040df80a10716 0xa9c06c80d70796 0x15542838779054a)) (q (w 0x19fa038c58f0b0a 0xd2c425807f86aa 0xfa438a8071082a 0x2fc06686250d02) (w 0x226c3428655015e 0x28602488f480e3 0x4942f886250c7a 0x6fe08a81330256))))) (q (q (q (q (w 0x11ec23e84750d15 0xe2e2aa82a68467 0xf841f383db0d01 0x6fc1c5858f082a) (w 0x24c604a860a8a0f 0x7c01185e30a0d 0x15c33f835703ee 0x141e02485f10d06)) (q (w 0xebc1d882bf0f75 0xa5a2f1c4050756 0x141c3b647bb836a 0x1db61f387728a0f) (w 0x24c24a2c41d08f1 0x17642aa82a7024e 0x1a041f6823309be 0x9401380cd0c4a))) (q (q (w 0x944854233817e 0x1c434142338466 0x141c1198111022a 0x8ce0dc829680e3) (w 0x226c014890b0f99 0x141c038810f022a 0x242e28383450d06 0x1c408781150e29)) (q (w 0x1dca498c6830a0e 0x17c4312820107e6 0x253e08a8139026a 0x604136848509bd) (w 0x15543cb82a5054e 0x19f420a858f0b0e 0x182c08a86850caa 0x1c40878683129e)))) (q (q (q (w 0x1e8c34049538a0e 0x1a0c03883e107ce 0xed41d989528f47 0x1a0c087894f0c16) (w 0x1e8c4a7c0710a0e 0x1e8e485834b1262 0x1e8c44dc89b0d05 0xa9c2d988488f47)) (q (w 0xc4c100868b1217 0x1a0409b83db0be2 0xf841f983e70c4a 0x45438a889b129e) (w 0xd542838071021e 0x1c634187a30cfe 0x141e14d829902b1 0x137238ac0b709d9))) (q (q (w 0xa9a3d1c2a5046a 0x2e4275475d8eba 0x24c613682a49137 0xa5a181c3030ded) (w 0x148a37bc2950472 0x6d414a45238832 0x4cc0fb876c929f 0xe6e20e839a92a7)) (q (w 0x7b24aac0590691 0x6dc4abc83502ee 0x21c624e887092b3 0x12d24adc0710c79) (w 0x22024aec225098a 0x5b40f2480f901e 0x2cc20580fc92bf 0xb3616682bc92c3))))))) (q (q (q (q (q (q (w 0x12a43d180790339 0x16ec3cb81db01f2 0x16c42aa85310a22 0x1f4442485b90b5e) (w 0x5940448479105a 0x1b44210836f02be 0x211c1ef866f075a 0x7c02c83e109ae)) (q (w 0x1b2c35187490042 0x1d3432384370d92 0x207c1a0834b006a 0xe9c00f83de81f3) (w 0x57e40f833f0e9a 0x12a436884070ca1 0x1b94151854d0b76 0x9841318265041e))) (q (q (w 0x58c23c88230fa2 0xf7c415842106de 0x13400f8059108e 0xcfc0ad874d0042) (w 0x57c40f82d10f9e 0x9ac1e0861482cb 0x207c16885e6867f 0x34421c863e8b63)) (q (w 0x11c41ed882d015e 0x1d541b68329064e 0x10dc210805f0e9a 0x5940ee45e7893a) (w 0x20b442485b90a62 0xd041a280351186 0x207c21b84210bce 0x179e24e864706c2)))) (q (q (q (w 0x16c43aa888506d9 0x208e3a6881f0a02 0xf541ef884f1095 0xdec2f38650910b) (w 0x17c41187cf110a 0x179e3a6881f0faa 0x12dc26f820f1021 0x11d419d882388f6)) (q (w 0x56c0f781e68677 0x1fa422088491056 0x1f4438c86ed0fba 0x210c2e585cf0baa) (w 0x18fc19d882d083e 0xafc19e80d1004a 0x2bc2d883a90f9e 0xf7c1f08399073a))) (q (q (w 0xaf41ba834b07aa 0xc3c3ea881f0e9a 0xd8c1b2874d103e 0x1341a2433b903e) (w 0x1d3219dc33b103e 0xc3c19d433d87be 0xf5a19dc74d103e 0xd041a484d7003e)) (q (w 0x207c3ea87e9861e 0xdb2442c3a90e9a 0xcf44258963864e 0x207c44282cb0676) (w 0xc3c3a6881f0f92 0x1c7a19ec81f0e9a 0x128c0cf84bf097a 0x1c7e3f385bb08ca))))) (q (q (q (q (w 0x13524b2c30f0681 0x24dc25149678976 0x16bc2aa85bb0df6 0x4cc10088490b72) (w 0xd8415e872d05d6 0x1d343a4881e8947 0x191c3ea84a3064e 0xdd41b7833b0bda)) (q (w 0x25943a6837b0ca2 0xdec3e8882d103e 0x146a251c33d0e9a 0x1bb438f844102b6) (w 0x179c424882b0b5e 0x115418283170402 0xe9c2c882bd08ae 0x11f425182bf0596))) (q (q (w 0xdd432887d106c2 0x20b419e836f06f6 0x18e43a6881f0faa 0x17b432386490c82) (w 0xca4461433d8676 0x11c43ea82cb057a 0x21a2251c821103e 0x11e40e384a30fc6)) (q (w 0xdec1ba842108e2 0x146e410874d103e 0x1c9c43484d70751 0x18fc41184208bcf) (w 0x94068847908ea 0xf8419382bd127e 0xb2c41083df015e 0x1d3440f87270bce)))) (q (q (q (w 0x146c1ef884b0faa 0x1d3440f833d1042 0x11ec24c433d886e 0x1d263f487128df7) (w 0x1bea3f4c2d10faa 0x1bee38084750b5e 0x194c0fd81dd0846 0x207c187874c9047)) (q (w 0xcac49484009187 0x179c23a83db06ea 0x1f5443d84510846 0x1d342d888470a02) (w 0xb4446183490042 0x179e40f833d0c9a 0x208a37dc6fb03b9 0xf6c19382bd05d6))) (q (q (w 0xd2401a85010696 0x17b43ea884705a2 0x843a685b10676 0x230c1a480591056) (w 0x207c19e864d05a2 0x1d2219dc5e702b6 0x1934168833b06ea 0x1d3440f87d5067a)) (q (w 0x1d343f4881e8677 0x16c6193884a867b 0x179e180885307aa 0x22ba3a4c74d103e) (w 0x34423a869508f6 0x12dc057820f004a 0x1c9c49f884707c2 0x1d2415e874d1042)))))) (q (q (q (q (q (w 0x1f5440f88850596 0x1f223f4c33b080e 0xaf43f4841f0b96 0xcf43a687d50e92) (w 0x1d2640f88850596 0x1f222cbc5970881 0x238a3f4c4d5073a 0x16bc0af83450696)) (q (w 0x1fa4229843b0dda 0x1d243e8882d057e 0x2214187833d0f9e 0xee41d5874d103e) (w 0x210c08c875e82bf 0x1f241f083f70c5e 0xcec203874d103e 0x57e416815f04ca))) (q (q (w 0x57c410857f08f1 0xcf43a484210e9a 0x57c2f382bc82bf 0x1d343ea88850596) (w 0x1d1c3a6415f903e 0x1534455433d903e 0x1154415871f110e 0x11f42c8881308ae)) (q (w 0x197436486a3103e 0x57c1bd86d106de 0xc5c19d84070e9a 0x1a5431781170f9e) (w 0xf6c05780d1018e 0x1084251882d0fa2 0xcf415f82d10f9e 0x207c1a583630bf6)))) (q (q (q (w 0x57c1ba82bd06f6 0xcec20387d50e9a 0x45e3a6881f127a 0x207c08b82cb0e8d) (w 0x1d3440f830f0e9a 0xc5e026881e822f 0x166429886e303b9 0x59402c84411056)) (q (w 0xd1415f8035062e 0x1f3c28d87d10682 0xcec203881f0a02 0x57c08b83d106f6) (w 0x3e43c941658e9a 0xd2c42481210b72 0x20ac01d86e30596 0xf4437583650bf6))) (q (q (w 0x45c19382bd103e 0x1d340b287d506ea 0x57c28d882d0f9e 0x1bea07cc33b080e) (w 0x112443d842302b6 0x8407c82eb0696 0xb2c1e8837b0dd6 0x17ec415803b0dc6)) (q (w 0x45c19382bd06ca 0x1f543a6815f06ea 0xcec203881f02ca 0xc9c15e82cb12aa) (w 0xdd408b83d102ca 0x1f5440f874d02be 0x1e6208bc05501f3 0x18520afc11503de))))) (q (q (q (q (w 0x3343fb416584d6 0x9ac413431781f2 0x72411c829e8677 0x454044833a867b) (w 0x185404c8807021e 0x45c18b8113012a 0x9ac3f843d181f2 0x12dc1ec84bb07c2)) (q (w 0x83c10c86d106f6 0x201c087811507a2 0x25430a87f70132 0x3e408b83170226) (w 0xa5c107833a87a3 0xf4434a87b70947 0x25408a88070c2a 0x44c08780890132))) (q (q (w 0x45c07c81d1062e 0x1edc251861487a3 0x40c04c80950d06 0x45407c81d10112) (w 0x146c06581128a37 0x146e07c8695022e 0xaa22bfc26b0f19 0x32c08745918f1e)) (q (w 0x45c28d869501f2 0xf6c1c989028a37 0x179e170859987be 0x12e4259823d0451) (w 0x1bee01289568ddb 0x1c7e0a0827704bd 0x7a4031815f041e 0x44428d884b004a)))) (q (q (q (w 0xf4407c8113015e 0x9c3924747822e 0x1d243a386fa8e93 0x45c1e880f90226) (w 0x45c07c8113017e 0x1c6e38d83ac8df7 0x12e43684747868e 0x1e2c128820f0432)) (q (w 0x107c13582a90a9a 0x169c08a82d1074e 0x7bc0128029021e 0x2240f581ed0eb2) (w 0x26434180950c2a 0xf4428d86fb01f2 0x1e3c152451b822e 0x1d3608a874984d6))) (q (q (w 0x1a0c04a86150112 0x56c07c86fb0132 0xb444ab451b8a36 0x43c01380250b4e) (w 0x1bec04c851b0eb3 0x45e07c811707a2 0x3e41e8c0cd021d 0x15437dc7f70a37)) (q (w 0xb8c169475f81f2 0x12e23c5c3af0756 0x8f425c478d86f6 0x12e23c7c37b0966) (w 0x1e4e1bd878f0452 0x18423ccc1b31239 0x44c04480950afe 0x7ac0f681ef004a))))))))) (q (q (q (q (q (q (q (q (w 0x45408b840501f2 0x3e410c80550ebe 0x33c3cc47b7900a 0x101407c87b70d22) (w 0x1ede12387f7022e 0x211c011802903d9 0x242a3dbc7f70f6e 0x1d3430847c98402)) (q (w 0x1540898089012a 0x1d7c18b87b702b6 0x1d3608b840501f2 0xc5c3afc0550a65) (w 0x1d3607c874d100e 0xf7a3dbc17104c1 0x169c02d8113074e 0x33407c874d061e))) (q (q (w 0x9c08947cf81f2 0x1f4607c874d00b6 0x1a4c057820f02bd 0x9408881e90196) (w 0x3e43a6805b0226 0x1c7c08b84030f9e 0x944ab81e900c6 0x169c42882d1017e)) (q (w 0x16c08881130fa2 0x1b1a0afc0f90e9a 0x15fc10782190972 0x1a0404a86130112) (w 0x6dc20f81b30d26 0x255c01485a7074e 0x3e43a6805b0132 0x45c20187cf02be)))) (q (q (q (w 0x164238fc1ef022a 0x7b40ad859184d6 0x1c7c16885a70052 0x184c044805b03de) (w 0x57c04c8681012a 0x1d3408b84030f9e 0x95238fc11501f2 0x1b1c10c841b0b2e)) (q (w 0x107c0a782290972 0x1d4c16883a702ee 0xa436285a7057e 0x7a4349815b036e) (w 0x16c38f87db03d6 0x57c04c86810112 0x1d3408b84030f9e 0x57c04c875901f2))) (q (q (w 0x45e07c874d00b6 0x3e40afc0570bdd 0x5ca2cbc7f705a2 0x6362248451031a) (w 0x254224c5e10221 0x169e07c826b0c26 0x22404a87490c25 0x184a2d6c5ad0222)) (q (w 0x2542d685ef8262 0x3e40b185a70892 0x20f408b866d0d7a 0x26422445a78b2e) (w 0x169c340444981f2 0x49c3a444498892 0x1a0c05f81630c5e 0x22404a80990c2a))))) (q (q (q (q (w 0x3e42f08111021e 0x45c22484030cde 0x1a0a224c597107a 0x1e14087433f867e) (w 0x3e406680f90662 0x20542bf45978892 0x211c0fb812d100a 0x12401180210bf6)) (q (w 0x26404a88070c2a 0x1bec18b810d0112 0x19bc22480f90b2e 0xcac2464597822e) (w 0x16b640182828b4f 0x83c10c82970d21 0xc5c08680f88bc3 0x17840fb857e8df7))) (q (q (w 0x17dc423812f100a 0x184402480230042 0x22404c809500e2 0x3e433583170df6) (w 0x165c2028449022e 0x11461688450825f 0x4be07c8057025d 0xd122bfc2bf0881)) (q (w 0xaf22cbc3490bce 0x146c22445e1859e 0xb440c6412f825e 0x68420d84e48893) (w 0x11e436244e582c6 0x45c201866d09ca 0x624116825e89cb 0x146e4808175029e)))) (q (q (q (w 0xb4421084e50d02 0x2bc1a482bf0ea6 0x100c3498027004a 0x4bc08180cd0196) (w 0x139624e80f9022e 0x1e0c2f3c1f903b1 0x100c08b866d0a8a 0x2bc36281a1050e)) (q (w 0x1bee08b84030cda 0xaf41bb83b90755 0x1bec38fc4750652 0xd243aa875302c6) (w 0x9c01287891096 0x33420186930cda 0x32c08b812f0206 0x1d5438f474981f2))) (q (q (w 0x83c132850e8e3f 0x56c13182610a1f 0x454425871f0df6 0x9c0128789015e) (w 0x1d2434080cb0d26 0x3e40978103019a 0x100c27286c70806 0x19ba272c0f9019a)) (q (w 0x10e237dc11703f2 0x32c34a866f015e 0x139437d80f9022e 0x106437782a68873) (w 0x4bc08a816308f2 0x1bbe37d81170cde 0x156c23d88650a89 0x1a0c2e4820f08ea)))))) (q (q (q (q (q (w 0x4bc08181170dde 0x18bc35e8027004a 0x3e40658695017e 0x212c1a584370df6) (w 0x10e43678349057e 0x139407c80cd004e 0x3340138725107a 0x7e42c8443981f2)) (q (w 0xd14165896289cb 0x14cc038455b8692 0x129a2c8c0f90872 0xc3c3d644a78b7a) (w 0x14c40ec45bd8872 0x22408a84e48ddf 0x13962c88163025e 0x164630a84030c25))) (q (q (w 0x19b633784030cd9 0x45c2de859109ca 0x93a272c0f9012a 0x139408945bd8432) (w 0x1b4a272c43901f2 0x19be21784310ca6 0x13ea369c30f0e49 0x14fc34d81f904d6)) (q (w 0x22408a8349074e 0x25430c86750d12 0x14cc369830f108e 0x4bc2728113022e) (w 0x128a27dc43901f2 0x7e42da44a3822a 0x11a42d585550b6b 0x454251883b0342)))) (q (q (q (w 0xc84338859105e6 0x4bc044866f068e 0xc4441f84190052 0x3e421c8533031a) (w 0x20f4392811705a2 0x1a022c8c4e509f6 0x19b2338c6830806 0x1c6c444466d822e)) (q (w 0xd1c338866d0b22 0x13ec41e82d10e4a 0x10e429984e50cde 0x1d1c444443981f2) (w 0x762272c2d10e4a 0x101436544fb8a52 0xc5c08945298d6a 0x135218bc43901f2))) (q (q (w 0xaf41ce84b70eb6 0x1cb43708443059e 0x2642948793083e 0xc4c13f885307b2) (w 0xc5c097810307be 0x164621c87f701f2 0x19b630884050c29 0x14ec417847d08cd)) (q (w 0x19b4044826b04a2 0x45c42f81a1012a 0x26440388050432 0x164421c80f9062e) (w 0xf7c189853705e6 0x3e418b812f0206 0x20da29dc4390fee 0xf7c014853b0946))))) (q (q (q (q (w 0x4bc08180890fee 0x2543368099100e 0x128e21c80f9062e 0x210229dc1630b81) (w 0x14dc211853b031a 0x8ac11c82950372 0x22408b885f041e 0x264403812f0206)) (q (w 0xc5c1d3836f01f2 0x1fdc251837b100a 0x117c26a422b8872 0xa7c0a7823f08bf) (w 0x1ba420082b5031a 0x6b421183db01ba 0xa5c14981b90052 0x4bc08181170456))) (q (q (w 0xe9c1d180f90132 0x128c1bd8375062e 0xcea081c4390fee 0x20dc10c812f022a) (w 0x128c1bd88050206 0x26440380890fee 0x3e418b80950cda 0x13441d541038872)) (q (w 0x12a40ad836f04c2 0x150c3c185bf03be 0x41c01a82830a8a 0x68407c812f0206) (w 0x1722115c11710be 0x41c08b822b041e 0x106c07c812f0206 0x8642d6422b9082)))) (q (q (q (w 0x68411588071016 0x45c42f8103006a 0xf84421422b9082 0x414011831787b6) (w 0x1fdc081812f01f2 0xdbc25485bb0b9e 0x4bc07c81070f16 0x2014420841b0206)) (q (w 0xcec10787b28677 0x414402822b106e 0x8ae07c812f0206 0x40a19dc8dd07b5) (w 0xcac23b44398042 0x1232251c30707b6 0x128c239853b839a 0x10840828439052a))) (q (q (w 0x1e2c1bd822b0a6e 0x40c09780f9020e 0x206c29b44398fee 0x1e2c1bd84210456) (w 0x3e408181070fee 0x16b40ef422b825e 0x58c10c822b0332 0x10e441b851b100e)) (q (w 0x210408b885f006a 0x41c3c5837b100a 0x1fdc081812f01f2 0x17ec20285f683bf) (w 0x4bc08a82a68457 0x3e4024822b03ee 0x125a21cc11710be 0x108c23e844b08a6))))))) (q (q (q (q (q (q (w 0x1cb447d44a38a6e 0x128c23a832b057a 0x1c043ee81dd02b6 0xd421c854d0aa2) (w 0x840ef8529020e 0x12411581fb108e 0xdd41ed811710be 0x1fdc011810507be)) (q (w 0x41607c812f0206 0x412083c7550ed5 0x3e607c810300ae 0x1cba081c34b1285) (w 0x58c36641058332 0x4be1088282822f 0x11e20efc41b0949 0x17b2108c473064a))) (q (q (w 0x17da115c03f008a 0x8ae11586430076 0x1f208bc1170d05 0xdec25943259072) (w 0x190c058862a8873 0x23c37c44a38d22 0x11cc29d82948a53 0xbac26a45378422)) (q (w 0x20c4270453b85d2 0x68c27585248a87 0x1496067829689d7 0xa542a2c01f03d1) (w 0x16b632581588b23 0x7922ddc41d0895 0xa522e0c18f0312 0x1a522e4c1a71066)))) (q (q (q (w 0xfa4313466d8196 0xbe419946718d2a 0xafc46c857c8ceb 0xfcc31646d38792) (w 0x8414a46e987ce 0x1a2237dc0cb021e 0x8c423471b8836 0x1cbe25d88b08e3f)) (q (w 0x193a3a3c6e90fc1 0x26c1d5474988fa 0x6cc02581e88e9b 0xa5c0e485448ea7) (w 0xad41b542918522 0xbe41e6436986d2 0x1cc623e873086d7 0x19123acc0f911ed))) (q (q (w 0xb8c37f475b87ce 0x117422542ef85de 0x1dae18683448dff 0x1c8e20d87231169) (w 0x1e0e11e84af0459 0x9723c2c02103c9 0x6dc3ab4789845a 0x1e163c281ea8eaf)) (q (w 0x50a3d6c0550fb1 0x167428a82b30002 0x10a40bf84590b36 0x17b409986468003) (w 0xca423a417f8ea2 0x166e04080ac8a2b 0x17922c5c4310b15 0x10bc2ab45e58816))))) (q (q (q (q (w 0x47e206811e8aaf 0x1c22205c40b0e85 0x10b42e14743880e 0x158e15685628b87) (w 0x254a275c14509d5 0x10ac24247518806 0x1db6201876c890b 0x24b21dec3bd1139)) (q (w 0x101447547b3880a 0x1f4620488568f9f 0x13fe00184ff008d 0x165a3eac41b0879) (w 0x942a247d9861a 0x1f8602a88f48fb7 0xd1a3f4c4b10841 0x168422c47f180a6))) (q (q (w 0x17ec1ac86b08b43 0x11cc108848c86b3 0x200e04c87b68fef 0x97a402c2f908d1) (w 0x61c4934807812e 0x10bc0ac480b8aea 0x205611081589027 0x1642263c395098d)) (q (w 0x1d943d94591836a 0x23604684ec8ecb 0x11d240dc3130a7d 0x168c424481f8b4e) (w 0xa6c40a45a39086 0xa3a410c297052a 0x157a147c2990442 0xb8c42648239282)))) (q (q (q (w 0xa3a413c3ab075e 0x72c239428f818a 0x7ec2f6482b8fee 0x20c60b8825c905b) (w 0x20ce01080290689 0x1cbe1e5872f09b9 0x1c2438782890b9e 0x94610c8250906f)) (q (w 0x20e613882751025 0x211a2c4c5891119 0x56241dc0250052 0x2c4316483d8d6a) (w 0x1ac417c86bc907f 0x20fe05d883e9083 0x213633d81a10d15 0x215e05a80bb0c3d))) (q (q (w 0x44242fc0b30c4d 0x1b2c0ac48658132 0x76c2978334910b 0x1bbe37784e08a5f) (w 0xdec429882707b1 0xb8417486e0910f 0x11e43f48296913b 0x1fa629f80d10372)) (q (w 0xa9a455c4cb1119 0x69414148af83f2 0x9e4138809a834b 0x230e02286b09163) (w 0x1b6a46cc0450ec1 0x7743a7868b02c6 0x19c0c8820691bb 0x89c25b419180d6)))))) (q (q (q (q (q (w 0x73c0e5806a91d7 0x14861f78520839f 0x1ec247ac9410b89 0xfbc2af41838306) (w 0x23d426048f787e2 0x6643fb48f5846a 0x242e18984789207 0x1e22290c3f10a41)) (q (w 0x6cc1484789893a 0x24b6027810e8523 0x119249ec1b703d1 0xf9c20a493f905e) (w 0x254e02c81e89287 0xb2627685610591 0x1bfa3f4c3130fd1 0x24fc45a46ff82da))) (q (q (w 0x4942b2496388fa 0xb5c21d4565880e 0x1e5c3e2872e92cb 0x250e1b089428e5f) (w 0x79a4b4c09309c5 0xb6c2ac41e78332 0xc7c1c7806f000a 0x3ec209841509ba)) (q (w 0x173c06c80d701fa 0x1c6428284f70ede 0x2c41f982850a8e 0xf9c29c406f880e) (w 0x208a06bc4070176 0xfa447040d986b6 0xe3e1f487b0863f 0x25a2282c0b709c5)))) (q (q (q (w 0x2ec39745598122 0x942cb48e187ce 0x23824b4c479103a 0x11d2470c0bb0f22) (w 0xa0a4b5c1c30396 0x1e410e496d8342 0xcca10ec2870506 0x157c17f82c106a2)) (q (w 0x8540d242ff8ace 0x25be0b88784834b 0x1c6437a873f0509 0x2ec153854d0a12) (w 0xb06160843a92e3 0x87a4b9c1f90f99 0x6cc48f421f8a6a 0x51c03c821e8a6b))) (q (q (w 0x87e1f384dc80f3 0x13a2243c48708e9 0xd542fb497584ce 0xf9c46b497786c2) (w 0x25e610181e891af 0x11407f497b834e 0x8140b581ea92fb 0x14b60b1852c92ff)) (q (w 0x26060fb803f0ffd 0x11d2464c1f91191 0x16dc3d949838626 0xf9c2fc49859192) (w 0x1ecc3b8873c930f 0x262610785408ee3 0xaa40ad826504c1 0x74c143498b83ba))))) (q (q (q (q (w 0x26362a98547054e 0xf324c7c7dd092d 0x229c3d887c50632 0x9c197431987ca) (w 0xfdc04180e49323 0x9ce139888e9327 0x19a447c2dd0b85 0x6242254995805a)) (q (w 0x26464c880e8932f 0x2f24ccc2190a81 0xe03d80030a06 0x1ee09581330bd5) (w 0x20f205ec47d0d71 0x422281c62b0532 0x4ac3154109817e 0x267609587cc9337))) (q (q (w 0x1b120bac18b02e9 0xf841ee499f87ce 0x70e0e1815887bb 0x220a3eac1630fa9) (w 0x56c0cb49a18236 0x66423d84f4832f 0x494098860689eb 0x26961f9862a9347)) (q (w 0x2124d3c0bd09bd 0x21607180e9073e 0xaa1cfc7e308e9 0x2ec2f949a98646) (w 0x3fc07d803b0bf2 0xf5e06383d69357 0x1a4a4d6c2d10759 0x25c13946718ce2)))) (q (q (q (w 0x2466189891884e7 0x18b24d7c3611091 0x22b24d8c8830dea 0xd842f548ad88fa) (w 0x1e7605f879c9367 0xf424dac0bf0219 0xca40e743d18092 0x15220e7c48b0912)) (q (w 0x12443244898092 0x3343eb88868a93 0xbb400a47d786f6 0x19d200ac06500d6) (w 0x100c18f42ed8812 0x19d620389a0863f 0x2362050c1370141 0x8842c4440d881a))) (q (q (w 0x162620189428443 0x12522d0c4290b41 0x101c29c4495828a 0x1be08d806e880f) (w 0x238229cc1470ff1 0x10241b547f98806 0x100e20188d686d7 0x56217fc40505fd)) (q (w 0x11f436741c7838e 0x10260e687f6880b 0x5a23fbc2bf11bd 0x66414341698ac2) (w 0x2196298874e8ac3 0x252a46bc1a702b1 0x7a21cfc311073e 0x5ac3c248d98052)))))))) (q (q (q (q (q (q (q (w 0x7a42a2871e91bf 0x12c49e471f9076 0x24f62aa873c91c3 0x1f8a4a1c1310c19) (w 0x7a423a83450396 0x252e0db831100b2 0x268633086ab0909 0x1ffa4dbc0c70f55)) (q (w 0x187a4dcc2970332 0xa9a4ddc0cb018a 0x127428d44fb89f6 0xf2c1c285628a37) (w 0x6dc48543cd879a 0x242e0f785448ac7 0x26f609581250c3d 0x19324dfc1250c85))) (q (q (w 0x3144de49c1824a 0x271600880669387 0xd741c0822f1045 0xa9443a83190a82) (w 0x267405a838f063e 0xa24387854d07d2 0xf9c0c143198e12 0x60e38785cf0f9a)) (q (w 0x2252075c23b01d5 0x1e2c1be82b70722 0x207441581e88477 0xf841ea431f836e) (w 0xe4609b8548871f 0xfa609981310bd1 0x1526327836b0c85 0x192a411c5cb07f5)))) (q (q (q (w 0x1df43fc464b824a 0xa9439482848ff3 0x235a2a3c5530a8e 0x1ca60f581ed031e) (w 0xa5a236c0cd08d9 0x155415148d78366 0xe2e0fc838a933b 0x26824e3c5cf09b9)) (q (w 0x8042d149a188fa 0x263e4c785509393 0x255a2f0c5e10dc1 0xc4c39549cb8366) (w 0x273e0dc8474939b 0x274630681270c4d 0x1b124e9c3230629 0x1f141e589d59086))) (q (q (w 0x193a4ebc0f90f2e 0x276632286430fa2 0x276e07c80bb0795 0x277607c81150829) (w 0x1a2c36d80450a59 0x1ac24efc0f90c9e 0x49436749bf937e 0x1ac409985f693c3)) (q (w 0x17ec1ac89c893c7 0x4cc30049c98d9e 0x17943c0884293cb 0x1af436788410c8e) (w 0x279e09286448bcb 0x18124f4c9e10c9d 0x3e445b49eb823a 0x27b6098861a916f))))) (q (q (q (q (w 0xd54474c8e90bad 0x21d24f7c0f913aa 0x23a442149f181f2 0x27c44f480f906aa) (w 0x27c601f852e91d3 0x4cc04a81090be5 0x262441b49f39286 0x1e44397483781f2)) (q (w 0x262607c87cc8f23 0x27d615a82b707f5 0xf224dac0951369 0x6844b68469112e) (w 0x1f9c3bc871905f2 0x2794367489781f2 0x185409685fa92db 0x279605083e987d2))) (q (q (w 0x26d608a89b507d1 0x279c35e49f78142 0x1074195882293f3 0x1c643c845dd8bba) (w 0x170a3c8c54d0a9e 0xe241a683510f46 0x21dc3d885550f2e 0x3e427088a70806)) (q (w 0x27ee05d88369047 0x42e04a80490215 0x18024fec8b70c69 0x22dc32749ff8402) (w 0x280e2ef89d49403 0x25dc3d8884312d9 0x3e445387971392 0x1f0415f82ec92db)))) (q (q (q (w 0x210c1b785cf0752 0x20da502c3550fa2 0x3e43c84a07816a 0x225604a88948f23) (w 0x186a504c5870f65 0x1b3c0c181310216 0x1e5c26f813708fa 0x25b450080f9114e)) (q (w 0x281c05780bb13fa 0x177441bc3e1106e 0x27ee4fd864292db 0x1ac40c180a113c5) (w 0x594152418381f2 0x155408a81351046 0x43a0b2c0f909c2 0x5940c148238042))) (q (q (w 0xab403884751046 0x2bc46383c905e6 0x1f14462836f0796 0xfec19580f9114e) (w 0x12741f088c50726 0x25b44fa83fd106e 0x170c16f82c082cb 0x10640cc82830462)) (q (w 0x100c1c4847108ea 0xbcc17a832b0f9e 0xfec32686410c8e 0xdbc1c989db0792) (w 0x27ec46280f907c2 0x165441b89f502ca 0x229c28b84f90f8a 0x12741f0896d09c2)))))) (q (q (q (q (q (w 0x225c2e7416581f2 0xafc29141839086 0x1f741768463122e 0x173c2ea87c10fce) (w 0xbe4421847d06aa 0xb0613b88068463 0xbd6421878106d5 0x422291c7f90a15)) (q (w 0x1ecc4f385ef012a 0x175c100876f0bf2 0xd544ea86c50b46 0xf841fe86bd0bba) (w 0x1ec22e1c1650d5e 0x22542f745d581f2 0x170c1f085d513ce 0x1abc35e835513ea))) (q (q (w 0x3e4477416582ca 0x17be08c89ea8b87 0x24422f2c8e90bc9 0x1ac430889a70262) (w 0x1f3c202478181f2 0x3e4453879709be 0x208e0c186ce8f63 0xd540fc81310ed9)) (q (w 0x60e41181830c36 0x1732411c9ef0d79 0x1b3c17a8137009e 0x9ac47645cd9392) (w 0xd54208858f0aaa 0x1c42e682310c36 0x60c03e84d11006 0xf043c085e51046)))) (q (q (q (w 0xff41d883e10bba 0x1ec20c1c0f902ca 0xf043c083b107c2 0x17361f081650762) (w 0x97c0cc84b108ed 0x19fc10e80990f16 0x994135826f0382 0x13e43cb88ed09be)) (q (w 0x1ed42c785870aaa 0x1acc30881310826 0x70607c849d0d62 0x7f4152826b0439) (w 0x1f343be855503fe 0x66407c88a709c2 0x1854364849d08ea 0x11de1e089e50782))) (q (q (w 0x11dc1d883e10f9d 0xec41e081c107fa 0xc8c0c185cd07c2 0x5941cc83fb0656) (w 0x7e43ab807c8307 0x4743c882a703de 0x1af432386150176 0xe641fd832b07c2)) (q (w 0x21d20e0c0f90782 0x17340c181c11346 0x5941d883e10782 0xd54357416581f2) (w 0x70617c88808307 0x11de32181210bed 0x16122e6c9ed0d9d 0x191a2f2c7b30b86))))) (q (q (q (q (w 0x1d5e4de862f0232 0x190a3c0c76f0f65 0x49c30f479186aa 0x269a2f7c5ef0c0e) (w 0x203a2efc0f90bbe 0x22b43e888090976 0x210a3d8c2f9114e 0x280a3dac1c10fe6)) (q (w 0x3e43d847cd87c2 0x1fce3bb88ae8f63 0x200e2ff81630be1 0xa407c0550055) (w 0xcd41e4836b0072 0x10542c287c10ef2 0xe07c82f906ae 0x17b201cc0c10f49))) (q (q (w 0x193c32086390006 0xeb41b786d28007 0x18fa1b5c0f90756 0x1b4e34a812513e6) (w 0xe601c80dd0a69 0x1332411c7d10d9d 0x20de46382270132 0x13cc19f820f0649)) (q (w 0xdbc28b88c50972 0x107c36686831046 0x1de44e3432581f2 0x1ac436782f90792) (w 0xe8c266487581f2 0x2256060877e899b 0x1a4434e82310d29 0x99c0fe8494912f)))) (q (q (q (w 0x1f9c15282a708ca 0x17642e7817b0aaa 0x14d414d89a71026 0x1acc20c81d11266) (w 0x164a456c0bd0d72 0x269c14b85cf0332 0x22b4258853501b6 0x1ae405e867f137e)) (q (w 0xf8444b80390832 0x1ed63da86ce8b27 0xd425d872909a9 0x14443cb80ff043e) (w 0x193c3d9858f0b0e 0x3e421785e505f2 0x9ec00780ac8bcb 0x17940bf89a30e53))) (q (q (w 0xa6c06e88130f6a 0x14d4223844301be 0x24cc1d583a90112 0xe601c841907c2) (w 0x14d42f2c0db11ad 0xe42c948ad8962 0xe61f08897115a 0x1844098826b0af1)) (q (w 0x15e607c86b10cfe 0x178a2c9c0c1101d 0xac102803512ee 0x1ed44af809b1346) (w 0xa2c2c980db02b2 0x12dc2bc85350536 0xf0439684c9065a 0x10bc20c80390762))))))) (q (q (q (q (q (q (w 0xf8444b88ad1266 0x5c426589268073 0x225c456803911d6 0x2f4232403987c2) (w 0x1bfc0ac428b8d72 0xfec15d85350536 0x225c01c85cb12ba 0xff44e9816507c2)) (q (w 0x7e41aa85a28073 0x1a4434e869500fa 0x4c42da453581f2 0x9ec2d586110aaa) (w 0x12b40cc84d50516 0x106406287af052a 0x6b448f45799026 0x1ac433f85790b57))) (q (q (w 0x1f41d484431266 0x17ea2bcc0f9124a 0x1c040ed803f0ee2 0x4540fc82a90a9a) (w 0x9ec3a680850142 0x6c25684d504ca 0x24cc40980c50f5e 0x6b407c819900fa)) (q (w 0x110c2bc8925123e 0xff401c85350752 0x16d22bcc3e102ca 0x19fc3088131122a) (w 0x1cf22f1c0f90d62 0x1b3c19f81c10fde 0x1a2c2da861a8383 0x16142aa87e7100a)))) (q (q (q (w 0x4540e084130b1e 0x31414a80850332 0x70607c83b10832 0x1dc607c8355066d) (w 0x249403e81c10bc5 0xf041d8893307c2 0x3e4217872d065a 0xff401c85350af2)) (q (w 0xa4a0e0c3e102ca 0x14d40e084b1018a 0xf840b283fd0072 0x22bc05089be8383) (w 0x17642d1855512ee 0x1ae433589a703f2 0x26742b845798d62 0x135415f82650ee2))) (q (q (w 0x7e425884ad0752 0x43c01a8021052e 0x3e403e84190f6a 0x7e411587fe8cd7) (w 0xc9c0cc80210322 0xe4c25883fb052e 0x1f40b285350e9a 0xf8420c87b51346)) (q (w 0x8ac4dc477181f2 0x12b400781f902fe 0x1dc413d84d5015a 0x15e422e807d0cd6) (w 0x3e41f081650a6a 0x20e40b7825c8cd7 0x14d43358771844e 0x234a335c3e102ca))))) (q (q (q (q (w 0x1f9e07c80a112ee 0x268c209838b0b1d 0x1ed407c87e70717 0x19ac1d883c10bc6) (w 0x37406f80e101b6 0xa64409877100fa 0x106429a81c10536 0xe41f0816507fa)) (q (w 0xf042e140e181f2 0x21244c285af1286 0xbe40fc835508fa 0x1a4434e869500fa) (w 0x1fcc42141c181f2 0x170e1f085788a6b 0x17ec17c835913e1 0x65a335c0f90d9e))) (q (q (w 0x14c415481d904ca 0x25dc4ee858f0aaa 0x6b40ac845d0cd6 0x8240fc80130332) (w 0x1bec09b8295022a 0x3e403e80c1112a 0x19ac09d81908027 0x26c0cc8021035a)) (q (w 0x1f40fc80c5052a 0xbe4022836b01f2 0x3e403e86cf0c8e 0x12bc4cb84d48183) (w 0xa0cbc45d0e9a 0x2240fc817f081a 0x61c0c583ab10da 0x135422584af02b6)))) (q (q (q (w 0x56422e819704f6 0xa4c14a8021035a 0xaec06a83e1018a 0xc9c00980c112ba) (w 0x7042e1895d065a 0x3e403e82bb07c2 0xe1f081c1124a 0x30636789b50a69)) (q (w 0xfa406ac0f90ee5 0x2840fc80c112ee 0x30607c807d112a 0xdbc0bf87290e99) (w 0x1b3c44287d10a6a 0x18020ecc0f900fa 0x844c08191140a 0x1ca402e42098332))) (q (q (w 0x17614b802b032e 0x840c8817f0411 0x25740ec815900ba 0xa6c06080f900fa) (w 0x174466815880bb 0x37c06e829b12ba 0xaec2e1800301b6 0xf840e0832d064e)) (q (w 0x7e402285288007 0x1a0c19f86470c2a 0x4543e7805d81f2 0x178c4ae80c5010a) (w 0xf0449283b100fa 0x1f42f1801301f2 0xf041d8895d124a 0x47402e401381f2)))))) (q (q (q (q (w 0x4a02ec6470c2a 0x4e19682bb07c2 0x56c0ee89230a55 0x7e422e84bb089a) (w 0xe941d181590966 0x2574087810d006a 0x172042c0f900fa 0xec403e80850716)) (q (w 0x17607c85790782 0x21611384cd10dd 0x36c14d80dd00ba 0xaec0e080030026) (w 0xe407085cb07f6 0xff40b283e113ea 0x3e43e6400393a6 0x277a001c0030027))) (q (q (w 0xf843d8403983f2 0x164a02ec6910d3a 0x1f3c36740c18366 0x1bca06dc3b10f62) (w 0x27643e889e106aa 0x36c462836f1046 0xcb44fa89d30182 0x107c2e583fb0bbe)) (q (w 0xff4001816500ba 0x17343c040c187c2 0xdbc07c87d10e12 0x12ca06fc8c501b7) (w 0x225406f84c901b6 0xec43e740db883e 0xe43e8836f118a 0x3e403e832501b6)))) (q (q (q (w 0x1741f085df0182 0xc4fa816507fa 0x89c2f289248073 0x5fc10488748183) (w 0x37403682970af2 0x24940ba814d018a 0x22ac493880b0aea 0x223425d822707c2)) (q (w 0x30403e886f06de 0x20dc04280f9083e 0x5941fe805d0072 0xfec196832713ea) (w 0x4c001841f0b96 0xe4c1cc88c48007 0x161436987b28027 0xf8434886950e1e))) (w 0x273c07c83fd02ca 0x4c1fd83230656 0xe4fa80030bba 0x1cc0f91235)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,31738066279019207557824551),(1,133605495619790),(9,1035949424625959112),(10,53198934889711963091353740),(28,53332488609824),(55,247617326743437667335059791901),(56,12215115830),(60,34456821090472030252523526),(61,85771571437601),(62,11677712430),(63,927841585306673206),(67,14832607381),(70,123615100178952994213257234),(80,10671595665),(82,133055538471123),(94,128656685768782),(106,436899746758918176),(107,29319808793396580555415574),(108,2028481146123219314910669719347234),(117,66497856869826268782346380),(124,95),(129,113808983597131),(130,1360181105307025455),(131,13893181590),(132,716158662683574417),(133,720663361889706129),(139,1035927976296177703),(143,10551893412126692425745),(151,1414162722278776874),(161,10847144912192706764806),(165,14905419600110310195234),(175,113812742340767),(180,1837511533753065478),(186,126455515504777),(191,10604380193),(193,981897974974726225),(198,1040455772025569454),(206,2170465435547780508135207559380998),(209,1342104577880981547),(210,777516413888008653463013933100),(223,100062068129825),(225,1026919682966642856),(227,1067478468093370536),(231,1067481765285863566),(239,13651113095330943262770),(243,792729752825872427),(261,950373334385942679),(264,129207784546474),(270,6368958896100904042723409526079528),(271,208914994700379),(272,8966135536155247419546),(273,133604757135541),(277,927828394320977935),(280,8522877700546430197839),(281,129205167079578),(285,1089997568292274326),(288,13960339654),(296,11437499272096421175318),(299,102266997989527),(313,7969817691493806317713),(324,3514715),(325,13356496664934795034666),(327,842273747780321437),(328,102816284008621),(345,14499591248083033849922),(352,12282380441),(355,10551974489564368805902),(356,30830265051111517839310854),(358,8523422699330979070151),(374,12322906976431257542726),(375,1094503917571219657),(378,481935743771074586),(381,4243016880121228558358),(382,1486246156383649867),(383,555396320233986056471815510634630555992130),(385,1058459725644292241),(395,1711488268481282155),(396,2028481149145902771803269584125981),(399,15772434607),(413,1058470171944501402),(414,103915862761628),(415,119309226213433),(428,113259362123857),(436,14027440272),(441,1522266157712302098),(455,120410617757789),(456,100615985537169),(461,1094503917571219669),(463,1058459723429658766),(464,73752592536779443454320793),(478,133055538389193),(479,125358889861273),(486,470970237928200222236037187581012574011418),(488,120407261962385),(491,990912328639266973),(494,986403780672307293),(500,10201727009),(511,12986944728738331623441),(513,7785422939),(514,15704367200),(515,29319845686869884500394006),(516,1067482319471222954),(517,10551947470165694996494),(519,2842945),(527,15705358563),(528,16242229475),(529,16242262243),(540,134156727894235),(548,1040455772629549230),(551,127558852591655),(552,127008761307302),(556,1621353597059530792),(557,15503999177),(559,9003047054645235482792),(565,29058596896),(566,120410416078998),(571,927828394321231905),(578,32946327961798488759795746),(579,1058458625931321514),(580,111611168940177),(581,15906717868),(582,15906472108),(586,30225285546890752019488808),(593,7600896314770914394139),(595,1878064824006098994),(608,1675403390463148084),(611,134706416476340),(619,125359158403281),(620,522480785271013458),(624,3539038),(625,1751936541212688390),(626,1040456872140914830),(627,30226429389155004641198104),(628,14315123789751604543522),(629,19949416053143706691321862),(630,1842008533760098310),(631,15089887040847405711394),(632,129204361674894),(633,3449143),(634,8744526850458294542350),(635,3514655),(636,3547451),(637,216198623455920160),(639,193138595101796551330933891078),(640,127007553347786),(641,62266653421680964301078556),(642,117570471193471488694116358),(643,1026924631440031901),(644,3383583),(646,2744607),(647,833264341313912858),(648,3547423),(649,262473513392659557448776220706),(650,1058460825156141226),(651,3440734),(652,3186987),(653,8486340044054076768371),(654,3219787),(656,14942313113000029519938),(657,10589525526351154995231),(658,986391134678106271),(659,3350827),(662,3800452647788931833870),(663,232756908816962640674497576974),(664,3547439),(665,100615985512590),(666,58830046486560),(667,1058470169796755610),(668,247607957310063223078939590662),(669,134154445988024),(670,3547447),(671,120410617757883),(672,51681006338074),(673,51681006338090),(674,96768768688283),(675,15791237168294516752410),(676,856725236946700783730016108570),(677,27808651491856696322809878),(682,3547457),(683,133056746512539),(684,14351864157160289329175),(685,995409330659524750),(686,21140242540),(687,15052993570294320398402),(688,172634801659930),(689,129207784661167),(690,6510018591),(692,3023183),(694,8597223188622178967702),(695,3514703),(697,3187027),(701,2842911),(703,1612398074918617126),(705,58830180974640),(708,1585320401255530513),(709,128108541313191),(710,59378997002272),(712,1058449279075877039),(714,3449191),(715,8412701699742960402574),(716,8412701700842472407194),(717,65288783476248604570755208),(719,8560329705972183711912),(720,31738066224962816010682402),(721,58830046756912),(722,2973999),(723,15906611372),(725,103366643785885),(726,810742502202261534),(728,121509928083611),(729,3023169),(730,1441182120482701337),(731,3023201),(733,1094503917638443174),(734,11437499272096421175334),(735,3449203),(736,101716571013289),(739,14497234967),(740,842269349196808334),(741,133605831188693),(744,7785513054),(745,51681006272538),(746,53332488618016),(749,1612413468148555846),(752,73450766964291902237212876),(755,166029410254886),(759,86871888822305),(772,127008761307337),(785,1067478470241165512),(797,827009234103651465859982557263),(805,125904685375521),(809,127558852821199),(819,15839617250),(822,87421577068602),(823,15369625702),(824,981886983817895994),(825,995415928669298886),(826,10551974491763392094230),(827,1094495120471482569),(880,133605361385670),(881,95667176079409),(882,11678122033),(883,1504255607157899334),(884,119857237205085),(885,113813011112078),(886,1094498968359354550),(887,423364756406353958),(888,2629919),(890,10551947470165694996502),(891,102816485294234),(892,28411823012470417455759374),(894,837722313356206107),(895,127008761045161),(896,3383599),(897,1585320401054597151),(898,8486484160886587252763),(899,423388948615282714),(900,3506270),(901,3468397745861227175958),(902,423355959239426062),(903,3383390),(904,29319698112917294823981078),(905,127008090243279),(906,123615100291544634567647238),(907,436900846807679008),(908,3383611),(909,8486321992267675230262),(910,711647912471961630),(911,133605361057967),(912,3481959),(913,4243233078744483151910),(914,127007486197902),(915,1058466873409683663),(917,133605428519114),(918,15302598860),(919,126039482614137331198418970),(920,58830852178000),(921,127007553347782),(922,1026937277300465809),(923,584376615431939793531317059724),(924,1058448728514674830),(925,126456253759655),(926,175925618925600),(927,101167351095319),(928,108205613165563492789141574),(929,28723388447),(930,10551974509357457203214),(931,14631010397),(932,128653464543262),(933,29319698112943136233275424),(935,11142315338119512449038),(936,436899197003096081),(937,102816149790865),(938,14027399318),(939,10604478497),(940,436899197539975200),(941,981871586695684126),(942,265738769112760346),(943,100617059295386),(944,232747236229651964539936358414),(945,1044962122311065775),(946,481938492617252896),(947,87971601793177),(948,87971601784974),(949,1058466322915647630),(950,436899197003104288),(951,3514721),(954,3481935),(955,3121473),(956,3383643),(957,2892123),(958,3416379),(959,87421711761561),(960,1932097572630552608),(961,134704335896755),(962,11812593830),(963,1396217593001721878),(964,6863017558368784269427),(965,126457931743382),(966,133605831172274),(967,133605831172277),(968,927828391167139870),(969,1094498968963334326),(970,1040432131183337622),(971,3416445),(972,1089973926376104090),(973,932341340804694166),(974,113810192195741),(975,932341891634380959),(976,14315123807345938333762),(977,1711543786435682336),(978,96218006151322),(979,133606032556210),(980,16309330098),(981,8412701696994047139994),(982,102816149790879),(983,12617998514),(985,1585320401323024416),(987,1040432681274695830),(988,96217939001494),(989,1058448728716075162),(990,1094504467595583658),(991,216198623187435534),(992,3383631),(993,2892111),(994,3416411),(995,114363102470286),(996,58829241057297),(997,1040432130981970062),(999,53332488683599),(1000,481935743771099215),(1001,1053905541636317280),(1002,108203104088588605979025455),(1003,133605360918678),(1004,8670996655768945770638),(1005,11812593819),(1006,3481969),(1007,3984920108318981578781),(1008,96218006151325),(1009,15906513068),(1010,14295900304),(1012,129208053096635),(1013,120410080493651),(1014,792727553399988360),(1016,936862535235526801),(1018,102816753819802),(1019,14496096279),(1020,15385678985515638415391),(1021,247607957051759260403119570950),(1022,27649245216),(1023,216198623455870990),(1024,1558298803491651610),(1025,8486322008206566809616),(1026,13355924648408021327914),(1027,101167352135833),(1028,3416427),(1030,13208332681418425950255),(1032,209460924923930),(1033,124806650757288),(1034,8412557571359201657000),(1035,15772434587),(1036,1058466322848465038),(1037,129207314825403),(1038,15772434575),(1039,1058467422024335530),(1040,68915671624569631903293594),(1042,13651108582383788974135),(1043,1026942225169875094),(1044,7969930299079226622057),(1045,129207784317098),(1046,711647909250457630),(1047,3481963),(1048,1040432681274720431),(1049,13960339627),(1050,96218677321870),(1053,16309248171),(1054,927840490828922958),(1055,981870484633411611),(1056,981897975645864011),(1057,25502244956),(1058,118761148981398),(1059,133605361270938),(1060,202317320814640),(1061,13960339611),(1062,8633913996085943459883),(1063,1026942225169916054),(1064,936862535503962271),(1065,120410617782426),(1066,99517681959056),(1067,711654509138894875),(1068,87971601793169),(1069,1094477526070509718),(1070,1094477526070542490),(1071,6862891406993494630427),(1072,113812742299790),(1073,133605361385622),(1074,15975362285431414972430),(1075,1094498968963555482),(1076,1058466322915647686),(1077,6715398548333900587023),(1079,1094498968359362743),(1080,124807925784691),(1081,15503851727),(1083,53332421574688),(1084,53332421525578),(1085,127007620407462),(1086,14765744338),(1087,9003002016999626956948),(1088,199018786078794),(1089,86441664356061815668711446),(1090,98967590600800),(1091,1094500068474699926),(1092,127007687565462),(1093,59379802308640),(1094,1099011914909311159),(1095,289712427452832603640900894772),(1096,1657384043413250121),(1097,986376289995956366),(1098,102815008792729),(1100,1657384043480358991),(1101,122407096840658888262115334),(1102,133605361328329),(1103,7453250304037310570638),(1104,1094503914618151066),(1105,436900846807670816),(1106,126455716888743),(1107,3407966),(1108,436900846807285789),(1109,1094498966815842487),(1111,21475221536),(1112,101716973568151),(1113,145657470096019569166547312004427082432546),(1114,3473502),(1115,876636),(1116,423370803921633306),(1117,103916332564659),(1118,423369154989801494),(1119,133605831123154),(1120,1950088878576943126),(1121,927794302950825999),(1122,1035946675645563080),(1124,1657384043010449455),(1125,932333094467485841),(1126,127008761110697),(1127,133605830877365),(1128,134155989614649),(1130,423355959239458838),(1131,102816284008602),(1132,111612242813070),(1133,1711431086494081075),(1134,747786514375139103323181146126),(1135,100617126535337),(1136,129204428857489),(1137,202317321011280),(1138,14496194583),(1139,57179973746720),(1144,1089990971088339142),(1145,130306826453197),(1146,35365286531782855188946978),(1147,15052993577442286829634),(1148,720663361889706126),(1149,127008090169494),(1150,118760544854169),(1151,67963555842068352477073370509482319890),(1152,1089973376687325334),(1153,129207784276011),(1154,120960977551517),(1155,16309256411),(1156,6775141880085588885621298107613254),(1157,96218677207089),(1158,129207382007965),(1159,129758144315567),(1161,4280081525947692154912),(1163,1657383493724545103),(1164,133606435152029),(1166,1089973926376063130),(1168,226503153811488),(1170,133603280773303),(1171,1094477526137757862),(1172,1026942225773822109),(1173,3984933620767533563933),(1174,788217906391629969),(1175,15503794326),(1176,175925417476121),(1177,133604757168309),(1178,1058466323519676623),(1179,127557845295161),(1180,129206509420686),(1181,129206509420689),(1182,238048025894944),(1183,1914089222441812010),(1184,1842027226665984034),(1186,1094503917571096746),(1187,27985281116),(1188,1094503916765667511),(1189,15772278959),(1190,129206576603281),(1191,1058449279075868826),(1192,16309305557),(1193,113811266068650),(1194,113813011087535),(1195,1035927981598785678),(1196,1058472368484507790),(1197,12214255646),(1198,133605830910133),(1200,10551947455322220896270),(1201,58830449524778),(1202,13208337187768711716937),(1203,127557845844085),(1204,8670996659618042208458),(1205,129206173704365),(1207,127005875372207),(1208,55617339620463924637597727),(1209,6308618272),(1210,117269494108169190139822114),(1211,113259362132049),(1212,788225053955334286),(1213,842269349196734606),(1214,86441664446142054620454934),(1215,824254950418817166),(1217,129758144454826),(1219,981863890114289680),(1220,393248),(1221,792372905794208177751364730894),(1222,15790678665314061991951),(1223,176478864867376),(1224,584374197137547170308611612812),(1225,66196547657538609962229900),(1226,7674566196924947480712),(1228,517965638153986074),(1229,927827291655487521),(1231,1053962166686457949),(1232,8633567165039774171176),(1233,86871619936289),(1234,927827291655610446),(1235,1711496515086417998),(1236,8154384211972057055372),(1237,5801308944721869864786460504481814),(1238,127008090218646),(1239,1657383493254381585),(1240,708167594684214036332414230550),(1241,702640713217220636),(1243,1026941125121343645),(1245,102814739316764),(1247,113260301500449),(1248,1035914782559707169),(1249,842260002139545633),(1250,62871558931738411075223692),(1253,1035930730847658126),(1254,133606435160283),(1256,837755302798901281),(1259,15385638519639512858650),(1261,12765561280206010277919),(1266,87421711745057),(1268,128653464518689),(1274,14832845001),(1275,10671595553),(1276,119857371365409),(1279,128652524994609),(1284,1873550777474736160)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2460996,get4 s2460996 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2460996 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ac202ec7670c2d 0x49431e40859336 0x3e438340c18d06 0x2314009837c81b7) (w 0x143c13140138006 0x3ea06fc1710f6e 0x3e407f40e181f2 0x3fe07c841681f7)) (q (w 0x3f20b2c0f90825 0x3e408040fd81f2 0x64607c83ca8203 0x10520cbc0f90791) (w 0x3e420841c181f2 0x82607c83ce83b3 0xcda149c0f90669 0x3e419942bb81f2))) (q (q (w 0xcb607c8338864b 0x1d82199c0f90e19 0x3e437c433581f2 0xce607c83fe866f) (w 0x22f21b5c0f91105 0x3e4387438b81f2 0xe9607c85d08733 0x145a1e4c0f909c1)) (q (w 0x3e445343cb81f2 0xff607c8708879f 0x24221ffc0f91169 0x3e447f440d81f2) (w 0x104e07c88b88823 0x1f7a20ac0f911a9 0x3e431d441781f2 0x113607c892a8897)))) (q (q (q (w 0x1c5a03ec0f900f9 0x3e42a144af81f2 0x133607c87308993 0x1362270c0f90e45) (w 0x3e429744d981f2 0x145e07c85408a1f 0x160a294c0f912c5 0x3e44b9452b81f2)) (q (w 0x150607c872e8a5f 0x14b22a1c0f90ddd 0x3e42e9452d81f2 0x15e607c89988aeb) (w 0x26aa2c1c0f91361 0x3e4454459381f2 0x173607c89128b87 0xf322e8c0f91145))) (q (q (w 0x3e438543cd81f2 0x177607c897c8ba7 0xff207cc0f90631 0x7a403e43198512) (w 0x38437a885e8bbf 0x179601e80fa8bc7 0xaea31dc3010a01 0xb4072466b8fee)) (q (w 0xecc1da855e8da7 0x1bbe15f82ba8767 0x143a379c1371125 0x1f237cc2f90342) (w 0xa9c45781ef12de 0x1c1e02683468df7 0x131a384c0450575 0x135412f83ab047a))))) (q (q (q (q (w 0x131e05880fc847b 0x3fa385c0c91041 0xd54386c5090b0a 0x2c276470f8bba) (w 0x177407e81dd00e6 0x2e02285090e02 0x168238bc7c30381 0x14c44c545a1830a)) (q (w 0x42430147238aaa 0x187409586370266 0x25409286510262 0x49409886510c3a) (w 0x39426b80ac8213 0x194628883c88c3b 0x1344ca47298202 0x42608486d08e5f))) (q (q (w 0x16ba398c797079d 0x1f6c03e474d8732 0x1d9e0f781f90ec3 0x20d23b8c5550791) (w 0x16041fa4773836a 0x16060f7898887eb 0xaea3d8c1a10825 0x1ed61aa80ff0f86)) (q (w 0xb8e17482e310d1 0xa4a3e1c3e7032d 0x18c1b645698ad2 0x1f7e19e81e88f9b) (w 0x1f22bdc57b0411 0x144407e47e783ba 0x16401547ef8ae2 0x1fce187884b1066)))) (q (q (q (w 0x143a3cdc0af0f35 0x143408f403f807e 0x1fbc149411f8526 0x2ec2bd840a8fdf) (w 0x202e1cc89208fef 0x237434d852d0cf5 0x160c2f18692901f 0x178e2df83ca8b07)) (q (w 0x1502411c3e10381 0x6ac4bc454187da 0x129e25383ce906f 0xf7a235c46b0791) (w 0xf9c0b24839861a 0x21b637880e090bf 0x81e0a78153040d 0xe9243ac82f07fd))) (q (q (w 0xc0416643a588fa 0xb3639a8345068e 0x3fa180c3610381 0x8044d7488386aa) (w 0x225e2b783fc9127 0x1752028c051068d 0xbe410448a387ce 0x1cc639884de914f)) (q (w 0xa1c002819f0ff5 0xff427b841501fa 0x47a3fdc3cf0efa 0xd3c2af411f807a) (w 0xfcc2ea434f86a6 0x22a608c82a486a7 0x832456c18f0f09 0x22d63c281ed0096)))))) (q (q (q (q (q (w 0x2622436c86d0549 0x21d423448b98232 0x22f646083c890eb 0x104a460c1990991) (w 0xba41b644138432 0xac423186aa85d3 0xe34260436d855a 0xe642e7873109b6)) (q (w 0x16ce2d988c88983 0x25d207bc0f70509 0x3dc20a838b0a0a 0x3de1e484f90a72) (w 0x231e18881b708f1 0x1262469c30d12d1 0x1bbc1d645698ad2 0x16ce2d988ae8ddf))) (q (q (w 0xcd246ac0450659 0x16043c243358076 0x154025817f04b6 0x23a61aa852a91bb) (w 0x268c30a811d0c8d 0x1f4e3e986cc91d7 0x1dde1538777043d 0x23b632789170c85)) (q (w 0x1b1228ac3210a29 0x11fc24a41df83be 0x125604b85ee88ff 0x2352477c75b0c8d) (w 0x1dda286c5dd0a1a 0x23fe35886af03f2 0x1d5c0bf80c50da5 0x23740f64909822a)))) (q (q (q (w 0x1f246ec25b0366 0x237646e89118a5e 0x26446e809711d5 0x192e32586ca91bb) (w 0x5fa489c97706b1 0x175248ac11500ca 0x247e323891b91de 0x248606880c50e8d)) (q (w 0x114439283110845 0x56017801488a3 0x102a017c1b508e5 0x7e424d49238ca2) (w 0x6243fa81589257 0x1f6c031884a8feb 0x237e46f815880c7 0x250e1a48321068d))) (q (q (w 0x3924afc7471085 0x128410f4963815e 0x1cfc28b421f93b6 0x11142c544a1882a) (w 0x1cfe46e8260888b 0x2376419884b052d 0x5624b4c72107fd 0x89c39d82710522)) (q (w 0xeb24b6c1890d6a 0x1344265888d088e 0xa2a265c25912da 0x14d2145c5e70b4a) (w 0x1abc32183ed0232 0xa5c268c0d10196 0x1ae4281828b0332 0xa5c268862a8517))))) (q (q (q (q (w 0x249414581ad0536 0x223420c841d0d72 0x1f40b7815b044e 0x34447f428b82e2) (w 0x6b414d8297010a 0x12ec2628159124a 0x5c40b7807d0516 0x1f2042c2270d6a)) (q (w 0x153445782a71216 0x190c08c80e10a12 0x2bc06280cb0c56 0xa2e0448227052e) (w 0x843f6810f08ed 0x7e427d810f822a 0x6cc03e8175114a 0x56c1458199051a))) (q (q (w 0x21411384cb04be 0x1aba042c2270f5e 0x190c070883b1136 0x26404486590d3e) (w 0x10dc28481430a3e 0x107c2a687ff000e 0x22ac45781f909f6 0x22b40dc810f00fa)) (q (w 0x20f40bd818f032a 0xa2c0cc828d038a 0x216c49387af047e 0x2161138247010a) (w 0x43e4558725083d 0xa40874143924e 0x43e49381b90042 0x126423d84750285)))) (q (q (q (w 0x24f42dc802703f2 0xa5c00f81ed00fa 0x12544938265044e 0x43c14b80c50196) (w 0x43e11388dd0696 0x15340a1c767054d 0x5ee40385ee82eb 0x19140a185410a9d)) (q (w 0x5d428480e11376 0x314057822702f6 0x96404480d10196 0xe9c4374175821e) (w 0x5620bdc349083e 0x111c25a8221086a 0xa41a4817b02de 0x217445081c50042))) (q (q (w 0x2494113810f02ea 0x1fd440987a6821f 0x624113885d038a 0xa4439d416f847e) (w 0xd2445584471026 0x8fc0b78027003e 0x43c131825f0312 0x2160428227124a)) (q (w 0x71a087c73f04b9 0x53400a416f8866 0x5d60a28512802b 0x3e20bdc42d0799) (w 0xf9c11840f98256 0x7bc3cf807c832b 0x71e154873d038b 0xd12110c0d111ad))))))) (q (q (q (q (q (q (w 0x18ba118c6eb0c46 0xb9422240b5816a 0xa2e23e844c84bb 0x52146c3210629) (w 0x8c2cc4015803e 0x95c25b4291803e 0x2641bb83aa84af 0xc561b7819085cb)) (q (w 0x199a190c5230e89 0x23c34043cd891a 0x6407644458c26 0x1db432240d381a6) (w 0x11de05d88a681db 0x1e2178c2f10e6d 0x1e612a8253045e 0x8be08a80e90ead))) (q (q (w 0x1ac42fd8359023d 0x1ac436782f90c8e 0x80c470411f8d7a 0x125610085ec86b3) (w 0x1c3407e40ed81da 0x134610089888997 0xb1a27dc8c30c8d 0x34c07342c7806a)) (q (w 0x39e1f386ae81a7 0x140e1e585950881 0x5be238816f08f1 0x17ea289c30f136d) (w 0x1ee03d862f0252 0x2622094c1b71169 0xd4447b451f8dca 0x5d21a8c16501fe)))) (q (q (q (w 0xf22291c2830376 0x9dc2b645358a7a 0x215c313456d812e 0x166641f86930166) (w 0xcba2d2c26b0c25 0x4842f845ef8046 0x1c360fc84988c47 0x10f239bc8470005)) (q (w 0xeaa0bec18502fa 0x18520c2c3770776 0x18ba1ddc6050256 0x106c34d4127824e) (w 0x1c6c345443d8d3a 0x1c6e02d89568c0b 0xb8e49a82e30579 0x11e623884f508f1))) (q (q (w 0x255227ac6230c79 0xbbc15e46238622 0x2ec10442ef8736 0x1cee3a6849a8737) (w 0x1cf636787d31101 0x202a39fc4cf021d 0x1bc437a47458dca 0xc4448746f1854a)) (q (w 0x1e9e02c89ca8ecf 0xc1401888330055 0x1cc2018c04d1096 0x1ebe4c485d50922) (w 0x22da0f4c58103d1 0xd1418787f58e8e 0x26cc4a6804d0c6a 0x18d23ffc62f0696))))) (q (q (q (q (w 0x1fd6188830f0fea 0x12c3ed859712bd 0x8042e7807d0bd6 0x14ac1cc81ef03f2) (w 0x17ae3fa87ff0c62 0x4543ab88cb00f5 0xf841ed86e8900f 0x177a409c8070baa)) (q (w 0xe7c23d896b0e1a 0x204c012801f08ea 0x17ac31a83990b5e 0x17ae3ff862f0fea) (w 0x4543ab848900f5 0x1c3602487688913 0x1d5c098807b0776 0xe43154769822a))) (q (q (w 0x1226244862f0bd6 0x1fd60f781f90bbd 0x1ba418986350a56 0xd5401480230912) (w 0x122631785eb0c56 0xf6c06687570285 0x155431783e10dd2 0x17520a1c4890792)) (q (w 0x18ac1aa81430ed2 0xcca0a1c62f0bd6 0x7e44054489806a 0x18ae0a788548bd7) (w 0x11ca374c7230791 0xe9c37644098812 0x250c15e418d831a 0xee41bb88c488e7)))) (q (q (q (w 0x1f0419242b7856e 0x22ec07547698b0a 0x1f242fd40eb8452 0x19bc23947c99226) (w 0x1dec0cb447385a2 0x1c4c1bb84728ef7 0x95e12b84d48fff 0x5140a488050cc1)) (q (w 0x1b3c17a86b09027 0x13062e284c085eb 0x11942648941093e 0xffc417847d025e) (w 0x17161d283c909f2 0x125a260c9410981 0x13242e2849f111e 0x20bc3ee812f08ca))) (q (q (w 0xe341e484f907fe 0x11f4398831d074a 0x4bc16e88b2825f 0x14ac24b8269063a) (w 0x15541ff87dd0546 0x1cc41d2838d0792 0x4544c4412f88fa 0x38401b85048547)) (q (w 0x20ac2c8403781f6 0x1dfa16ec1b50812 0x14bc33c44098186 0x7cc137880a893f) (w 0x9be084849e83e7 0x2e420a80770411 0xa4a24fc3fd0512 0xf6417983e10e2e)))))) (q (q (q (q (q (w 0x208c1ea459187be 0x1fbc28482f30b0a 0xf562c880af01fa 0x11aa2c8c1091311) (w 0xd541a945c584d6 0x20413c82448cf3 0x8de11b8794848b 0x228a13cc0290691)) (q (w 0x8d423547178212 0x23dc3f7c941074a 0x1754257882385be 0x16bc42484cd0d5a) (w 0x1b6408486df0732 0x243431b46ad8cc6 0x4242ea83e106a6 0x18de38b86c70d5a))) (q (q (w 0x180a084c1090549 0xd541b086bb0fe2 0x1302356c34b04de 0x5c4084868d04ce) (w 0x7ac0ad843f0dba 0x1aec30182bf00a6 0xd8424884930d5a 0x198c2c881ef06aa)) (q (w 0xf2c2ca826f0db2 0x42631b83990a9a 0x9be153840f1001 0x19aa084c1090da1) (w 0x40201ec5e5007a 0xbcc18b440f8176 0x79403e43179102 0xe741c984b683cb)))) (q (q (q (w 0x164610788308927 0x15c22f2c89705d9 0x43422581150e46 0x4844c4444b8132) (w 0x238403e46038402 0x198e3a9807c8c6f 0xf8e1f183e50f41 0x1cd415e82cb00a1)) (q (w 0x268c05083ba80a3 0x4221ddc3e90c2a 0x1fe408443e58f1a 0x1b8c420803e8d1b) (w 0x244c36785fb0d62 0x12e4084403f80fa 0x1ab644e81088973 0xa1229cc5390505))) (q (q (w 0x11420746bb842a 0x12d625a8108881f 0x236a363c65101f9 0xe6428b80db0b9e) (w 0x1b1e02286c68da3 0x1b662f6811d0bd1 0x1b6409681210c0d 0x4b605d82848243)) (q (w 0x60410c82670a45 0x1b66025889e8c0f 0xf5a145c11b0515 0x22f21ebc30f1252) (w 0x75e209821903ae 0x42236ec7bd0211 0x1274116437b86f6 0x8961128108845b))))) (q (q (q (q (w 0x422262c4c50211 0x12dc08444b38966 0x107620e8108896f 0x422211c49d0845) (w 0x12c408444ad895a 0x12ae25581088963 0x4221bec49d06f9 0xde4084437786ee)) (q (w 0x89e113810886f3 0x155a261c4c30211 0x211c0844557893a 0x108624e84208dbf) (w 0x422371c86f0211 0x2284084471790ce 0x88e11181088e47 0x4223a9c49d11e1))) (q (q (w 0x254408445cb8b96 0x1b8637081088f1b 0xef233bc6770211 0x1e4c08443bd893a) (w 0x1e3e3c781088f27 0x4223dec49d1201 0x12743cc47f192ba 0x10e621c81088f33)) (q (w 0x4223fcc9330211 0x20ec08446ed8dda 0x20c643181089057 0x422419c8870211) (w 0x2514084483b919e 0x1f5e3eb8108907b 0x42211dc49d0475 0xc084471f8e3e)))) (q (q (q (w 0x1cae39581088007 0x4222f0c5e10211 0x127411e483f90ba 0x16ee2dd8108847b) (w 0x422042c0850211 0x127448e45418a82 0x29624e80a4908f 0x1142172c2e50211)) (q (w 0x1ea40844451893a 0x1ea645f8108893b 0x42242ac9cd0211 0x246408447378e6e) (w 0xc86190810890af 0x42242dc9070211 0x63408442ef85de 0x95e12b8108831b))) (q (q (w 0x4223ffc7ff0211 0x614084485d9292 0xade15b8108830b 0x1f9a084c4930211) (w 0x6842f344938dca 0x202a2f3c6930d8a 0x210439e46e5822a 0x1eb441a820c8fcf)) (q (w 0x32c14a829b0142 0x1543ef81b300aa 0x32c0d98295052e 0x81410181588143) (w 0x83602a8958840b 0x15823d6c0bf0f71 0x14d42de456189f2 0x1c94014879e8b7b)))))))) (q (q (q (q (q (q (q (w 0x14d4129479f80b6 0x7bc3ed87b90112 0x27423efc15b1016 0x4443f080950b7a) (w 0x15405087df022a 0x1b943d245bd82b6 0x1e140f681ef004a 0x1e922dec0550b7a)) (q (w 0x7b40f780250546 0x14d412a815b0f0a 0x9ac30680550432 0xa8e05080950112) (w 0x16f21c5c2190715 0x106c49f42a38546 0x1adc35c853587fe 0x5c42f3807c8b7b))) (q (q (w 0x1f5433d45e782b6 0x362372c69d0d36 0x4c41dd40d986ba 0x1a423f0c8850fbf) (w 0x1ec2405c6950ba2 0x4ac2e147b18432 0x170e34186250762 0x256a431c5d10cfd)) (q (w 0x23e208cc6250232 0x46406080bf022a 0x46402480c08233 0x3060e4829c8093) (w 0x13d208cc1bf0d05 0x15a2024c04900e2 0x12da0dfc47d05f2 0x464235429d841e)))) (q (q (q (w 0x15a623d888a89eb 0xf628487c10079 0x1fd2433c265066d 0x26242ba886f8332) (w 0xf601e87fc910f 0x254a446c03b0a59 0x2d435e41a98352 0x223e0eb8728816b)) (q (w 0x49e1dd8131024d 0xeee316811b0d79 0x13a40ae81f503b9 0x263a0fac0f50ab2) (w 0x1cb2316c8af03f2 0xdec429889b8d0e 0xd543b481c0913b 0xafc33f86830232))) (q (q (w 0xbcc44e86e10cee 0x1b7c42982bd07c2 0x107c1bd871707b2 0x3441ec47178d0e) (w 0x1c5a3b4c37b0f26 0x214c39685e11036 0x1c5e343879306f6 0x1c5a44ec0d10f25)) (q (w 0x1c5e3b4889d0b96 0x173414284bb0539 0xdec05781190cf6 0x1a0c0b2858f09f2) (w 0x216c1f083b10232 0xa74429872c853b 0x1cb214ec68706f6 0x14fc42d86870646))))) (q (q (q (q (w 0x18f214ec37b053a 0x212c066834b080e 0x107c3418839015e 0x1c5c1bd81190e26) (w 0x20c4044885b07c2 0x251c2854323853a 0x189423a836b08f6 0x215c415867b0c7a)) (q (w 0x4641e9881b019a 0x20c4044885b07c2 0x1b7a1b5c37b053a 0x175a1b5c36b0626) (w 0xf8408c84dd0f02 0x216c34183230cfe 0x83c037895a87a7 0x19ec1e984bb096e))) (q (q (w 0xdec33e86550d0a 0xb3c34189290c4a 0xa743708717083e 0x1be1b5885b0d0e) (w 0x8c28681ed0cc9 0x18f429f882b05e6 0x107c223806f00e2 0x1c5c1bd811906d6)) (q (w 0x20c404486e1057e 0x1be191867f053a 0x170c15a86870a25 0x21dc340889b10c6) (w 0xa7634183b10232 0x94e34085a504a5 0x14d2191c0a100f9 0x994250436b88fa)))) (q (q (q (w 0x128621c86c087a7 0x18c4325877f0fc1 0x1b4407c87af015e 0x1a9c32f842507ce) (w 0x5440aa86990d96 0x17432540f982ae 0x17636581150262 0x97c30b826b0d0d)) (q (w 0x13541d183c1045a 0xa941f0826507b2 0x10c421a805d0f5e 0xe642a681570d96) (w 0x4c400f888680bb 0x1a1c10782c10c2e 0x17405785790a2e 0x3e436086990d96))) (q (q (w 0x1fbc44888f680bb 0x1a9c32f842508fa 0x240c26440f98d96 0x22dc1f384a08863) (w 0x1743658435085e 0x12741078430886b 0x10bc02e84350dae 0x18c202ec69902aa)) (q (w 0x4ac3258617112a 0x4c602e86cb0262 0x17443d98823122d 0x1a9c32f842511d2) (w 0x10961cc85af0d96 0xe642d780f91311 0x109435a866f116e 0x16b43a1876f0262)))))) (q (q (q (q (q (w 0x5540ab81510142 0x10bc01786d70d96 0x14ba017c05d0866 0xbe017807d0262) (w 0x5fa02ec1fb1119 0x4cc29740a1809a 0x3e602c807d0bda 0xd24188852b0c9d)) (q (w 0x4c41a587068263 0x1c740984133809a 0x191c1d3813301f2 0x4c63bd81c081f3) (w 0x13403e88d912a9 0x3e40f7849503f2 0x1cd438340f9874e 0xd0a0a8c02f0267))) (q (q (w 0x12620aac04d0e6a 0x23ac24441578696 0xd2407c80970112 0xd0e05d857a83f7) (w 0x10962fc85f30b26 0x6740e9826d0551 0x127c43a80410a9a 0x106c199839903e6)) (q (w 0x17e42128601010a 0x17a42ff830f0622 0xbcc19885fd0bea 0x74e01d8332833b) (w 0x1ffa0cec36f033a 0x7ce21b845110f6 0x109219ac1f70669 0x56c12d8335052e)))) (q (q (q (w 0xc3c014802703e6 0x484179836f033a 0xe8c04b81fb068e 0x1bd20cec08901f2) (w 0xa40f443358686 0x25c090819d00fa 0x4860fd802303f6 0x7b403e88eb0bd5)) (q (w 0x13412c8265012e 0x6760fd80290242 0x16bc26a84531255 0xe8c0f6807d0732) (w 0x13520f4c3950696 0xf9c34a42598b16 0x1de42f38335032e 0x24ac2dc85af0a62))) (q (q (w 0x194c03e8453052e 0x7a412d82590f96 0xd2c1d1836f0112 0x23ac1bb8423072a) (w 0x3e41a3873506ca 0x1340ce82f3012e 0xa4188830f0242 0x48601781fb004e)) (q (w 0x67600e802701c9 0x7a635e83350d29 0x1b4a0aac02f02a9 0xe9c090413b8276) (w 0x17fc3ea86008243 0xe9c09941fb8be2 0x247a099c02f06ee 0x9940bf81f9066e))))) (q (q (q (q (w 0x12ac19482bd0a76 0xc4440e834b08ea 0xddc03e82410042 0x22402c802f006a) (w 0xe9c49c8133074e 0x1a4c01b87a08267 0xfc4350865b0d7e 0xe1c4c384f707ce)) (q (w 0xde2ea83fd095e 0x90212cc489068d 0xe9c09987530fca 0x4ce1d3893b0746) (w 0x21ec0b9814d0fc5 0x84148842108ea 0x206418688d30c46 0x4cc1bd802f10d2))) (q (q (w 0x14aa099c3a70242 0x193c323871d105a 0x114c4b384d88523 0x17430081fb0836) (w 0x1e1c02ec3cb0b2a 0x7ee1e4853d02c6 0x17fc366812303a5 0x46443583328247)) (q (w 0x1124148812303f6 0x2240aa895500fa 0xe9c1d1812106de 0x4cc1bd842306ea) (w 0x9e40f64123861e 0x7ee13c895683a7 0x5e2148c5990829 0xa420bcc7990892)))) (q (q (q (w 0x9c09d81790eae 0x9043f2804d0692 0x3e409080890136 0xe4c1cb81330846) (w 0x48c1d183a70ea6 0x4540ce87568267 0x74e02c81d282f3 0x9062c9813b0b05)) (q (w 0x3940ce80170691 0x6440eb8670833b 0x6742cc83bb0202 0x40612081150232) (w 0x4040c8c01f10c1 0x1f41fe84f70512 0xdbc044809b03a6 0x1d4c1c9839701f2))) (q (q (w 0x4cc09183a3074e 0xa442341018242 0xd41a48415015e 0xe4c08089090666) (w 0x4840448753072e 0x3e409183a70746 0x17d440180788203 0x1f4435803b0082)) (q (w 0xccc29e827f0f4e 0xa5a01dc3c9082a 0xbac32980798962 0x10dc1a487ff0052) (w 0x1e422441338e66 0x64409980590042 0xe8c04481510076 0xe9c080837701f2))))))) (q (q (q (q (q (q (w 0x22412c403b8242 0x164c0fd807c80f3 0xff419984f7006a 0xb5401b81e88267) (w 0x1644aa847305e6 0x1cd4099843706de 0xde01783770696 0xdc03e86510b25)) (q (w 0x22401d80790e6a 0x4041bb80f90246 0xde0178121074e 0x4041bb873502fd) (w 0xaf201dc02f006e 0x554182801d138a 0xec0bf801d809a 0x26c1d3810106ee))) (q (q (w 0xbc0908037022a 0xbc39a801c806f 0xee1d3815e803b 0x71a03cc099006d) (w 0x185413580290ee2 0x3e603c80370d06 0xdbc044887904a5 0x58c2da86188203)) (q (w 0x21e434041018202 0xf2c279836f0202 0x1f2080c3990a9a 0x1e4080812192ae) (w 0x1e92080c03700ae 0x1124175879f0f9a 0x9f429d41238ca6 0x15c3cf88350c56)))) (q (q (q (w 0x5cc0c4853a8267 0xddc3ff80510266 0x7cc09184230956 0x1e4080843710e6) (w 0xbc01b80570746 0x21242db858880a3 0xc14014805080f3 0xbcc1878311004e)) (q (w 0x82c01b809501f2 0x45401d4029806e 0x1e2014c0370052 0xa41d4403786c2) (w 0x1461be80028077 0xce01989a901d1 0x1e615c83f900a1 0xefa07cc02f0579))) (q (q (w 0xbc4274101805e 0x4ce01781588247 0x135a0a8c02f0e59 0xbc4944155805e) (w 0x57e01784e482b3 0x20520b9c02f0b2d 0xbc4104189805e 0x67601788268323)) (q (w 0x1eaa0e3c02f1065 0xbc2f041d3805e 0x7a6017861c83af 0x141a0f9c02f0e15) (w 0xbc0e141fb805e 0x82e01787348387 0x237a120c02f11a5 0xbc1184253805e))))) (q (q (q (q (w 0x96601782f08463 0x1f6213ec02f0599 0xbc1774291805e 0xb3601782e2857b) (w 0x81216ac02f07ad 0xbcc428402f805e 0x26241c688f4840b 0xb8e1d288b708d6)) (q (w 0x21d2177c495054d 0xac4156807d0342 0xa44d642f18d1e 0xcde0a883058e26) (w 0xd0e15782b11049 0xe6a1a3c89711a9 0xd1a1b2c2af055a 0x1f0a1a3c2ad0556))) (q (q (w 0x101a1c6c2af055a 0x1902091c1230112 0xab41b282090f36 0xaac4064395855e) (w 0x20bc44043978562 0xac4156839b87fe 0x190409286a28747 0x183c47585b48777)) (q (w 0xe5c35483050782 0xf2c1a385950d3e 0x19a432083990a9a 0x14940828290868f) (w 0x1b9c350869f019e 0x12a410786a3071a 0x16fc29887750512 0xf2c1e483ff07fa)))) (q (q (q (w 0xabc15882ad0556 0xe8c35581f9068e 0x6bc09940cf8cd2 0x117424b847b0dba) (w 0x41620e87f108a6 0x56c0a689030a85 0x16bc08285bb0b3e 0x19a40fc82470732)) (q (w 0xe5a082c6ab083a 0x4140a6c6a912d2 0x33e33483a3019e 0x1dd4082c6e70d45) (w 0xab415583ff035f 0x1a3c2f18342868f 0x11221cbc0cf0687 0xe5c355814d083a))) (q (q (w 0x33c1a3869f05e2 0xd4a067c2470cd2 0x1a8c425811b0696 0x215441c81590c52) (w 0xd9208dc37b0cee 0xbc6350814d8632 0x91c3d3868f0236 0x91c3d3411b819e)) (q (w 0x1e4c1784319819e 0x107c18c82f18d1e 0xbc208dc2470236 0x33c123841f0f4e) (w 0xdec479876685e3 0x1a3c0a686a1059a 0x33c08d82f10632 0x21d410686aa8237)))))) (q (q (q (q (q (w 0x190402d89570332 0x91c15882ad0236 0x11fc43a411b819e 0x84c16e86ab06da) (w 0x20bc21d84a908ae 0xf2c1ff85950b7e 0xac415682ab04fe 0x33c0e882af0d4a)) (q (w 0x1aa408d84210686 0x46c1a3869e8237 0x53618781728237 0x2bc10480d10d41) (w 0x84e15782ad0f76 0x84c166c39b0d55 0xff414482b1055a 0x178c2544213819e))) (q (q (w 0xac4109820f05bb 0x1aaa109c343055e 0x231c06742f19102 0x33e08d8213083a) (w 0xaac06781050d3d 0xb341fe856f055a 0x1d72067c2b1055a 0x31c3ab868f0342)) (q (w 0x1aac05780cd01a2 0x2334189816e820b 0x46e1bd8223083a 0x18a20b7c0cf0cfa) (w 0x215c320868f0cea 0x1e2c044809910ba 0x33c33e837b0d46 0x144419882b105e2)))) (q (q (q (w 0x1b9c2b588090ae2 0x84e15582ad0d46 0xac4109816f05e1 0x1a8c373856b1012) (w 0x48a0b7c2ab055a 0x212c091c3e10696 0x2bc0668641024a 0xdec35187271072)) (q (w 0x412109c16f0d3e 0x48c3f9866903f2 0x6406386410eae 0x21f436f80af019a) (w 0x5bc34f8213061e 0x1f5a00cc6a306f6 0xf8443e41058132 0xabc15681308247))) (q (q (w 0x1a8c1aa87df07ce 0x6435082c1010a 0x4c6067867d044e 0x5be32083bb0fed) (w 0x82c35187510be9 0x6435083450696 0x15c0b742138d3e 0x1a8415782ad006a)) (q (w 0x1a7c098868f0032 0xeec044833482df 0xee417283ab0c82 0x19f415782ad06ee) (w 0x1a84098868f019e 0xc4410942cd8032 0x84e166869f02de 0xd9405785330c81))))) (q (q (q (q (w 0x5bc2d482890412 0x84c35581a108d2 0x1a3c15782b1055a 0x19f400c86a10262) (w 0xa242a3416f819e 0x4441ca80af022a 0x4c434780990ebe 0x19f434f80190d42)) (q (w 0xab41784213819e 0x15f4417894b0562 0x1a3c109864106ca 0x1a7c00c86a10262) (w 0x19a402c816f0cd2 0x1f2a0b7c69f02de 0x6bc2be421384f2 0x1a8415682ab06ca))) (q (q (w 0x5bc098868f0032 0x82405785328263 0x1a8c373856b0f8a 0x19f415782ad0556) (w 0x5bc00c86a1019e 0x1a8a098c1310c82 0xcb42b587c5071a 0x1a840b78131006a)) (q (w 0x6615682ab0032 0x1d7c33481f70895 0x17d41ab874b0762 0x43401a8115026e) (w 0x26415682ab0a66 0x4c605f80cf0cfa 0x16c33481f70dd1 0x14cc01a81310d3e)))) (q (q (q (w 0x43409b85f5022a 0x33c33e8099017e 0xac416e40bf8d46 0x83c00cc019055e) (w 0xac415585028263 0x1e542f5866882df 0x9940ad816f0d52 0x264098825f04c6)) (q (w 0x19f405f86290256 0x1d0205fc6a3019e 0x641e5820f0b2a 0x190409289888033) (w 0x19a2095c0bf0d46 0x4ac0f781d503d6 0x165401a844102b6 0xac415583cb0666))) (q (q (w 0x1a8c05f8641024a 0x1aa400c80890d52 0x33c33e82b10556 0x4ae2aa86fa8033) (w 0x190409281318792 0x1a8c067867d017e 0xc4c0e940198032 0x55428040bf925e)) (q (w 0x29444440cf860a 0x100443e4155860a 0x64045808c82df 0x3416c82c88117) (w 0x1c3c3da84cb00e6 0x3600c8355008a 0x4ca039c37501f1 0x6d43b985c90dee))))))))) (q (q (q (q (q (q (q (q (w 0xfec1c9819c811b 0x6d622e85ba835f 0x23ea076c71d01d9 0xeaa0eac0f9057a) (w 0x75615e81d506ee 0x244c0fc822b08f1 0x20ec099406980d2 0x1a20fbc41d119a)) (q (w 0x6d40c3818b0226 0x107440e88170266 0x3ac3ab862c80d3 0x167c25a84530226) (w 0x7dc034814f098a 0x11c403e847b0652 0x6c40dc815f0e6e 0x207400d830b036e))) (q (q (w 0x10740ea8211102e 0x1a600c85588037 0x11aa075c41f0f25 0x82c4a6411387a6) (w 0xea402682e8829f 0x65a0c3c3490682 0xf04182418b8702 0x107401385368363)) (q (w 0x8720dac1b9107a 0x13e415382a50302 0x47417d41d58aaa 0x24b208ec26b011e) (w 0x642764137826e 0x84600c87a083ef 0xaca10ec0190abd 0x64271422b8032)))) (q (q (q (w 0x9e600c841084c7 0x1c52155c0190909 0x6427542ad8032 0xac600c8520855f) (w 0xbfa159c01911ed 0x6428242bd8032 0xb3600c83b28593 0x1fea005c0190015)) (q (w 0x6407b42dd8032 0xb9600c84e681ef 0x13fa174c019069d 0x6406c42f18032) (w 0xbee00c835081b3 0x14e2097c019025d 0x641f142ff8032 0x6600c81f48627))) (q (q (w 0x3f20fac0c5107d 0xc662a680af0a12 0x270a19ac7a700f9 0xa41ef40cb8196) (w 0xd0618780cd08da 0x1baa1a1c30f0dbd 0xd1e1a1801f061e 0xd0c1bd85b110f9)) (q (w 0x156c4b58014869f 0x67404b813d073e 0xd3c07c85cb083e 0xd1c187801f004a) (w 0xd0c1bd80c710fa 0xd0c00f87250682 0x16043ed4015861e 0x4f606687571222))))) (q (q (q (q (w 0x4f440380591221 0x146a09ec13d029a 0x1640b9419d8052 0x4f4063830f0687) (w 0xad41658186868f 0x6740c3c30f05aa 0x8e4116419d802a 0x134c09f825f01d2)) (q (w 0xa421186530362 0x13400b8057121a 0x1c9418280cf030e 0x4f40638347033a) (w 0x147a00ac015061e 0xd040b9804d0142 0xd0c00a80d1061e 0x56187801501a2))) (q (q (w 0x1a2c312828b0d05 0x1a0c18085f08053 0x99419f805c827b 0xc043a286470d9a) (w 0xff43b7813d00fa 0x53402b80a080bb 0x1744018492827f 0xd403e83c90a62)) (q (w 0x4fc0a68057009a 0x1b7c1a384210482 0xf840678015061e 0xf7c1b7830f07b6) (w 0x54c3f1404d861e 0x8c439581090452 0x90423a876b0842 0x7c0128015061e)))) (q (q (q (w 0x187a02bc04d01a2 0x3aa02ec64706a6 0x5402680d100ae 0x2134143867a819f) (w 0x3441e484f9015e 0x1f402b8015009a 0x5a427040eb868e 0x1b940b181f708aa)) (q (w 0x4263d8869b0cae 0x24408485790d39 0x165407e800501d6 0xff41e5841509ee) (w 0x1f40578331019e 0x1340688057068e 0x1ec43c940eb802a 0x107c31e864f0c7e))) (q (q (w 0x42410d8254827f 0x1a6c34e804102c6 0xf2429e888f0e52 0x62020c3cb0b2a) (w 0x1b5434e81f10d76 0x3d4084880f0cc2 0x165402080910126 0xf241e5853109f2)) (q (w 0x4fc0758119019e 0x1f400a833100ae 0x33406880af068e 0x13400f8725009a) (w 0xdec1ec4015861e 0x118c0de82ae8033 0x1052020c2f9100a 0x1bb2026c5170496)))))) (q (q (q (q (q (w 0x49431f4057883a 0x9ec08080ac819f 0x25c13b80a8815b 0x3d61aa83d481d7) (w 0x260a084c15b09c1 0xb7c172413f836e 0x5a616f85a0829b 0xcb20b9c2370f6d)) (q (w 0xc4a0c3c043058a 0xa4c00482d704c6 0x2e605c83c7064a 0x67613f866d10b1) (w 0x1af208bc1171179 0x764323869513b6 0xb240348728837b 0x66c0ae816109d2))) (q (q (w 0xf2429881db03ba 0x58618481d282bb 0x52a0cdc30b12d5 0x21941e4414b8562) (w 0xeba0edc6cf0d2a 0x1b32052c3ad014a 0x33c34a41f19382 0x7b40c781c2819f)) (q (w 0x24143ab41c383d6 0xa840ae807c83d7 0x13741c586d9046a 0x173c07980f10332) (w 0x8641cc85170992 0x1d5c32e86c90c8e 0x20a2078c17f019e 0x7bc15d849b057e)))) (q (q (q (w 0x3ce033806d006a 0x14b40ee844f03e1 0xaa0aec3c90a62 0x7e40ae80351182) (w 0x5760bf8757005a 0x1b640eec1990505 0xbac170815d00fa 0x15bc27c835501e6)) (q (w 0xe641fe83c90b5e 0x33c08a821901e2 0x23ac0088757005a 0x2aa078c9bf02fe) (w 0x3c408c809704ee 0xfe408083e1022a 0x5fc47581590022 0x31c0f580150e6e))) (q (q (w 0x20406040f18eae 0x3ce016813b01d2 0x19c03282e10ce6 0x264c08080f90022) (w 0x45401680230612 0x31c0bf875711d6 0xfa2078c75701e2 0x3c4204811507a2)) (q (w 0x49c085807a82bb 0x334078811502ba 0x1c3403d40f181e2 0x42e4fb8115024e) (w 0x1f1423b88ef032d 0x57617682f90ad6 0x6c1be82b906cd 0xd2c0ae89e9032f))))) (q (q (q (q (w 0x26fc07889f9019e 0x25c17082d3057e 0x5761b7810b11d6 0x3c44fc834b0bc9) (w 0x7ae08582bf137e 0x6c33384470f79 0x40419481eb13d2 0x23ac04b815d0756)) (q (w 0x57617082d30216 0xd9a0f5c3c111d5 0x28c48a41f78652 0x145409d80f30042) (w 0x199c2ab8367064e 0x1d5c01688eb022a 0x7dc1d3805702fe 0x42c17082d302ba))) (q (q (w 0x15c0cb83aa80af 0x3c40f582e105a6 0x17944f440578216 0x3c44fc834b00ae) (w 0x15e15f810b137e 0xea20aec10b03d5 0x258c2bc419786ee 0x4541d4839303ef)) (q (w 0x166a10dc083032e 0x18601780611162 0xbe40bb86dd13d1 0x2bc012820903c6) (w 0x28c1b380e50652 0x184032800f0022 0x26fc47581150096 0x1860bf8757005a)))) (q (q (q (w 0x6f424183890299 0x232420181f90e76 0x103c324864711de 0x13dc144806100fa) (w 0xe641fe85850b5e 0x2744df89f90696 0x22406788eb11fa 0x1443a9836f075a)) (q (w 0x15c085815d0752 0x1d5c016821b01e2 0x23f408c80cf02fe 0x42c475805702ba) (w 0xb5c2ed866680a3 0x120c0ec82e508aa 0x1dbc2ca847b0e92 0x19241fe83cb0e62))) (q (q (w 0xdfc04e81250eb6 0x15e475830503e2 0x1861bb84c3096d 0x1842bc80eb0091) (w 0x20c08a812d041e 0xf3c3be80bb0eae 0x40402b864711d6 0x33c4fc83630416)) (q (w 0x42c07888eb02fe 0x1f2024c0510696 0x12c03e405180a6 0x19c00f80f280af) (w 0x14b403e406180da 0x19c0f7802f006a 0xb404080a300da 0x30400f806a81d7))))))) (q (q (q (q (q (q (w 0x49601680d30276 0x45404b80eb0231 0x186016806081d7 0xb4c07280eb0759) (w 0xf040f880a1003e 0x1d5c0308011005a 0x454024817f11d6 0x81c09240eb8216)) (q (w 0xeb40bb80a303da 0x212c01282d311fa 0x44075806b01e6 0xf040788061001e) (w 0x5fc3ab802d11d6 0x3ae08581150092 0x3c1ce80a708bd 0xc439780f9035e))) (q (q (w 0x3c407589f50026 0x23ac1e0817f0eae 0x4e08581150092 0x9dc11e825d0f79) (w 0x464018c09711fa 0xc0678579014f 0x42c00980f1060a 0x3c406789f90176)) (q (w 0xb5c37340eb8216 0x12f423a82e505e6 0x66423d84830ade 0x1cc41fe84030f9e) (w 0x27a405382190992 0x3ac3248647032a 0x26fc4fc80cf013a 0x3c4182800307c2)))) (q (q (q (w 0x8f204ec10b0026 0x29e04b82770ada 0x2a4069823f0249 0x25c1d5837d0106) (w 0x1d5c02480f1022a 0x3ae04e810b02fe 0x182079c0af0af1 0x20c1be83ab0146)) (q (w 0x5fc3ab8049022a 0x7dc078809d0216 0x33c08a80eb0232 0x42c0bf8757005a) (w 0x21fc0cb4061813a 0x3e40e7832e81d7 0x90c11f80a901d6 0x3c00881c90266))) (q (q (w 0x94033806b107a 0x3940bc80d3003e 0x4c0788049022a 0x42c0bf8757005a) (w 0x1be2054c061013a 0x20f44f481db06aa 0xd4011802100fa 0x1b403381ef005e)) (q (w 0x33c02481150146 0xc144df80f113f2 0x1840bf802d0026 0x42c3ab80a90102) (w 0x1b40c780aa80c3 0x17bc03540a3801e 0x28c09980c1039a 0x1841d682cf01f2))))) (q (q (q (q (w 0xb40098049022a 0x20c040809d02fe 0x4e08587570152 0x4cc07c81cb1321) (w 0x19c035800f0022 0x20c009822f003e 0xb404e80a90102 0x42c08a875702fe)) (q (w 0x42c47583c10092 0x1ab401189948027 0x6436f81590022 0x1d5c47581150192) (w 0x3a2008c01302fe 0x3140a7802d0006 0x8ca024c013022a 0x1860098757018a))) (q (q (w 0xf2429e82a1049d 0xd40f881630a5a 0x1b64015883d00fa 0x1ae0bf8757005a) (w 0xea408b836f10f1 0x1d541708089036a 0x3e43b9806700fa 0xbcc18580230202)) (q (w 0x3c030820f00d6 0x12414d82990266 0x444fc88eb022a 0x4640dc817f005a) (w 0x4c3ab80c50e46 0xa6c188881e8093 0x20c48480e30006 0x23ac08a81b90092)))) (q (q (q (w 0xb400980c50022 0x7c2024c17f0eae 0x3e42968259059e 0xcbc0f781930202) (w 0x7d408c811500da 0x20c01a86d900fa 0xa64099800f1212 0x284001822f0536)) (q (w 0xb406280110056 0x5fc47580130eae 0xd2c0fc81be80c3 0x27a44fc848b00c2) (w 0xd436c807d0092 0xc117829b137e 0x314008802b0142 0x1d5c009817f005a))) (q (q (w 0x20414c80e28057 0x11447785a280c3 0x82c4df82f90a1e 0x63c1a581e90106) (w 0x3c3f6806703de 0x6cc010807d0266 0x444fc8199035a 0xb4030804913d2)) (q (w 0x23ac3ab80c502fe 0x7a2035c1150026 0xa340c7820b0106 0x196007806700ca) (w 0x20c00e82cb01f1 0x3a407180330006 0x8c03281330536 0x124030806b0056)))))) (q (q (q (q (q (w 0x45400880c5005a 0x5fc3ab88eb0026 0x4c14d85aa8007 0x211c00140118eae) (w 0x9cc0098757018a 0x23ac0bf80110266 0x31403081eb022a 0x45400988eb0eae)) (q (w 0x7bc1a5852a8007 0x843f689e900ce 0x4cc00780030372 0x4c08a80c500c2) (w 0x440bf875711d6 0xe3ab817f005a 0x2540ce80cb0219 0xc08a812700f6))) (q (q (w 0x22544f2400f8026 0xe0098003001e 0x3e20a88e501b5 0x1382008c0430559) (w 0x1f2003c0070012 0x9942354013834e 0x862e4807c803b 0x1ea2015c08d00f9)) (q (w 0x15cc108402d86f2 0x12637e86bc8067 0xa92030c5d10d6d 0xe642a689890c0e) (w 0x14bc032c3cf0efa 0x1ae0e187b680cf 0x172036c8ef0f5d 0xb8c345405d8f22)))) (q (q (q (w 0x1aa040c6850caa 0x6a035c17102e6 0x22406f40838112 0x4b41328590811b) (w 0x1bd4285877d0de2 0x84a046c0bb011a 0x1f204ac2d100b2 0x27605d808d0d8e)) (q (w 0x12c050c1b70f95 0x2a60b887bc8147 0x1f2034c06909d1 0xfc40e0406b80d6) (w 0xb3417d40ab869a 0x306055826d09de 0x3da065c1530251 0xccc0fe81ff0086))) (q (q (w 0x58403940d39312 0x2262039c0c707b2 0x22a206dc4290856 0xe642a680b1009a) (w 0x39604980fa81c7 0x4619980110829 0x1af2029c05304f9 0x147417e40e985ea)) (q (w 0xbc4023849f09fa 0xb2435f84e8808f 0x127c17840eb8176 0xcc40e8834905e6) (w 0x87c09640f1806a 0x153c38c87790f2e 0x1204232410b8a9a 0x2244159410d833e))))) (q (q (q (q (w 0x1f208ac7ef08fa 0x85416e4117863e 0x46620a851700ea 0x49610587c701f1) (w 0x26240ff81fd01ed 0x49e1bd878a81ef 0x2152094c08901c1 0x1f209dc7b307c2)) (q (w 0xec4007414d9296 0x136a007c3e710ee 0x1e2a0a7c42d0856 0x211407c41538112) (w 0x40c2a5415d8202 0x1e220b0c3e701ae 0x7bc315803510ce 0x2a404487850142))) (q (q (w 0x108c3b140a182e2 0x1407b40a18142 0x1af434180d31246 0x1a5432e86c90d62) (w 0x58e3a680da8153 0x1a44073810b0df5 0x5ce0c183550217 0x1a54358809d0d79)) (q (w 0x5de0ff82a8813b 0xf9c0e0812b0b1d 0x7e43b6412b8d26 0x3ea046c08d00fa) (w 0x5e6156808b0086 0xb340bc812901bd 0x1afc32d80a70c26 0xb6415940a78762)))) (q (q (q (w 0x7e4005870911ce 0x70405580a700fa 0x14243e0876f0e06 0x1afc37d854d0aa6) (w 0x2e095808d0cb6 0x5cc005810b0d5d 0x864096400b813a 0xf241aa84f90d22)) (q (w 0x1a4a046c07f0306 0x1de418a409d9146 0x22414e85850756 0xf9c06b85790382) (w 0x99c07540a78176 0x11ac0ff81fd0126 0x1a042bc898901a6 0x2740b180a70cb6))) (q (q (w 0x35c05386ae81af 0x2c054808d013a 0x2361aa86908017 0xb5c16f88e30819) (w 0x1eba053c51d0456 0x5da06bc35501ce 0x10c07240df84d2 0x35e06b88a28087)) (q (w 0x1a4c35f865b01a5 0x20c17186c481cb 0x1a0435f865b01ca 0x4c400580d70d5e) (w 0x20c17186ce81af 0x197436486bd0ba6 0x20e00580d70d2a 0x3a06bc08d1145)))))))) (q (q (q (q (q (q (q (w 0x35e06b80e58176 0xaf416b82790021 0x15dc05b80c1076e 0x29c08981ff03fa) (w 0x196c4c482a50156 0x12bc2ea83870d7e 0x153423083fd0ade 0x461cc85af0b0a)) (q (w 0xe941528453126d 0x4436280c1899a 0xe64257854d0762 0x1a4c36181830d5e) (w 0x3ea008c08301ae 0x1f042c785110cd6 0x25fc09940838b0a 0x44c34a40d7906e))) (q (q (w 0x272008c0110092 0x39607280eb811a 0x15bc04480f70ddd 0xff406980930762) (w 0x60c3578681095e 0x3ac072865b0d7e 0x4600880a90022 0x1e22049c8170675)) (q (w 0x2a622e84cf0196 0x282065c1f911cd 0x196417140a18146 0xaca051c6b90d66) (w 0x24c41da89891282 0xc406086610c36 0xd542e880db0762 0xe41cc85af0a9a)))) (q (q (q (w 0x4409884210ac6 0x7412f40319222 0x1e2c1b784a9041e 0xf2c2df83330112) (w 0x44c05b82f0803b 0x106c00e80070c06 0x10840e885630d72 0x244432c86910d6e)) (q (w 0xc609880310022 0xf94415825b03d9 0x214c2008857083e 0xdec15b83d9038e) (w 0x15741424039806a 0xf6410784bb015e 0x1eca072c4b90966 0x44018837b0246))) (q (q (w 0x1b82085c3990b0a 0x2240a8850d057e 0xf7c0e3885305e6 0x1e5c4d3411386f6) (w 0xf8407d850b10ae 0x128c0e380190112 0x1f2091c0ef015e 0x22bc0f781298e3e)) (q (w 0x3f4284854d054e 0xe448841238246 0x26942034039815e 0x1e2c42b89130112) (w 0x35e01a837b01ae 0x83c1f0881109b9 0x10e425c80e50976 0x4ae1bd841f017a))))) (q (q (q (q (w 0x263427b815301c1 0xe409580d700fa 0x1a441bd82230246 0x4409880310216) (w 0x5c405480a08063 0x125c4a082e88073 0x114c25e84bf11c6 0x108c202876309b6)) (q (w 0x1b2432e80390d9e 0x1f742a787970d62 0xe601886fb0aa2 0x2bc31780bf0d9d) (w 0x3f4263874f0112 0x1f427d81f90bba 0x153428487010072 0x1a5400880ef0df6))) (q (q (w 0xdaa01cc0310d62 0xd4050c98910de 0x158c36787d3003a 0x1084008852f00fa) (w 0x7601880390d9a 0x1b3c364865d05c5 0x169a054c11b0073 0x4fc43e84010336)) (q (w 0x2fe1bd88570e3e 0x75412d804b03cd 0x8040fe878b0bf6 0x136c44585d903de) (w 0xf9407284bb07c2 0x2fc20f84050872 0xadc1bd86c9048e 0xc64457404b8d2a)))) (q (q (q (w 0x12c03e84fb0226 0x7405486b101de 0x19200ec0110062 0x80401e40318daa) (w 0x3dc15680fc807b 0x12e1fe84f70086 0xea401a887109e1 0x1232054c42301ea)) (q (w 0x158205fc13f06b2 0x189423a858f0162 0xf8403c832b0f66 0x11ec09f40798cfe) (w 0xf6c0638625089a 0x2a405f830700f2 0xa7403f803d0be2 0xf6211867b0cfe))) (q (q (w 0x1ecc16f83ef0001 0x20c00687bf0906 0x11406581f90b66 0xa40ac80728003) (w 0x1f401e845b0ac6 0x195414e807f0002 0x7421b80110cfe 0x189c1f0890c8003)) (q (w 0xe642c286790f66 0x2344235400d8846 0xe3a014c3a90886 0xec40a88165060e) (w 0x12a425d836f0052 0xe642c28219094a 0x108c20c83cb0b7e 0xa400686908053)))))) (q (q (q (q (q (w 0x133416f8458801b 0x29c2ce85630d3a 0x37c3d9807d07de 0x202c046852f0156) (w 0x153421b83c50d2e 0x15bc1cc85af0b0a 0x4008800d07fa 0x11840b18066801b)) (q (w 0x14bc06080308053 0xf61aa83990a9a 0x5140a485290cc1 0x17441d8803c808b) (w 0x400680298052 0xf0406c80c0801b 0xa941f7861104ce 0x47403387af1312))) (q (q (w 0x3435986910cb2 0x600083990a9a 0x18941f0890d0d15 0x1fc33c87af0182) (w 0xe642a6867f053a 0xe1c2e282e4801b 0x1334486869c807b 0x189c1f0803d08aa)) (q (w 0x23433c80ab0f66 0x161434b869b1016 0x34014800d0732 0x1ebc08a89888053) (w 0x1a4432c806700e7 0x3401486b70d66 0x4006c3990b5e 0x216a000c01d0022)))) (q (q (q (w 0x214c057840707c2 0x110c12b84c303ae 0xdec41886e10112 0x2bc38840298f26) (w 0x5443068853011e 0x23401483b10782 0x3da014c06f06f6 0x10c07a804501b6)) (q (w 0xe641fe85af09ee 0xa4051841d06f6 0x440378793083a 0x60a014c001003a) (w 0x1832033c0ff10be 0xf0401a84450816 0x224047830502be 0xc141dc847280f3))) (q (q (w 0x13dc03c4083886e 0xf7203cc3fd0666 0x12a4421808d86de 0xdac440828105e6) (w 0x23e05786890c0a 0x210c1b983f10065 0x106c0ef84a9070a 0xf2c2df85cf0432)) (q (w 0x224405d86bf016e 0xce1cc85af08fa 0x572051c00f0d85 0x3e416581010076) (w 0xd2c10288008077 0x17ca053c693013a 0x246a054c6930b12 0xef404140b18f22))))) (q (q (q (q (w 0x2fe0b5807c816f 0x1f2060c1b700f9 0x7b403e40c78356 0x35e0d9807c8197) (w 0x1f2072c17100f9 0x13c03e405580aa 0x3be0f0807c809f 0x1f202cc05900f9)) (q (w 0x5b403e405b80b6 0x3de101807c81eb 0x1f207fc83500f9 0x1e6403e41018606) (w 0x44e2a2807c8217 0x1f208ac5c100f9 0x1d8c03e411b8e72 0x48e4bd807c823b))) (q (q (w 0x1f2095c75f00f9 0x1bfc03e41318f72 0x526496807c828b 0x1f20a9c94f00f9) (w 0x88403e41598f76 0x18e031807c82bb 0x6320afc25300f9 0x1c6c03e416383a2)) (q (w 0xfe0e8803e82cb 0x1f20b5c2a300f9 0x6a403e402f805e 0x5c6106807c82db) (w 0x1f20b9c7ad00f9 0x70c03e4137826e 0x4fe09f807c82ef 0x1f2078c0f100f9)))) (q (q (q (w 0x29c03e4095812a 0x14e029807c814f 0x71203ec1350f39 0x61401d41358332) (w 0x5e6001852e8077 0x61621684270949 0x1a4c1b0835b008d 0xd40578291013a)) (q (w 0x9340b38333082a 0xcc434d865708c2 0x129c2298966808f 0xeac15f836f087e) (w 0x14f412a8089075a 0x6361e585950792 0x49443b837f05c9 0x1a4c1ae835b0202))) (q (q (w 0x2bc148809d0152 0x92c1998415006a 0x18341e08047031a 0x42b2826504d6) (w 0x1dbc34a86970c7e 0x91c0b8869b07fa 0x16fc0c28064808f 0x86423080658796)) (q (w 0xc2978047024b 0xaac179818a808f 0xd743d1834509be 0x228c43b83e70696) (w 0x54054869300a2 0xff43b782890cae 0xe642a680df0b9e 0x1a4409d80ea8317))))))) (q (q (q (q (q (w 0x1a541fe876f0316 0x2421f418b808e 0x1304178848f0013 0xccc026870509a2) (w 0x53c4c483cb0b2a 0x153415282670b9e 0x1b4323404d8732 0x92c10b804d00db)) (q (w 0x99c29181470492 0x2624152814f0302 0x11c2308331002a 0xe642e7854d0316) (w 0x1ada026c3c909f2 0x34c178848f0012 0xf2c2ca86030982 0x99c2e7814f1312))) (q (q (w 0xe642a682a50666 0x85c1258249028e 0xf2427c82670a46 0x153415289890302) (w 0x261cc85cf029e 0x24323813b0c85 0x261cc858508c2 0x440a3c0b10c8d)) (q (w 0x11c02680090303 0x91c0b8852f0316 0x582004c0030a5e 0x192023c321006a) (w 0x30c0e9404d8432 0x10740b1801a80cb 0x58e20e811682c3 0x2c03c8035016d)))) (q (q (q (w 0x24a005c009048e 0x1faa03cc3cd060e 0x86420984a9015e 0x18fa049c3cb0b7e) (w 0xea20b8c6950002 0x12ec1b784d50886 0x94425284a904ca 0xf2429e84190432)) (q (w 0x4fa0c5c3cb0b7e 0x4fe001852f091a 0x10640cc846f0125 0x33e06781708127) (w 0x5c433c80650c4d 0xc04986950d22 0xad403c8475002a 0x5c2032c13f060e))) (q (q (w 0x16fc2548219019a 0x18ec1b783db0796 0x1f8c479832b0006 0x1e420c800900ca) (w 0x22032c13f060e 0x3ac34a4079866e 0x5442e3818a8127 0x86420c84a906de)) (q (w 0xf3400483cb0b7e 0xc03c80650126 0x3ae076864680f3 0x1e4080800b8016) (w 0x16c05b413f80ca 0x4fe0048065027e 0x5fc1f4807d00f5 0x1e603c8101027e))))) (q (q (w 0x136230804d0125 0x5e403280790006 0xc34243833680cb 0x19603280c70012) (w 0x2dc02d80510015 0x2e0bc80650012 0x80406181370be5 0x5c44c4862703f2)) (w 0x19634a86910cf2 0x159c10e82d70819 0x194297812480f3 0x658016))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,7600896291127454597151),(1,33),(3,517972787932028935),(4,129208052826167),(5,8670902062028654305312),(6,569518614360795155363214925856),(7,436899193781739546),(8,981897980946939935),(9,102815948431406),(10,1794255),(12,120960977158258),(13,129208119640178),(14,927843790100889631),(16,842268248410013742),(20,8523323605838142373919),(21,1058448727105191982),(22,124259512524914),(23,98967925956654),(24,70726403676006759702839328),(25,38884340726760936948367092358509223963),(27,3948040130968699535377),(28,128650511646752),(29,932357283320610930),(30,30226576985625592454373408),(31,70730204155692638603173930),(32,7342497225312352008643822783447046),(33,10551893424771143294983),(34,1916963),(35,512541634229084661043201040406),(36,981886979790856219),(37,1012665178195782736859827011615),(38,581897712522194017617246011424),(39,87420906364974),(40,113809185431598),(41,8523382166934332252206),(42,10671480878),(43,9731956782),(44,13892706350),(45,113810124955694),(46,7600770212877876592670),(48,8486430071511235362848),(49,932333643954790446),(50,8670956105224182751264),(51,12987489725866499047456),(52,247604632505755320172889235479),(53,1040432129304018990),(54,119857370890270),(55,120408737988662),(56,12215115830),(57,111225123471703401627402272),(60,67797402372311843970821542283622080588),(63,927841585306673206),(64,1053942376013676576),(65,127007486181518),(66,102816619053134),(67,14832607381),(69,1841990941372784663),(70,986399379404070995),(71,4237645265776174848451023481030303853744406555),(73,981897980947152928),(74,127007486042158),(78,8043618138999738548256),(80,639574376186699808),(81,69521277867677805363585050),(82,119860056211571),(83,57493532895554604748503086415183347738),(84,106393515744252206776795168),(85,1585320400450592800),(86,7527032778381721763976),(88,8043708244528531243038),(90,981870487116668955),(92,454633859523945114543345161980447652306971),(94,128656685768782),(95,100616656707630),(96,15771983918),(101,93469629595694),(103,927843788423847994),(105,247611886318976961277103169558),(106,436899746758918176),(107,12550758446),(108,30226724537062931430776866),(109,202316918300751),(111,175925551767584),(112,1288047087694594070),(113,265742616732360733),(114,127005875298350),(115,981897974974750798),(116,8634058124470977789978),(117,981871589849301022),(118,8043492064049836064798),(119,94019452526638),(120,34397790533355212293517456751487737862),(121,85219869155383),(122,127004935774254),(123,97318390079534),(124,14228750536),(125,1288047087694561294),(126,1288047087694594062),(127,93469830922286),(128,1058459725644046382),(129,113808983597131),(130,120408805466226),(131,13893181590),(132,752164366870962246),(133,842273196212117550),(134,1630361895557357613),(135,102816686727334),(137,96768433020974),(138,101716235460654),(139,15772434478),(140,2332742053813671556461868345450522),(141,1058448727910498350),(142,1044962122311065646),(143,579421832443497172223551340570),(144,1035927981263011886),(145,842268247806033966),(147,1035948324644110450),(148,120408335335470),(149,100615985512494),(150,1414180314733232159),(151,32342455289248690408390690),(152,87421510402094),(153,12081004712),(154,932332537328812075),(155,716158662750642222),(157,106394143082153007930531872),(158,12987327562194717425696),(161,1277980),(162,127008760995886),(163,981897979067891742),(164,720663361889640494),(165,247617327739620395210714185762),(166,15772278830),(167,3113061),(168,1777868),(169,1058449279075696686),(170,1040451374582775923),(171,202324166148144),(172,1058448728715903022),(174,120409074057262),(175,824257699667869742),(176,8671010148424207974447),(177,129208119345198),(178,8486434619096227373102),(180,31738066301526758991953954),(181,716155361597775918),(182,113811266052142),(183,986404880721215644),(184,7600896314768162766880),(185,87421711728686),(186,32040223802814887383883816),(187,833264898251276334),(188,47),(189,7018003432872599576237763172302874),(190,1612345298024603689),(192,981897980947972128),(193,981897974974726225),(194,203417369485362),(195,12322888955435275247623),(196,842273747646120104),(200,6899906535768945041562),(203,118761551609970),(209,1342104577880981547),(210,777516413888008653463013933100),(216,15503843481),(227,120406859235442),(238,172634801659954),(242,96768433111086),(249,8080516178031825715357),(250,842273747042017394),(253,103916399558813),(264,1747451636638908488),(270,1837523629186318408),(273,115461003321458),(274,102816485367922),(275,102816619585650),(285,1035947774888296563),(290,9002857884217955819673),(311,3579078218550895443994),(324,3514715),(327,842273747780321437),(343,2140029502325308669958),(345,1837523630058872904),(352,12282380441),(355,10552181678238582693913),(369,513469188103487520),(375,1441238751841091614),(383,777456569993672701235324846086),(386,15503917263),(395,14021155919491226230882),(401,12550660142),(409,17594266599438),(410,1035941726299537454),(411,15503843532),(412,1585320401054203921),(414,103915862761628),(415,119309226213433),(436,14027440272),(437,63229100089386),(444,120410819158130),(445,14698569842),(456,100615985537169),(460,413),(464,73752592536779443454320793),(484,432),(485,420),(487,416),(506,123313975794438577060413468),(510,428),(511,424),(514,15704367200),(522,17594266632214),(523,486438792501616669),(527,15705358563),(528,15436898419),(529,15705333875),(542,8634112156672665083962),(557,15503999177),(565,458784),(581,15906717868),(591,409868250168680467),(598,134705409581170),(599,53332220182560),(600,124808731189362),(608,4206344092544605233186),(609,16443416690),(610,16443154546),(614,7181500496),(616,262161),(624,517972787932479526),(631,15089887040847405711394),(634,12214272054),(635,3514655),(636,3547451),(648,3547423),(652,3186987),(659,3350827),(663,385056),(665,100615985512590),(672,15385386260885707923482),(676,856725236946700783730016108570),(682,3547457),(692,130298302300192),(695,3514703),(698,3959767066),(700,63225878470682),(703,1612398074918617126),(709,128108541313191),(710,59378997002272),(714,3449191),(734,70730646877534465519370282),(735,3449203),(738,3691249689),(744,53332220174368),(746,53332488618016),(751,96768432914478),(770,8634112154473641828406),(772,127008761307337),(795,129204428611630),(817,102816149545006),(828,53331615809565),(838,15385098021163707621407),(880,120411020378226),(881,1017928977057505394),(889,986375740105826446),(891,102816485294234),(898,8486484160886587252763),(912,3481959),(920,884828),(923,995408780903792754),(926,13356496678130075566154),(927,128105655492774),(931,14631010397),(932,128653464543262),(939,10604478497),(940,436899197539975200),(942,265738769112760346),(944,11812429870),(946,481938492617252896),(950,436899197003104288),(954,3481935),(955,522470889196224544),(956,3383643),(958,3416379),(961,134704335896755),(966,15168348274),(967,124259512262770),(971,3416445),(977,1711543786435682336),(983,6510313504),(985,1585320401323024416),(990,837770147146154099),(996,927820695256956960),(1000,481935743771099215),(1001,1053968764360220768),(1006,3481969),(1011,896339319089546946716262817888),(1012,129208053096635),(1015,15089918592433411866656),(1016,124257364779122),(1018,11409670193),(1020,115461271756914),(1022,27649245216),(1028,3416427),(1033,1630431714076123171),(1047,3481963),(1048,120411019985010),(1053,124257096343666),(1055,842273747041992818),(1056,981897975645864011),(1057,25502244956),(1065,120410617782426),(1069,14765744242),(1071,1585320401255989280),(1078,252219173399379990),(1080,124807925784691),(1084,53332421525578),(1088,199018786078794),(1089,1585320401054588960),(1090,98967590600800),(1093,59379802308640),(1096,1657384043413250121),(1097,202317320953873),(1105,53332421509152),(1115,876636),(1116,3221479453),(1140,58830382293040),(1141,10604445729),(1142,111229809408600771780157470),(1143,119857371389982),(1154,120960977551517),(1161,13825605713),(1163,1657383493724545103),(1168,12550627421),(1184,1842027226665984034),(1185,113813212414094),(1200,10551947455322220896270),(1202,13208337187768711716937),(1208,55617339620463924637597727),(1219,981863890114289680),(1220,393248),(1231,1053962166686457949),(1232,8633567165039774171176),(1234,927827291655610446),(1235,1711496515086417998),(1259,15385638519639512858650),(1279,128652524994609),(1284,1873550777474736160)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2460996 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x2c032852f0099 0x240b1800b8006 0x91c004800b02c2 0x2e448814a8013) (w 0x12a417b838307e9 0x1f4c39e87310096 0x38c32e84050d62 0xf3c4048247001a)) (q (w 0x16fc10c8185078a 0xf2006c0090796 0x1ebc2e880ab08aa 0x1934323864311da) (w 0xe642d78585001a 0xf2c2df8219030a 0x33c0188009019e 0x40a006c009002a))) (q (q (w 0x2a404e888100a2 0x161421e869d0d2a 0x241e788090732 0xcc2bc404b801a) (w 0x1c1405140338012 0x1af2019c033009b 0x13e40188033025a 0x86400680090792)) (q (w 0x604006806d0096 0x482006c003001a 0xdac2f98199009e 0x1a6c34e86951126) (w 0x241cc85af048e 0xbcc0464033801a 0x12fc005404b8952 0x1294086847d0f5e)))) (q (q (q (w 0xf3c40485af0836 0xf2c2df8219030a 0x2e1cc854d01be 0x245c032c1fd02d1) (w 0x18435b87fd04ce 0x16bc022800b08d6 0x2400a80310732 0x12c398400b8066)) (q (w 0x2c20287d30e7a 0x20241e585bf01e6 0xcc10c8009079e 0x91c0ee81648017) (w 0x86400683c909f2 0x2bc09b404b8066 0x1ebc4c385790e8e 0x341cc85af1126))) (q (q (w 0xcc004800b0062 0x2c02580310fce 0x241e788090066 0x2e001852f0006) (w 0x6c404182c70c19 0x1444005863f02e2 0x17a2006c6950792 0xec419f80510672)) (q (w 0x116c18281b10106 0x33c304800c8067 0x3600580090846 0x1a2025c2df0565) (w 0x1ac409780d303fa 0x61400580290cba 0xa61e585bf0432 0x262447680651105))))) (q (q (q (q (w 0xa432386390c86 0x16bc2c2800b086e 0x9a413380090732 0x161421182470066) (w 0x9ac00480310732 0x2e005800d08d6 0x2bc06680a70125 0x17cc30681390292)) (q (w 0x1a54235889304d6 0xff414483990b5e 0x36004869d0016 0x5ac2bc80af0261) (w 0x14bc001800d0016 0x195c171400b8006 0x2434e800b0d2e 0xb444a18336801b))) (q (q (w 0x36001800c8053 0xfdc1e183790741 0x10fa018c0530986 0x123c36d81670586) (w 0xfbc0ba82ff1342 0x1ebc0fe84c105c6 0x16541e484f9008a 0x173c0a789890796)) (q (w 0x1534152826904ce 0x24006800b0732 0xc403c80bc801b 0x18d430d8601095e) (w 0xf9c1f88491133e 0x250417183f307de 0x1143d784d10982 0x53c1fe856f1312)))) (q (q (q (w 0x11ac13383990b9e 0x34004800b0b8a 0x14bc004800b0072 0xf9c3d740098006) (w 0x2e00486830d02 0x2a006c00900e1 0x5f408c4031802a 0x18f400584f5011e)) (q (w 0x181434586850caa 0x19ec34483990b9e 0xf2c2df85950012 0x1c40a683cf1012) (w 0x7bc0ab400b8012 0x17cc02885df068a 0x2204449819905e6 0x1a5421e847d06d6))) (q (q (w 0xe642d7869d0d36 0x1eba019c3cf1012 0xe602680a1133e 0xe436680a10d9d) (w 0xe602c814d002a 0x193a022c9ff1311 0x18e4324864700e6 0xe642d780390c9a)) (q (w 0x4d42ba4039829a 0x16c29980af1312 0x2c01c814d0066 0x40401d860a8017) (w 0xa9442f813d013e 0x1a34044854f0b0e 0x1bc340804707ce 0x19ec31e86830016)))))) (q (q (q (q (q (w 0x2400580810012 0xbc01b85f28067 0x5b40af403783de 0x1a5401b86928073) (w 0x1e0c26a40378d3a 0xf0413083ab0b16 0xee1608277012e 0x11e36288930bf1)) (q (w 0x210c18d82db02f5 0x1d643b687771116 0x11c1f380bb04de 0x15443bc87970fba) (w 0xcc4153854d0a9e 0x22c30a404d81d6 0xc741f5821d10da 0x222c1af826504ee))) (q (q (w 0x1242fd89710b1a 0x197436486bd080a 0xbc0758037009a 0x5441d803903de) (w 0xcc005814d083e 0x502006c00d0017 0x5cc08380630076 0x16c04c85330222)) (q (w 0xc2005c00b001a 0x14bc001800b012a 0x1bc008400b8006 0x4341400d8c7a) (w 0x600580090c7a 0x1e427785270349 0xe1c1f881ff03fa 0x262445187750efa)))) (q (q (q (w 0xffc1e784af0baa 0x1924321864706aa 0x2c0b8801d0c72 0x32008c00108c2) (w 0xbba006c00b0012 0x163c094802f0aaa 0x190c1bd813b0446 0x7bc31b402f8016)) (q (w 0xbc32280ed0eda 0x74321864706aa 0x14bc008800d0016 0x13343f7804a8023) (w 0xd5432486390ba2 0x193c3a487650b1a 0x74323864306aa 0x6000800b0022))) (q (q (w 0x4006800b0039 0xf8442d88ee801b 0x190c323864f0eca 0x40058011001a) (w 0x3600480710003 0x13c07386f31349 0x2c1aa89130f5e 0x33409840118002)) (q (w 0x1ef4072823b0132 0x4006800b0132 0x154035401d8a5e 0x441d884ae805f) (w 0x7400680991062 0x5cc3a340318002 0x26401880110baa 0x15a2006c001001a))))) (q (q (q (q (w 0x943a384750fea 0x1540958173004e 0x26409340118132 0x36297800c804b) (w 0x1f22013c099005d 0x210420b862f0722 0x1af400886cf080a 0x40058695004a)) (q (w 0x74004800d0d06 0x9c00040118a5e 0x44004800d0d06 0xe4405a875c804b) (w 0x6c36781a1007e 0x940fc8099020a 0x3434186950022 0x2c0048001003a))) (q (q (w 0x2613f80018006 0x2005c3350001 0x35c000400d8fd2 0x1adc33c86328023) (w 0x42c000401b86d6 0x961128000803b 0x2013c2990001 0x324000402f81a2)) (q (w 0xce06280008063 0x201bc2950001 0x240d14039852e 0xfe11380008077) (w 0x2009c0130001 0x1b8c00040498536 0x1363f880008097 0x2027c009055d)))) (q (q (q (w 0x8400040538236 0x1560c480008043 0x202dc1910001 0xa3c00040618ff2) (w 0x196331800080c7 0x2034c1230001 0x54c000406b907e 0x1be0ac800080db)) (q (w 0x2038c1f30001 0x214000407383f6 0x1ee0ae800080f3 0x203ec10f0001) (w 0x1cfc00040819242 0x21637b80008107 0x2045c3230001 0xac000408d83ea))) (q (q (w 0x2600480408003 0x1ecc17983e11209 0x6c23e85bd08ce 0xffc41783990b0a) (w 0xae07f81328037 0x12a2020c1bb1311 0x24403a80770c0a 0x106020804e80eb)) (q (w 0x1ae2010c0210055 0x6a015c6350cf2 0x22e200dc02b0082 0xc400d862f0fea) (w 0x144407e8005006a 0x2bc20a80750792 0x161e585bf003a 0xc4002805d0c8d))))))) (q (q (q (q (q (q (w 0x340088015003a 0xb9c05640058006 0x12406e86e10266 0x21c0b7815101f2) (w 0x71c00c88530136 0xb4017837b006e 0x14006841f0f1e 0x2fc03e40058022)) (q (w 0x19e42fb401984ea 0xa9c10080650286 0x5403880370392 0xe642a6801900aa) (w 0x1403d8011005e 0x20bc0178316802b 0x1f4c1cc83ff0b9e 0x3600680150d9e))) (q (q (w 0x14006803f00f5 0x36c35940058006 0x1fc4518680801b 0x1ecc40980b8802b) (w 0xe642c283550ba2 0xffc41783fd0ade 0x6e1cc85af001a 0x6ec10885190075)) (q (w 0x11f447483ef1122 0x1b1405587b306d6 0x161435786bf0d86 0x269a015c3990b5e) (w 0x173c21081170036 0xac00783e70732 0xf416f89648037 0x1abc36180ab0f66)))) (q (q (q (w 0x341ff87210b0a 0x2015c3990b5e 0x3c48980af00ae 0x1614033802b1146) (w 0x5408b84190732 0x2015c0050016 0x38407d80af006a 0x11f4448803c8003)) (q (w 0x1b142e887b30156 0x342c286af0d86 0x269a006c3990b5e 0x3445183e706aa) (w 0xac00a83990b9e 0xc002800b0162 0x9342bf83ac801b 0x41528089067e))) (q (q (w 0xffc2aa85110e42 0x1a0c08b84190792 0x600686cd0c8e 0x127c00487d305c5) (w 0x2c35888410086 0xf241ff8511105e 0x191c34180010d9e 0x3435e865d0d92)) (q (w 0x422000c003000a 0x6641a480cb057e 0x22041b5805105e6 0x1b0c362841b008e) (w 0xdc406c89888017 0xd2c1a282f310f2 0x1142ea87a300a2 0x155433086d5133e))))) (q (q (q (q (w 0x20bc00585cf0792 0x45c1cc85af07fe 0x1884078400d8842 0x105415f80070166) (w 0x22403184e10666 0x1f412f801102b6 0x1a4099805504e2 0x1e00c805f00a2)) (q (w 0x20bc00583e7116d 0x45c1cc85af07fe 0x1f2005c00d0842 0x4c077813304e2) (w 0xc005400d8032 0x13442fd400b800a 0x1b3435e86cf000e 0x14001800b0c8e))) (q (q (w 0x1e0008421022e 0x1c002801b0161 0x22005c421022e 0x20bc17c841b030e) (w 0xff424f83ff0ade 0x1af436788410d62 0xc00586470d9a 0x142108117000e)) (q (w 0x2601a87f4800f 0x150432280fd054e 0x163c2c385550a22 0x50c05787470f66) (w 0x1e4060806f011a 0x275c504400b807e 0x1ac04680af0e8e 0x107c025836f0022)))) (q (q (q (w 0x1c03c80050016 0x244b0400b8002 0x15042a7850b054e 0x1bc0468143015e) (w 0x1f42004c03f0182 0xdbc009806b0102 0x1b3c026804b110a 0x191c35e8009083e)) (q (w 0x1e400c80050016 0x22c0018001000e 0x1604280208003 0xbc0aa81b10135) (w 0x1522003c01d0002 0x26322861f07da 0xd402988710149 0x105427b808901fa))) (q (q (w 0x45c0a380af07fa 0x175400781828017 0x24057874701d2 0x2c05783fd0512) (w 0x74003802f0066 0x1cdc19740078006 0x45425684d502a2 0x1cc245814508ba)) (q (w 0x5c01180370092 0xe402c805706d2 0x116a004c001000a 0x65c1d480f90962) (w 0x3e2005c1510002 0x2c22382cf0f1a 0x7940008737065e 0x2414f833d039a)))))) (q (q (q (w 0x15c011801706d2 0xdc01c816300b2 0x1c0008011000a 0x400f8028800b) (w 0x3d40654009800a 0x2e0008133003e 0xbc04080d5023d 0x2bc0f780f71226)) (q (w 0x40b1800b0226 0x1c0048011000a 0x4404240038006 0x153c15340058006) (w 0x1d8404081ef13ae 0x184057836f005e 0x1c0b18003000a 0x9c12240058002))) (q (q (w 0x1314002875711d6 0xe0038003004a 0x1bc036805b0679 0x108c041811c800b) (w 0x1ac00c81e5000a 0x1f41388177001a 0x7c001800101ca 0x39403e827102ee)) (q (w 0x5e404580010006 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  intro h30 h31 h32 h55 h56 h59 h61 h62 h69 h95 h96 h107 h112 h123 h128
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u120 := (R u56 Z2859 56)
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R (R (R (R Z3316 u96 96) u112 112) u120 120) u126 126) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u60 := (R u124 Z3071 124)
  have good : Claims4 f s2460996 := ⟨⟨⟨⟨⟨(R u1 Z11 1),(R u56 (R u32 Z1202 32) 56),(R (R Z2381 u112 112) u126 126),Z3913⟩,⟨Z497,Z1464,(R u62 Z2762 62),Z4040⟩,⟨(R Z750 u31 31),Z1880,Z3417,(R Z750 u31 31)⟩,⟨(R u18 Z981 18),(R u34 Z2119 34),Z3749,(R u18 Z981 18)⟩⟩,⟨⟨(R u69 (R u65 Z232 65) 69),Z1262,(R (R Z2538 u81 81) u97 97),Z3941⟩,⟨Z581,(R u32 Z1623 32),Z2922,Z4083⟩,⟨(R u32 Z785 32),(R u98 Z1932 98),Z3517,(R u32 Z785 32)⟩,⟨Z1038,Z2166,Z3800,Z1038⟩⟩,⟨⟨Z317,(R u82 Z1331 82),(R (R Z2620 u55 55) u59 59),Z3967⟩,⟨Z647,Z1752,(R Z2989 u60 60),Z4126⟩,⟨(R (R Z829 u96 96) u112 112),(R (R Z2005 u111 111) u119 119),Z3591,(R (R Z829 u96 96) u112 112)⟩,⟨(R u18 Z1089 18),(R u124 (R u107 Z2259 107) 124),Z3841,(R u18 Z1089 18)⟩⟩,⟨⟨Z398,(R (R Z1392 u95 95) u123 123),Z2700,Z4007⟩,⟨Z717,(R u98 Z1826 98),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z717⟩,⟨Z934,(R u56 Z2031 56),Z3651,Z934⟩,⟨Z1167,Z2329,Z3883,Z1167⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1232 u96 96) u120 120),(R u63 Z2396 63),Z3922⟩,⟨Z512,(R (R Z1473 u31 31) u61 61),(R (R Z2800 u120 120) u126 126),Z4044⟩,⟨(R Z771 u95 95),(R u69 Z1887 69),Z3460,(R Z771 u95 95)⟩,⟨(R u82 Z998 82),(R u34 Z2131 34),Z3761,(R u82 Z998 82)⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),(R (R Z1282 u73 73) u81 81),(R u34 (R u18 Z2557 18) 34),Z3947⟩,⟨Z614,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R Z2938 u59 59) u61 61),Z4091⟩,⟨(R u32 Z791 32),(R u98 Z1943 98),Z3536,(R u32 Z791 32)⟩,⟨(R u69 Z1052 69),(R (R (R u107 Z2217 107) u111 111) u123 123),Z3808,(R u69 Z1052 69)⟩⟩,⟨⟨(R u69 Z328 69),Z1343,(R (R Z2641 u119 119) u123 123),Z3973⟩,⟨Z654,(R Z1770 u43 43),(R u128 (R u124 Z3109 124) 128),(R Z4133 u112 112)⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2010 u111 111) u119 119),Z3596,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u82 Z1113 82),(R Z2297 u61 61),Z3861,(R u82 Z1113 82)⟩⟩,⟨⟨Z402,(R u32 Z1399 32),(R (R Z2726 u55 55) u61 61),Z4020⟩,⟨Z721,(R u98 Z1836 98),Z3321,Z721⟩,⟨Z941,(R (R Z2061 u112 112) u120 120),Z3680,Z941⟩,⟨(R (R Z1179 u95 95) u119 119),Z2333,Z3895,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨Z185,Z1236,(R Z2456 u64 64),Z3928⟩,⟨Z524,(R (R Z1495 u95 95) u125 125),(R u56 Z2875 56),Z4053⟩,⟨(R (R Z775 u95 95) u111 111),(R u69 Z1894 69),Z3467,(R (R Z775 u95 95) u111 111)⟩,⟨(R u82 Z1008 82),(R u98 Z2145 98),Z3784,(R u82 Z1008 82)⟩⟩,⟨⟨(R u69 Z277 69),(R u18 Z1297 18),(R u98 (R u82 Z2583 82) 98),Z3954⟩,⟨Z621,(R u34 (R u1 Z1669 1) 34),Z2958,(R Z4105 u112 112)⟩,⟨(R u32 Z796 32),Z1958,Z3543,(R u32 Z796 32)⟩,⟨(R u69 Z1059 69),Z2223,Z3827,(R u69 Z1059 69)⟩⟩,⟨⟨Z335,(R (R Z1364 u31 31) u59 59),(R (R Z2646 u119 119) u123 123),Z3978⟩,⟨(R u69 Z664 69),(R u107 Z1789 107),(R u128 (R u124 Z3116 124) 128),(R Z4138 u112 112)⟩,⟨(R u82 Z909 82),Z2016,Z3617,(R u82 Z909 82)⟩,⟨Z1129,Z2307,Z3874,Z1129⟩⟩,⟨⟨(R u1 Z415 1),(R u124 Z1424 124),(R (R Z2747 u119 119) u125 125),Z4026⟩,⟨Z725,Z1850,Z3331,Z725⟩,⟨Z961,Z2070,Z3688,Z961⟩,⟨(R u56 Z1186 56),(R u62 Z2343 62),Z3901,(R u56 Z1186 56)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z1248,Z2488,Z3934⟩,⟨(R u107 Z557 107),Z1532,(R (R u56 (R Z2883 u55 55) 56) u64 64),Z4058⟩,⟨(R u32 Z780 32),(R u34 Z1906 34),Z3495,(R u32 Z780 32)⟩,⟨Z1023,(R u98 Z2154 98),Z3792,Z1023⟩⟩,⟨⟨Z307,(R u82 Z1319 82),Z2598,Z3961⟩,⟨Z631,(R u98 Z1739 98),(R (R Z2964 u123 123) u125 125),Z4109⟩,⟨Z808,(R Z1984 u55 55),Z3575,Z808⟩,⟨(R u69 Z1069 69),(R u124 (R u107 Z2252 107) 124),Z3832,(R u69 Z1069 69)⟩⟩,⟨⟨(R u69 Z342 69),Z1375,(R Z2671 u60 60),Z3993⟩,⟨(R Z695 u30 30),(R u34 Z1802 34),(R (R u62 (R Z3198 u61 61) 62) u64 64),Z4147⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u56 Z2021 56),Z3632,(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z2325 u111 111) u125 125),Z3879,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z423 1),(R u124 Z1436 124),(R (R Z2752 u119 119) u125 125),Z4031⟩,⟨(R Z745 u31 31),Z1866,Z3339,(R Z745 u31 31)⟩,⟨(R (R Z969 u67 67) u81 81),Z2096,Z3733,(R (R Z969 u67 67) u81 81)⟩,⟨(R u56 (R u32 Z1191 32) 56),Z2364,Z3908,(R u56 (R u32 Z1191 32) 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z1211,(R u63 Z2385 63),Z3915⟩,⟨Z498,(R (R (R Z1469 u30 30) u31 31) u61 61),(R u62 (R u56 Z2767 56) 62),(R Z4041 u112 112)⟩,⟨Z751,Z1881,Z3445,Z751⟩,⟨(R u18 Z983 18),(R u34 Z2122 34),Z3756,(R u18 Z983 18)⟩⟩,⟨⟨(R u69 (R u65 Z233 65) 69),Z1265,(R (R Z2539 u81 81) u97 97),Z3943⟩,⟨Z593,(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R (R Z2933 u59 59) u61 61),(R Z4085 u112 112)⟩,⟨Z786,(R u98 Z1936 98),Z3521,Z786⟩,⟨(R Z1044 u5 5),(R u107 Z2200 107),Z3801,(R Z1044 u5 5)⟩⟩,⟨⟨Z318,(R u82 Z1332 82),Z2623,Z3969⟩,⟨Z648,Z1756,(R u124 Z2994 124),Z4127⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z2006 u111 111),Z3593,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u82 Z1103 82),(R u124 Z2265 124),Z3848,(R u82 Z1103 82)⟩⟩,⟨⟨Z399,(R (R Z1393 u95 95) u123 123),(R (R Z2721 u55 55) u61 61),Z4011⟩,⟨Z718,(R u98 Z1827 98),Z3317,Z718⟩,⟨Z935,Z2041,Z3661,Z935⟩,⟨(R Z1176 u95 95),Z2330,Z3884,(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1233 u96 96) u120 120),(R u63 Z2398 63),Z3923⟩,⟨Z513,Z1478,(R (R Z2801 u120 120) u126 126),Z4045⟩,⟨(R Z772 u111 111),(R u69 Z1888 69),Z3462,(R Z772 u111 111)⟩,⟨(R u82 Z999 82),(R u34 Z2132 34),Z3762,(R u82 Z999 82)⟩⟩,⟨⟨(R u69 Z244 69),(R (R Z1285 u73 73) u81 81),(R u34 (R u18 Z2560 18) 34),Z3949⟩,⟨Z616,(R u34 (R u1 Z1663 1) 34),Z2946,Z4093⟩,⟨(R u32 Z793 32),(R u98 Z1948 98),Z3538,(R u32 Z793 32)⟩,⟨Z1053,(R (R (R u107 Z2219 107) u111 111) u123 123),Z3809,Z1053⟩⟩,⟨⟨(R u69 Z329 69),Z1344,(R (R Z2642 u119 119) u123 123),Z3974⟩,⟨(R u69 Z658 69),(R u107 Z1777 107),(R u128 (R u124 Z3110 124) 128),(R Z4134 u112 112)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2011,Z3613,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u82 Z1115 82),(R Z2299 u61 61),Z3866,(R u82 Z1115 82)⟩⟩,⟨⟨Z403,(R u32 Z1400 32),Z2732,Z4022⟩,⟨Z722,(R u98 Z1837 98),Z3325,Z722⟩,⟨Z948,(R (R Z2062 u112 112) u120 120),Z3682,Z948⟩,⟨(R (R Z1180 u95 95) u119 119),(R u62 Z2335 62),Z3896,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z1239,(R Z2458 u64 64),Z3930⟩,⟨Z529,(R (R Z1496 u95 95) u125 125),(R u56 Z2878 56),Z4055⟩,⟨(R (R Z776 u95 95) u111 111),(R u69 Z1898 69),Z3488,(R (R Z776 u95 95) u111 111)⟩,⟨(R u82 Z1009 82),(R u98 Z2148 98),Z3786,(R u82 Z1009 82)⟩⟩,⟨⟨(R u69 Z282 69),(R u18 Z1302 18),(R u98 (R u82 Z2586 82) 98),Z3955⟩,⟨Z622,(R u34 (R Z1729 u2 2) 34),(R (R Z2959 u123 123) u125 125),Z4106⟩,⟨(R u32 Z797 32),(R Z1979 u55 55),Z3553,(R u32 Z797 32)⟩,⟨(R u69 Z1063 69),Z2236,Z3829,(R u69 Z1063 69)⟩⟩,⟨⟨Z336,(R (R Z1366 u31 31) u59 59),Z2647,Z3981⟩,⟨(R Z667 u73 73),(R (R Z1795 u67 67) u97 97),(R u124 Z3117 124),Z4142⟩,⟨(R u82 Z910 82),(R u56 Z2017 56),Z3618,(R u82 Z910 82)⟩,⟨Z1132,Z2311,Z3875,Z1132⟩⟩,⟨⟨(R u1 Z417 1),Z1428,(R (R Z2748 u119 119) u125 125),Z4027⟩,⟨Z726,Z1852,Z3333,Z726⟩,⟨(R (R Z964 u67 67) u81 81),(R Z2086 u43 43),Z3697,(R (R Z964 u67 67) u81 81)⟩,⟨(R u32 Z1187 32),(R u62 Z2345 62),Z3902,(R u32 Z1187 32)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),Z1251,Z2499,Z3935⟩,⟨(R (R Z559 u67 67) u73 73),Z1534,(R (R u56 (R Z2884 u55 55) 56) u64 64),Z4059⟩,⟨Z781,(R u34 Z1911 34),Z3496,Z781⟩,⟨Z1025,(R u98 Z2157 98),Z3793,Z1025⟩⟩,⟨⟨Z308,(R u82 Z1322 82),(R (R Z2615 u55 55) u59 59),Z3963⟩,⟨Z634,(R u98 Z1740 98),Z2965,Z4111⟩,⟨Z814,Z1985,Z3577,Z814⟩,⟨(R u18 Z1077 18),(R u107 Z2253 107),Z3833,(R u18 Z1077 18)⟩⟩,⟨⟨Z346,Z1381,(R u124 Z2681 124),Z3997⟩,⟨Z707,(R u34 Z1810 34),(R (R u62 (R (R Z3199 u30 30) u61 61) 62) u64 64),Z4153⟩,⟨Z917,(R u56 Z2025 56),Z3633,Z917⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R Z2326 u111 111) u125 125),Z3880,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z424 1),(R u124 Z1440 124),Z2753,Z4034⟩,⟨(R Z747 u31 31),(R Z1874 u5 5),Z3341,(R Z747 u31 31)⟩,⟨Z970,(R u107 Z2102 107),Z3735,Z970⟩,⟨(R u56 Z1192 56),(R (R Z2376 u112 112) u126 126),(R Z3909 u112 112),(R u56 Z1192 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z1214,(R u63 Z2390 63),Z3918⟩,⟨(R (R Z509 u66 66) u73 73),(R (R (R Z1470 u30 30) u31 31) u61 61),(R u62 (R u56 Z2768 56) 62),Z4042⟩,⟨Z752,(R u69 Z1882 69),Z3456,Z752⟩,⟨(R u18 Z985 18),(R u34 Z2125 34),Z3758,(R u18 Z985 18)⟩⟩,⟨⟨(R u69 (R u65 Z237 65) 69),Z1268,Z2541,Z3944⟩,⟨Z597,(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),(R (R Z2934 u59 59) u61 61),Z4087⟩,⟨(R u32 Z787 32),(R u98 Z1937 98),Z3524,(R u32 Z787 32)⟩,⟨(R Z1046 u5 5),(R u107 Z2205 107),Z3803,(R Z1046 u5 5)⟩⟩,⟨⟨Z320,Z1337,Z2630,Z3971⟩,⟨(R u69 Z652 69),Z1765,(R u124 Z2995 124),Z4128⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z2008 u111 111) u119 119),Z3594,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u82 Z1107 82),Z2276,Z3849,(R u82 Z1107 82)⟩⟩,⟨⟨Z400,Z1394,(R (R Z2722 u55 55) u61 61),Z4017⟩,⟨Z719,(R u98 Z1828 98),Z3318,Z719⟩,⟨Z936,Z2044,Z3663,Z936⟩,⟨(R (R Z1177 u95 95) u119 119),Z2331,Z3885,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1234 u96 96) u120 120),(R u63 Z2402 63),Z3924⟩,⟨Z517,Z1481,(R (R Z2805 u120 120) u126 126),Z4047⟩,⟨(R (R Z773 u95 95) u111 111),Z1892,Z3464,(R (R Z773 u95 95) u111 111)⟩,⟨(R u82 Z1000 82),(R u34 Z2134 34),Z3763,(R u82 Z1000 82)⟩⟩,⟨⟨(R u69 Z275 69),(R (R Z1286 u73 73) u81 81),(R u34 (R u18 Z2561 18) 34),Z3951⟩,⟨Z617,(R u34 (R u1 Z1666 1) 34),Z2947,Z4097⟩,⟨(R u32 Z794 32),(R u98 Z1949 98),Z3540,(R u32 Z794 32)⟩,⟨(R u69 Z1057 69),(R (R (R u107 Z2221 107) u111 111) u123 123),Z3823,(R u69 Z1057 69)⟩⟩,⟨⟨(R u69 Z330 69),Z1349,(R Z2644 u123 123),Z3975⟩,⟨(R u69 Z659 69),Z1778,(R u124 Z3113 124),(R Z4135 u112 112)⟩,⟨(R u82 Z906 82),Z2013,Z3614,(R u82 Z906 82)⟩,⟨(R u82 Z1120 82),(R Z2300 u61 61),Z3868,(R u82 Z1120 82)⟩⟩,⟨⟨Z405,(R u32 Z1406 32),Z2733,Z4024⟩,⟨Z723,(R u98 Z1838 98),Z3327,Z723⟩,⟨Z950,(R (R Z2063 u112 112) u120 120),Z3684,Z950⟩,⟨(R (R Z1181 u95 95) u119 119),(R u62 Z2339 62),Z3897,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z1242,(R Z2459 u64 64),(R Z3931 u112 112)⟩,⟨(R u107 Z545 107),(R (R Z1497 u95 95) u125 125),(R (R u56 (R Z2880 u55 55) 56) u64 64),(R Z4056 u112 112)⟩,⟨Z777,(R Z1899 u97 97),Z3491,Z777⟩,⟨(R u82 Z1010 82),(R u98 Z2151 98),Z3787,(R u82 Z1010 82)⟩⟩,⟨⟨Z300,(R u18 Z1303 18),(R u98 (R u82 Z2587 82) 98),Z3956⟩,⟨Z628,(R u98 Z1735 98),(R (R Z2960 u123 123) u125 125),Z4107⟩,⟨Z804,(R Z1982 u55 55),Z3560,Z804⟩,⟨Z1064,Z2241,Z3830,Z1064⟩⟩,⟨⟨(R u69 Z340 69),(R (R Z1367 u31 31) u59 59),(R u56 Z2653 56),Z3983⟩,⟨Z671,Z1799,(R u124 (R Z3121 u123 123) 124),Z4143⟩,⟨(R u82 Z912 82),(R u56 Z2019 56),Z3619,(R u82 Z912 82)⟩,⟨Z1135,(R (R Z2323 u111 111) u125 125),Z3877,Z1135⟩⟩,⟨⟨(R u1 Z420 1),(R u124 Z1429 124),(R (R Z2750 u119 119) u125 125),Z4028⟩,⟨Z729,Z1854,Z3335,Z729⟩,⟨(R (R Z966 u67 67) u81 81),(R u107 Z2091 107),Z3706,(R (R Z966 u67 67) u81 81)⟩,⟨(R u56 Z1189 56),Z2351,Z3904,(R u56 Z1189 56)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z1259,Z2525,Z3937⟩,⟨Z565,(R (R Z1548 u96 96) u126 126),Z2912,Z4060⟩,⟨(R u32 Z783 32),(R u34 Z1916 34),Z3498,(R u32 Z783 32)⟩,⟨Z1027,(R u98 Z2160 98),Z3794,Z1027⟩⟩,⟨⟨Z309,(R u82 Z1323 82),(R (R Z2616 u55 55) u59 59),Z3964⟩,⟨(R Z639 u5 5),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u62 Z2971 62),(R Z4124 u112 112)⟩,⟨(R (R Z826 u96 96) u112 112),Z1991,Z3579,(R (R Z826 u96 96) u112 112)⟩,⟨(R u18 Z1083 18),(R u124 (R u107 Z2257 107) 124),Z3835,(R u18 Z1083 18)⟩⟩,⟨⟨(R Z351 u67 67),(R (R Z1389 u95 95) u123 123),(R u124 Z2682 124),(R Z3999 u112 112)⟩,⟨Z713,(R u34 Z1811 34),(R (R u62 (R (R Z3200 u30 30) u61 61) 62) u64 64),Z4155⟩,⟨Z922,(R u56 Z2028 56),Z3639,Z922⟩,⟨(R (R Z1154 u31 31) u55 55),(R Z2327 u125 125),Z3881,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z426 1),(R Z1441 u96 96),(R u62 (R u56 Z2755 56) 62),Z4036⟩,⟨(R Z748 u31 31),(R Z1875 u5 5),Z3384,(R Z748 u31 31)⟩,⟨(R u18 Z972 18),(R (R Z2115 u73 73) u97 97),Z3738,(R u18 Z972 18)⟩,⟨(R u56 (R u32 Z1197 32) 56),(R (R Z2378 u112 112) u126 126),Z3910,(R u56 (R u32 Z1197 32) 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R (R Z1230 u96 96) u120 120),(R u63 Z2392 63),Z3919⟩,⟨(R (R Z510 u66 66) u73 73),(R (R (R Z1471 u30 30) u31 31) u61 61),Z2789,Z4043⟩,⟨Z755,Z1886,Z3458,Z755⟩,⟨(R u82 Z997 82),(R u34 Z2128 34),Z3759,(R u82 Z997 82)⟩⟩,⟨⟨(R u69 (R u65 Z238 65) 69),Z1274,(R u34 (R u18 Z2551 18) 34),Z3945⟩,⟨Z599,(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R (R Z2935 u59 59) u61 61),Z4088⟩,⟨(R u32 Z789 32),(R u98 Z1942 98),Z3525,(R u32 Z789 32)⟩,⟨Z1051,(R u107 Z2211 107),Z3806,Z1051⟩⟩,⟨⟨(R Z323 u5 5),Z1341,Z2636,(R Z3972 u112 112)⟩,⟨(R u69 Z653 69),(R Z1768 u43 43),(R Z3016 u126 126),Z4130⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z2009 u111 111) u119 119),Z3595,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u82 Z1109 82),Z2285,Z3854,(R u82 Z1109 82)⟩⟩,⟨⟨Z401,(R u32 Z1395 32),(R (R Z2724 u55 55) u61 61),Z4018⟩,⟨Z720,(R u98 Z1829 98),Z3320,Z720⟩,⟨Z937,(R (R Z2058 u112 112) u120 120),Z3670,Z937⟩,⟨(R Z1178 u119 119),(R u62 Z2332 62),Z3886,(R Z1178 u119 119)⟩⟩⟩,⟨⟨⟨Z184,Z1235,Z2453,Z3926⟩,⟨Z518,(R Z1494 u95 95),(R u56 Z2872 56),Z4051⟩,⟨(R (R Z774 u95 95) u111 111),(R u69 Z1893 69),Z3465,(R (R Z774 u95 95) u111 111)⟩,⟨(R u82 Z1007 82),(R u34 Z2137 34),Z3764,(R u82 Z1007 82)⟩⟩,⟨⟨(R u69 Z276 69),(R u18 Z1290 18),(R u98 (R u82 Z2577 82) 98),(R Z3952 u112 112)⟩,⟨Z618,(R u34 (R u1 Z1668 1) 34),Z2948,Z4104⟩,⟨Z795,Z1955,Z3542,Z795⟩,⟨Z1058,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3826,Z1058⟩⟩,⟨⟨Z334,(R (R Z1363 u31 31) u59 59),(R (R Z2645 u119 119) u123 123),Z3976⟩,⟨Z660,(R u107 Z1780 107),(R u128 (R u124 Z3115 124) 128),(R Z4136 u112 112)⟩,⟨(R u82 Z907 82),(R u56 Z2014 56),Z3615,(R u82 Z907 82)⟩,⟨(R u82 Z1121 82),(R Z2302 u61 61),Z3873,(R u82 Z1121 82)⟩⟩,⟨⟨(R u1 Z408 1),(R u32 Z1411 32),Z2745,(R Z4025 u112 112)⟩,⟨Z724,(R u98 Z1839 98),Z3328,Z724⟩,⟨Z952,Z2064,Z3686,Z952⟩,⟨Z1182,(R u62 Z2341 62),Z3900,Z1182⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z1247,(R Z2460 u64 64),Z3933⟩,⟨(R u107 Z548 107),(R (R Z1499 u95 95) u125 125),(R (R u56 (R Z2881 u55 55) 56) u64 64),Z4057⟩,⟨Z779,Z1905,Z3493,Z779⟩,⟨Z1021,(R u98 Z2152 98),Z3789,Z1021⟩⟩,⟨⟨Z305,(R u82 Z1316 82),Z2594,Z3958⟩,⟨Z630,(R u98 Z1736 98),(R (R Z2961 u123 123) u125 125),Z4108⟩,⟨Z805,(R Z1983 u55 55),Z3572,Z805⟩,⟨(R u69 Z1065 69),(R (R Z2247 u43 43) u60 60),Z3831,(R u69 Z1065 69)⟩⟩,⟨⟨(R u69 Z341 69),Z1370,(R u56 Z2654 56),Z3985⟩,⟨(R Z694 u30 30),(R u34 Z1801 34),(R u62 Z3194 62),Z4144⟩,⟨(R u82 Z914 82),Z2020,Z3620,(R u82 Z914 82)⟩,⟨Z1141,(R Z2324 u111 111),Z3878,Z1141⟩⟩,⟨⟨(R u1 Z421 1),(R u124 Z1430 124),(R Z2751 u125 125),Z4029⟩,⟨Z735,Z1855,Z3337,Z735⟩,⟨(R (R Z967 u67 67) u81 81),(R u107 Z2093 107),Z3726,(R (R Z967 u67 67) u81 81)⟩,⟨(R u32 Z1190 32),Z2362,Z3906,(R u32 Z1190 32)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),Z1260,(R (R Z2537 u81 81) u97 97),Z3940⟩,⟨Z575,(R (R Z1552 u96 96) u126 126),Z2921,Z4079⟩,⟨Z784,(R u34 Z1918 34),Z3505,Z784⟩,⟨Z1032,(R u98 Z2161 98),Z3799,Z1032⟩⟩,⟨⟨Z310,(R u82 Z1325 82),(R (R Z2619 u55 55) u59 59),Z3965⟩,⟨(R u69 Z646 69),Z1746,(R u62 Z2972 62),Z4125⟩,⟨(R (R Z828 u96 96) u112 112),Z1997,Z3589,(R (R Z828 u96 96) u112 112)⟩,⟨(R u18 Z1088 18),(R u107 Z2258 107),Z3837,(R u18 Z1088 18)⟩⟩,⟨⟨Z353,(R (R Z1390 u95 95) u123 123),(R Z2696 u120 120),Z4002⟩,⟨Z716,(R u34 Z1813 34),(R (R u62 (R (R Z3201 u30 30) u61 61) 62) u64 64),Z4159⟩,⟨Z924,(R u56 Z2030 56),Z3641,Z924⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R Z2328 u111 111) u125 125),Z3882,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R Z483 u2 2),Z1447,(R u56 Z2757 56),Z4038⟩,⟨(R Z749 u31 31),(R Z1877 u5 5),Z3385,(R Z749 u31 31)⟩,⟨(R u18 Z974 18),Z2117,Z3739,(R u18 Z974 18)⟩,⟨(R u56 (R u32 Z1200 32) 56),(R (R Z2379 u112 112) u126 126),Z3912,(R u56 (R u32 Z1200 32) 56)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
