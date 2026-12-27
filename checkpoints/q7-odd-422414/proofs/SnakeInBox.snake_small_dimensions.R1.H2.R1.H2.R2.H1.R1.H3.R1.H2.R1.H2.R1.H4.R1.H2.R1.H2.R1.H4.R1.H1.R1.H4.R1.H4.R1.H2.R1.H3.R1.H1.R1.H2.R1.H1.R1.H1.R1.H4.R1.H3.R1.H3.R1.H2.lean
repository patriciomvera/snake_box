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
private def s2460996 : Store4 := (node (node (node (node (node (lf 1161964990027153414) (lf 401449) (lf 6375989279) (lf 95667175669776)) (node (lf 5570256915) (lf 101717107974297) (lf 129207784521898) (lf 100067235512366)) (node (lf 8117414157133615890572) (lf 50033081294923) (lf 3514795) (lf 8117414157133615890572)) (node (lf 126456052383911) (lf 6241820755) (lf 3277139) (lf 126456052383911))) (node (node (lf 1663117) (lf 92487031301390908245950482) (lf 133606435250403) (lf 100065759117336)) (node (lf 100615985504407) (lf 103916399599773) (lf 1990771) (lf 15369420854)) (node (lf 1318945) (lf 7315628109) (lf 3309861) (lf 1318945)) (node (lf 58827026571307) (lf 14564352151) (lf 3359079) (lf 58827026571307))) (node (node (lf 25840603766799) (lf 12685090997) (lf 1612345848116068390) (lf 10469531676)) (node (lf 7969822190145161576596) (lf 11953940565911115726914) (lf 2007157) (lf 1876035)) (node (lf 10805829777) (lf 12322848423588720623630) (lf 3391797) (lf 10805829777)) (node (lf 7315234859) (lf 1794139) (lf 3359091) (lf 7315234859))) (node (node (lf 113811198828687) (lf 101167352135846) (lf 108807751456828358694338600) (lf 10604027934)) (node (lf 14698127515) (lf 126457663258823) (lf 1693419987324829752) (lf 133055537627226)) (node (lf 125356406571176) (lf 14027448521) (lf 3522881) (lf 125356406571176)) (node (lf 1360113478899417102) (lf 120410617757850) (lf 3375485) (lf 1360113478899417102)))) (node (node (node (lf 4765048839) (lf 97318457409704) (lf 1810641) (lf 113259361976336)) (node (lf 46731190542357) (lf 1531963) (lf 893005) (lf 119858445107246)) (node (lf 17044242358287) (lf 129206509478091) (lf 3211543) (lf 17044242358287)) (node (lf 89464347826477860678582280) (lf 7852499029) (lf 3391835) (lf 89464347826477860678582280))) (node (node (lf 1400987) (lf 133603213631667) (lf 1876069) (lf 119856968712216)) (node (lf 100066162573463) (lf 103915929829532) (lf 1666395641519816754) (lf 12214796342)) (node (lf 18144022437905) (lf 14832771277) (lf 3326247) (lf 18144022437905)) (node (lf 10994736874783114616866) (lf 14497235094) (lf 3539303) (lf 10994736874783114616866))) (node (node (lf 43432789794823) (lf 16443220149) (lf 127558852821190) (lf 15369207836)) (node (lf 1269787) (lf 1745101) (lf 7852679253) (lf 983107)) (node (lf 10805780625) (lf 114912858267791) (lf 3506487) (lf 10805780625)) (node (lf 15906218155) (lf 50033349713947) (lf 3539315) (lf 15906218155))) (node (node (lf 114908697059465) (lf 1515577) (lf 59930564976683) (lf 133051511095326)) (node (lf 120409073901723) (lf 5973352521) (lf 25502253148) (lf 15704342629)) (node (lf 56628540153895) (lf 941365585509941392) (lf 3227973) (lf 56628540153895)) (node (lf 96768768688294) (lf 6241820701) (lf 3473789) (lf 96768768688294)))) (node (node (node (lf 92919001391241) (lf 1466419) (lf 1777825) (lf 126453501706256)) (node (lf 116560313417877) (lf 1414162721943142426) (lf 130307833233580) (lf 128654538260526)) (node (lf 10551960965571011592206) (lf 15772262603) (lf 3408159) (lf 10551960965571011592206)) (node (lf 15637749927) (lf 16443416787) (lf 3244381) (lf 15637749927))) (node (node (lf 10537279629) (lf 3825639475) (lf 958565) (lf 128653061865496)) (node (lf 84626873552489231146975240) (lf 21475229728) (lf 134706483716275) (lf 12483076154)) (node (lf 2214830105) (lf 14832738445) (lf 3309867) (lf 2214830105)) (node (lf 12550774955) (lf 66526426865689) (lf 3457387) (lf 12550774955))) (node (node (lf 11745239183) (lf 1396146674501828646) (lf 127008761233574) (lf 10469965852)) (node (lf 50031738724379) (lf 1630279) (lf 134706483601589) (lf 126457662455886)) (node (lf 811043) (lf 113813011087502) (lf 3506491) (lf 811043)) (node (lf 15906218125) (lf 12765570287405265141786) (lf 3375481) (lf 15906218125))) (node (node (lf 7674566190327676371080) (lf 8120639543) (lf 1630362445917274154) (lf 12482723875)) (node (lf 103914386186389) (lf 15638012103) (lf 3195139) (lf 983141)) (node (lf 88858040197222780681601030) (lf 12470404363979179180050) (lf 3293515) (lf 88858040197222780681601030)) (node (lf 1450033) (lf 14832853197) (lf 3408255) (lf 1450033)))) (node (node (node (lf 109962438312073) (lf 32439284424723) (lf 63229100089443) (lf 85772107743256)) (node (lf 30238247673863) (lf 103366643826842) (lf 202317388120144) (lf 12214362166)) (node (lf 87971601793174) (lf 15772377291) (lf 3178789) (lf 87971601793174)) (node (lf 12416524425) (lf 16443482325) (lf 3514795) (lf 12416524425))) (node (node (lf 95118293082253) (lf 12416622771) (lf 2007269) (lf 10469269532)) (node (lf 119307280507029) (lf 614467) (lf 134156727894194) (lf 133053390143546)) (node (lf 88521357631633) (lf 44535523139655) (lf 3457327) (lf 88521357631633)) (node (lf 15772016811) (lf 14564368537) (lf 3441009) (lf 15772016811))) (node (node (lf 113811198713999) (lf 101717107957927) (lf 7047274537) (lf 102265185058846)) (node (lf 10671595675) (lf 13893181639) (lf 66527500640313) (lf 14630559834)) (node (lf 1876137) (lf 5436465169) (lf 3408193) (lf 1876137)) (node (lf 26941189349391) (lf 120960977617098) (lf 3473785) (lf 26941189349391))) (node (node (lf 1812127763) (lf 3825541145) (lf 129758144512202) (lf 15435874339)) (node (lf 8117288054694580748428) (lf 14027399305) (lf 3326211) (lf 15436021862)) (node (lf 127005875314855) (lf 133605361361107) (lf 3490127) (lf 127005875314855)) (node (lf 3288719377) (lf 14832738461) (lf 3539327) (lf 3288719377))))) (node (node (node (node (lf 1543626759) (lf 401425) (lf 1576312102422429726) (lf 100065222246416)) (node (lf 5570453523) (lf 101717107875993) (lf 1941613) (lf 102266258800686)) (node (lf 1302559) (lf 58829979639883) (lf 3547567) (lf 1302559)) (node (lf 1384489) (lf 7852433491) (lf 3342675) (lf 1384489))) (node (node (lf 1269903) (lf 102816619602099) (lf 128658297356515) (lf 102264782405656)) (node (lf 10671562903) (lf 103916332548268) (lf 64329148555315) (lf 126456051843126)) (node (lf 18144022470681) (lf 14027432139) (lf 3326245) (lf 18144022470681)) (node (lf 58827831877675) (lf 14564253847) (lf 3408231) (lf 58827831877675))) (node (node (lf 43432789811215) (lf 12416622741) (lf 1612345298024710182) (lf 113260167282716)) (node (lf 7969822186296669536392) (lf 1679561) (lf 8121131123) (lf 15435874371)) (node (lf 88521223381137) (lf 12322848423588720590862) (lf 3359031) (lf 88521223381137)) (node (lf 7315267629) (lf 52233044189267) (lf 3391859) (lf 7315267629))) (node (node (lf 79724190736521) (lf 101167352135830) (lf 1049465172316979368) (lf 15369224222)) (node (lf 120409073885339) (lf 1646665) (lf 208914994790492) (lf 14630715482)) (node (lf 1368103) (lf 14027448465) (lf 3547567) (lf 1368103)) (node (lf 1360113478899384334) (lf 1810525) (lf 3391869) (lf 1360113478899384334)))) (node (node (node (lf 13745036271623) (lf 97318457409680) (lf 14832771233) (lf 119856431841296)) (node (lf 99516339658901) (lf 172627285393450) (lf 892973) (lf 11677769774)) (node (lf 10551960966121102983190) (lf 13893214411) (lf 3424537) (lf 10551960966121102983190)) (node (lf 11879653543) (lf 7852433429) (lf 3473755) (lf 11879653543))) (node (node (lf 1663131) (lf 102266796671155) (lf 827491) (lf 10201374744)) (node (lf 1253401) (lf 3825606689) (lf 1666395641519685682) (lf 12482797626)) (node (lf 2214846489) (lf 15906513101) (lf 3424553) (lf 2214846489)) (node (lf 102816082665643) (lf 14497136790) (lf 3342697) (lf 102816082665643))) (node (node (lf 43433863667727) (lf 9002857885867424759956) (lf 127558852821158) (lf 126454307012636)) (node (lf 32437673631771) (lf 1876173) (lf 8121131093) (lf 119860592590926)) (node (lf 319523) (lf 114363102478534) (lf 3522871) (lf 319523)) (node (lf 12685025453) (lf 12765570287955625001034) (lf 3309941) (lf 12685025453))) (node (node (lf 114908697043081) (lf 3825655861) (lf 58830516477995) (lf 10604183582)) (node (lf 14698373275) (lf 7047094345) (lf 3129438) (lf 15705350250)) (node (lf 30239724199943) (lf 1728595) (lf 3293509) (lf 30239724199943)) (node (lf 96768768688270) (lf 6241755165) (lf 3539325) (lf 96768768688270)))) (node (node (node (lf 110511187435657) (lf 32439284441139) (lf 1712289) (lf 128652524994576)) (node (lf 1237015) (lf 103916399648923) (lf 130307430383788) (lf 133052584837166)) (node (lf 88521357615255) (lf 129207314800843) (lf 3473695) (lf 88521357615255)) (node (lf 12416589993) (lf 14295916693) (lf 3342685) (lf 12416589993))) (node (node (lf 11611021453) (lf 7852171315) (lf 1876195) (lf 133051108442136)) (node (lf 84628054252200188107210772) (lf 175925618933792) (lf 134706483585203) (lf 15369453626)) (node (lf 2214830097) (lf 15906480269) (lf 3359023) (lf 2214830097)) (node (lf 15772000427) (lf 66526426767385) (lf 3285391) (lf 15772000427))) (node (node (lf 13892722831) (lf 1396146674501828630) (lf 1908841) (lf 10603487262)) (node (lf 50029859659795) (lf 56630151028807) (lf 134705476960436) (lf 128656685744206)) (node (lf 10773348927599370633250) (lf 1712209) (lf 3522875) (lf 10773348927599370633250)) (node (lf 8707709976289488486540) (lf 121510733439179) (lf 3408249) (lf 8707709976289488486540))) (node (node (lf 7674638247921714299016) (lf 66524279136281) (lf 1630361895557480490) (lf 13825064995)) (node (lf 121508719730843) (lf 13490512009) (lf 3227907) (lf 1876088)) (node (lf 88859811120682653817520134) (lf 12470512450370236071954) (lf 3359055) (lf 88859811120682653817520134)) (node (lf 3288719401) (lf 14832853149) (lf 3441023) (lf 3288719401)))) (node (node (node (lf 1171597) (lf 63225878470707) (lf 106993846205060452603936802) (lf 86871619387416)) (node (lf 30238650327059) (lf 103366643761306) (lf 202317388120112) (lf 113261912113206)) (node (lf 87971601793166) (lf 1679437) (lf 3195173) (lf 87971601793166)) (node (lf 15637881001) (lf 14832803989) (lf 3162467) (lf 15637881001))) (node (node (lf 112710479126669) (lf 12685058227) (lf 1892455) (lf 95667980976156)) (node (lf 101715094462601) (lf 680003) (lf 134156727763122) (lf 12483231802)) (node (lf 10805829789) (lf 44535523139599) (lf 3522863) (lf 10805829789)) (node (lf 15772115115) (lf 1777865) (lf 3457393) (lf 15772115115))) (node (node (lf 11745353871) (lf 101717107859607) (lf 66527500754985) (lf 10603749406)) (node (lf 102815008792731) (lf 127007486189767) (lf 1693419988130267224) (lf 15369715802)) (node (lf 1482925) (lf 5436448785) (lf 3440961) (lf 1482925)) (node (lf 26941189316623) (lf 120960977617050) (lf 3539321) (lf 26941189316623))) (node (node (lf 3422740499) (lf 8120639529) (lf 129758144512170) (lf 15704342563)) (node (lf 8117414157133615939732) (lf 15638143177) (lf 3350935) (lf 133056611369066)) (node (lf 127005875364007) (lf 16309248211) (lf 3539279) (lf 127005875364007)) (node (lf 3288702993) (lf 995415378645057692) (lf 83572547584016) (lf 3288702993))))) (node (node (node (node (lf 2617368583) (lf 97318524526737) (lf 14832836817) (lf 102264245534736)) (node (lf 15944596496403) (lf 101717040857256) (lf 893035) (lf 11677491246)) (node (lf 18144022454295) (lf 12175328519691929477186) (lf 3383707) (lf 18144022454295)) (node (lf 3825606697) (lf 6241853525) (lf 3178841) (lf 3825606697))) (node (node (lf 1400975) (lf 133602945179827) (lf 133056343867619) (lf 10201096216)) (node (lf 12282175639) (lf 103916332548252) (lf 64329148424243) (lf 128655075131446)) (node (lf 18144022470673) (lf 14832738507) (lf 3211559) (lf 18144022470673)) (node (lf 58827831894059) (lf 14161600663) (lf 3424615) (lf 58827831894059))) (node (node (lf 43433863553039) (lf 16443187381) (lf 128108608413863) (lf 119857237147676)) (node (lf 7969822190145161576584) (lf 1745097) (lf 66528306159701) (lf 15704342595)) (node (lf 10805813401) (lf 12322848423038629232654) (lf 3424567) (lf 10805813401)) (node (lf 11879686315) (lf 52233044189259) (lf 3424627) (lf 11879686315))) (node (node (lf 114908697059469) (lf 101167352037526) (lf 128108407095464) (lf 126454441230366)) (node (lf 12550660251) (lf 5436416071) (lf 25502318700) (lf 15435874405)) (node (lf 30239724216359) (lf 14027432081) (lf 3178821) (lf 30239724216359)) (node (lf 97318524510375) (lf 6241869909) (lf 3416479) (lf 97318524510375)))) (node (node (node (lf 22541666230281) (lf 97318457376912) (lf 1810593) (lf 9664503824)) (node (lf 117108525703317) (lf 172627285393434) (lf 130307900154029) (lf 15369355310)) (node (lf 10551960966121102983182) (lf 129207314784459) (lf 3375389) (lf 10551960966121102983182)) (node (lf 12416524455) (lf 14564368595) (lf 3490139) (lf 12416524455))) (node (node (lf 1663147) (lf 133053122248883) (lf 860261) (lf 15369175064)) (node (lf 48930482233367) (lf 21475295280) (lf 1666395090623021106) (lf 113262180548666)) (node (lf 2214846481) (lf 14027432077) (lf 3162411) (lf 2214846481)) (node (lf 11745468587) (lf 14094483606) (lf 3359083) (lf 11745468587))) (node (node (lf 9961593105863934074886) (lf 1499191) (lf 1044962122311188646) (lf 128653330300956)) (node (lf 50029859676187) (lf 1876181) (lf 8121131061) (lf 13825253454)) (node (lf 352291) (lf 114363102478478) (lf 3359035) (lf 352291)) (node (lf 15906250925) (lf 12765570287955625000986) (lf 3342709) (lf 15906250925))) (node (node (lf 114910844559497) (lf 3825655849) (lf 1630362445917470794) (lf 11677319203)) (node (lf 981886983952629915) (lf 14027399367) (lf 3162371) (lf 16241279077)) (node (lf 56628540203047) (lf 63228026200147) (lf 3342661) (lf 56628540203047)) (node (lf 96768768655502) (lf 12839352759550854397980) (lf 3359103) (lf 96768768655502)))) (node (node (node (lf 110512261243017) (lf 63225610018867) (lf 120960776274080) (lf 133050571571216)) (node (lf 30238247673875) (lf 103916399583387) (lf 7315726385) (lf 11677925422)) (node (lf 88521357582479) (lf 14698537163) (lf 3490079) (lf 88521357582479)) (node (lf 11879653513) (lf 14832836821) (lf 3211615) (lf 11879653513))) (node (node (lf 13758505101) (lf 7852204085) (lf 1908965) (lf 10201530392)) (node (lf 84628054252200188107210760) (lf 175925618933792) (lf 133605898215603) (lf 126456320278586)) (node (lf 2214797329) (lf 8707854109071898132620) (lf 3408175) (lf 2214797329)) (node (lf 12550791339) (lf 1549287205720621080) (lf 3375473) (lf 12550791339))) (node (node (lf 96217938927759) (lf 1396146674501730326) (lf 8121032807) (lf 95668115193886)) (node (lf 50031738740763) (lf 56630151012359) (lf 66528306077785) (lf 133054732320846)) (node (lf 1417385) (lf 5436465229) (lf 3350935) (lf 1417385)) (node (lf 1433647) (lf 121510733439131) (lf 3424633) (lf 1433647))) (node (node (lf 7674638256168252850316) (lf 3825639449) (lf 130307900334283) (lf 14630469667)) (node (lf 121508719730837) (lf 14564335817) (lf 3260675) (lf 128658296356966)) (node (lf 100617059377319) (lf 14698586323) (lf 3408207) (lf 100617059377319)) (node (lf 3288719377) (lf 121510733455517) (lf 3473791) (lf 3288719377)))) (node (node (node (lf 1269901) (lf 63225878437907) (lf 106994141352965631956762658) (lf 10200834072)) (node (lf 30238650327047) (lf 102816283967642) (lf 202317387923504) (lf 119858981978166)) (node (lf 87971601760398) (lf 6241755211) (lf 3227941) (lf 87971601760398)) (node (lf 15637749897) (lf 16443416725) (lf 3309923) (lf 15637749897))) (node (node (lf 1171471) (lf 12148170901) (lf 1612345848116297798) (lf 100066027552796)) (node (lf 119307280490633) (lf 811075) (lf 1099011914909499570) (lf 13825065027)) (node (lf 88521357598865) (lf 43435743043599) (lf 3162419) (lf 88521357598865)) (node (lf 1417261) (lf 1777817) (lf 3482023) (lf 1417261))) (node (node (lf 13892837519) (lf 100617327796375) (lf 8121032777) (lf 113260301500446)) (node (lf 120407194837147) (lf 15503794375) (lf 1693419988130267192) (lf 126458467762266)) (node (lf 1876141) (lf 5436416017) (lf 3473729) (lf 1876141)) (node (lf 25841409253391) (lf 120960977551514) (lf 3187075) (lf 25841409253391))) (node (node (lf 5570224147) (lf 8120639513) (lf 129758144315562) (lf 16241279011)) (node (lf 8117414157133615939724) (lf 15638012041) (lf 3449251) (lf 15704457322)) (node (lf 100067236446375) (lf 133055538430163) (lf 3162451) (lf 100067236446375)) (node (lf 401453) (lf 6376087631) (lf 85771570872336) (lf 401453))))) (node (node (node (node (lf 4764917767) (lf 97318524493969) (lf 1810649) (lf 9664225296)) (node (lf 29139004497941) (lf 101716906541208) (lf 7315742797) (lf 113261375242286)) (node (lf 18144022421519) (lf 120410416455883) (lf 3244303) (lf 18144022421519)) (node (lf 7046897705) (lf 7852466261) (lf 3359067) (lf 7046897705))) (node (node (lf 1663119) (lf 133603213615283) (lf 133056612303075) (lf 113259898847256)) (node (lf 12282224791) (lf 103916332482716) (lf 1666395641519816786) (lf 133053121708086)) (node (lf 2214846493) (lf 15906480331) (lf 3309863) (lf 2214846493)) (node (lf 10994520702001000833058) (lf 14497235142) (lf 3457383) (lf 10994520702001000833058))) (node (node (lf 25840603750407) (lf 12685058197) (lf 127008828350631) (lf 10469810204)) (node (lf 7969822190145161560200) (lf 1876169) (lf 66528306159669) (lf 16241279043)) (node (lf 10805813393) (lf 114912858300615) (lf 3473719) (lf 10805813393)) (node (lf 12684992683) (lf 51133398278219) (lf 3473779) (lf 12684992683))) (node (node (lf 97316511015049) (lf 100617260679318) (lf 1925227) (lf 128653464518686)) (node (lf 14698143899) (lf 7047028807) (lf 25502318684) (lf 15436914790)) (node (lf 56628003282983) (lf 14027399313) (lf 3195205) (lf 56628003282983)) (node (lf 97318524477583) (lf 6241869853) (lf 3441021) (lf 97318524477583)))) (node (node (node (lf 40133852274697) (lf 97318323159184) (lf 1777873) (lf 15369109520)) (node (lf 116560313385109) (lf 172627285327898) (lf 130307833233612) (lf 126455514972206)) (node (lf 10551960966121102950414) (lf 14698520779) (lf 3359007) (lf 10551960966121102950414)) (node (lf 11342766217) (lf 14832804051) (lf 3539291) (lf 11342766217))) (node (node (lf 909820593553129612) (lf 133053390684339) (lf 893029) (lf 126454038577176)) (node (lf 48932092911641) (lf 21475295264) (lf 134706483716307) (lf 119859250413626)) (node (lf 18143888220177) (lf 15906611405) (lf 3244331) (lf 18143888220177)) (node (lf 129204361732267) (lf 1777753) (lf 3391851) (lf 129204361732267))) (node (node (lf 10671497359) (lf 31339772796951) (lf 127558852591782) (lf 133051376877596)) (node (lf 50029725442067) (lf 125358554317000) (lf 112434528969722038816768052) (lf 15369617486)) (node (lf 417827) (lf 114363102445710) (lf 3391803) (lf 417827)) (node (lf 15906349229) (lf 12765570287955624935450) (lf 3252619) (lf 15906349229))) (node (node (lf 6493974569610265067656) (lf 3825655833) (lf 1630362445917470762) (lf 12214255651)) (node (lf 10478164982626875818004) (lf 14564270279) (lf 3187075) (lf 16242221170)) (node (lf 56628540137479) (lf 63228026183699) (lf 3211591) (lf 56628540137479)) (node (lf 96218677297294) (lf 14832853205) (lf 3383707) (lf 96218677297294)))) (node (node (node (lf 109962438246537) (lf 32439150206995) (lf 1859683) (lf 9664659472)) (node (lf 30238650343447) (lf 103366643826858) (lf 7047094321) (lf 102266795671606)) (node (lf 720663361889681550) (lf 15772278987) (lf 3522847) (lf 720663361889681550)) (node (lf 15637815465) (lf 16443449557) (lf 3318163) (lf 15637815465))) (node (node (lf 13758603405) (lf 11363716797751741530132) (lf 1941733) (lf 86871887822876)) (node (lf 101715094462613) (lf 581699) (lf 134156727894226) (lf 128655343566906)) (node (lf 88521357631641) (lf 1695823) (lf 3440943) (lf 88521357631641)) (node (lf 129205167055019) (lf 1777877) (lf 3408241) (lf 129205167055019))) (node (node (lf 113810124972175) (lf 1396146124410372118) (lf 7047274569) (lf 100066161770526)) (node (lf 50031738707987) (lf 12027628456416746422278) (lf 66528306077753) (lf 13825409102)) (node (lf 1482921) (lf 5436465225) (lf 3375425) (lf 1482921)) (node (lf 26941189349415) (lf 121510733373595) (lf 3449251) (lf 26941189349415))) (node (node (lf 7674638256168252833928) (lf 8120639541) (lf 130307900137643) (lf 1876003)) (node (lf 6936696433977169445004) (lf 15638077641) (lf 3293443) (lf 133056342933606)) (node (lf 127005338443943) (lf 16309199059) (lf 3457359) (lf 127005338443943)) (node (lf 401455) (lf 14832803997) (lf 3506559) (lf 401455)))) (node (node (node (lf 1400973) (lf 92484965266054652776169490) (lf 106994141370980030466244642) (lf 95667712540696)) (node (lf 10256632912558071889926) (lf 103916399665309) (lf 202317119488048) (lf 12214640694)) (node (lf 87421510402190) (lf 6241787981) (lf 3260709) (lf 87421510402190)) (node (lf 1400875) (lf 14564352199) (lf 3342691) (lf 1400875))) (node (node (lf 43431850270727) (lf 16443154611) (lf 1612345848116297766) (lf 102265050841116)) (node (lf 7969714099905612644488) (lf 630857) (lf 133605831098546) (lf 14630469699)) (node (lf 10805829785) (lf 12322848423588720623686) (lf 3277107) (lf 10805829785)) (node (lf 3288703019) (lf 14564270233) (lf 3539313) (lf 3288703019))) (node (node (lf 13892968591) (lf 828762948696850582) (lf 8121032745) (lf 119857371365406)) (node (lf 12550643867) (lf 15503843527) (lf 1693419988130136120) (lf 128657491050586)) (node (lf 1876149) (lf 14027448525) (lf 3506497) (lf 1876149)) (node (lf 1360113478899417126) (lf 990912328639266970) (lf 3219847) (lf 1360113478899417126))) (node (node (lf 3422773267) (lf 66524279021593) (lf 1062978719843958954) (lf 983075)) (node (lf 8117414155484147122316) (lf 1663051) (lf 3482023) (lf 16241328242)) (node (lf 126455515512999) (lf 1744981) (lf 3195219) (lf 126455515512999)) (node (lf 3288670225) (lf 6376087583) (lf 86871082516496) (lf 3288670225))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1802380c37b074d 0x10f2381c20303ee 0xea2382c2b7057a 0x10fa259c2630966) (w 0xb3a383c14b02a2 0x1c0c24f470985ea 0x1c362f785a08e17 0x155c287c5ef0a1d)) (q (w 0x1c462eb85368e1f 0x42a389c5ef0aad 0x941a6471581aa 0x158628185608e2f) (w 0x156c38cc5d70ba9 0x17542eb85b88e37 0x1c7610182b28bab 0xb3a38fc4210891))) (q (q (w 0x17bc2994721877e 0x1c9622a84da8e47 0x14042fbc5f709d5 0x1ca608787278a2a) (w 0x1cae28285ed09d5 0x17bc2f6472d8ba2 0x1cc638685d08e5f 0x1cce22a8725087a)) (q (w 0x148239ac5ef0a99 0xb040a9856b0b2e 0x1ce639684de8e6f 0x110c39dc4ff0b4d) (w 0x1cfe0c682628e7b 0x14ca397c72f0ba1 0xc4c1ec45338e26 0x1d0e13482628e83)))) (q (q (q (w 0xf623a2c19108c9 0xc8c384474786f6 0x16d23a4c34f0e13 0x1d362f6874b8bde) (w 0x1d3e22a84eb093e 0x145a3a8c027069d 0x6dc0f745178a06 0x1d5611482628ea7)) (q (w 0xaca3abc7230b69 0x6dc32c475983ee 0x24c131475b8caa 0x1d7e06a810c8ebb) (w 0x14c00d820d03a5 0xd423b0c02500be 0x1d840b047498e92 0x1c2e22a870a8ec3))) (q (q (w 0x127a3b1c1a503c1 0xd8c1a744d989b2 0x1d9e0a0811c8ecb 0x88428c85dd0a79) (w 0x29c08f422182a6 0x1da613882508a7b 0xddc1d48397096d 0x1db612284d28ed7)) (q (w 0xeaa3b7c4cd09c9 0x16823b8c2ed05ea 0x1dce24c874b8e96 0x115427085d50935) (w 0x9c23e4775890a 0x1cd42ab477783d6 0x13fc29c81e28ef3 0x1df608785130ef7))))) (q (q (q (q (w 0xb042c885cf0ad1 0x5ec225456987da 0xac4387810e8b23 0x1e0605181188eff) (w 0x46a3c1c0a30239 0x16c340478580c2 0x1e2628285e08f0f 0x15e22bbc5bd0aed)) (q (w 0x13f42a245798b32 0x178c2f2855889fb 0x161a3c6c2b10f17 0x17942a7478f8bde) (w 0x1aba3c9c5110f23 0x1e023cac0df01c2 0x1e3c2f04137826e 0x1e6627d856c8f2f))) (q (q (w 0xd2a3cdc361059d 0xfc43cd479d85be 0x1e7e2f984ea8f37 0x14e2390c3b90e41) (w 0x1dec2ae47a189fe 0x1e8e1af82ce8ef7 0x137a2a1c5ef0a85 0x150c2ab47a58e36)) (q (w 0xa323d4c2550f4f 0x14042a447ab8422 0x17d22a4c51504ae 0x13ac29c87ad8b7a) (w 0x14ea3d7c1e30a73 0x6b40f5453b8a06 0x1ec60bd8266835b 0x14523d9c5e50bc5)))) (q (q (q (w 0x153414645018a02 0xac428ac5570a0a 0x1ed6030811e8a9b 0x3943dbc05d0235) (w 0x1eee03081ea8f73 0x148a3dec5650581 0x7ba27dc15309f6 0x8c0f7452380be)) (q (w 0x6ac14d829704b2 0x1f0618a83dc8f7f 0x12e23e1c05b0235 0x1f1e21987c58872) (w 0xa5a3e4c3a506a1 0x47a3e5c2990052 0x6dc23e47cd80b6 0x1f46210847a8f9f))) (q (q (w 0x15ca3e9c77b0561 0x17942c445738bde 0x1f5e21084be8fab 0x144a3ecc2df069d) (w 0x1c442a247db8aee 0xd3c013834a8a8b 0x1a1c20086548e23 0x1f7e18a83d88fbb)) (q (w 0x7ba3f0c17b089d 0x1c4c2f647e382f6 0x1b8a389c4eb0562 0x11023f2c66b07fe) (w 0x100436b47e788aa 0x1d2c24f47e98cd6 0x19a420c86668fd7 0x8f611e80908fdb)))))) (q (q (q (q (q (w 0x1fbe2198439096d 0x17c3f8c1b503d5 0x1fd627f85ba8fe7 0x1fde015847d084d) (w 0x1fe60e381cf08f9 0x1fee21b832b0925 0x17442d6c5ef0b59 0x1ffe0d2828e8ffb)) (q (w 0x1dee0fa877b0565 0x1712400c7570935 0x9403745c58bae 0x17bc2e04803803e) (w 0xa12403c557100b 0xaba404c15502b6 0x2036273880b8f16 0x17823bdc16d0ef5))) (q (q (w 0x20142da480f8b5a 0x17063c485c09023 0x90414c478989ce 0x1ecc2e948138472) (w 0x205e26e84e3102b 0x13b228ac515055d 0x428c88198bba 0x6860d0881b82a6)) (q (w 0x170a40ec4c30cd5 0x20142e8481f8bca 0x110e0b184429043 0x168e2e185e50b45) (w 0x1bf22e1c5570561 0x14cc158482384e2 0x84412f482583c2 0x13b4000425f82c6)))) (q (q (q (w 0x130c25544ed89de 0x14d62f2853489df 0x9c431a48278a9e 0x9c4340482984de) (w 0x140e28185529057 0x1782212c4330849 0xac240482d8e6a 0x9c240482f8052)) (q (w 0x11542704831804a 0x16ec27f855c9067 0x12742ddc2b309ff 0x20de10d84ac906b) (w 0x20e615787a704a5 0x7aa2d8c5bd0b61 0x7aa41dc1c70396 0x86c146483d8316))) (q (q (w 0x21062f285ae907f 0x782421c5030515 0x14d42d747578eae 0x15f62ee857c8a6b) (w 0x16be16083710aca 0x13a23cdc3ef0f35 0xedc1674845890a 0x211e1d683a905b2)) (q (w 0x21261dd82d90755 0x1272425c37b07c1 0x175c2d2484d890a 0x200640081e2909f) (w 0x5fa428c4110231 0xb7c1a8473f8e7e 0x21561f883dc90a7 0xb3a42bc0230699))))) (q (q (q (q (w 0xfc41ec485987e2 0x21761ca82ce90b7 0xf6a42fc0610699 0x56c1074861864a) (w 0xedc1dd82ce90c7 0x9542a281de90cb 0x219e0aa82868a8b 0x1c0a434c38f059d)) (q (w 0xfbc42c486b80ae 0x21be206811890db 0x82e10681550415 0x46a106c2110539) (w 0xf840138871881a 0xd1c1d3487381ce 0x21de209811a90eb 0xd322a1c5430b69))) (q (q (w 0x21ee43888798056 0x1e8a43ec5b108e1 0x6340bf47a386c2 0x220639f826690ff) (w 0x220e36783fd0db5 0x1414442c5e109d1 0x440c85648a0b 0x3c00585658582)) (q (w 0x2cc05a8089010a 0x86440d400f825e 0x1fac21f40858426 0x134a044c45502da) (w 0xff437140b38492 0xff434d40b58dae 0xff431442198d3a 0x8a413347eb8c4e)))) (q (q (q (w 0x221e114829c9033 0x2226340826f0c3d 0x2224137816d0c5d 0x13a2444c25304ae) (w 0x2236242888b87ce 0x223e02781410235 0xd42211c4330845 0x17408e48918056)) (q (w 0x22561bd83a89127 0xaca44bc399096d 0x1c0a3d3c2530f4e 0xf8244cc1f103d6) (w 0x8a425f486190c2 0x227622384249137 0x1ce244fc5e50a21 0x1f542f847398986))) (q (q (w 0xc0618085649143 0x159617b82ed089d 0x228e1ed802b07b1 0x161a3d2c7a5055d) (w 0x161e1e585058a0a 0x62452c48508d9 0x227c2c448a785e6 0xc0c06683ce8b13)) (q (w 0x8fc1248296913f 0x22ae065810a9153 0x4962fd81250c31 0x7ba456c2df0759) (w 0xac42b483d907a 0x22be0cc801690af 0x22c630f827d09c1 0x12e209ec13d0239))))))) (q (q (q (q (q (q (w 0x84425d48b38452 0x221a45bc4c1116b 0x62c0bf48b98376 0x22f639387149177) (w 0x17c245fc5f109d5 0x13ac2f1c5e30bca 0xb02460c4e30be3 0x30430f456d8ada)) (q (w 0x23162f084e49187 0xa1c24084b104c1 0x124c0aa81b302fe 0x13441cb83a9014a) (w 0x169a0d9c2c90d1a 0x115421e84eb0f5a 0xb4432a83ff0f5b 0x219442383a7014e))) (q (q (w 0x187a463c68f0d1a 0x105c46348c9814a 0xb2434a81b3096e 0x174441584dc8367) (w 0x10f42d088c78bde 0x11540e48481082e 0xe5c1d382d10926 0x1a3c164868d0982)) (q (w 0x10f439884e09197 0x47a398c68f08aa 0x1e2c27448cd80ba 0x23462fa84ea919f) (w 0xffc3d6c7ad0d1d 0x1dcc21e48d38caa 0xd341a984550ee7 0xe9c16888d300ba)))) (q (q (q (w 0x232c25b841710ca 0x120c34681b30d2a 0x6ce344868f0592 0xb243468865074d) (w 0x234e09081189197 0x235627585e309d1 0x17e246bc3e70c75 0xa4627582910a06)) (q (w 0x6ce0d982e11195 0x6ce0d983ef07b1 0x232e1d3831705c1 0x6cc23a84b7072e) (w 0x1c942ea84988367 0x17562b082ae88eb 0x152a46cc1210235 0x94c2fc854b8ac6))) (q (q (w 0x178c27248db89d6 0x9740be45e389d6 0x237621084650896 0xea446e81550925) (w 0x12fc1cb868d0592 0x6ce0d98421096e 0x120246ec54b04ad 0xe9a46fc34d004a)) (q (w 0xebc1d348e185c2 0x23962f288be91c7 0x13ac1ff886b0ca9 0x16f42da85f50936) (w 0x10f42d085a70bde 0x120420b869508aa 0xd34168868f004a 0xebc1d445a18696))))) (q (q (q (q (w 0x24c2f785d109c2 0x20ac27588db0bda 0x3f22d3c4550d02 0x35431d86550272) (w 0xa3438183e70192 0x17842a9849b09d2 0x17e42f785630b6a 0x1a0c15184eb0bda)) (q (w 0x11542d382250452 0x1a3c19982110d2a 0x12342d0868707fa 0xb3c193832f0656) (w 0x123624181b30d1a 0x130427588c70bd9 0x1cb4392455388aa 0x154c0bf82608ac7))) (q (q (w 0x1a543b684d302ae 0x1a1c1fe848d0976 0xcac19384830b42 0x1a340d982cf0d1e) (w 0x9840ab817e891b 0x12341ec86888aa7 0x6cc167832f064e 0x8fc269448d8d1a)) (q (w 0x10842d0c4b7097e 0x1a340d9848d0b4f 0x12361bb82ce8367 0xffc2dec74d09d5) (w 0x17438186550936 0x13822fac34d00a6 0x187c13e872d8e5a 0x187a3a6c3af077a)))) (q (q (q (w 0xb841d5486b8292 0x235a473c0a7118f 0x126c3818885028e 0x13ac2f685ef0b6a) (w 0x1a1c1fe874d082a 0x11541bd86890bea 0xc9c197832b0d1e 0x123434a81b30906)) (q (w 0x10f22fac1b30d1a 0x64c132474d88aa 0x235e0bc844a910b 0x23a6240802907b9) (w 0xde41678327065e 0x1d1422848eb8d12 0x23942a747458892 0x354472c28f0a9f))) (q (q (w 0xa4341811f0caa 0x12040cf80250376 0xb3c343832707fa 0x1a341bb82df074a) (w 0x10843a284210366 0x1a34475868d0bea 0x6ce2fa84210366 0x1a242fac30d10b5)) (q (w 0x118e0c884628d07 0xb0242dc0d5079d 0x9f430f456b8ad6 0x23b61ff84ea91d7) (w 0xc241af871708f9 0x23b439784e08e2f 0x105c25b472f84e6 0x1a5413e873091df)))))) (q (q (q (q (q (w 0x1cc634685a1082e 0x5c416087990a51 0x138421f84cb04fe 0x175c2e885a50e4a) (w 0x23b42f685f30bde 0x19b434286550e5e 0x105c34a84550d16 0x1cb213fc68d0b42)) (q (w 0x9fc053868104e6 0xb4416982d5075a 0x1a5422a83fd0e62 0xef430f86830d1e) (w 0x1c5c34388e1075e 0x1a34167831b0366 0x9f409882ae84ff 0x16362cc858c8a53))) (q (q (w 0x11e22ccc0eb07c1 0x2382258c4b11196 0x23822d2c3d90626 0xb423c45ed876e) (w 0xa322f9c47b0bdf 0x105c3d6454f8a9e 0x12fa38bc4b70d07 0xb4438b84b10d06)) (q (w 0x9fc0d983b7074e 0x1d3434744b18d2a 0x20ac13e88c88d07 0x1c6e38d82ae8e2f) (w 0x16961db83ef0b49 0xa401288770699 0x232c1ff847d0caa 0x17b41db85a50d12)))) (q (q (q (w 0x9fe13f81b30962 0x12c627588a10799 0x17ba2d2c2df074d 0x9fc2f7c7d10842) (w 0x58c21f427f8366 0x1cc6011811c8e5f 0xd0a3ccc0430219 0xd8c385487785a2)) (q (w 0x63c00c48a186a6 0x1db621c876c9193 0x1192269c43909a5 0x10dc2494465886a) (w 0x123e21b848e8927 0x2ca248c4370921 0x5340d440b38732 0xc1615c83048353))) (q (q (w 0x133a230c42d08c1 0x53c10f44cf8862 0x5c60a58170843f 0xdca1b8c2bb06e1) (w 0x5340d343738576 0x52e0a58172834f 0x10720b9c2b705ad 0x54420d42d782a2)) (q (w 0x10760a8841e8837 0x88220fc3ff0e29 0x17443d4221829e 0x6860a681a08e2b) (w 0x2180c2b90601 0x13e400044f789ee 0x13c6278800089f3 0x2279c4f30001))))) (q (q (q (q (w 0x14640a9400189ea 0x146628d815289eb 0x54a28dc51d02a5 0x14840a9451d8a3e) (w 0x626295818882a7 0xb0211bc541046d 0x165420142c18ace 0x13ae2fc84ea8807)) (q (w 0x142a11bc5e5046d 0x175c0c4450b8bae 0x147e2ee859a8313 0x15fa290c5dd0a59) (w 0x177c278452b8bbe 0x14662ef851889e3 0x13ca160c5df0581 0x173c28d44f38b9e))) (q (q (w 0x62d980008a37 0x15c228ec5b30a39 0x165c27b452d8b2e 0x15062cb856a89ef) (w 0xb5a27cc55509f1 0xaf420d42d7857a 0x107615e841c8837 0x106a16bc42b05ad)) (q (w 0x10ac20e441b8856 0x109e2198426883b 0x1fda059c4390165 0x1a3424645558052) (w 0x1741a6448d84fe 0x1a1c32a835f0612 0x1c2a2b3c3fd07fe 0x11e22b5c35306ca)))) (q (q (q (w 0xc02188c4b50622 0xf2c1e6863b019e 0x19b434583e307f2 0x105409082ae819f) (w 0x138426e8387019e 0xb4c16a83ab0e2e 0x12e420b87ad05a2 0x1f5422a836b0622)) (q (w 0x1c642758561117e 0x23443fa856b0f3e 0x22c2067c68f0ace 0xd2a2b8c3af077a) (w 0xc243d6857f85a2 0x33c25c8687082e 0x1e7c38c85710622 0x23443fa856b08aa))) (q (q (w 0x20aa067c5670d1e 0x1db426e87170966 0x1c642b880cf0982 0x1a3c34a84550f3e) (w 0x9fc2b381b30592 0x9fc1bd8689091a 0x33c0d985ee819f 0x6ce068828c819f)) (q (w 0x222213fc7b309c9 0x137434085db0a96 0x24c38b80a70146 0x178c1ff876b0caa) (w 0x8442608455090a 0x108c25f84b70d2a 0x1a2434682cf0d1e 0xb3c1bb80cf0d22)))))))) (q (q (q (q (q (q (q (w 0xfbc45143118d1a 0x1a34167831106f2 0x12ce13e82ae8623 0x155a2b3c27d0565) (w 0x16f424e45718e56 0x165e1d082628b2b 0x20ac38b816304c9 0xb94270844104d2)) (q (w 0x80427d856d05d2 0x132c24c849b03fa 0x16d42e8873b099a 0x1a2c39588d10bc6) (w 0x166e22a866d0d0a 0xd7c02e830b0699 0xff41ff86870caa 0x1a2434a84850b36))) (q (q (w 0xc6c06786910d1e 0xc3c1ee459b8622 0x166c1bd85a08b67 0x108c34683110592) (w 0xe3c44b4311819e 0x12e41c884be8b37 0x173e2d286868723 0x1a4445285b111a1)) (q (w 0xddc45186888baf 0x16922eec68707fa 0x17961bb85df876e 0xc0c274880f1149) (w 0xfbc2cd8689082e 0x178a2fcc48507c6 0x1dae20b84b70982 0x228c34483030bae)))) (q (q (q (w 0xb3c34385f9090a 0xddc06786910d1a 0xac23d6c68d059e 0x17943d647f78e06) (w 0x179634682cf0622 0x1a4434385f90bb9 0x33c2f283770bbe 0x177634682cf0622)) (q (w 0x3442748797079d 0xb443a245df87ce 0x175c2bc8417067e 0x227a2f2c68d0bee) (w 0xdac47745f987ce 0x20ae3fa849c8f5b 0x11b416884170e89 0x16d42b985ad067e))) (q (q (w 0xd4c1b28703093a 0xd7c02e87d890f7 0x16b420b846c8fb3 0x13a41b585e10b42) (w 0xb2434683e30b0e 0xf9c282889e9113 0xd6441a45058c76 0x187c300870304fa)) (q (w 0x20d60908145028e 0x17ac0a085610fed 0x14141f384e90caa 0x105409088350c76) (w 0x1a54242887b1112 0x1774188868d0606 0x1c42282c0cf0d22 0x233c158483585be))))) (q (q (q (q (w 0x1a1c1af883490f7 0x14162ee83110a0a 0x222607e8247011d 0x9243e5489781f2) (w 0x22c62b882b2913f 0xbfc181879d0d0d 0x1dac1cf87449197 0x121434685d7082e)) (q (w 0x1dae34888cb0d22 0x1daa465c037112d 0x33c2828311081e 0x1dae1b584ba8a0b) (w 0x23b62298163089d 0x2352477c1a30e6d 0x8443a148d5890a 0x165624285948e87))) (q (q (w 0x4ac31d80dd0ca9 0x37613e82af0262 0x168417f84170bad 0x33c346837b07b2) (w 0x141434483f10592 0x1f6432a40cf8bba 0x1a241fe83ff0d0e 0x175e18783d88a0b)) (q (w 0x14141f887d986f6 0x33e18885dd019e 0xc462fb85010215 0xb5601f82d50685) (w 0xf341e7836f0601 0xb4419f430187fa 0x14162f884e686df 0x23c626185dd87c6)))) (q (q (q (w 0x1952479c0cf0d26 0x23cc2f683ff0e2a 0xb3c1f78689071e 0x23ce20486950d1a) (w 0x33c34988f10d29 0x1a241fe85ce91e3 0x23d624185f28b9f 0xe5447985cf11e1)) (q (w 0x1a3416783ef071e 0x12141818586872b 0x23c62b882ae8b0f 0x23ce2f585610569) (w 0x139c0d984a50799 0xf9c3c684e68367 0xdbc1d344a58986 0x13921b7c36b078e))) (q (q (w 0x105c2f988f78906 0xdbc27348f9894e 0x178440f857911f2 0x1a1c39588bf0bee) (w 0xd4c06786930986 0x12921b7c395082a 0x72424948f98266 0x11e447ec48111f7)) (q (w 0x16941a3842511ff 0x9f44614901874e 0xab2461c2690e2e 0x24041c988c30ae2) (w 0x10541b783630e06 0x33c1ca868d059e 0x12cc30f436f8d2a 0x1c0c2f581490ac2)))))) (q (q (q (q (q (w 0x130c1f384a509ce 0x9f445844a58242 0x51c0a287030c3e 0xdbc09084a50c76) (w 0xdbe06786930d2a 0x1792259c0930755 0x130c2f145e58606 0x121434a80cf0d26)) (q (w 0x1d721b7c36f0d22 0xedc1b748c38422 0x22921b7c68d059e 0x130c20c87250ffa) (w 0x3762b880dc8ffb 0xb3c480c3751145 0x178a481c3950d1a 0x1a22482c691090a))) (q (q (w 0x1a421b7c36f1206 0x228420c834d062e 0x176438687f50d06 0x130c02e84dd0ba2) (w 0xe9c1d482d10e2e 0x19542e7868f08aa 0x1a241fe868707fe 0x1a0e09f87828b9f)) (q (w 0x46c08e83a51121 0x129431d471780ba 0x19542e787170276 0x1a241fe83ff0d0e) (w 0xdbc1db86931202 0xe5434682cf019e 0x122439b436f8d2a 0x16f424c43958916)))) (q (q (q (w 0x173e2428498894b 0xea238bc31311fd 0x3440d9478386d6 0x13fc24f41b387ce) (w 0x2232450c2b31123 0x2244158478d8f1a 0x3341f383cc911b 0x1c0c2b3861e9123)) (q (w 0x159e0a38121028a 0xf2a47fc0a30751 0x15842bd490386d6 0x127c0c284dc920f) (w 0x1214271490988be 0x24361be83a69217 0xdca487c4170951 0x28c1d549118b02))) (q (q (w 0x245621084789227 0x245e1cb8377096d 0x243a48cc0a50755 0x9c1ee490f8422) (w 0xdc248ec11b1237 0x247e25484a70106 0x3841ee4921900a 0x24961bd88a29247)) (q (w 0xc1419f49278d26 0x248e18c8922860b 0x11b2494c2d10755 0x16aa18ec321063a) (w 0xb741d3432189f6 0x242e261890a8b57 0xf72495c0e11095 0x24be075892d8632))))) (q (q (q (q (w 0x112a498c23d0185 0x154a499c45105e2 0x134a2a9c4d30eda 0x24c1d649358492) (w 0x8b611d822c926f 0xa6a49cc29d0536 0x155c159493b81be 0x12ec06487aa927b)) (q (w 0x9ec15647ab87b6 0xbfc481493f8402 0x23ae47587389207 0x1fda294c5290c75) (w 0x1fde300863b0266 0x14a63fb852910d5 0x127438f84850d21 0xbb438587030d1e))) (q (q (w 0x33c1a9836705ee 0x132c49f83948fef 0x21ae27484e7099a 0x1052294c5670a51) (w 0x12624a0c2fb05ee 0x10524a1c3550912 0x105c1de84790656 0xdac06e84a70c3e)) (q (w 0x130c18685f507ba 0x129a06ec79f0b8a 0x1a3c1b58449082e 0xd9c176870b074e) (w 0x21944a0841506a6 0x1fd429480dd06de 0x1e7c46885610b8a 0x1a4c261868d09d6)))) (q (q (q (w 0xef447540dd8d2a 0x121427248eb875e 0x130c06e89049283 0x130c2ee86950d26) (w 0xc0206ec6950d26 0xfc1b683c9078e 0xd0c19f845d094e 0x11e4168849f082e)) (q (w 0xc8c48686010e06 0x1a2c16483650656 0xd4c34486930cda 0xb14176890c807f) (w 0x1a3c2f286908603 0xc041b7856b007e 0x1fd4294841506a6 0x15842e287d50af2))) (q (q (w 0x22fc2fb88d111d6 0x1a4c26184eb0f3e 0xfe06e86890d2a 0x37616282dd1219) (w 0x1a4c26185dd007d 0x16f43fb403f8d2a 0x10542b8852886db 0xeec34a836d0a53)) (q (w 0x21aa1b6c03f019e 0x13ac45f85610f66 0x19b4342868b0ad7 0x33c34a83e305c6) (w 0x1f2a01fc03f06da 0x8a4130436d8452 0x17761dd80ce8b7b 0x11e4240832f11f5))))))) (q (q (q (q (q (q (w 0x146c29781a88bcb 0x14be073892c8a37 0x8ba300c17d0895 0x19b613382650472) (w 0x47c1d5803d10ed 0x1c261c687088d17 0x69e27a8521034d 0x1fde3cf85c5094d)) (q (w 0xdba43bc0110189 0xa6247dc2c50592 0x734039492d8452 0x15fe17f857e928b) (w 0xd424a3c2df0891 0x92414c494980a6 0x252e18b879c8533 0x253616282d91219))) (q (q (w 0xf7246fc31711bd 0x2546189894f90ae 0x139a4a9c3150f39 0xb042b749558986) (w 0x7f410084fa8583 0x116c0b4843e8adf 0x255e118822088b7 0x20d24acc17f04c9)) (q (w 0x1ecc274495b86a6 0x15042e584ce92bb 0x257e18b834c8b97 0x1cfe114873f1031) (w 0xd2a4b0c39f0695 0xc2c3ce49638612 0x16841cf871092cb 0xac08d49678846)))) (q (q (q (w 0x1c424b5c35112d3 0xc94434496d85b2 0x87e29f821e90d3 0x1d1229fc21b1071) (w 0x244a4b7c44905f6 0xb7c3b249138e42 0x17762ee869292e3 0x1a524b9c4c30f49)) (q (w 0x25341b748eb91d6 0x1284475841507f2 0xfc34388fb0f46 0x25b406749758d1a) (w 0x23ec3d189750d26 0x25d6346803f0d0e 0x1a544ba85710acd 0x159c47584148ae3))) (q (q (w 0x23ec3d1872b0aae 0x1a54346803f0d0e 0x159e2b883f3124e 0x15c61a583d3074d) (w 0x18ec34483e70a09 0x141634a84c30ace 0x17941b782db0849 0x254418983f10696)) (q (w 0x1a542618505120a 0x1a1c47d87a30942 0x177416dc68d007e 0x1e8c1fd85288627) (w 0x1a3401f868711f6 0xb6c34980cf0586 0xdbe18985670d2a 0xdbc282c2d90e01))))) (q (q (q (q (w 0x33c01f86870626 0xe9a01fc2db0d26 0x28408e42db85b2 0x58c20b843e8627) (w 0x1334265839486df 0x159e06883cc8a53 0x124a2eec4210e89 0x46a475c4d302b6)) (q (w 0x1e1c0f5490581b2 0x249e0f881f70d02 0x139a4a8c1b908f9 0x13c482497587c6) (w 0x121423e86a492ef 0xef41d549798906 0x25f62b082b092f7 0x12724bfc27d0d51))) (q (q (w 0x9c34d897906b2 0x1e04310498180ba 0x16fc4be8121026a 0x223c30180251302) (w 0x18824c0c1f70046 0x6dc14e49838146 0x1e1e4c08786930b 0x260a4c0c4210901)) (q (w 0x17ac2b082b10262 0x1a741f3897909d2 0xa401580e70c7a 0xa4493498381b2) (w 0x1e1c30187671306 0x117422f8394924f 0xac4bc887a9307 0xf9c49382030052)))) (q (q (q (w 0x36431e80e70d3a 0x364099863c90f7 0x127243dc92710f6 0x6ec14e49278912) (w 0x13e410b869712f3 0x2c411b800b0422 0x127c26a8983010e 0xecc1d8856d093a)) (q (w 0x21343528927001e 0x24c34f866f0d32 0x1fd42ad850b0ab2 0x1aa413e82b50aba) (w 0x180c101813f0c42 0x4ec31e81210282 0x1e1c43d811f0236 0x1a943c6869c8017))) (q (q (w 0x1a6c1a6895f062a 0x18f4101800b06b2 0x504209813b0c06 0x1e1c43d811b0242) (w 0x3e27f884c8017 0x17c1a640b18562 0xa8414f8160842f 0x13e613b82ae856b)) (q (w 0x13fe157823509cd 0xb3a285c0d309ed 0xa723c3c3f907ee 0x58243dc29b0476) (w 0x6dc14d49278d42 0x245e2108916930f 0x7ba4c4c05f06a1 0x6e44c5c83d0302)))))) (q (q (q (q (q (w 0x263e250889c931b 0x46a4c8c00b0cad 0x65445349938276 0x23f2453c07100ea) (w 0x229247ec9150842 0x5dc0f447ad8f5a 0x1ffc4168844932b 0x20b6029834c8fff)) (q (w 0x12624cbc84f087d 0x168c25348119022 0x2666241849c8b47 0x126c21f81d708dd) (w 0x266e3fa873b0b62 0x1d5e42681a50ead 0xaa241cc26f1071 0x267e0e5899d8476))) (q (q (w 0xaca3d3c26f0f4d 0x8fc11549a18f52 0x262a4d1c4bf096e 0xa40f749a58052) (w 0xd3c38483aa934f 0x1ea63d482ae8e13 0xb824d4c0e70235 0x26ae1d683a905de)) (q (w 0x12fa4d6c37b097d 0x8fe1bd84b7047e 0xdec11f822b097d 0x26be0da8938847f) (w 0x14f24d8c2030161 0x5ec13249b380b6 0x1ea641487a8936b 0x262a4dbc3a507c1)))) (q (q (q (w 0xd3c1a682df005a 0x26ee13789a09373 0x5f24b5c05d12d5 0x26f622484510322) (w 0x1c724dfc1330561 0xcbc24949c1826a 0x271616f84509387 0x15924e3c2dd059d)) (q (w 0xdac25649c982c6 0x63411782629397 0x2736336817f02ae 0x14524e7c1f703bd) (w 0x129a28ac21104d2 0x120c23e49d18832 0xadc160817293a7 0x2260fc808882e7))) (q (q (w 0x10cc21a89470dcd 0x214c38488ac8583 0xe7c3a4470985be 0x14cc0ef48ad871a) (w 0xaf4215881a83bf 0x14ce16f844e8857 0xba4eac2dd1379 0x124a4ebc1c903a2)) (q (w 0xebc49449d9839e 0x277626184dc93b7 0x274a4efc1210561 0x205427249d3833e) (w 0x2786109828a902b 0x20e24f1c4c30dc1 0x74c0b048398436 0x11ec193848083a7))))) (q (q (q (q (w 0x11402585fe864f 0x1974020860893cb 0x1f7401f49e593ca 0x27a61ac849e93cf) (w 0x21524f5c04b0e51 0xdec25b430d861a 0x1974065864290ab 0x276414d49ed8d5a)) (q (w 0x13aa4ecc32708f6 0x1bbc0b048439086 0x27c601181ea93df 0x5840d589f38536) (w 0x72c3df49f58cc6 0x27de1c7837c8f7f 0x198c0b049f987aa 0xf9c479884493f7))) (q (q (w 0x205426e48f38266 0x12e41c8876c902b 0x27f621084508edb 0xa5a4ffc4210895) (w 0x6340f44a018482 0x20ec14d4a038326 0x8e450041ab8356 0x280609f811c9077)) (q (w 0x281627d859f05ad 0xd02503c303067d 0x6340f64a098606 0x283607281189417) (w 0xa6a507c0e50a79 0x20142554a1181d2 0x29c012811e8957 0x285626186d49427)))) (q (q (q (w 0x185250bc4c30df5 0x9414d4a198986 0x212a50dc0e50236 0x6dc2404a1d804e) (w 0x1dae260876a943f 0x288616182c507f5 0xea2511c4850ccd 0x1440f54a258152)) (q (w 0xd9c1674a27836a 0x56c4fa4a2986ca 0x27d60e781cd02aa 0xa5c14e81cb13e1) (w 0x28b622a849a9457 0x15e41a04a2f83ee 0x28c61fe83030bee 0xf3a519c3030cbd))) (q (q (w 0x38c1ed4a358606 0x168e2d1843c81c7 0x1c7a252c4850949 0x8aa17dc2fb05de) (w 0x3fc31b4a3782f2 0x124c2ef81d1039e 0x119430045df8906 0x27d411486009473)) (q (w 0x27ec23285df0cb2 0xb3c1c8859b08f6 0x177e2108663064e 0xe742ef81550925) (w 0xac1bb84b709a2 0xb3c18c865f07fa 0xb423d832705ba 0x1974210866305fe))))))))) (q (q (q (q (q (q (q (q (w 0xb2447e439d85be 0x177e3b6826289a3 0x55c2328601044a 0x112c0cd82649477) (w 0x27ec25c822b02f2 0x16841d28a3b09a6 0x198c0dc81bb09a2 0xe7424089150392)) (q (w 0x8aa1cec2dd0842 0xb0c47e44d184ca 0x11440c8802d08ca 0x28ee1ce871f0842) (w 0x56c0bd89f50455 0x27940fc880093eb 0x20c418b80730bfe 0x11440b1871f08a6))) (q (q (w 0x11ec2418481073a 0x27d432a84211476 0xbdc17e84d30972 0x11440c88465058a) (w 0x7340ad839d0e3e 0x11ec193849303a2 0xd32039c4211476 0xa9a1cec36300b2)) (q (w 0x2342152c2a502b6 0x1192153c4190e7a 0xb241b4445185ee 0x1704272473d858a) (w 0x940f445c1894e 0x27d611782609003 0x1dda4dcc05f1371 0x20040f647778372)))) (q (q (q (w 0x1fc602d87f09003 0x31a51dc3f110c9 0x12c34d4a3d8116 0x118e21a8462947f) (w 0x216a38ac4090e29 0x10cc2aa485b87fe 0x22461ff88908aab 0x17e23ccc4010f31)) (q (w 0xbd418045f987fa 0x1d7e1ff875e8603 0x1682215c1510855 0x10c42e545a18fde) (w 0x20e609888388b97 0x260a1cac42f0729 0x10bc2944983885a 0x161e1fe85868a53))) (q (q (w 0x132479c20311e5 0x12e2026c4f30a0e 0x1052279c39109a6 0x24c44a45079452) (w 0x290e20c843e9483 0x92a243c4870e6d 0x58c0f6424b854a 0x10dc2f94a45807a)) (q (w 0x292601489f0948f 0x292e225893308c9 0x1092526c05b1209 0x14940b84a4f896a) (w 0xc86190846082e3 0x1d9a230c8570a79 0x29430d452580aa 0x11ec193849294a3))))) (q (q (q (q (w 0x1bdc22a86fe94a7 0x1bd422a86fc94ab 0x2966379816094af 0x26d24ccc7f51331) (w 0xc0c2394a5b814e 0x12f626084bc94bb 0x1db252fc0a504c5 0xfe44324a618452)) (q (w 0x29961d8817294c7 0x299e37984c30ddd 0x10cc0b04a6982c2 0x29b6111816094d7) (w 0x29be30a83590da9 0x2192538c4c30d51 0xac14d4307860e 0x29d622a84dc94e7))) (q (q (w 0x16624f9c1b713e5 0x8c14d4a778632 0xeb4177885c94f3 0x207c254485d8752) (w 0x294c0e6847a94f7 0x29fe0fc85fe94fb 0xd32540c17b04c1 0x2552541c025005a)) (q (w 0x1dac2734a858be2 0x16342f0876b879a 0x199a543c5f70e56 0x2a2e3348a8980e6) (w 0x20ee41d8a0314d5 0x212a14cc2991165 0x15c2501c029005a 0xfbc16782d910ca)))) (q (q (q (w 0x186a546c62d07e2 0x2a3431483ff0e2a 0x4cc101888c951b 0x2a362048a8c911b) (w 0x21ba547c8291019 0xf54200861b074a 0x21be54686270fd6 0x18d42618133151d)) (q (w 0x29c310888f0bf6 0xdec319886f0756 0x21941f9861907aa 0x186c31687eb07e2) (w 0xf8c54686270802 0x1fac200861b10e6 0x582437ca8d0c4e 0x1b3c0b048738dd6))) (q (q (w 0x3540658644951b 0x2a460c08800951f 0x18da549c0450da9 0x197254ac0d101aa) (w 0x18fa54bc3fd07fe 0x282434d4a99819a 0x29c08e4a098d4a 0x2a7637381609537)) (q (w 0x1be254fc2ff08e1 0xf6a550c6a902da 0x21861bd886110ba 0xbd617682f50e01) (w 0x6ec2408a4f0539 0x28ba527c59901d6 0xac22ddc1f70b76 0x6a41454aa383ee)))))) (q (q (q (q (q (w 0xcce1998492954b 0x74a553c23502a5 0x1bd20e9c0250036 0x78c3b186a502da) (w 0x233e46782ac9553 0x1d403881950411 0x22c613888b08413 0x219a555c2290975)) (q (w 0x73403a486782b6 0x152c3b44aad83a2 0x2ac61748394955f 0x2ace1f183af0829) (w 0x7ac1a6819f153d 0x15bc2e64a9f80b2 0x2ade01488a8956b 0x2ad611a8ab5099d))) (q (q (w 0x22a255cc3190901 0x22cc11484f30376 0x28ae0da8a2a9153 0x5ec52581971001) (w 0x135c2724abb8b22 0x4ec50d4abd8936 0xf0c1c085ae957f 0x2b0602a811a8b5f)) (q (w 0x6b2561c1b903d5 0x17c0f541ad80a2 0x293e18c8a4e958b 0x2b1e0ba805b03dd) (w 0xf3a564c20313d1 0x1daa565c4e908d2 0x13b23b5c7b30faa 0x1c9c3cc44ed813a)))) (q (q (q (w 0x26e04d84ec8e4f 0x1da2276c5570559 0x150e0b68a2f0a86 0x54c20d84c70951) (w 0x73423e4acd8b3a 0x1fc4ab4acf838a 0x200203fc28f0516 0x230c1464ad182f6)) (q (w 0x155c2878735083e 0x235a39ac0d50562 0x90413048d78336 0x7dc3894ad38476) (w 0x2b5e025875e95ab 0xa3a050c0a11401 0x1d8e0d28763104e 0x18f2413c4c30c9d))) (q (q (w 0xa844934ad984e2 0x6d449d4adb853e 0x2b76168844e9277 0x58c0ed81ed007d) (w 0x20f20edc1f1007a 0x1043bf4adf80be 0x2b8e13584f495c3 0x7aa570c1f515c1)) (q (w 0x28fc32b4ae5840a 0x20a44bf8620947f 0x2b9e0b18adc92ff 0x7b2574c04b021d) (w 0x1eba575c20702ea 0x9c430147af82da 0x161c3624aed8c2e 0x153a577c2bb0d7e))))) (q (q (q (q (w 0x5e44fa4af18422 0x14040ec875e93eb 0x3542fb871311ca 0x58c134826495e7) (w 0x184a57ac1e30566 0x84452f4af78606 0x2bee13888f095f3 0x30257ec66b0cae)) (q (w 0x1fd424d4aff8122 0x2c0e06a86969603 0x3e2582c03b01f1 0x63c1324b07811a) (w 0x21de14188769613 0x172a04fc509013d 0x7dc458450985d6 0x2c2e01880708b97))) (q (q (w 0x28ba586c49308f9 0x86c2a74b0f8906 0x2c4e0c982849623 0x2c56150829f13f5) (w 0x2a3258bc4850da5 0x194258cc643053e 0x9c436b4ad995b2 0x9c452c4b1b8d36)) (q (w 0x2340634927924e 0x19d435f8736963b 0xf403a47378db2 0x2c860c7817e963f) (w 0xa0c584cb090189 0x2c9606b84f69647 0xf7a593c18f0189 0x95a1efc2ff07c6)))) (q (q (q (w 0x7140b04b298422 0x1bd453a86fc838b 0x2944988a5e9657 0x1ab402586589263) (w 0x2cbe3ab8658965b 0x582598c1f90c11 0x72448a4b338c1e 0x1143054b359302)) (q (w 0x7e40f14b378d96 0x292a59bc60b166e 0x2c5c274425984b2 0x22a621088a89673) (w 0xe9a59dc7fb08f9 0x3543024397872e 0x43c08580410c16 0x11444a980dc967b))) (q (q (w 0xb044a3896f0e8a 0x27d2228c43b05be 0x10d4224495382ae 0x2cfe16f83aa93eb) (w 0x1db25a0c4550e59 0xe4c11e425984b2 0x29452f83a90182 0x1db618c892a847b)) (q (w 0x285a495c4851459 0x130c4a04a17890a 0x19124a0c6f70dea 0x23025a1c8ab083e) (w 0x65c2254b45890a 0x19240b04b4782f2 0x2d2e05381189693 0x4623dbc0d90f6d))))))) (q (q (q (q (q (q (w 0xac59a4b4d81b2 0x20c421b853d02c2 0x99411281790be6 0x2cd621080a704c6) (w 0x26a25a7c05d12bd 0x13c4b449a9809e 0x2a6e0278a9a92d3 0x2c260628b09002d)) (q (w 0x6212cc42104b1 0x1be037807505f2 0x29c17cc7310231 0x2a4e549861496a3) (w 0x6b20e8c1d10665 0xff450341ad840a 0x4e609c89768667 0xc8214cc2230531))) (q (q (w 0x5340d34321885a 0x16be15d85ae834f 0x2124bbc12d15c1 0x10044f54085829e) (w 0x281e0aa8a9093d7 0x12da393c4010e4d 0xff451a4a918842 0x2b864858612946b)) (q (w 0x1ab20e4c1c902c1 0x17f25a9c60506b2 0x49430d41298252 0x4940918128824b) (w 0x4a606887fe8247 0x29523ffc1cf14a5 0x5ec5254b558986 0x87e000821e96af)))) (q (q (q (w 0x15025acc4cb0ad9 0x9fc2db4b5b86ba 0x115424284c30936 0x1a5434786930d22) (w 0x10fc004817284ff 0x137422a8a9c82e7 0xb4425945b794d2 0x1a3e1ad8b5a8967)) (q (w 0x2382348c19f051d 0x2d6e1bd85f510ca 0x251c4e2819108a1 0x19741ac8b2e88a3) (w 0x27943338a7f0bfe 0x2d76065828c965f 0x18dc32f83e70251 0xb3a094c6590cce))) (q (q (w 0xf9c36545ab8b56 0x228c2cd85a096bf 0x4bc2ff4b6186f6 0x48e09181250c6e) (w 0x49654a8a8f0cbd 0x1d32043c087046d 0x257a097c34b05a2 0x7aa11bc3171676)) (q (w 0x2b0a59dc34d005a 0x15843ac4b6380a2 0x108c14c84f296cb 0x3945b3c2291172) (w 0xd340e687fa96d3 0xc5c02f81eb08fa 0x16c08e41cd8372 0x19ec362839496d7))))) (q (q (q (q (w 0x2dbe06f8b6696db 0x209209ec0550279 0x11f25b8c29d033e 0x37c31b49999332) (w 0x77c1584b7381ca 0x2ae60dc8ab883bf 0x20025bac1f113e1 0x2b3c1074b7783e2)) (q (w 0xb141c688c6959f 0x7aa463c9ab06fa 0x2de60dc883114fa 0x30e17782f30185) (w 0x2202177c0a7118d 0x284c5084b7b896a 0xabc3a1828c9423 0x1b2a2afc55f0aa2))) (q (q (w 0x1d0e54b865f0802 0x1b3a509c3b709a5 0x1b4254bc6630802 0x189a5bec6650802) (w 0x13825bfc61b0802 0x1c3438c843d14ca 0xd6c1ae85570ab6 0x115410188a10e3a)) (q (w 0xffc332435b84fa 0xffc36d435d8dba 0xff43684a658cc6 0xff43054b818dba) (w 0x28541fe89e29707 0x201e40384ee93c7 0x2c325c2c1b50539 0x280c25d84d302b6)))) (q (q (q (w 0x17d418c83d907de 0x2c361bd8b610846 0xb645be8b0f08f9 0x2c3c0f789e6961f) (w 0x1fa43a6870d0b6a 0xb4420b8b0d04ba 0x2df442580231406 0xf641f782cf05b2)) (q (w 0xea405387010632 0x2d8421185f510ca 0x1952586c37b0fde 0xd2a32ac68907fe) (w 0xedc1d18b0f8f46 0xedc1d085a096c3 0xe943d18710970f 0x2a3c2a64b8986ee))) (q (q (w 0x7dc09483ff0d5e 0x59c13b8ab09717 0x139426e84db093e 0x1fd438387050fce) (w 0x157438687b30e32 0xac42ab85590ab6 0x48432a81f708aa 0x1d0c20a8a830a46)) (q (w 0x18a41ff861a82cf 0x127c5bb870a9563 0xd8c26e85d90fea 0x59c22a827d06a6) (w 0x1304168837f0fca 0x12dc1d385a104ba 0xd745c38b89097e 0x2945588a650e86)))))) (q (q (q (q (q (w 0x2c3a0b3cb0d014e 0xab2385c377074a 0x2dde2d48b0f8ac2 0x1f940fb827d0e9a) (w 0x1d0c1ae81cd0caa 0x115413e88a0971b 0xe9c1688b8c971f 0x108c18b8b610e16)) (q (w 0x1d0c0b38b61882e 0x29c0528ab114ca 0x1d443854167961a 0x59c2cd87a3074a) (w 0x2c340538a650e86 0x2d840b3859b0b42 0x2945588a650e86 0x25820b3cb0d014e))) (q (q (w 0x21241bb82cf0616 0x1c2e586816714ca 0x12440e7808f01fd 0x10345c58335028a) (w 0x2c8c09140ff8242 0xcbc1528b8b0ec2 0x14c07f841507f2 0x195410882250036)) (q (w 0x220442b834d0e7e 0xb3c185870b042e 0x59c532884906ee 0x89450940ff961a) (w 0x3fc25f84b70752 0x211a07fc16711be 0x12fe1af87a306ee 0xea41de8b8d1561)))) (q (q (q (w 0xd34168805f16f6 0x105c21183170696 0x59c53284bf01fe 0x17423040ff961a) (w 0x17408e841301fe 0x1cc207fc0ff02ce 0x1d0c0b388510822 0x2e3a230cb0d01fe)) (q (w 0x1fac44c854d16a6 0x1d9c06480290242 0x1d0c29e811d1402 0x14a4516470b816a) (w 0x1fd4383870509ba 0x156c2ae870d0e32 0x74c15981830aae 0x4ec3f582a504fa))) (q (q (w 0x1c0c08c8121027e 0x13c02d80230416 0x84411284550e16 0x177c5b4848f016a) (w 0xeac17082c305c6 0x59c5c0888308c2 0x74e58680ff0e86 0x82e418882f0a79)) (q (w 0x2c3407f874303a6 0x7ac0158ace83a7 0x14943e681b9158e 0x108c25a888100b6) (w 0x1d0c0b389ab03a6 0x19a207fcb0d01fe 0x16ea0b3c6650ffa 0x16b446241d3890a))))) (q (q (q (q (w 0xa9620c8485114a 0x136c168836b11c5 0x201438c874d13a2 0x10642f085e70e1a) (w 0x21d41ec446188aa 0x59c1ff86e0891f 0x18520b3c35d0ffa 0x19543a68a9f0832)) (q (w 0x7dc101870d0b5a 0x1dd416885d103e2 0xbfc13e834b1066 0xebc1de81671562) (w 0x59e242874306ba 0x1c2e36f83ff0ccd 0x83a398c3ff0c15 0xe744f887a302ba))) (q (q (w 0x1f244e6883d042e 0xdd407580230052 0xc5407f87df07ba 0x1cfe230890a842f) (w 0x1bbc3758a670de6 0x26dc1a547518dce 0x85c18a840910ae 0x1bcc23084e28ec3)) (q (w 0x138e24286ef14ce 0x1d844248751059d 0x85c1f183f107de 0x175c432421781fe) (w 0x100436a45d78742 0x22943f684190ec3 0x121424c85b50b5a 0x199c20086d28eeb)))) (q (q (q (w 0x1d863b086688f93 0xf64402836b13a1 0x1dd424c82ff0b6a 0x1f2424284550986) (w 0x58c40047758ec2 0xacc21f89e703e2 0x4842b0870d1336 0x10542ed85d10bb2)) (q (w 0x1dd413e835309ba 0x2dfc3f484550986 0x121454b80a50bae 0x1f2407f87610832) (w 0x1c922ebc21716fa 0x1fa426189d11042 0x130c2d14775875e 0xeac16887e908aa))) (q (q (w 0x175c4d5836b0eea 0x1f2407f87610832 0x1cfa2d1c21716fa 0xf8c3f485d78986) (w 0x2df43e487610b46 0x23a210bc0ff042e 0x85c07f8319084a 0x1cfe13e880c8b47)) (q (w 0x85c18c85e50b45 0x253210bc0ff084a 0x1e8c0b345a38776 0x29943a180ff076e) (w 0x59e10b87e50e16 0x15840fb89df0829 0xd7432a8a2f0b7e 0x137409a8a188eeb)))))))) (q (q (q (q (q (q (q (w 0x1f7e22a827d171e 0x211c00b8393017d 0x2ac40528b090506 0x1e8c20987df0507) (w 0x1dd41a9836306be 0x7dc51785b90e32 0x168c532835d0caa 0x1d2c51647758e86)) (q (w 0xb440b181f10fce 0x2a0c1a781ef03d6 0x80c50c474b80be 0x115413e87df09ba) (w 0x12642dc87190506 0xd8c1af87a30826 0x59c3ba874b06a6 0x3fc3a185a314ca))) (q (q (w 0x12141ae87e508aa 0x19a20b3c2170e16 0x175a141c6e107fe 0xd743f2816707c6) (w 0x85c38580ff0506 0xd7c4eb849282cf 0x237c418882f08f2 0x85c3a18167062e)) (q (w 0x1cca0b3c0ff084a 0x299c20c87fd0afe 0x11d210bc6ef0dd6 0x11543758a67090a) (w 0x121440889d088eb 0x7e43988a7e8aff 0x1cc607387c08b47 0x47e073891b023d)))) (q (q (q (w 0x219c4ac4733814e 0x2204508899d02aa 0x4fc09d89b3139a 0x3fc05380e70232) (w 0x104c42f474b82ce 0x283c08e802b139a 0x3fc053805d0a7a 0x276c419477582ce)) (q (w 0x155c38684550882 0xbba3e0c55b0e32 0x3fc0b3874b0eea 0x59e5c483a681ff) (w 0xf72177c0e70b65 0x25ca2d9c30f01d6 0x1aba3a5c76104fa 0x190a3bac6ad07fa))) (q (q (w 0x253a3efc6cb1116 0x7dc0f147fd862a 0x20864fa896e9023 0x3fa423c0e71239) (w 0x1d8c3564851906a 0x2cbc20089ed1662 0x1d123b1c9e50f92 0x217e1bd839f084e)) (q (w 0x219e35684010cb1 0x2dfc2df827d16c9 0xeac22980a50936 0x7dc42880ff0892) (w 0x1244464894490eb 0x743b183350292 0x19b41ee80e10046 0xe9416785b3061e))))) (q (q (q (q (w 0x2aec3ee887505ba 0x228c1bd8375084e 0x2a5c07f81210822 0x21443e484850fd2) (w 0xeec42f88a2861f 0x3fc18784150ec7 0x25f2187c851152e 0x1f742e4885f83ee)) (q (w 0x105c3f184c3094e 0x20bc01180290ec2 0xf641ee836b06f6 0x214407f81210632) (w 0x1d2c038812290eb 0x384011801d1192 0x17d41d0837b0cda 0x21945bf85b3061a))) (q (q (w 0x10541d783bd0776 0x1fa454b830f10ea 0x7dc24d412390a2 0x17a43ee84530fea) (w 0x12144858abb0892 0x1fa407f87c9084e 0x1e24253430d8ec2 0x130c18685e5082e)) (q (w 0xe9c3b0836b07a6 0x219416782dd0e02 0x48c1f183f107de 0x214407f8a970fd2) (w 0x46420687330247 0x48e09180a701ce 0xc361fe83590c15 0xc3e34383fd0d11)))) (q (q (q (w 0x1f7a2f4cb830c11 0x26c436f4687962e 0x1a1e34383fd06b2 0x2a4c02288f90c85) (w 0xdf447d81e3166e 0x109c55d844b02c6 0x29c20883a90276 0x155c391820301fe)) (q (w 0x156c38c84dd08a6 0x4840a085e90e3a 0x1d0c09f87eb04fa 0x214409180b513c6) (w 0x88c0e782a8808b 0x9c14e829b08fa 0x1a2650781bb01ca 0x1a24336889d0415))) (q (q (w 0x4ec20883ab008a 0x21440918743014e 0x2144091874316a2 0x2cd446b8258808b) (w 0x1e2c343420b8842 0x1fac2f4827d0e3a 0x48409d813f0282 0x2d4022820b16a2)) (q (w 0x2144091874301fe 0x190c1fe8644808b 0x182420085fe8247 0x78c4e483688417) (w 0x16fc433853b0b66 0x7dc4f2849d0eae 0x2aec1ba87dd1452 0x1f2421388a3090a)))))) (q (q (q (q (q (w 0x11454b835301fe 0x120c2e042598e86 0xa4417847d082e 0xc641ec83dd06d6) (w 0x1d0c3f484c304b2 0x10243a189250ec2 0xdd43d14259808a 0x78c476849e8b83)) (q (w 0x17242e3853b0fea 0x1a1e022835301fe 0x1e8c43283750b49 0x10ec160804506be) (w 0x1c0c343468981fe 0x214c4c4803d0caa 0x109c2618317094e 0xd8c22887e5082e))) (q (q (w 0x16941b5828305be 0xd7c21d82c110ca 0x1a2407f8259008a 0xddc2d2468784b2) (w 0x10ec16087a310ca 0x9641af80ff0d13 0xbe407fc687008a 0x964209804484b3)) (q (w 0x254a022c0ff014e 0x100434d40ff91ae 0x1d8a12cc0450cae 0x58c22642f9952e) (w 0x202c272440188a6 0xbe420a8121089b 0x9643f482710986 0x228a17cc7c9090a)))) (q (q (q (w 0x174440289d106d6 0xbe45be845509ba 0x9c43b084c30f92 0x12aa17cc2590fd2) (w 0x137c2fa85d106d6 0x13ba255c3af10ca 0x155c1d4880506d6 0x48429f82af0126)) (q (w 0x130c10d84ab082a 0x24bc43344ab84e2 0x1fa417c84ab0a7f 0xbe612c8761152e) (w 0x2134255cb0f0b7d 0x82c3f482710406 0x1f2445183751452 0xbe41a98259152e))) (q (q (w 0x86c40382ac8d0f 0x82c101853f04e2 0x228c1b583751452 0x9643b08a970fd2) (w 0x1b9a105c68705f2 0x5b44d042f988ea 0x1ff4105447584e2 0x1c5c22882f88a7f)) (q (w 0xebc43284330de6 0x1b9c22a857e8d0f 0x1bbc3798a670dd6 0x1c8e1b583750f46) (w 0x1c5c1ba84330f45 0x123a399c35f0e82 0x1ccc21384510e46 0x14fc1af83530d0e))))) (q (q (q (q (w 0x274c24e420b8416 0x171c29d87f503c2 0xffc34e453f8b92 0x13922e3c0450cae) (w 0x1144242835d08c2 0xa0c3f284c30e86 0x1186213820b0e16 0x11e22e4c30910c9)) (q (w 0x1c942e987b311ee 0x1d0c53283af0b92 0x9c438d84dc8ba7 0x11542e984150242) (w 0x1d0c4a5835d084a 0xa0c3f284c30b8e 0x21922e9c20b08c2 0x168c29f468794ca))) (q (q (w 0x26244298655007a 0x105c1b584a7062e 0xa0c22882df0b4a 0x14fe10586870e86) (w 0x17fa38dc2710b8d 0x127c101860b07fe 0x9c426e85d90fea 0xd7c29f835d08aa)) (q (w 0x11842e9835306c6 0xa0c3a187e50986 0x2662105c20b0b8e 0x9542a28547033e) (w 0xd742e3816d0b46 0x1186492820a87ff 0xedc4b3896510c9 0x11841058a650e86)))) (q (q (q (w 0x15164dc86548a7f 0x1c6c41a835d03a6 0x1f9429f84150242 0x11843858743008a) (w 0x137410884bc83a7 0x152c38c827104a6 0x115424c85bf0b72 0xd7421184850fca)) (q (w 0x21941bb80930b4a 0xd4c1af87a3097e 0x29943a1870b03a6 0x74e10584610b8e) (w 0x1c343a684170b41 0xb441cf88330ba2 0x1e741a5827306ba 0xef41db85c91562))) (q (q (w 0x1f9410585c7075e 0x11843a18a6503a6 0x195424185ba897b 0x11454189b908fa) (w 0x1f9420a871b0242 0x74c25e894b06ba 0x74c18b84610e86 0x1f9225ec4610e86)) (q (w 0x195229fc4610e36 0xd1c29f83ff039a 0xddc04983a70b4a 0xd7c3d184bf0d0e) (w 0x74c25e835306c6 0x82c230874314ca 0x96413887e883a7 0x95420084dc8417))))))) (q (q (q (q (q (q (w 0x17ac2f3854b0e32 0xb741d5890b0126 0x1f2412c81d307c6 0x175c5be43ff8986) (w 0x1f2410587e907fe 0x21943b083e3084e 0x74c1f783f1059e 0x17844aa420b952e)) (q (w 0x179420b84a7100a 0xf8c1d3836b07a6 0x130c1f88a9710ca 0xc642f243d383a6) (w 0x1fa41e982dd084a 0x2a5c3b082cf0416 0x82e0e983ef07e2 0xf4e228894b084d))) (q (q (w 0xffe1dd86f3059d 0x11434a8aa10fa5 0xb3c38b87508803 0x15c41e982d9084a) (w 0xfbc1f883e3080e 0x1372105c1d30416 0x152c2e88253116e 0x105c21e85a90e1a)) (q (w 0x1fa42d0827108aa 0x1c0416882dd16fa 0xfbc12c8865059e 0x74c1f8885d0126) (w 0x966105837b0fde 0x1fbc4328505059d 0xfc4105825906f6 0x74a105c1d307de)))) (q (q (q (w 0xd72105c20b0812 0x1c2c21384510bae 0x1d0c14187e507c6 0x237a12cc20b03a6) (w 0x1d0c12c894b084a 0x9660e984090416 0x195425c82110a85 0x9c440b89b90982)) (q (w 0x20d41ae842308aa 0x74c1f18045090a 0x9643f285c70e86 0x74c204820b0e16) (w 0xf4e0b686548507 0x166c2d088690bc9 0x7dc5bb843e88c3 0x12f6138845502da))) (q (q (w 0x105c210835d0a8a 0x29940e9804508c2 0xa0c12c87e50b8e 0x2122282c20b0e86) (w 0x14141dd82d902ce 0x82c3a1825914ca 0x95c0dc83d282cf 0x16a4241854b08fa)) (q (w 0x84422a874d0ee6 0x12ec1ae82d1068e 0x24c20b8421074e 0x12fc23083770732) (w 0xd4c20283610f46 0x1f9412c828302ce 0x171c532874303a6 0xd644d841678416))))) (q (q (q (q (w 0x74e34d86a50c06 0x1cda105c9e30f49 0x124427481bd07ce 0xc345af42598906) (w 0x2db2141c49d09d2 0x132c2668283090a 0x20aa1a3c5e90406 0x28642ae83590406)) (q (w 0xd763d282af142a 0x59a1e9c1330bf5 0x208417c440585de 0x1b3c307839f06b2) (w 0xebc20288651146 0x12460b389a9084e 0x59c1db82ef07fd 0xbbc492849085df))) (q (q (w 0x1246098820a85df 0x232a282c1390245 0x14fe091816701b2 0x137c22f845d068e) (w 0x1ecc38c87f509c2 0x27042ac855b0aba 0x10441db83af0bd2 0x220c43283bd0fd6)) (q (w 0x25a401a8334868f 0x117c22e825902ce 0x156c3d9871909c2 0xabc26584cd0ab2) (w 0x1fac1d781310f4a 0x220c432831b077a 0xd1c2828411068e 0x104441482ef016a)))) (q (q (q (w 0xef40b380450016 0xbbe2198a4684b3 0xcd612c840510ca 0x82c2d3839f0e3d) (w 0x9cc44183b7075e 0x11410c83bd0fd6 0x20cc2298b81016a 0xabc2ad871909c2)) (q (w 0x1fac13983af0262 0x2d40228219077a 0x220c43284110a7e 0xedc1de8259066a) (w 0xcd61fe86de84b3 0x9621a3cb17090a 0xcd43694259880e 0x114138800a866b))) (q (q (w 0x285c1ae453f82ce 0x59c0a081210f4a 0x106c48f86fa8a87 0x113428f857d090a) (w 0x10b426a84550f7a 0x130c53784988a3f 0x147a2a2c4dd142e 0x1214244851f8d8a)) (q (w 0x1fd42a284d5089a 0x156c2ae88050e32 0xecc1e082af0aae 0x50409085430762) (w 0x130c226454782ce 0x151c3188633090a 0x151e0b3813f0242 0x27042b8c359001d)))))) (q (q (q (q (q (w 0x17f430c864d0406 0x44c1ed457d8c86 0x151c1bd88950b47 0x96429f8167082a) (w 0xf561ea81188a8f 0x4c431680a311fe 0x2154533880d0242 0xb3c21984390c92)) (q (w 0xf8c1f883ef07e6 0x96429f81670a8e 0x10541cd88588a8f 0x25fc051813f0182) (w 0x1bcc0b3804504d2 0xabc10185708b73 0x105409081410c2e 0x1bf42dc886d02ce))) (q (q (w 0x9642a386d70de6 0x28545648a188a8f 0x4841ae844d09aa 0xea21aec1670282) (w 0x17ca26ac1670b46 0x120c20282cf0866 0xabc2ae87f506ba 0x13541ba81210a7e)) (q (w 0xdec12c8547082a 0x15c612c841509aa 0xfc41f782ef059d 0xb3a1f8c5470ae2) (w 0x105426a8375080a 0xfc4379886d0de6 0x85404343f184b2 0x1afc33a86e1072a)))) (q (q (q (w 0xec41d983e708be 0x278c10584e709ba 0x156c38c85590f66 0x11410c8271055e) (w 0x58c4ff8b80810f 0x1074232818908b6 0xe542ce8183001a 0x138444683b30d1e)) (q (w 0x9c435e86731306 0x1c6410180450432 0x12841a38485085e 0x82e05a84cd0996) (w 0x2b2435f86751305 0x132c266820b07fa 0x17bc5c0420b816a 0x21c10584dd08aa))) (q (q (w 0x1fd41418483068e 0x157438687b30e32 0x80c2ab85590ab6 0x48c3f585e9055e) (w 0x48409d813f0282 0x8641388167082a 0xfc412c80b5008a 0x33c051813c810f)) (q (w 0x4cc0fb87eb0bd2 0x158415782ad0262 0x82e0b388450bd6 0x7dc051813d061d) (w 0x4cc15687eb0bd2 0x17ac40685610262 0xcd4105884513c6 0x11410c827102ce))))) (q (q (q (q (w 0x1e1c09183e3016a 0x4f61f88883010e 0xb3c067832f12a1 0x2e041bb8869097a) (w 0x118420b842111c2 0x96405a80450432 0x4f41f88883010e 0x23fc4fc8118827b)) (q (w 0x4c43f582158146 0x4f44f1880d0242 0x21c1f187870246 0x86444180b504e2) (w 0x59c022825907e2 0x4f64798610810f 0x96609881350bf9 0x1e742118b871125))) (q (q (w 0x24c3e043b182ce 0x25fc15743f188ea 0x114090813f080b 0x23cc370445b82ce) (w 0x209c2618a190df6 0x26e22b8c80d0a8f 0x2644dd45a3808a 0x183c101835b02de)) (q (w 0x48409f81410c5a 0x114350842902ce 0x1b7409e864a8133 0x1144dc80ce827b) (w 0x7dc1f8875886b7 0x1140b3800b02da 0xfc409e86f487e3 0x20a40a0813b0242)))) (q (q (w 0x1140b3800b027e 0x1e343284429906a 0x7dc21486e30dfa 0x59c09d812106b6) (w 0xf9c2b8435b810e 0x12142a388148853 0x1b7a09ec13d08aa 0x4f609e864d0852)) (q (w 0x1bf432888f30c2d 0xd6c09e84298dc6 0x4fc0a08829106a 0x2c04381210276) (w 0x1adc04502ce 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979736741134342),(5,12215115830),(7,176478797561904),(31,11677712430),(34,1499231),(38,193138595101796551330933891078),(55,53198934889711963091353740),(57,1094503917570736158),(63,6368958896100904042723409526079528),(66,247607957310063223078939590662),(67,114363035353183),(68,36573806514018464341286929),(76,69216943569521441065656398),(77,14351864157160289329175),(79,14462490561363849658374),(80,100615985504398),(88,58829241188384),(89,16443482301),(90,119860592836703),(97,7416487435122425118868),(103,133604085973038),(110,1089998118048170185),(113,990912328639144093),(127,8929264587446643253417),(143,120960977199254),(145,981897978934190108),(146,981871590654828571),(148,70730204065628346663690270),(151,108206535633400155970789474),(155,87421711761561),(156,10671595665),(158,4908922549543367911461917339090976),(165,10847144912192706764806),(169,14905419600110310195234),(179,1294431),(184,14462490573459618586630),(185,59485062437019639940388342522091995207),(196,127243279689435022388150280),(208,2170465435547780508135207559380998),(211,30225285546890752019488808),(212,1342130966160048171),(213,842269349196808334),(214,11745468561),(217,940939013525358918276846411805),(226,1026919682966642856),(228,1067478468093370536),(230,15772278959),(232,1941645),(233,8634004068084530724896),(237,51680335159311),(239,216198623455920160),(260,62870562861605474578579596),(261,4929165337811543228539317504114717),(262,102815746965555),(266,8929219545951066382489),(267,599233709624117157146938630232),(268,981897980679020598),(271,163425616602537183590800834566),(272,282280554095039643588122443794),(278,133053592027315),(283,1058459723429658766),(286,7969822202790015107225),(287,1094498968963334326),(293,73751338014049648795418772),(300,85771570913305),(303,828762946816860199),(319,8929278100443742208046),(321,7708226839150606677115665945853981),(328,423370803921633306),(332,8966135536155247419546),(338,522480785875066954),(339,4243233078744483151910),(346,1026924631440031901),(352,15369625702),(362,100949106390483070995275783),(363,194621209362531),(365,118761350357193),(375,1925349),(378,133605361328329),(380,73148646198865377637367888),(381,1094503917571219657),(384,133055538405577),(386,6775141880085588885621298107613254),(387,1026941126128033995),(390,981863889979973711),(391,981897980142149678),(392,423355959239458838),(393,824246703410585742),(398,1630361895557636173),(400,297137347494716228791800496162),(403,129207784546474),(409,12322906976431257542726),(410,1053962173397418079),(419,1053962173397442655),(429,8634058125577469304927),(430,911197016526910271826869084216),(438,133603280773303),(439,1612413472376422503),(440,1522266157712302098),(441,1522279351851835410),(456,133605831123122),(458,32946327961798488759795746),(459,134704470311110),(462,113813010899089),(472,601709589259966059933143924831),(489,684626310412345368),(490,8154447284907231404182),(495,986403777450582091),(504,4464575988829891452960),(511,119311240364152),(512,69519654635263013777833998),(513,1765463286771990558),(514,175934075502624),(525,194620672491619),(526,194621209395299),(527,10551947470165694996502),(529,15705358563),(530,16242229475),(531,16242262243),(532,8634058096986408550456),(533,3652689537967054798854),(545,1612380482732572742),(550,63778922627104),(552,133056410960079),(557,21476155487),(560,8966176091094768132296),(561,128108541313191),(562,15638003880),(570,36573806320346087641317398),(579,18112901908010467452966108524538298402),(582,8966176077898883383342),(583,8117553799511947223247),(584,4908882928204976918504677908389913),(585,15906472108),(594,58830852178000),(597,24763629616),(600,423388948615282714),(601,14496096279),(606,544992186337779759),(607,1094500067804045462),(615,13724918087124272185396),(616,6863017556719449718934),(617,16443408564),(618,8117553799511946829919),(620,13577348622738778431536),(625,1089997011086532700),(629,3539038),(630,27649310768),(631,1666398390298755122),(632,1769950939722170374),(633,133605830852786),(634,14315123789751604543522),(635,1823994135250616326),(636,175929981050912),(637,15089887040847405711394),(638,3449143),(639,1711543786435682336),(640,3514655),(641,3547451),(642,8043708245081508798492),(643,8412706208291061235857),(644,2434178864865653283477311055216692),(645,122407096840658888262115334),(647,3383583),(650,833264341313912858),(651,3547423),(652,14499591230488700059682),(653,262473513392659557448776220706),(654,14794739135668052885538),(655,33799924071970554350490398832213172833776606576672),(656,3186987),(657,113811198918822),(658,96217938968721),(660,36574323072387726801436706),(661,3219795),(662,3318091),(663,129207382007967),(665,127558852665510),(666,2973999),(668,2482270),(669,3547439),(670,100615985512590),(671,8120950841),(672,14942313105852063088706),(673,599233708775355213293067894840),(674,7627097207990588210018749575397432),(676,1292563332980850710),(677,3547447),(678,265739869027041306),(679,51681006338074),(681,9039940540592490430638),(682,133056746512539),(687,15791237168294516752410),(688,3547457),(689,544999333499224152),(690,127007620407462),(691,104575551798932480008347677),(692,247616118703174372530829410332),(693,36573695815546221785268258),(694,15052993570294320398402),(695,1842027226665984034),(697,3383631),(699,3481935),(700,3514703),(702,70729761208659289473220636),(703,35063092001903540909523024),(707,481935743771099215),(708,2842911),(710,3514715),(712,1044962122311065775),(714,58830180974640),(715,977397129965658290),(716,120410617757883),(717,133605831188693),(720,133605831114962),(721,114363102257247),(722,127008090243279),(723,8966176092744169717970),(725,8523422701530337919180),(726,3383659),(727,30226650790620134361333778),(728,3481963),(729,120960977576123),(731,931004058041005668197806841912),(734,1094477526137757862),(736,1026941125725397199),(737,27649245216),(738,3449203),(741,544987235649708064),(743,202317321011280),(746,29058596896),(747,544998784011919452),(750,8966176092744169619654),(751,1094498966547349654),(753,7785513054),(754,129207784677578),(756,981897978128883728),(758,1035945026378121416),(759,133606502392039),(760,3121246),(761,15839617250),(762,129207314825421),(763,3506270),(764,12765628834200219279389),(768,8560329705972183711912),(822,1089973376687325334),(833,10671562894),(836,1094501717071487180),(837,827009234103651465859982557263),(840,172634801659930),(896,133605361385670),(897,11678122033),(898,196819561537603),(899,196819561537571),(900,1040456872140914830),(902,3383655),(903,2629919),(904,13960339654),(905,6308626464),(906,14832754847),(907,1058470171944542412),(908,3449209),(910,175925618802705),(911,1094503917638443206),(912,125358889861273),(915,355801964828901393),(916,423355959239426062),(917,3383390),(918,544992735825428536),(919,1612380482799722594),(920,120960977592479),(922,55617339620463924637597727),(923,539769061058762446553242501160),(924,544998783139381304),(925,3481959),(926,117112015798416),(927,544999332760518681),(930,1040456873416392902),(931,133605428519114),(932,8412692695292820635790),(934,1612355193965133894),(935,544992186069549104),(936,1089999768121024604),(937,1058448728514674830),(938,1094477526137757846),(939,3947963552182848315406),(941,8670739917045080899614),(942,101167352135703),(943,10551947470165694996494),(946,113812742217870),(947,87421241925774),(948,1396182408629731366),(949,126039482614137331198418970),(950,133606435152029),(951,208915330334773),(952,14027399318),(954,981897980947456058),(955,129758144102575),(956,2629947),(957,31131906138136776894717966),(958,232747236229651964539936358414),(959,3468204076233776087054),(960,87971601793177),(961,14496743507),(962,932341340871843994),(963,125359158263965),(965,3121473),(967,3383643),(968,3416379),(969,2580767),(970,86322065391674),(971,3121499),(972,10551893412126692425745),(973,1026942225773895887),(974,127007553347786),(975,3440734),(976,3481903),(977,125358554357967),(979,2029367054479845957654),(980,684577382480478230),(981,94909679945352030904270907),(982,13356541721272637874250),(983,3800452647788931833870),(984,1040432131183337622),(985,3416445),(986,932341340804694166),(987,113810192195741),(988,113812004143263),(989,932341891634380959),(991,6899915550115629490349),(993,96218006151322),(994,133606032556210),(995,16309330098),(997,12617998514),(998,96217939001494),(999,1062978718233223343),(1000,1094504467595583658),(1002,3416411),(1003,1094503917571162290),(1004,133605428519117),(1005,2744607),(1008,1044962120432017583),(1009,1040432130981970062),(1011,1612355193964904486),(1013,981897978665754648),(1014,8929278060856559296542),(1015,16309330130),(1016,102816149790879),(1017,113812004274351),(1018,3481969),(1019,522480785271013458),(1020,129206173802669),(1021,15906513068),(1022,120960977600719),(1023,1067482319471222954),(1024,11812593830),(1025,792727553399988360),(1026,3383667),(1028,12416630957),(1030,63777848885280),(1031,3121515),(1032,166029410222094),(1033,102816753819802),(1036,1094477526070509718),(1037,247607957051759260403119570950),(1038,86869271273502),(1039,3416435),(1040,127008761389254),(1041,128649974456375),(1042,216198623455870990),(1044,10201014327),(1046,114363102478481),(1047,15772434587),(1048,15772434575),(1050,15503851727),(1051,13651108582383788974135),(1052,4243016879569727856662),(1053,8375664084311025746090),(1054,96218677321870),(1055,1414193508872806426),(1056,3416427),(1057,51681006338090),(1058,25502244956),(1059,120960977207455),(1060,13893181590),(1061,133605361270938),(1062,202317320814640),(1063,3449191),(1065,127007486197902),(1066,134156727894235),(1067,13960339611),(1069,12765561280205473407007),(1071,29058523168),(1072,1094500068474699926),(1073,99517681959056),(1074,15302598860),(1076,1026942225236975816),(1077,940931148387020655640126701602),(1078,125359158419656),(1079,121506236194840),(1080,121506706440334),(1081,1053941280395296874),(1083,65288746528717261354746001),(1084,114363102093454),(1085,102816485294234),(1086,1914089222441615402),(1087,126456253759655),(1089,125908712800351),(1090,824256049930616982),(1091,1094477526070542490),(1092,544757696257672149703024877708),(1094,57179973591057),(1095,10671571089),(1096,1558295504352436253),(1098,133605361385622),(1099,66498742218954119836795020),(1100,93468153200689),(1101,1094498968359362743),(1103,134702725243058),(1104,468418345470132256),(1105,14765744338),(1106,199018786078794),(1107,62871485144761566481203340),(1108,1094503917570973879),(1109,86441664356061815668711446),(1110,1026940026213752974),(1111,109963579097225),(1112,544987235649716256),(1113,1099011914909311159),(1114,134156727762995),(1116,1094503914618151066),(1117,126455716888743),(1118,3468397745861227175958),(1119,3407966),(1120,63778922938460),(1121,101167351095319),(1123,1089997568292274326),(1126,113810125045910),(1127,59379802374192),(1128,3473502),(1129,87421510402081),(1130,7181418588),(1132,87421510336545),(1133,423369154989801494),(1134,1950088878576943126),(1136,1035946675645563080),(1138,51681006272538),(1139,8486475164689026703519),(1141,134706080940236),(1143,145657470096019569166547312004427082432546),(1144,6308692000),(1145,481935191666040849),(1146,15772434541),(1149,14295613486),(1150,1094503917571113162),(1151,118761349963929),(1152,14765744341),(1153,12766097270135124099163),(1154,87971601817742),(1155,2744641),(1156,13873608934620693921833),(1158,1089990971088339142),(1159,1666456668710273139),(1160,1801502528748806162),(1161,1026932878515363993),(1162,1094504467595583690),(1163,1094503917571219669),(1164,118760544854169),(1166,990912325283471514),(1168,124834061396685075216285780),(1169,129207382007965),(1170,16309256411),(1171,819754099772031033),(1172,14496743495),(1173,1657391190507315248),(1174,1094478076094898330),(1176,65289816507440175504367752),(1177,127008761258150),(1178,16443408573),(1179,14094483479),(1180,1089973926376063130),(1181,103366643802269),(1182,226503153811488),(1183,21475827753),(1184,14020615495787379368038),(1185,202317119479885),(1187,127558852821199),(1188,113813011087505),(1194,208915330392156),(1195,282280554205729115229634494482),(1197,15503843409),(1198,27985281116),(1199,129206576603278),(1201,1058460275534569670),(1204,111611168940177),(1205,113812742340767),(1206,13960339657),(1208,127007485730958),(1210,25503178868),(1211,423364205576634385),(1212,129205167079578),(1213,13288808598),(1214,29058531360),(1215,12215058489),(1216,1094503917571096746),(1217,36574027906474746008993826),(1218,1058448728716075162),(1219,1058449279075868826),(1220,113813011087535),(1221,1035927981598785678),(1222,1058472368484507790),(1223,124807925784691),(1224,12214255646),(1225,87421711761550),(1226,1040428282691272873),(1227,1896072624640639014),(1230,103915862720668),(1231,103915862761628),(1232,2066283060625804623894),(1233,1094498968359354550),(1234,1035927981598662798),(1235,96218408771726),(1236,120407261962385),(1237,126457931743382),(1238,133605831172274),(1239,1089973926376104090),(1240,58829241057297),(1241,100617059295386),(1242,1040432681274695830),(1244,114363102314671),(1245,2029358041783033077782),(1246,1040455772025569454),(1247,175925081907217),(1248,175925618745361),(1249,15906611372),(1250,127008761307302),(1251,1040456872476901575),(1253,1666447868322136114),(1255,166029410254886),(1258,1040455772226896046),(1260,1058470169796755610),(1262,1693419988063158328),(1264,1414162722278776874),(1265,8929206029652008542303),(1266,927828394320977935),(1268,1657381842778980369),(1269,355810211233259542),(1271,1089970077414260850),(1272,96768768688283),(1273,1058449279075877039),(1275,133055739805907),(1277,810742502202261534),(1278,1094503917571063974),(1279,1094503917638443174),(1281,16309248171),(1282,282281160255261575416230772770),(1283,1035927981665935533),(1284,6774904225824438227951665614864398),(1285,833262699832221838),(1286,102815075917974),(1287,102816619421838),(1292,1089950282781990928),(1293,103366643679391),(1294,133605360877711),(1295,1058470170803527855),(1296,121510666248348),(1297,128653464543262),(1298,972892980448051352),(1299,102816149790865),(1300,125358554357905),(1301,102816284008621),(1302,1657391190574424112),(1303,1657391190574424111),(1304,481935193277063182),(1305,8043492043707663343646),(1306,12765628834750780792858),(1307,8523233530552564129959),(1308,8523413685532976595112),(1309,125359158419673),(1310,65288783476248604570755208),(1311,7600878300365559554063),(1312,133605361385495),(1313,13208386729564038815782),(1314,96768767614991),(1316,11812593819),(1317,127008760987814),(1318,96218006151325),(1319,129208053096635),(1320,824245603361079320),(1321,129207784276138),(1322,133056342933609),(1323,128658296356969),(1324,98967590600824),(1325,1040432681274695839),(1326,13355924648408021327914),(1327,101167352135833),(1328,1094498966815842487),(1329,125359158403229),(1331,16242221173),(1332,1089970077414260853),(1333,124806650757288),(1334,8412557571359201657000),(1335,1089984369185931345),(1336,100063410806838),(1337,111613048217770),(1338,1693419988130259000),(1339,129207314825403),(1340,103366643761295),(1341,1878064824006230066),(1342,129207784317098),(1344,1040432681274720431),(1345,13960339627),(1346,66528171769948),(1347,8965919312239735300122),(1348,1094501713648107550),(1349,1040418382992457758),(1350,927840490828922958),(1351,981870484633411611),(1352,1099011915513651410),(1354,711654509138894875),(1356,6862891406993494630427),(1357,100616052662417),(1358,1035926881885814886),(1359,896331460222980056011221336171),(1360,1035927977906790439),(1361,21475221536),(1362,94911671576630320557309996),(1363,122105824769582096451960866),(1364,747786514375139103323181146126),(1365,1099011913835569335),(1366,8744693534779314937998),(1367,1950125162796302374),(1369,114359947468889),(1370,297140974715023048830978760738),(1371,134702725243035),(1372,129207784661167),(1373,127008761110703),(1374,14021182887209833275440),(1375,103366643671197),(1376,788217906391629969),(1377,129204428857486),(1378,113811266068650),(1380,202317119479825),(1381,940939005888312295069405503514),(1382,549957784193497929607120731413282958934050),(1384,127005875372207),(1385,103916131229862),(1386,6308618272),(1387,86441553765684210439553055),(1388,100066027577372),(1389,6973711533059362496566),(1390,127558852329543),(1391,113811198918825),(1392,114856586588201142180347920),(1393,117269494108169190139822114),(1394,788225053955334286),(1395,127558851551271),(1396,86441664446142054620454934),(1397,824254950418817166),(1398,100065222270992),(1399,1053962165746786371),(1400,98412599402522),(1401,3468397745862233817119),(1402,792372905794208177751364730894),(1403,8633724794875492786192),(1404,101167351930931),(1405,66526762164256),(1406,819741999908519966),(1407,534854176828936409132123234454),(1408,233653469511728),(1409,6863008500583537827867),(1410,66498483964537087903039633),(1411,66498779112442267255906444),(1412,534850550051491076043279876240),(1413,7674566196924947480712),(1416,517965638153986074),(1417,101717040857265),(1418,6973711525362110013470),(1419,128656685768782),(1420,62266653421680964301078556),(1421,113261912113209),(1422,65289853400915678606860424),(1423,7674638256168252833807),(1424,126455515504777),(1425,7969817691493806317718),(1426,122407096840672632358789126),(1427,65288783422209257534333078),(1428,1396214294466838550),(1429,13873005512194010202168),(1430,7600896314764337471503),(1433,810742502202146832),(1436,1711496515086417998),(1437,936862533759131790),(1438,5801308944721869864786460504481814),(1439,127008090218646),(1440,544992186069614648),(1441,708167594684214036332414230550),(1442,63778855829596),(1443,1040455771018895529),(1444,810742502202245148),(1445,100616052662426),(1446,87971601817750),(1447,129206576603295),(1448,12282232991),(1450,1089997561781985385),(1451,1040455771018879144),(1452,123314898239734150616121410),(1453,73450914547256639171969224),(1454,1414162721943052317),(1457,129204428857489),(1458,238048025894944),(1459,1094501165839081626),(1461,96218006151318),(1463,1094501165839081629),(1464,56523849801454888566390798),(1465,102814739316764),(1466,96218677207089),(1468,15772434607),(1472,1035947774887903327),(1474,102816284008602),(1479,4464575980583017250841)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2460996,get4 s2460996 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2460996 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x151e0b387150829 0x151c432830b0761 0x59a1d8c35b010e 0x96409e4215842a) (w 0x1140b3800b04e2 0x59c43c811a827b 0x15c09e84288ae3 0x85443785711052)) (q (w 0x59c00584150f0e 0x21c228835b008a 0x186209ec3b1084e 0x2d54270421587a6) (w 0x1c0c15643d389be 0x4741d187488853 0x10a22b8c3b702ce 0x11441e985db0ac2))) (q (q (w 0x59c0058829084e 0x4d43bd43d3808a 0x18d430b86f90d2a 0x15c401e805707a6) (w 0xebc1de85a31052 0xec42138451027a 0x1140b3800b010e 0xe7c3f7405786b6)) (q (w 0x2acc10b413d8a8e 0x20d4388813d0ea2 0xd6c02b86f30582 0x28644064057810e) (w 0x15c5a78166827b 0x21b43984057810e 0xd6e043805702ce 0x17441c284191241)))) (q (q (q (w 0x138c10b86ef14ce 0x215443989470b6e 0x1bcc1608717124e 0x10e40ae82cb086a) (w 0x1140af843302b2 0xcdc1e084030a56 0x15c1ad81670206 0x5a40c44057810e)) (q (w 0xff4370400d801a 0xd1c46740878daa 0x17a4013820311fa 0x10345108139120a) (w 0x3740b382c307c6 0x10841a341698776 0x1fd40b182831266 0x15642ae87a90f66))) (q (q (w 0x48c2f482af0406 0x1054090813b0282 0x244c1d5809302d2 0xb0c0b380dd05ba) (w 0x14fc0228219058e 0x5a602b83bb016a 0x28c1f881350fd5 0x17a402d8119061e)) (q (w 0x288409c890501b2 0x14a20c4c167081a 0x19cc26e8283001a 0x1ecc38c87f50d7a) (w 0x15642ad855d061a 0x17a4157888d0406 0x4fc0a081230fd6 0x8640b381210276))))) (q (q (q (q (w 0x1052006c455008a 0x5a45c0800d0312 0xeec05a853f05c6 0x25b402b400d80ae) (w 0x2682006c00d02d3 0x11435486951542 0x85e09e86168313 0x28b422a8ac9162d)) (q (w 0xacc2ae87f5027a 0xc361018b8e827b 0x62413f84751281 0x58c3d9893303de) (w 0x226415989a10ab2 0x44c08a83dd005a 0x25fc0a081210126 0x1140b3800b027e))) (q (q (w 0x59c08f8427081a 0xeec20684d506f6 0x340b3840d0a5e 0x39c0b3411380ae) (w 0x100409e8940823f 0xe942ac89bd0f66 0x1c0c1f081310566 0x26a402d80270afa)) (q (w 0x21c401e8a1d084e 0x28c4bf886f023e 0x59c1f983e3008a 0x59c1ea83a8823f) (w 0xacc580855c827b 0x5f4227845304b2 0x11f4241849302aa 0x1c0c01283a5084a)))) (q (q (q (w 0x21c442583e10bca 0x39c4d483190f86 0x28c08f897f10de 0x44c20a83f3027a) (w 0xb0c0b380450776 0x59a006c00d00ae 0x5a400640579436 0x44e42286b6801b)) (q (w 0x47e00683530619 0x270209ec4090019 0x20a4007c203001e 0x4fc0a087eb0bd2) (w 0x864006835302ce 0x117439b4169808a 0x213424c820103fa 0xfac1f484cd0fea))) (q (q (w 0x82c226855d07ce 0x341a98131055e 0x5f6022821904e6 0x3e0068353001d) (w 0x17a40b3817d0a09 0x11410c8273001e 0x5f619a8347016a 0x28c34180230231)) (q (w 0x5f4105c7eb0313 0x5f619a816902ce 0x141413fc1310899 0x9cc0b3800f0bd2) (w 0x278c10580450432 0x59c1a3816902fa 0x17a20b4c335016a 0x9cc0068367001e)))))) (q (q (q (q (q (w 0x1fac05a80450432 0x220c19a81671226 0x340b482ed0586 0x5f608f86f482d3) (w 0x82e006835f0d11 0x25fc007817d0df9 0x320bec0450156 0x3944d1430d8826)) (q (w 0xc3e0b380450236 0xddc1d38349061a 0x341af87a310ca 0xcd60b4820b0846) (w 0x1bac3078273001d 0x11419a86f30d42 0xcd6006816906c6 0x80c18781211141))) (q (q (w 0x17ec4bf805d08aa 0xddc05186350c5e 0x59c02287a3097e 0x82c006836306a6) (w 0x4fc00b80c4861f 0x18b414283bd0146 0x114187815f02b2 0x341b0836302ce)) (q (w 0x5a41058423066a 0x5f609a817c861f 0x18442eb83c50549 0x184c30586151432) (w 0x11441b1817d0c2e 0x340b4830f084e 0x219417c83fe82fb 0xd7c1a983af076e)))) (q (q (q (w 0xa96006842708a2 0x18842fd882911e5 0x4fc30c86290c62 0xd8c0b380450276) (w 0x15fa17cc00d02d2 0x115426185d70786 0x18bc31486310c66 0x109c22883530c6a)) (q (w 0x5a4187817d001a 0x244c1a48682866b 0x5a4006835f066a 0x28c062433582ce) (w 0x18b41428347802e 0xbe419a815f02b2 0x11418782a502fa 0x341b0836302ce))) (q (q (w 0xd4c044416982d2 0xd4c0584089801a 0x262a058c203001a 0x21b4451417d836a) (w 0x5a400682f506f6 0xbd64238166854b 0x1bea17cc2ed074d 0x147a187c6151362)) (q (w 0x1174244848507d2 0x15142a1835d12aa 0x15f409081690782 0x59c0a0813f0276) (w 0x1bf40588616866b 0x341a9830f066a 0x1ecc2ab88050242 0x1fd42ad87190ab2))))) (q (q (q (q (w 0x1144bf845b0aba 0x2c60b38141027e 0x185437d800f0c65 0x3c26186fc861f) (w 0x9641878217101a 0xbb4489886f12fe 0xfbc1f9886d1452 0x59c02283e30652)) (q (w 0x3e1528169001a 0x2c400782f502d1 0x5044d4400f854a 0xb1c165836902ce) (w 0x3e0b4800d001e 0x123a058c79b0019 0xd7c167886506ea 0x5a4058800d06c2))) (q (q (w 0x269408d40b1801e 0x264044868d00c2 0x27bc4a386e70832 0x1a84375860f10aa) (w 0x10e40ae84350de6 0x2c40af843302b2 0x114007833706c6 0x3e0b4800d02ce)) (q (w 0x2e04141842111e9 0x3c2f4811f0406 0x15743fa85590f66 0x86405a8273055e) (w 0x268a044c131008a 0xd9c1bb88e10842 0x48c20780891452 0x3c441800d008a)))) (q (q (q (w 0x108447a849c8113 0x80c2ae8b810fea 0xd4c09a871d023e 0x11410c8273001a) (w 0x17a204cc0b5001e 0x59c04480990272 0x20142d784ee8113 0x2541d9842f07d6)) (q (w 0x124413f873f0aae 0x48c09882af1072 0x21c10d89e304e6 0x2563ba80450432) (w 0xcb42a680c9112d 0x1cf41b481350406 0x4ec3f5800d0bd2 0x254180813902ce))) (q (q (w 0x86c05a800d02ce 0x4f43f58089010e 0x21e3ba80450432 0x3c044c3190e8d) (w 0x104c17a4095827a 0x4f404380b1801a 0x2d6072888e810f 0x59c3f580990bd2)) (q (w 0x11f204ac095010e 0xc8c19580998376 0xc04441800f059e 0x2d439e411f801a) (w 0x21c0b3800d023e 0x8b44bc411f812a 0x102c02b800f008a 0x2c40b380e9001a))))))) (q (q (q (q (q (q (w 0x15e0438095023e 0x1b9435a86c30109 0x26ec0b6816b02ca 0x18ba043c2590f4e) (w 0x6f40438635097a 0xa40498417046e 0x24142468703105e 0x1740e6811b023a)) (q (w 0x59c022800b0826 0x341b0836306be 0x11602b820b001e 0x46c4298425105d) (w 0x3c0b3805d062e 0x11402b800d0826 0x343dc8166801b 0x622006c30d00ae))) (q (q (w 0x360068167027e 0x2fc06282430121 0x11612c8214801f 0x15e31181310c7d) (w 0xf34043c8450dbd 0x25600687b30faa 0x1472058c00d15f9 0x6fc2188581030a)) (q (w 0xe0c1b982b109fe 0x53404182af09ce 0x1e441478095051a 0x49c2fe40838f66) (w 0x25c31640e9825a 0x20a4157411f8d42 0x161c333412383a6 0x1eba09ec65f0cba)))) (q (q (q (w 0x199c35286f50096 0x1e0c04a4165801a 0x49c32240958126 0x4ac30c41678cbe) (w 0x5ae00688d482d3 0x6f60068af1150d 0x1084197859b07f5 0x3438941d38bde)) (q (w 0x8561b585868417 0x2b6210bc0d50379 0x1c0c068826914b6 0x22fc3898083055e) (w 0x20e00684eb0ac2 0x296c08c80a30245 0x1c4c04187030276 0x13ac2b082af04d2))) (q (q (w 0x13c08b4083801a 0x50454d897f0146 0x158425082af0106 0xf8c0de80c909d6) (w 0x5ac3264083801a 0x48e1018612822f 0x15844bf82ad02d6 0x4843c0800d09d6)) (q (w 0x20c0908b510272 0x6f406881170192 0x5ac333408387c6 0x16aa041c3e30106) (w 0x85c04142198fde 0xb8c435408387c6 0x1ba437e82178f0e 0xae418186eb0cf6))))) (q (q (q (q (w 0x3441e58b39022e 0x6f42b087d50f66 0x341f184eb117e 0x8b651088e6822f) (w 0x29c116813b1699 0x16841b58116845b 0x20e04184230b36 0x20c043c5f1010d)) (q (w 0x6f2041c00d07c6 0x85c321411781a2 0x22fc08b85610f66 0x1af436683e309d6) (w 0x1b5c00686cf0ce6 0x18f40b7842a842f 0xb4c116843d0882 0x35c54a848b099a))) (q (q (w 0x13a4273886b08aa 0x190449f864b037a 0x85c0e986470c72 0x15841f181170106) (w 0x213c45f87b309d6 0xe5206bc00d0f3e 0x1b0c33c878705c6 0x10743a6416f8dce)) (q (w 0x21ac27d82d30b3e 0x5bc22a87070e0a 0x122c21783e3127e 0x120c26684cb0bde) (w 0x12841f184e909ce 0x1ecc275856108ce 0x343cf884f117e 0x169c48188fc82df)))) (q (q (q (w 0x5bc10b422d801a 0x2a9a06bc0d70106 0xb541568187164a 0x185c10183591592) (w 0x122c37c866b0272 0x13a4273822d01aa 0x19441fb83f9037a 0x1bcc33f86c90de2)) (q (w 0x1ecc2bc85b501ae 0x1cac08b85610faa 0xf8c27588bf0bee 0x35e0068083042e) (w 0x1b7429682d30609 0x122c26685ef02a6 0x139c15f83570906 0x15e449f886b09d2))) (q (q (w 0x22fc2fb85610f66 0x1afc23383e309d6 0x3436586750db2 0x20e06b80830dc6) (w 0x28d206bc0250235 0x5a20b7c8450f2e 0x101c0414169824e 0x6f618188a48107)) (q (w 0x182210bc4551591 0x1802116c65d025a 0x8de2198159086a 0x2752139c1f70559) (w 0x854375427f8842 0xaca10ac6cf0fde 0x8a42a9428392fe 0x105c0de42a59166)))))) (q (q (q (q (q (w 0xb4e2d685a10597 0x44c2c385e106d6 0x23c2089c6ad0d6e 0x2dc216ac00d12fe) (w 0x13a40648a230096 0x15643d9876b1672 0xbd600681f70562 0x4c409980b50bf5)) (q (w 0x2dcc4478258816b 0x2d608180b50c32 0x5a430d81310c6d 0x190c2c3864c82d3) (w 0x22fc3ea83cd019a 0xb5209ec00d027a 0x2b4c154425996a2 0xaa63e5817b1456))) (q (q (w 0x8a415482f5019d 0x44c510825905aa 0xaa620683e30106 0x2d9c4598ab709e5) (w 0xaa421182d50452 0xaa61f180830226 0x44c15480b502d1 0x2832154c3e30106)) (q (w 0x4fe09f82f58146 0xc0600685f11671 0x3445f80950621 0x33446a864c812b) (w 0x25600680b1012a 0x111c2ef430587c6 0x8a405282670756 0xc1609f83bd060a)))) (q (q (q (w 0xc14470836b0279 0xaa409f83bd1442 0x4f61f180830226 0x3409388d50ccd) (w 0x210426087ac860b 0xc0c45f8b450b0e 0x3418286430c9a 0xaa409f813d060b)) (q (w 0x44e04183e30226 0x1adc0de880f1089 0x964512413d8d5a 0x96409f809484b3) (w 0xc1447f80b4812b 0x4f4555840d012a 0xe642cd83b7082e 0x20c1f18113071e))) (q (q (w 0x3457d8696812b 0x181458f810c816b 0x1c4c393851703e2 0x2d4432c80cd09d6) (w 0x3431f86ad016a 0x28c170897a8227 0x44c02b81270cb2 0x28841fd83290662)) (q (w 0x17b202bc0830c7e 0x103402b4113871e 0x74c08980830d76 0xc9404c8a21012a) (w 0x74c08983fb065e 0x18a202bc0951442 0x49c098865f05ea 0x21e1f18086812b))))) (q (q (q (q (w 0x2b5204cc00d00ae 0x2b5209ec00d0242 0x1f3c067813d012a 0x44c1fd832f064a) (w 0x1abc322809903a6 0x34510808300ae 0x256106825280af 0x26632188910cb9)) (q (w 0x14e2067c78b1545 0x36c3e1413d801a 0x74e06d8136827f 0xfdc1fc8a630431) (w 0x1adc2c3836b041b 0x9661f186b30d5a 0x19ec374856b0df9 0xb8c18085870d8a))) (q (q (w 0xdac1f184330f0e 0xf8c18042a9801a 0x5dc15a893a85eb 0x1baa182c7871266) (w 0xbd4182830d8b0e 0x101c10c836b0552 0x8661fc83f707c6 0x83621982a90419)) (q (w 0x83410c89d50f0d 0xdac1f182f5061a 0x8661fb820d0b42 0x86445980b306d9) (w 0x20c02b8259041a 0x8660798b84841b 0x11ba0d3c201034d 0x211212cc6d3162e)))) (q (q (q (w 0x3404340cf819e 0x1ada106c20d010f 0xaa61f186ad0b0e 0x166c2d0836b1276) (w 0x20c02b820d0846 0x19ec29486fc85eb 0xb8c0c184e909ce 0x1e1c0b087b30b0e)) (q (w 0x85445f830115de 0xdac1f1829f0542 0x34211859b0b42 0x2c5c51786d0842b) (w 0x7dc0b243018dae 0x1cac2da83010b0e 0xf8c17a82a5007e 0xdac1548215157e))) (q (q (w 0x834211859b0b42 0x21c00680570106 0x8a410c836c810f 0x8361f1816a82cb) (w 0x1aac35886710ad5 0xb8c1f1800d0d76 0x20c02b86b30f0e 0x289400a80c68107)) (q (w 0x29ac41d8165096a 0x3d415089d9053a 0x4fc49d80f3053e 0xbbc43282cf081a) (w 0x6dc02b83f707f2 0x118200ac083010e 0x3ce210823704fe 0x3d6308812d0cc9)))))))) (q (q (q (q (q (q (q (w 0x19ac550804b1021 0x24c04a413f8dae 0x2c08c882901ae 0xab204ac0db03a6) (w 0x7dc395855704e2 0x1a7c43540d7801a 0xf8c06b86990cde 0x1ecc01f878705c6)) (q (w 0x543958557117e 0xfc09f800d00ae 0x5407988d10f42 0x103404a800d010e) (w 0x15c041879f09fa 0x5604382ef001a 0x15c00a88a916dd 0x78200ac083010e))) (q (q (w 0x342e5405793ca 0x18dc09985fe8107 0x25600684b0810f 0x21a06bca330ccd) (w 0x44c1be408781d2 0x37206dc01511c2 0x99a074c78714c6 0x3ce0bd89b50a2a)) (q (w 0x43a085c00d0215 0x34086410f801a 0x4460068110821b 0xf4209fc00d079d) (w 0x341a04165801a 0x856006834283a7 0xd1210cc00d067d 0x343bf4237801a)))) (q (q (q (w 0xa96006872884ff 0x1ce2154c00d0ef9 0x3445542ef801a 0xc0600688da85eb) (w 0x178a182c00d0e55 0x34275430d801a 0xca6006879e861f 0x17da195c00d117d)) (q (w 0x34468432f801a 0xa4600682908663 0x6ca188c00d0621 0x3434541b3801a) (w 0xfe006803e866b 0x159a19fc00d1085 0x342524341801a 0xa9e00682a68687))) (q (q (w 0x158a1a2c00d0fed 0x345044349801a 0xd7600688c086b7 0x153a1b9c00d1509) (w 0x345434383801a 0xec600688b0870b 0x16521d9c00d1595 0x3456a43c1801a)) (q (w 0xf16006876a8787 0x76a1e5c00d0f5d 0x3447241db801a 0xf3e0068976879b) (w 0x2c421e8c00d15e5 0x345a043d3801a 0xf860068b4287ab 0x1cb21f8c00d1679))))) (q (q (q (q (w 0x343a743fd801a 0x100600688bc87ff 0x36a006c00d15d1 0x7ac01f40db90da) (w 0x102e0f6803e8807 0x1036085841f1531 0x852214c043021d 0xc407c442b8966)) (q (w 0x3a61f980e88883 0x7c4226cad1007d 0x85222dc2b11546 0x12c10a447595ba) (w 0x123e065810c891b 0x12462b0853b15e9 0x444252c517061d 0x15842f0886a8223))) (q (q (w 0x1bb4258c30f060a 0xb8c1f1867d0d8e 0x1bbc099864f0f0e 0x1a0a259c6150dfe) (w 0x1bfa259c4b3009e 0x193c3c382e30962 0x1bbc2598669024e 0xf8c33e86c70dda)) (q (w 0x12f63d9832a8967 0x48426ac3bd0829 0xc142da44e38966 0x13fe241849d09d7) (w 0x49c3278031160d 0x1416090888f0cd2 0xa424083c10df5 0x13fc282802b0aaa)))) (q (q (q (w 0x12cc2718a2906a6 0x73c08044e38dde 0xfa0e8c49303a2 0x7c40fb84ff9492) (w 0x1da28ac4e30a0b 0xec28ec0f9017a 0x282a28fc4150e42 0x31c12089ef00ca)) (q (w 0x3e407d806b0072 0x147c2078a29011a 0x2b0433481270c9e 0x7c40fb803f0a2a) (w 0x12cc09086ef09c6 0x19618284ec8073 0x193c09681370cd1 0x12ce01c86150266))) (q (q (w 0x12ca271c561061d 0x4cc334864f01b2 0xe601c8615025a 0x185409881390c9d) (w 0x18cc0958669026a 0x6dc41e40398072 0x13b60f8820a8967 0x6d40d5883d02c1)) (q (w 0x147e4cf81ea8a2b 0x1ed2294c58902c9 0x14a43af452b8192 0xc1449e452d81aa) (w 0x1ad41e586968a5f 0x1e4c14745399552 0xf8420686ae8a7f 0x10362e2832887c3)))))) (q (q (q (q (q (w 0x13622a1c2030939 0x1366198852f0fea 0xf1208bc3e7022d 0x6bc57243c587ce) (w 0x2c5c2f584e48a8b 0x15362ea830e8a8f 0x2c122a7c87d0661 0x1cf444b455387f2)) (q (w 0x159e387810a8ac7 0xc322b5c5b10661 0x6040f44571890a 0x15fe2bc832e8afb) (w 0x5922a7c3030a9d 0x12f427445818606 0xc0d1881a8b13 0x1404188810d051e))) (q (q (w 0x16561958791065e 0xd561ab83550ad9 0xd722cdc1330415 0x49c157435d8986) (w 0x16ae0c988008b47 0x82a2b3c567055d 0xa7412545af824e 0x92c12e89b88497)) (q (w 0xa044dc424b8182 0x15ac239424b8496 0x15ae13886ba88e7 0x92a2dbc36310ad) (w 0x1e1c16783990736 0x840f780710026 0x105419285b71506 0xef40b0839d06c6)))) (q (q (q (w 0x92e1038059040a 0x18dc322885b0c7d 0x4fe066813e864b 0x59a05dc0bb0751) (w 0x1f541f08325027e 0x24c187832b0a2e 0x29cc09480bb0182 0xe6c47d82090396)) (q (w 0x1e1c43482cf07c6 0x1c43908013082a 0xb4010830b062e 0x92c1b18969004e) (w 0x20b205dc31505fe 0xc3a05dc0bb06c6 0x86c148412991ba 0x13941c484ce827f))) (q (q (w 0x82618285e10b12 0x92e18b81b90901 0xaa2148c04b046d 0x265c19442a98082) (w 0x15e0fb8056864b 0x126a1ccc12b0785 0x2940b4439b9446 0x343ed8290873b)) (q (w 0x133e1e1803e87c3 0x27144298317084d 0x1fb453d832a8a2f 0x1ba2dbc6690cca) (w 0x6dc23d40338066 0x16e6252875e80df 0x8522ddc1411535 0x204c0b045c786b2))))) (q (q (q (q (w 0xb9c24c45c9831a 0xc8c1a745cb85ca 0x230c1c145d386a2 0x111423145d58622) (w 0x2a0c42b829c888b 0x175e39d833088c7 0x115453084170649 0xc960b186d10dae)) (q (w 0xdb4120897b050d 0x96c0c688b3088e 0xab42b085468bb3 0xdb40d881cf0fa2) (w 0x9140b084c104d2 0x1ec401f81f70bb2 0x8a412d818d064a 0x12bc1cb41cf8d9e))) (q (q (w 0x56c27984d3088e 0x227c546415b8452 0x56e0bc822902b6 0x9164e7853504b1) (w 0x19741f38127019d 0x33e07580e50d96 0x2c64122819f053a 0x33c32142458da6)) (q (w 0x9140d882a1053a 0x105c21086d306da 0x5e40b182291166 0x33e0ad817b007e) (w 0x2a8c1588b75007d 0x49c085850f0aae 0x37c07286430cba 0x24c114829d0192)))) (q (q (q (w 0x200c08d822c82b7 0x77c0d8c121004a 0xfc59088bb03ee 0x56c0cf8295036a) (w 0x8a40e7826302c6 0x33e11487cb019e 0x42c501850b0d95 0x24c33986bd0cba)) (q (w 0x143c0a58527014e 0x155c41280050876 0x2a8c0fb81df0846 0x6ec0d8803f14c2) (w 0x60c0c981990b56 0x67c14a81c7151a 0x16f43e5824102b6 0x8a412680cf1032))) (q (q (w 0x29844298422800b 0x33a0a5c5bd019f 0x16f40dd8025005a 0x120c23e814a819f) (w 0x16fc01581f7093a 0x8c0f7803f16ca 0x16f41348229053a 0xa7406f80e5073a)) (q (w 0x8a42318353019e 0x52e28282b0819f 0x297c0b4415b8aae 0x52c1e285588333) (w 0x143c0858b730cbe 0x324114819902b6 0x24c07580e501be 0x226a0a5c0cf04b6))))))) (q (q (q (q (q (q (w 0x56e1a88423074a 0x12e414c843902c1 0xd440ad8179088e 0x22e40e38025005a) (w 0x8a4067814b110e 0x29ac3e240cf86da 0x8a444381c70b92 0x21fa0a5c241031a)) (q (w 0x29842238a6b1456 0x52c015802306a2 0x99c131818d0482 0x14114836d019e) (w 0x99c0a5892c800b 0x28a2067c22904c6 0x10dc0e4414b9202 0x5e61a9821482b7))) (q (q (w 0x2ea0ccc1470aa5 0x55401940bb8292 0x44e16281128067 0x14520d8c14d0a35) (w 0x2e120e3c05b01ca 0x9c432b41c981d6 0x77e1788444839f 0x402122c4930be5)) (q (w 0x1aea00ec0ed003a 0x1ab2076c62304fa 0x96632e86cb01aa 0x15f212dc0d50b01) (w 0x62c44241af835e 0xa563ea825a84cf 0x19aa14cc20309b1 0x15ac34b42f1839e)))) (q (q (q (w 0x199453a866a864b 0xe5e13882ae86db 0x80c2ff439d8dc6 0x1116101820a878b) (w 0x120200ec01d01f5 0x8da07dc47902b6 0x6fc0d8415b807a 0x19aa145c28b088f)) (q (w 0x29c231c61b04fa 0x11e6134826314be 0x27ea240c0a714a1 0x289c257c205040e) (w 0x13660b4829f09a7 0x24ea269c15709a5 0x19a226cc16909b2 0x161c1b9836b0976))) (q (q (w 0x21b40a5450587ce 0x5aa28ac66306ce 0xf8c26a451b87ce 0x197c28a84bd09d2) (w 0x13a63338a230a36 0xcac40f881d0951 0x105c10882270cd2 0x13a43ad8a53052e)) (q (w 0x12bc102828903aa 0x2b4c17880648513 0x197a0f2c1f103ca 0x19ac28284e981d6) (w 0x19740f2829d0cce 0x92411d86630176 0x293c32f40bb895e 0xdcc3348073070a))))) (q (q (q (q (w 0x13a20f2c9850192 0x261433581e507ce 0x12bc144823b0176 0x48426c8637144e) (w 0x134c58a893a8177 0xf1410541e58176 0xfc02c80870477 0x2a22124c6630f0e)) (q (w 0xdcc3354289841a 0x19a4257c3e3070b 0x52144c28909a7 0x9241a744d990da) (w 0x1d3421f82d102da 0x1422a84170cae 0xcdc33584610cb2 0x21b432f8015022e))) (q (q (w 0xa2433287870c6e 0x134c33183310e76 0x92410686668493 0x121c37e42498812) (w 0x116422b867f0d92 0x127c24e842d08aa 0x10b618181d28513 0x11660628243017d)) (q (w 0x1abc0668a950c7d 0x6941e64461951e 0x134e0968726890f 0x182a274c12d0c05) (w 0x2c0c34e4505825a 0x2b6409382f08a2b 0x12ae255849c8a37 0x10f2293c3590a85)))) (q (q (q (w 0x212c00a417382e6 0x150e13e86188a6b 0x151e1bb83b90751 0x195a2a9c8571199) (w 0xc5c4c444e989d2 0x245c17d82ce8ab3 0x15ae12380fc85f7 0x5922bec0311111)) (q (w 0x13ac24f458181aa 0x16ae0fa897c89d7 0x197a2dec38d017d 0x20741b645058a0a) (w 0x1bfc49586fa8b7f 0x4ac33545c98dee 0x16ac18745d98c6a 0xabc387841e8b57))) (q (q (w 0x178e101859a8bb7 0x5f22dec3930b79 0xf9c1c2417d80be 0x49c32443858c6e) (w 0x123404c45e78cc6 0xfc19785790b1a 0xe41c28161035a 0xb3c1ba854702ce)) (q (w 0xd4c1b1836706ca 0x21c43b897b05a2 0x8f414083a906d6 0x5a41de8121014a) (w 0x27dc1d440998bce 0x179c20a80a510da 0x4840b483bd0132 0x8f44168014847b)))))) (q (q (q (q (q (w 0x179c043886d10d2 0x26405283a9082a 0x8f60908169077a 0xe3c11e82f3001d) (w 0x25ec1de84150752 0x5a40908099014a 0xd4541802e801f 0xbe02988570616)) (q (w 0x7aa01ac3430c99 0x7dc201423d89da 0xe161e0828183e2 0x3a2f4c1f70a5d) (w 0x150c56c81210626 0xc4e32882ad0562 0x27404245eb89c6 0x18dc0b1876904aa))) (q (q (w 0x289c3e188010c7e 0x7f401f85fd1492 0x7c40fb82030402 0x15842a58121055a) (w 0x18f456c830f0a9a 0x21632886410c8e 0x121424c833908e1 0x193422a87e7033e)) (q (w 0x1445b1864b0502 0x20042fe816302f6 0x16d432881f10406 0x1cec1958841060a) (w 0x144043409d8662 0x274105831300b6 0x276042830f0ac2 0xab42a18781001d)))) (q (q (q (w 0xc3c1e185610242 0x194404e803f03ee 0xa042f5400f810a 0x3e00780290046) (w 0x71a042c15710c5 0x2760da80e510f6 0x17f40fc80870415 0x17c029805d007e)) (q (w 0xffa0fcc00f0c86 0x192a189c65103ee 0xd341a9831310a6 0x73422a80348627) (w 0xc4c31d82df0c96 0x7e41a6835106a6 0xd600786430ca2 0x28ba0fcc281093d))) (q (q (w 0x58c0f7803f090a 0xd4c1a782d10fce 0xcc42da873b03f2 0x19443258455060a) (w 0x9c18b864d12b6 0x3c3218035005a 0x1934013802d070a 0x3c3218035062e)) (q (w 0x112c0cd8a4a801f 0xbf40ce8464806b 0xab424a84e48337 0x7e602c8970833b) (w 0x11ea17ec2311599 0x1a642ca43138ffe 0x53403d824f0d3e 0xe0c18881ff0462))))) (q (q (q (q (w 0x7fe105854d079a 0x268c42a80b30535 0x234a059c37b07b6 0x174c16743398192) (w 0xbe617c88e0870b 0xddc16f82c10709 0x50456043858b4a 0xf40f38474892b)) (q (w 0x54452e867a88eb 0x17341044151829a 0xcfc2b784a30413 0x16c424289e108de) (w 0x15c418785030662 0x8262b782088a87 0xabc1c1810504a5 0x152c2b0826b0426))) (q (q (w 0x3541f64105861e 0x164c10d883f16ba 0xc3c281856f0412 0xfb60828589063e) (w 0x150c25185090935 0x1fd44f0846f067e 0xc3c28183310b62 0x162418f85710712)) (q (w 0xbac477433f890a 0x126c136831f067e 0xcc43fa82ad0782 0x15c41c4830f0ac2) (w 0x1b5a136c4850b12 0x15e4235821908a2 0x2041b842eb8942 0xbac25688a5078e)))) (q (q (q (w 0x15b417384570df2 0x16c419786f10d92 0xe24195881f0662 0x160c24285890ae2) (w 0xc7420c83208103 0x16c424b8081057e 0x8242b785890662 0x80433f81fd090a)) (q (w 0x1eec36b40818de2 0xd0c1f683550cd6 0x86c41f84270102 0x82401f819f0942) (w 0x7c40fb85430ade 0x1bc4364867f04da 0x15c41c4830f0a06 0x1aec37e84850b12))) (q (q (w 0x19ac04983388103 0x41415782530706 0x1584040826b0426 0x20635d830f0a96) (w 0x1532082c1210415 0x1644353820984e2 0x7dc2298a550d26 0x119c21383c10686)) (q (w 0xd5436a42138dfe 0x18541868a9f0996 0x7dc101856f0d26 0x1bb4363867d03e2) (w 0x27ca136c353090a 0xafe0db831314fa 0x14ba173c3c30d25 0xb9a0f9c1f304f2))))))))) (q (q (q (q (q (q (q (q (w 0x1f40b242798072 0xcbc2c680d30622 0xb9e0a1851c80fb 0x19a2175c0390415) (w 0x1fc430a86d50852 0x9e40da8a27158a 0x24c197850109da 0xa424a43138072)) (q (w 0x11c419d82a50cd2 0x8f401c8279033e 0xe413c8a6f00a2 0x121419885b10126) (w 0x9c412a431f8daa 0x20042c881630d4e 0x173c0f8845314aa 0x1fd437f8279109a))) (q (q (w 0xc8637d84270662 0xc3c2a58093063e 0x117c502431f8df6 0x7ac0f8849b145a) (w 0x11c4452819f0346 0x1bb433e834d05fe 0x1dbc19885b10fea 0x9e418285e1090a)) (q (w 0x184152866883d7 0xc8219cc279007a 0xc7c19c81eb06a6 0x1bfc04980390df6) (w 0xc4c35c830f0a96 0xbac0f88ac283d7 0x16c33442eb84f2 0x7ac175803d054a)))) (q (q (q (w 0x7ae049803904f2 0x7c41388ad10d4d 0xbae13c820b0a9a 0x1ec2189c27100fd) (w 0xb41a842398472 0x15c411a854c863f 0xe415743218ade 0x62c227433984e2)) (q (w 0xd7c4b1433b832e 0xe417586fe867f 0xd560e5883a85d7 0xce2109c0390425) (w 0xce637f83050aae 0xdc621480430855 0x2a94109c26d0425 0x13d413185210422))) (q (q (w 0xabc49f81fd04d2 0x754376867d0416 0x16c4187850304f2 0x1bfc27c81eb0662) (w 0x1a9c18285570072 0x84c2e441d58672 0x75435c82bf0df6 0xe413c86ff09f2)) (q (w 0xc142da8557084a 0xe617583310b62 0xa5a0eac4d70a99 0x5ec0f48a8106aa) (w 0x27a4229847483d7 0x98e26183488427 0x1cec21e426d8c6a 0xe42d08331082e))))) (q (q (q (q (w 0xe7c317845504da 0xc244b1879d05a2 0xedc3168865075e 0x189a136c6270c6a) (w 0x9e631688650616 0xd2c1db839f0b41 0x18b431387a304f2 0x4ba13cc423076e)) (q (w 0x189c3d183310e76 0x4be31a83b70c5a 0x75c175c1e9007d 0x58c172828903e2) (w 0x1d34236819f0382 0x16c40b98473087e 0x131417f85b50e76 0x4bc1828331098e))) (q (q (w 0xe420c84550692 0xebc315862f04f2 0x18b4432831b0c6a 0x105c452412f8c62) (w 0x18c419885b11042 0x4bc3ce82ff05be 0x18b431383b70f46 0x18b431387a304da)) (q (w 0x98c01c412f876e 0xe8455541738c6a 0x165c25d41c18eaa 0x188c06a828d0422) (w 0x25fc5a8861b0382 0xf5428184c104d2 0x18a4208830f0692 0xeec1d7817316b6)))) (q (q (q (w 0x18bc09783370c5a 0x150417e41738c6a 0x13941f2848b1306 0x18ac312861d09ce) (w 0x171418285e10986 0x61e22e81870652 0xe7c25384171041 0x61c31485f506d6)) (q (w 0xca42e885c509b6 0xe426182ef060a 0x18b4432831b075e 0x18d40b9843b08ce) (w 0x17741cf85a68383 0xedc1dd862d0382 0xdec3d5417382e6 0xb442bb83328383))) (q (q (w 0x75e1ac87450662 0xcc40eb85b10595 0xb440ad88a683af 0x16c40de84171042) (w 0xec19883030aee 0xdac169803882b7 0x21142c3835d0bc2 0x17ea131c48507ce)) (q (w 0x98c30c815b03ae 0xedc31688650776 0x1044207812f0c6a 0x15c20adc1730c62) (w 0x1f6401c81d78986 0x101c31a862d10ca 0x56c31481730c62 0x15b42b78a2c82b7)))))) (q (q (q (q (q (w 0xd5c2da82350996 0xd0c18283fd0692 0x18ac312861d090a 0x18b4432831b075e) (w 0x11540b9812f0c62 0x4be0ad862f0c6a 0xcca0adc2111501 0x18b404e41738afe)) (q (w 0xcbc2bc8334813b 0xa7427e8b28846b 0x18bc0b681e30a6e 0x260431842638c42) (w 0x74c293893908d2 0x14ec2bc85b503c2 0x98c187832f060a 0x24c053862706b2))) (q (q (w 0xf4013805d004a 0x187c0fb811b0232 0x39444785fb013a 0x189c1ac82348237) (w 0x456072811500ba 0x7dc31083b10c69 0x46c0908115141e 0x187c072888f0bf6)) (q (w 0x186204ec12f013a 0x12544c985fb0bc6 0x45646c83c3007e 0x18641e981170071) (w 0x32407380d90c52 0x2743118621022a 0x1e3c1f38340822b 0x186410189bf0aae)))) (q (q (q (w 0x3642fd836b0c52 0x14f42dd83a901ce 0x2743118115014e 0x12442bd409d825e) (w 0x29c08c83350242 0x78c57385c6822b 0x13ac3d0857708a6 0x18841e5862f0662)) (q (w 0x187c3818359022a 0x16c01185fb0c4e 0x27401e804f00ba 0x4b4105409d825e) (w 0x1dda08dc203022b 0xf0c105803f03e2 0xaac24f41e18c62 0x61c2b4423589ba))) (q (q (w 0x8d422a845d033a 0x10541a98a2906fe 0x12240f08121024e 0x17841f184e50906) (w 0x1fd42fd85570ba2 0xcc408d830506e6 0xe431a81d70986 0x4bc316862b0c4a)) (q (w 0x9820c3c09d0c36 0x10fc1d38163096a 0x18bc3a6845505a2 0x167c3e8847b083a) (w 0x187403f84fb033e 0x9a431884a10c56 0x9dc55e84830916 0x18d4155897f1052))))) (q (q (q (q (w 0x786198873b0fea 0x7dc130cb63007d 0x784156826383e2 0x1ecc3c881870c62) (w 0xc3c2b0893f0656 0x4b42fd86350c46 0x78604e812f0c36 0x3541bb88b50705)) (q (w 0x70420a86291452 0x15c442284c107c6 0xcac3c887b303c2 0x17ec3168121030e) (w 0x274097861b025a 0x108431841c18c46 0x65c24d8b57090a 0x157440087f503e2))) (q (q (w 0x114c16a845b02f6 0x9b60c381c103c3 0x6f417f87470c51 0x16b43188627114a) (w 0x155c4ff8533082e 0xb5422d817b0b22 0x9b60c381c104da 0x1f8429982dd09b1)) (q (w 0x18b40f082d502f6 0x78613681870382 0x2b5c0068a410c51 0xdec20f8628801b) (w 0x189c59f85a50126 0xac42ab850f001a 0x186c0f0861f03ee 0x61c0e08623013a)))) (q (q (q (w 0x7041e1400d825e 0xd8c02c8b3a83c3 0x82c08d81f10bf6 0xfc0e0809d0c36) (w 0x15bc5ac41e183c2 0x250c27c83570ae2 0x18d422a820b0b9e 0x70431586250c3a)) (q (w 0x16d42ab800d0c5e 0x9b618281e10c4e 0x1e440fe81b1051d 0xcac10584f9127e) (w 0x70431586350786 0x18a406a83050aae 0x61c13686310112 0x9b6311809d0c36))) (q (q (w 0x3bc435838b1569 0xac415784e70196 0x5417183f30c32 0x78413683e301b6) (w 0xc142ab850d0bc2 0x61c25081c1001a 0x18ac312861d0c46 0x27430d812f0c5a)) (q (w 0x211453b8630801b 0x5a408585110f66 0xdec44a83f30126 0x3404e861b025e) (w 0xdac51240ef87c6 0x5419b8005012a 0x27409780ef0c52 0x18d204ac3e3001a))))))) (q (q (q (q (q (q (w 0x3be01c83e306e6 0x140544095812a 0x1e1c00a83371092 0x3404e862d07e6) (w 0x289411481c8830f 0xbfc31383e1007e 0x212c16882d90126 0x1c041bd889510da)) (q (w 0x18640b480cd0c52 0x3404e861b0c5a 0x3bc0c3812f0192 0x10640de4095812a) (w 0x3be513803e819b 0xf040c3c1f103ee 0x98c10541bd801a 0x6f431881210383))) (q (q (w 0x260c13b819c8393 0x16d42f0849d093e 0x130c18783050ac2 0xbe20cec6250c3a) (w 0xe411483770fae 0x1920cec37f033a 0x98c31a819d12fe 0x72420a83631452)) (q (w 0x4bc31681bd0c62 0x126a0cec095001a 0x157427287f503aa 0x61c0dec2b1097a) (w 0x4840e08631090a 0x340ce8353082a 0x3631a812f012a 0x186c006811b0bf5)))) (q (q (q (w 0x27f401c400d813a 0x4be4d68038812b 0x61e30180430d35 0x67630b80430dad) (w 0xe20e0c0970019 0x12e401c41c989e6 0xb7c015898883ab 0x98e252810c83c3)) (q (w 0x10941538a1f0df9 0x140b182d10072 0xac0be81ef1312 0x78437c833700be) (w 0x29640e58ac483c3 0x78456f887b0536 0x26d43df8a5883c3 0x15dc109426d84ce))) (q (q (w 0x24c08785130fea 0xf4111835904da 0x14430b812d03e2 0x185a087c05b0cd6) (w 0x7a402881f1022a 0x21ec0e3866b03de 0x7ec57141158de6 0x1b2404d820b0a9a)) (q (w 0x4b40c1867f0de2 0x60c2a484288307 0xa7410886d7025a 0x1bcc43d81c70cd6) (w 0x289c30b81630d52 0x45444381810316 0x28c4371411583c2 0x16c406641838dfa))))) (q (q (q (q (w 0xafc37e40cd8662 0x1b8c0f086d7019a 0x45437c8039084a 0x21141ef88a4819b) (w 0x17842d884ad06d6 0xca418283310b8a 0x33455c86fd0832 0x109401c86f90422)) (q (w 0x2962066c29d022a 0x6dc43d84b30356 0x296401387f8822b 0x4540db887b0536) (w 0x27fc08789ae8317 0x62c4ca8177032e 0x1b5c066829d022a 0x43e01181b703c2))) (q (q (w 0x19aa08ac3590305 0x16620bbc617025a 0x26ba0c1c37b004e 0x1e6406484271576) (w 0x43c0c1832f0a02 0x16c33586d702ee 0x3320c1c0510c2e 0x1e640648183036a)) (q (w 0x1b5c335832f0a02 0x16c02881770c2e 0x1b5c01e81148307 0x185a087c183021e) (w 0x43e02f810f00a2 0x45617883c50a5d 0x2af20c1c127001d 0xab413b827b072a)))) (q (q (q (w 0x65e1de81688317 0x62e2b6856f0315 0x62c1a9845d0931 0x21141f183eb082a) (w 0x13342ab85b50bc2 0x288c2b883050996 0x194c32d86610cce 0xb8c4368088838f)) (q (w 0xd4c266823483c3 0xfac1f484150316 0x17840f0886b07c6 0xc1438c85570b6a) (w 0x196c33081210652 0x1cc33284550ca6 0x179c0908197038e 0x1ce00781830cd6))) (q (q (w 0xab41ab80050a35 0xfc22e81f709d6 0x155c2f080bb10d6 0xf9c08b83050cb2) (w 0x194c335807302ce 0x3c0c186610cb6 0x12c1314073810e 0x28a40158b068177)) (q (w 0x4ac2fd41178042 0x4b430d418b8bfe 0xa320c5c18b026a 0x1d3435a419781aa) (w 0x86c135828a838f 0x17041ec41e1830a 0x25b20f4c3150ffa 0x7a60f4886d0f36)))))) (q (q (q (q (q (w 0x4fc10d81dd0251 0x4fe3e880388253 0x8ba0eec37b0071 0x89401c41fb8942) (w 0x86e11380388427 0xe2111c4b70071 0x108401c42258976 0x8be2508426844f)) (q (w 0xdf2135c4b50071 0xddc01c426d8942 0xa261bc803884f3 0x1552114c2290071) (w 0x212c01c42a78942 0xb2e25084248557 0xe2169c5a10071 0x128448642e58b4e))) (q (q (w 0xc2e38f803885fb 0xe218dc3910071 0x128406e4335922a 0xce6380803881bb) (w 0xe21a0c5dd0071 0x1284336423f847e 0xd5e47e803886ab 0xe21bbc4a1135d)) (q (w 0x1284533437990aa 0xdf62508a6886f7 0xe21bfc8b30071 0x280c01c43899346) (w 0xe4644a80388717 0xe21cac8610071 0x1284228439f8bbe 0xf2e5488038878f)))) (q (q (q (w 0x231a1efc4bf0071 0x128407f43e18942 0x5600a803881ff 0xe21f4c7470071) (w 0x27fc01c43eb910e 0x16002803887db 0x24e2067c0cf0071 0x12842db43fd8942)) (q (w 0x107625085168823 0xe2210c7c70071 0x14d401c40898112 0x109e3b68038884b) (w 0xe2215c9250071 0xe1401c42fb85f6 0x10fe2a38038870b 0x3a2059c0b30071))) (q (q (w 0x1cc01c40e98942 0xf3c01e840a8073 0x5c0c7819504fe 0x23406080c70126) (w 0xf9c0b74017825a 0x1fc441e820e80e7 0x39414d82a10272 0x16c28f81b500b6)) (q (w 0x3940da829b053a 0xf9c1d9828e82df 0x16c4c6418f81a2 0x9fe06c87cc841f) (w 0x2741d9c131001d 0x2dac0908a4d0146 0x25fc297409d8242 0x113e22a8a42879f))))) (q (q (q (q (w 0xebc17783bd12fd 0x49c4c844518d52 0x484585445d8c7a 0xc422e445f88ba) (w 0x28a42078b1c88d3 0x484350845f081f 0x103c22e445f88ba 0x1092235c6a10242)) (q (w 0x9c01180f908a2 0x484063803100a6 0x1092063c45f08ba 0x109635483e306e6) (w 0x2e40138023082a 0x31c029846b0242 0xef406240b988be 0xa8a05cc1210172))) (q (q (w 0x3e4080824101be 0x117409083f71012 0x117e0e582a2818f 0x2e405b8469018d) (w 0x8c21280f8818f 0x11740908053004e 0x2de05c8469016e 0x31c05b8a2900e1)) (q (w 0x2de23481210d42 0x28a4142819300ed 0x116423480b90d42 0x48405b80bf011a) (w 0xb9a05bc45d077a 0x18c3c384150046 0x484350806900ce 0x18e05b801308ba)))) (q (q (q (w 0x1a92033c2410509 0xa0423e8a3f0eae 0x2924014802b0d02 0xd4c1b1836503a2) (w 0x2c22e812100ea 0x2e403684d48173 0x440788adb0d2e 0x4c3c3812100c6)) (q (w 0x18e350845d016e 0x1e1c04680bd0a0d 0x1c8420a40b98026 0x4c3c3803b00d6) (w 0x40403180f880d7 0x1a843c380b900d6 0x2dc009845d0242 0x18c00584e880c7))) (q (q (w 0x2c095865680c7 0x261a031c0630c42 0x1012035c4b315b6 0x18c2a640b780c6) (w 0xd6c4838282817b 0x1a841a083590406 0x1a02063c69b00c6 0x17cc35240f18b56)) (q (w 0x29c41868483090a 0x8cc10f41018596 0x167420d84a7095a 0x1e400383c90a16) (w 0x171c2dc842d03a6 0x180c0c384290f32 0x1a6c03186990cde 0x171419785790a02)))))))) (q (q (q (q (q (q (w 0x87c27741878652 0x74c03c80070792 0xa942dc810d042a 0x1a7403186990cde) (w 0x171419785790a02 0xf3434b40078652 0x124c23e87cf033e 0xbfc18186a50a8a)) (q (w 0x1e4494821880f3 0x1e601e80930212 0x54c35281fd0781 0x1a5c064850b00d6) (w 0x1a0403c84010622 0x1c01e8a3f0092 0x1aa4538890909f2 0x1a7c1a9818706ca))) (q (q (w 0x195c03186990cde 0x1a6c080843b08a2 0x17442da85570d3a 0x2c1978579060a) (w 0x51c0748414800f 0x1ae08084510d42 0x1a6c3018359030d 0x1e4003806a80f3)) (q (w 0x10ec00586570d3a 0xd6414c40078202 0x25fc30186a905de 0x18c20a8145028e) (w 0x1c1f9869b08a2 0x18c1b8860280d7 0x140434d800b0cae 0x1a84197814b0af2)))) (q (q (q (w 0xd4c00383f308a2 0x9a4297400780d6 0x80c1e7801700d7 0x2c32b80630826) (w 0xd8c30187a308a2 0x20d4350800706c2 0xdc2003c101000e 0x5200bc50f0ae6)) (q (w 0xb8c258407987e6 0xd8c20a83e30f0e 0x46c3014101828a 0x19bc34f83bd0202) (w 0x2c32b86a10d32 0x40603182d50d52 0x82c1e6819f0501 0x18c06a875f007a))) (q (q (w 0x42634b800b0cae 0xfcc0ee80e107b5 0x426084869d000e 0x103c0cf80690501) (w 0x80c0fe86030626 0x51403c83bd082a 0xac405b826904f6 0x143c3c88557055e)) (q (w 0x1a8434f81090a22 0x404354800700c6 0xafc30040698d2e 0x4060ee80e2816f) (w 0xeec34e82d1018d 0x5c08086a30b8e 0x155c03c84550ae6 0x18c4bf82831142))))) (q (q (q (q (w 0x80c3548069000e 0x2c32b8043066e 0x5c2e1407986b2 0x2c32b8063077a) (w 0x5e03c83590406 0x6f203cc227057d 0x18c03c86a5090a 0x80c00380690d52)) (q (w 0xc142da849a818f 0x148a080c6a5090a 0x105c194884f0e5e 0x40434081b7057e) (w 0x80c03184550b56 0x1a8c06380f08203 0x18c00b869b0202 0x217a00bc0690d52))) (q (q (w 0xac2063c30f00c6 0x6d414040f180c6 0x31c340805101e2 0x180c03483050aae) (w 0x271c4de4017802e 0x31e094811080d3 0x3c631681310c91 0x2d22080c3bd11fd)) (q (w 0x8fa084cb330266 0xe2c059412981d6 0x1a8451d40b38252 0x257428841298856) (w 0x18f423e82f50906 0x109c1c586970cae 0x18c1eb8a7701ce 0xe44049842b07c6)))) (q (q (q (w 0xaaa098c1dd0252 0x21b2098c1310632 0xce4059842305ba 0x4c421586a10252) (w 0x4a60b7803e8167 0x7dc105812116a1 0x4d409c8b328263 0x5740ac815f01e2)) (q (w 0x9fc32441338c5a 0x149430782030b36 0x4c60538131007e 0x10cc1c1821103a9) (w 0x1baa0a5c0d50872 0x67c23d815383ae 0x1acc06a814b079a 0x27ec36d84370866))) (q (q (w 0x5640ae86f30262 0xa1c132414b82be 0x57c1d483bd02fe 0xe64316417f82b2) (w 0xfc136817f014a 0x27ec21b82cd00de 0x57c0ac815d0262 0x10cc21c814b06fe)) (q (w 0x138413e862c82ff 0xb4417e83af077a 0x5fc37584190e9a 0x1c6437982cd08aa) (w 0x52c1bf8329109e 0x57454e84330872 0x112a0a5c15f02b2 0x10cc02581e302c6)))))) (q (q (q (q (q (w 0x251c367417f886a 0x7dc19887a102fe 0x27ec0a58591007e 0x56421a84330262) (w 0x249a0a5c15d02be 0x5fe0ae815902be 0xef40ea826d0751 0x944049811f0422)) (q (w 0x10cc187854b04aa 0x1a840bf82cd0872 0x16141da411f8296 0x1bac2e7809b05d2) (w 0x8ac180806f012e 0xdec1c384210422 0x5b422a8a75007e 0x57c2258a9d07aa))) (q (q (w 0x10d40ae81590866 0x58c3608677086e 0xcc43fa83290e32 0x52c0bf86a10de6) (w 0x4e4331409b823e 0xef41a3411f8136 0x14ba0b6c159058e 0x5b431681350406)) (q (w 0x5fc09d811f0c1e 0x52c0af8159050a 0xaba08fc09b0cc6 0x5740af81590212) (w 0x15840bf82ae82db 0x74e0a58187861e 0x3c41de80a315fd 0x47c0b6814103a6)))) (q (q (q (w 0x5fc166830f0ac2 0x52c0af8159050a 0x297a04dc09b0cc6 0x9a413e862d03f6) (w 0x10e41bc86f30a9a 0x3c60af809b0866 0x54a08fc2690ba9 0x82c0fb803f00de)) (q (w 0xde407886f3086e 0x61c219809b0872 0x38e1f980e280df 0x18b4099812b13f5) (w 0x3c60ae815902be 0x95420a810702f1 0x179c0b182d107e6 0x1b3c225844913f6))) (q (q (w 0x10d437382c1013a 0xebc350806f0242 0x10e41bc817f05de 0x56404d86f30866) (w 0x5fc53a815f02ba 0x15dc19484fd0e32 0x10e41bc837d0662 0x26c0ae815f0866)) (q (w 0x105204ec6f302b2 0x11541de823506a6 0x179c09583f30c5a 0x164454e813113f6) (w 0xde41be86f3013a 0xca419887190fea 0x56421a84390866 0x1bc090815d02be))))) (w 0x9d8136 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805979736741134342),(2,102816619053134),(3,100066095161398),(5,12215115830),(6,1245208),(7,1277980),(10,121510666289266),(11,12215099446),(14,544759510679549847462653173908),(23,114363102503057),(25,6494033124652429222030),(26,127008761127078),(28,86871888511009),(31,1425454),(34,85772108693537),(38,193138595101796551330933891078),(43,11142761248914890154026),(49,12214255649),(50,458800),(51,103916265455784),(52,69823878815972524104794286),(53,12415533088),(55,1876000),(57,481935193209544730),(60,1058472918575865970),(62,409868250168680467),(63,6368958896100904042723409526079528),(64,128655343681591),(65,66524144853024),(66,12148154512),(67,86871888756769),(68,129207382007922),(74,1058472919313989746),(76,941352938038853665),(77,1876186),(78,1876143),(79,14462490561363849658374),(80,100615985504398),(88,100066161590302),(89,120408737988662),(90,837769594369687584),(91,71032952232065436533309608),(92,68914675383286714151870601),(93,355810211233259546),(94,12214272054),(97,7416487435122425118868),(99,34758794277445106609111062),(102,8486344543255389225080),(103,842273745968218226),(107,8634058098081557733406),(109,8486529216131966288072),(110,1040451375187173491),(113,120410617634973),(116,1040456873080496243),(118,102264782405689),(119,102816149545006),(120,15369175073),(121,69822218379288214656778266),(122,1035914785378320417),(125,1058470170803470504),(127,8523413677836462268531),(128,14094164121),(130,1318960),(132,6641602578040793202721),(133,1288047087694594070),(134,1288047087694594062),(135,102816082419832),(136,17044175241230),(137,126458669998286),(138,819742003263963166),(139,564567156545865551465025839249),(141,253969),(143,6751774074693939879962),(145,128652524994609),(146,981871590654828571),(148,12550660142),(151,124259512238194),(155,87421711761561),(156,10671595665),(158,303),(159,1062978720179241074),(168,1630431714076123171),(173,1040432681274695731),(178,1558295504352788506),(179,981871590655082529),(180,86871888822305),(181,876636),(183,12550791327),(184,14462490573459618586630),(185,481935193277063238),(187,86871083253793),(190,1035941726299537583),(191,15369420857),(193,10469253151),(196,10738720921),(197,86871620321313),(199,114860719424477891580616733),(203,1414180314733232159),(204,923324245609709713),(205,1908873),(206,927820696128839695),(208,2170465435547780508135207559380998),(211,30225285546892401421156395),(212,1342130966160048171),(213,842269349196808334),(214,11745468561),(215,71032878224385271357874344),(216,32040223802814887383883816),(217,114860719424482289627127837),(222,66527701631008),(224,83566574952471),(226,1026919682966642856),(227,108207347195519275251580986),(228,124256894992498),(230,15772278959),(231,819742001720664094),(232,8744747595017273712788),(234,134155586650226),(235,8121114731),(237,3288653839),(238,14698569842),(239,15637995687),(240,6368961373795883984928796530057262),(242,6899870500373311791134),(244,15302615247),(245,69823841746828046554751146),(249,25841274978329),(252,127007485976721),(255,55010072661427373574668305),(260,8120623136),(261,393248),(262,1810539),(263,1058472368484507807),(265,100617462112370),(267,1657391190238683153),(269,102816485367922),(271,163425616602537183590800834566),(272,282280554095039643588122443794),(273,134155586912370),(274,134154512908402),(275,129208120270962),(276,102816619585650),(278,927828394321231905),(279,15705333875),(283,1504245711217672206),(284,8523229028602338467990),(285,86871082532894),(286,96218677100576),(287,1017933924792713330),(290,129207784538284),(292,121509457936414),(293,129207784562863),(300,8043708259925788049435),(301,104576031409769848825667615),(303,828762946816860199),(304,129204428611630),(305,17594266632206),(307,100617193595030),(309,124808731189362),(310,119860996235379),(313,21475295279),(316,14295916658),(320,11409670193),(324,120410819158130),(325,6368939089060275454118814315561000),(328,12322780866295170981919),(330,126034464707929516676702239),(338,17594266599438),(339,129757607059571),(340,14508844000472858901004305),(341,120410080493682),(346,1026924631440031901),(357,15436898419),(361,124259042738290),(363,194621209362531),(365,118761350357193),(370,8671010171515966210162),(373,96768433111086),(375,66528171720760),(376,100066161795102),(378,10551803340134145040406),(380,1035946675645587662),(381,8671010171516301705330),(382,981903480251269235),(384,30790016974870),(386,413),(387,1026941126128033995),(389,1058473471284658290),(391,432),(392,17594266632214),(397,124259109585010),(398,1630361895557636173),(399,113812742430862),(400,15089918592433411866656),(402,102266795671609),(403,129207784546474),(404,420),(405,416),(407,428),(408,424),(409,12322906976431257542726),(410,1062978720179503218),(412,120411020378226),(413,127006882013353),(415,129206509478086),(416,8671010171515160805490),(417,7181500496),(418,63779392733266),(420,66528238952536),(426,837770147146154099),(427,1058472919716937842),(430,66528171884636),(438,13872987458213081710622),(439,1612413472376422503),(441,8121114716),(443,842273197621723251),(447,1099002566443196530),(449,3959832602),(450,69823436008539760924442726),(452,1017928976990388338),(456,120411019985010),(458,1026941121899708530),(459,175929981067296),(461,13577857567431432994846),(462,1441271733566234656),(463,1017914133046280306),(472,66524144861216),(473,10469253145),(481,385056),(482,86871082672158),(483,127008761307251),(485,1099007517198532722),(486,3959767066),(488,409860004838113311),(489,63225878470682),(495,1026935627898339442),(496,1035947774888296563),(500,120960977551474),(501,842273747041992818),(502,1058473471284396146),(504,708167595791243854139286085654),(510,842273197286178931),(511,66527366348848),(512,409860003831472150),(513,96768432914478),(517,96768164479022),(518,371),(520,70730646661362233630933022),(526,1040445324517294195),(527,10551947470165694996502),(529,15705358563),(531,129207314391154),(543,117108257243250),(544,8117288054694580748433),(545,1612380482732572742),(546,262161),(547,32040223802816536785543208),(550,127005875372078),(551,13208413755560050876454),(557,175937364090912),(559,103916332548273),(560,8043618172539943247899),(561,86871619608606),(562,15638003880),(569,58830449360938),(572,100617259786270),(576,100615447625752),(579,58827831894042),(582,12322785372643577421855),(583,10551803340134145040398),(585,15906472108),(586,96217939001489),(597,59378997067824),(599,121506639011870),(601,1058448728514699406),(615,1425440),(616,6863017556719449718934),(617,43432789884945),(618,120960239009945),(625,321),(630,1450016),(631,1666398390298755122),(632,1769950939722170374),(635,1823994135250616326),(636,175929981050912),(638,3449143),(639,11812429870),(640,3514655),(641,3547451),(642,981871589849776161),(647,3383583),(650,8043618185727237677083),(652,14499591230488700059682),(657,113811198918822),(658,96217938968721),(660,1292583126337929242),(661,932341340804661275),(662,27506087995559712257204238),(663,3758489632),(668,747786514375157185341655736334),(669,3547439),(670,100615985512590),(671,157783878352922),(674,1058442131310518414),(678,458784),(679,486447589735653418),(681,114363102126230),(684,129206509420719),(687,15791237168294516752410),(688,3547457),(689,4462647634005372157630106764968076),(690,127007620407462),(691,252219173399379990),(693,66497598520821549844570252),(694,15052993570294320398402),(695,1842027226665984034),(696,950379),(699,3481935),(700,3514703),(702,544757696257672149703024877713),(703,335),(704,12765556771658043711519),(710,3514715),(714,145657469730894100293893100078064612884498),(721,175925618794525),(722,127008090243279),(727,3221479453),(728,3481963),(729,120960977576123),(732,409860003831472142),(734,7859263322892843270280),(735,13872987458213014601758),(738,3449203),(739,1504245710948802574),(741,202317387866183),(747,359),(748,86871620124705),(749,3357573164581626568726),(754,129207784677578),(755,125904685858849),(756,3758481440),(761,15839617250),(764,12765628834200219279389),(768,8560329705972183711912),(840,172634801659930),(900,1040456872140914830),(902,3383655),(904,13960339654),(908,3449209),(912,125358889861273),(922,55617339620463924637597727),(925,3481959),(926,117112015798416),(934,1612355193965133894),(937,1058448728514674830),(942,101167352135703),(943,10551947470165694996494),(946,113812742217870),(947,87421241925774),(952,14027399318),(955,129758144102575),(956,2629947),(960,87971601793177),(962,932341340871843994),(963,125359158263965),(968,3416379),(970,86322065391674),(977,125358554357967),(984,1040432131183337622),(985,3416445),(987,113810192195741),(998,96217939001494),(999,1062978718233223343),(1002,3416411),(1009,1040432130981970062),(1011,1612355193964904486),(1017,113812004274351),(1018,3481969),(1021,15906513068),(1024,11812593830),(1030,63777848885280),(1038,86869271273502),(1039,3416435),(1041,128649974456375),(1042,216198623455870990),(1047,15772434587),(1048,15772434575),(1051,13651108582383788974135),(1054,96218677321870),(1055,1414193508872806426),(1056,3416427),(1060,13893181590),(1063,3449191),(1065,127007486197902),(1067,13960339611),(1074,15302598860),(1078,125359158419656),(1085,102816485294234),(1096,1558295504352436253),(1099,66498742218954119836795020),(1100,93468153200689),(1105,14765744338),(1106,199018786078794),(1110,1026940026213752974),(1111,109963579097225),(1136,1035946675645563080),(1141,134706080940236),(1154,87971601817742),(1159,1666456668710273139),(1160,1801502528748806162),(1161,1026932878515363993),(1164,118760544854169),(1166,990912325283471514),(1169,129207382007965),(1176,65289816507440175504367752),(1178,16443408573),(1179,14094483479),(1181,103366643802269),(1188,113813011087505),(1195,282280554205729115229634494482),(1199,129206576603278),(1205,113812742340767),(1210,25503178868),(1213,13288808598),(1215,12215058489),(1218,1058448728716075162),(1220,113813011087535),(1221,1035927981598785678),(1223,124807925784691),(1224,12214255646),(1225,87421711761550),(1226,1040428282691272873),(1230,103915862720668),(1231,103915862761628),(1235,96218408771726),(1236,120407261962385),(1237,126457931743382),(1241,100617059295386),(1242,1040432681274695830),(1246,1040455772025569454),(1247,175925081907217),(1249,15906611372),(1253,1666447868322136114),(1262,1693419988063158328),(1266,927828394320977935),(1269,355810211233259542),(1272,96768768688283),(1273,1058449279075877039),(1277,810742502202261534),(1283,1035927981665935533),(1296,121510666248348),(1297,128653464543262),(1298,972892980448051352),(1300,125358554357905),(1302,1657391190574424112),(1303,1657391190574424111),(1304,481935193277063182),(1306,12765628834750780792858),(1307,8523233530552564129959),(1308,8523413685532976595112),(1309,125359158419673),(1310,65288783476248604570755208),(1313,13208386729564038815782),(1314,96768767614991),(1316,11812593819),(1317,127008760987814),(1318,96218006151325),(1323,128658296356969),(1324,98967590600824),(1329,125359158403229),(1333,124806650757288),(1334,8412557571359201657000),(1339,129207314825403),(1340,103366643761295),(1345,13960339627),(1349,1040418382992457758),(1359,896331460222980056011221336171),(1361,21475221536),(1366,8744693534779314937998),(1367,1950125162796302374),(1372,129207784661167),(1380,202317119479825),(1387,86441553765684210439553055),(1388,100066027577372),(1392,114856586588201142180347920),(1397,824254950418817166),(1398,100065222270992),(1403,8633724794875492786192),(1404,101167351930931),(1412,534850550051491076043279876240),(1413,7674566196924947480712),(1417,101717040857265),(1421,113261912113209),(1425,7969817691493806317718),(1427,65288783422209257534333078),(1429,13873005512194010202168),(1430,7600896314764337471503),(1433,810742502202146832),(1439,127008090218646),(1443,1040455771018895529),(1445,100616052662426),(1451,1040455771018879144),(1454,1414162721943052317),(1457,129204428857489),(1468,15772434607)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2460996 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xfc0fb817f00c9 0x26a4084409d813a 0x5740ac815f0bce 0x41e03781210136) (w 0x3f415181d706fd 0x27ec0968b330062 0x3c437587810de6 0x10e421980e11246)) (q (w 0x5740ac806f0242 0x26c08383f302be 0x118c297406f813a 0x1c441b1818b078a) (w 0x1e8a04dc0a5074a 0x3c61a5809d80de 0x24c01e82a50135 0x48407c8086820f))) (q (q (w 0x8c00d81070213 0x3c41c783931292 0x35429440f186a2 0x41e305860507e2) (w 0x6840ec82750565 0x1f423980470aae 0x1064152830503e6 0x182c0838613000a)) (q (w 0x17ec3088315062e 0xbfc19b860d0c0e 0x1402082a4800b 0x15941c2400586d6) (w 0xaa2023c43b083a 0xa74083413183ea 0x11c0b1825d0262 0x1418a802d0056)))) (q (q (q (w 0xd3c0c582ff06d6 0x26c1d080a501e2 0xb411e40058126 0x2940c58005007e) (w 0x16078802701e2 0x1600280530ec9 0x11e011801b0211 0x26e010802b01f1)) (q (w 0x50c22040f1828a 0xd8c0a48414820f 0x161d280048213 0x7dc0208aed0a5d) (w 0x23ac0ea404186c6 0x19ac0e7836c8263 0xfc18f81ee8267 0x5261d2834e8287))) (q (q (w 0xfc08a80410549 0xb2c418404186c6 0x21c0788350822b 0x10241c98041008e) (w 0x24c38883630f46 0x1bc00280a9074a 0x8bc1e3898a8083 0xd3c01687a304f2)) (q (w 0x1042ac805f1312 0x160378005074a 0x141d2841312d5 0x1402e81488083) (w 0x10616d80058082 0x14e20a4c26d0029 0xfc1178069027a 0x1bc167406980de))))) (q (q (q (q (w 0x52e0378720827b 0xb920a9c06f10c9 0x1bc0b0415980de 0x57e037834082bb) (w 0x1c220b0c06f1225 0x1bc456416d80de 0x5fe0378a2882f3 0xe520c3c06f14d9)) (q (w 0x1bc1ef41a180de 0x78e037830683a7 0x298a0f9c06f10d9 0x1bc3c341f580de) (w 0x36e03780da83f7 0x71210ac06f0569 0x1bc17d41c580de 0x3a603780e88433))) (q (q (w 0x7a208bc06f022d 0x1bc05c41e980de 0x1be0378a3a8173 0x11ca115c3c50561) (w 0xaf415c803f034a 0x1459f42338d56 0xaf441b40058b4a 0xae42c042358576)) (q (w 0x130c1a2423d8576 0x196a13ac2bb057a 0xae411e81650a56 0x16c4452427f8576) (w 0xaf415c82838662 0x9d613a86c8850b 0x1d342d4856104e5 0x9ce13882bd056e)))) (q (q (q (w 0x1804312818d164d 0x114c1d780ad07da 0x75426084dd09be 0x95412880930422) (w 0x1c640908227049a 0x2b4312418d89fa 0xe9410880c504a6 0x13041d783cb03aa)) (q (w 0x1c6427e84dd09c2 0x114c0cd8121044e 0x58c04a83ed006a 0x7dc156855b031a) (w 0x9cc361822704e2 0x20c36286850d92 0xa1413a86c90d0a 0x1aac2068234815b))) (q (q (w 0x66e3a686c8831b 0xaf415b8329109e 0x8fc35f42358d86 0x59407586be84a3) (w 0xaec15c89850192 0x95614186c484a7 0x163415e82b904a6 0x12b2129c0ad065e)) (q (w 0xaf41298211081a 0x54a0c6c18d0576 0x264c3204253867e 0x59432d80c901a2) (w 0x94415d82b9047a 0x1aac113832f0b1a 0x2b411a818d00f2 0x92c0564079849a)))))) (q (q (q (q (q (w 0x2b611a818d044e 0x1af411b803d00f1 0x15e415c82b7015a 0xaf415c8255065e) (w 0xb740f988a280f3 0x228a056c1dd0672 0x2b60ee80ad080e 0x89c362418d846a)) (q (w 0x16c43a688a50d86 0x3240b2858b0e76 0xae415b80cf073e 0x1a6411482bb057a) (w 0x63435f86c900f2 0x9f4095854c819f 0x29405386250cb6 0x1b2403c8699019e))) (q (q (w 0x14b40968606819f 0x16342af42358cb6 0x47413f80c90242 0x33c35580a71366) (w 0x1a6435e818d0d7e 0xc7c3f1424b80f2 0x1cec3a686c305be 0x92c32d823d0b16)) (q (w 0x1a6415e82b700be 0x1aac0c686bf00f2 0x17e36486bd019e 0xffa119c0cf0465) (w 0x214c1a686c306a6 0x1af411986c5062e 0x17c34281f70d92 0x174029823480bf)))) (q (q (q (w 0xaec15c805f007a 0x33c355818d0d7e 0x1a443f140538d7a 0x1a142c7850301aa) (w 0x8f42c585770522 0x33c355818d0d7e 0x1a6415c82b700a6 0x66c361405d80f2)) (q (w 0x8f42c5873b00ba 0x63435f82bd056e 0x26fa02ec0cf0d56 0x181c2c782030ac2) (w 0x4ec0a081650c82 0x29c29e811d0192 0x63435f82bb0572 0x17432d80790d32))) (q (q (w 0x32409d8b4a80bb 0xaec0b280d10c82 0x15d43ea823d0cb6 0x14c02e803d046e) (w 0x63435f82b9056e 0x1e434c80cf0d56 0x24c01e816c80a7 0xc3c2b0845a80bb)) (q (w 0x14e13a805280bf 0x1e61138b791379 0x9e40af82c502b1 0xeac12e8130819f) (w 0x4fc1938219019e 0x1e603c8095044e 0xb423282c306ad 0x254185819100f2))))) (q (q (q (q (w 0xc9c16e813c80f3 0x9e404ac079044e 0x97405b8388819f 0x5541d48a4b08ca) (w 0xc9c10c813f0926 0x89c04a831b058a 0xb419a4095819e 0xb241ab40b7812a)) (q (w 0x33e04a80b708ee 0x89c0ab82130c01 0x34451b80fa81a3 0x1342068c22707da) (w 0x77c232803502ae 0x28e201ac22701a2 0xd40e4839f02ae 0x5641d28b790376))) (q (q (w 0x2dc23b8079044e 0x1e201ac0cf012a 0x14ba01ac03505ba 0x105203cc203025a) (w 0x44c1ed409587e6 0x5fc20a40b786ea 0x12cc0c040cf86ea 0x21ec0ae40d18ea6)) (q (w 0x3ee0db84b30356 0x42a08ec155035d 0x15f40cc41318a7e 0x50658d85e8827f) (w 0x123208fc11f0a99 0x61403f41558afe 0x158428182b1055e 0x6029800080ff)))) (q (q (q (w 0x15b20abc05309ed 0x14c278415980a6 0x5b6029859482bf 0x87a026c0530099) (w 0x143c086405380a6 0x5f60be803e8303 0x19aa0c6c10308c1 0xf320c8c66703ae)) (q (w 0x22bc060419b8196 0x6be1c683930b7a 0x6de35283970df9 0x290a0ddc1dd07b5) (w 0x6fc4ab41c98bae 0xf1415641df830a 0x105c22181ee8427 0xc4210cc1b916f2))) (q (q (w 0x28f210fc383049e 0x143c0854227877a 0x8d611c89b48467 0x8e641f8779072d) (w 0xa94200804900a5 0x27e0af809e80a7 0x57e3af841f0092 0x8f61db81f5112d)) (q (w 0x92e1b983e7001d 0x31e0638b2d0221 0xb4a127c33d02c9 0x15ac0cc42518846) (w 0x64c0e241998076 0x1a20c9c1ed03de 0x281c44c803f13ca 0x117c1518449014a))))))) (q (q (q (q (q (q (w 0x3f417b82ed0ee2 0x9c0bf808b06d2 0x3c4191802d0042 0x105445183dd06ea) (w 0x3840dd822f077a 0x7a41f989230242 0x15f41c988a28043 0x840c5803101f2)) (q (w 0x8609083f301c2 0xc641f180cf07b1 0x49c335819106e6 0x21c01c8121001e) (w 0x84016c169077a 0x1e044d480448043 0xfcc48e40698242 0x8409080e700d2))) (q (q (w 0x1d40ca80188043 0x6bc09e401980e2 0x4840b083a905b2 0x112034c14b0146) (w 0x1d61fd838f0202 0x185c3db83730029 0x33e09083e3026a 0x3408080690291)) (q (w 0x105403a83f7019e 0x8f2034c12102a6 0x10541de80d9006e 0x11201bc12107f2) (w 0x1d609080458312 0xde03a803700d1 0x6c20481370ac5 0x48406c87b7120a)))) (q (q (q (w 0x840908045006e 0x4e41d9800c8037 0x28c3b340378036 0x6e00d804f006e) (w 0x3241e9812b0cb1 0x289413c839301f2 0x6c0b4812100c6 0x17640eb8666806f)) (q (w 0x744153847f0256 0x5a409082790726 0xae014801b0056 0x118c022c1f700c9) (w 0x1f8c027c03f0256 0x6c014802b11c2 0xa8c22f80328057 0xac07e80f9048e))) (q (q (w 0x6c0b480310242 0xac028804e8057 0x341fb8031006e 0x5fc1b3801b02d2) (w 0x1b4a015c36502a6 0x2cb4518403382aa 0x32424387950d5a 0xdc0198666806f)) (q (w 0xb4417087e3007e 0xde00d80a50756 0x30405f801100cd 0xf4c06386588023) (w 0x19642438666809f 0x1e540b986ac80cf 0xb440338033090e 0x6c0278279074e))))) (q (q (q (q (w 0x89a019c0630192 0x2924151806d0482 0xfdc0468107035a 0xcc01f404f82fe) (w 0xdc0088093009e 0x744011802908fa 0x23408b801d020e 0x6c010812107ee)) (q (w 0x54c0bf836706a6 0xf4a008c02b06ca 0x49c32c402b824a 0x264031802b0c7e) (w 0x6c01080110072 0x5cc01a86128023 0xea416882e104da 0x1cf41de835312f6))) (q (q (w 0x67c44c402b8ee2 0x4441e68065007a 0x354015809315da 0x84282812d0c0a) (w 0x6c008822d0316 0x138c1094033849a 0x44019803785e2 0xf12019c24d0036)) (q (w 0xccc2558575052a 0x4b4309404f890a 0x4b432c40679516 0x9a4033804f0c0a) (w 0xdac13680351612 0xeac1d482d105c2 0xcc03180a50ee2 0x141411683bd0e7a)))) (q (q (q (w 0x8409080110316 0x184a008c3530036 0xf341a1819f08fa 0x184430b80d508aa) (w 0x14141a9812d0c0a 0xd7c0e883bd000a 0x4841b081fb0136 0x62c043809d011a)) (q (w 0x8400883630036 0x19941ff866a8067 0x141a98033078a 0x6c1b1818b077a) (w 0x10442440118022 0x10620a81fb0067 0x4840c58087077a 0x9240fd8182809f))) (q (q (w 0x4409084150066 0x16401f40678036 0xee4017813c80b3 0x19c008804f077e) (w 0x54c02040678036 0x13c0338169005e 0xbe008801b0242 0x2caa020c27d05dd)) (q (w 0xebc0578415041a 0x130c18285d10082 0x664047404f8242 0xec00c802301f2) (w 0xedc1dd81530033 0x13c01dc015082a 0x484008800d0042 0x1764017818b02d2)))))) (q (q (q (q (q (w 0x8401d404f8036 0x5a40908011005e 0xd7201dc01b0316 0x10542f983e30906) (w 0xec1658041075e 0x48400685d9009e 0x2ab201dc0110036 0x17cc2f28245004e)) (q (w 0x14401f4041882a 0x1dc0f88539009f 0x104585803d0062 0x8da020c30f0a76) (w 0x2b82033c5c715ee 0x10e033819d0086 0x2de417f8291007d 0x8b401b80430bca))) (q (q (w 0xf8405280410a0a 0xb4417985790f66 0x288417e832f0656 0xf8c06d81130586) (w 0x8409083bd082a 0xec01780110036 0x5426a40378596 0x484017803b006e)) (q (w 0x922017c0110042 0x5406e80e90306 0x6c0108121082a 0x8601780050022) (w 0x7d400c402f877a 0x840a983b70776 0x4401781690316 0x3da008c1210036)))) (q (q (q (w 0x5fa00cc08b053e 0x6e20a80f90726 0xfcc1fb80330291 0x5fa00dc01b03f6) (w 0x860838415011a 0x1c400a802507f9 0x10240fd80130066 0x38c1d480a50042)) (q (w 0x48406f80310036 0x3d2009c3bd0022 0x7c44c817707fe 0x62c046804701f2) (w 0x10541a98363013a 0x12ba00dc12103f6 0x21c0078109024e 0xcc00d803902d2))) (q (q (w 0x4fc0c5401b800a 0xedc203815302d2 0x6e090801b077a 0x37c42b8363010d) (w 0xfa00dc0110036 0x7e0cf81b500ae 0x86576812d05e1 0x14ec108801f0539)) (q (w 0x8400fc30f0602 0x2464049802580c6 0xef400882ed0ee2 0xaa017c01b0316) (w 0x7c03280930406 0x8b40c580630042 0xbc09e85b30a0a 0x44204801b0e7a))))) (q (q (q (q (w 0x7c0528b22803f 0x6407e82a102ba 0x1cf4017813d065a 0x37c00d81210812) (w 0x660c583bd0022 0xf8404980a50049 0x25420a801501d2 0x4840c583bd0032)) (q (w 0x6600880df0036 0x9f40f28045007d 0x4c00685d90256 0x59a009c0110032) (w 0x49c335802d0496 0x4e0098039001e 0x29c031826f00c9 0x3400981210232))) (q (q (w 0x39408c81f70146 0x4c0b7803f0242 0x5e41d640118022 0x6ac01f40138756) (w 0x6e07d803e8033 0x182a00fc0ff16ad 0xaba010c65f0236 0xc142ab820b03c2)) (q (w 0xf0c012c32b0f22 0x155c04982328057 0x8d40c989b4805b 0x434049803d02f6) (w 0xbe19785010622 0x111a018c83f0d51 0x24c07940338d3e 0x60008910806f)))) (q (q (q (w 0x96c51a807d0702 0x9a40ad403b8606 0x14443c885db032e 0xde06a8037083e) (w 0x16e2020c05d083d 0x1a6a021c40100ba 0xfa022c6d7072e 0x1d7a023c3d1006e)) (q (w 0xc42a885010082 0x2ec01f403181aa 0xfa01bc0d5006e 0x1aa2017c0bb005e) (w 0x1a72020c0d507a6 0x7a02bc6e30412 0x14c01f84a9082e 0xbc069824d13d6))) (q (q (w 0x7c48787b080a7 0x14c04983c3007e 0x158440f84c309f2 0x1ab435d830f0656) (w 0x1532029c0470ce2 0x1c125405d864a 0x17406a804107a6 0xe5c34e400780a6)) (q (w 0x1b8c187856100be 0xc435d4007800e 0x1416f82528063 0x1e40fc8604800b) (w 0x1a5c1928083007e 0x1c02f80310083 0x182a018c0070086 0x20c01f807903f2)))))))) (q (q (q (q (q (q (q (w 0xc4371869d04e2 0x1e008800700be 0xc636b80370d75 0xb5c2cf856f0415) (w 0x1adc18188a509f2 0xbc0a880d50d62 0xd418785610876 0xdc02386ac806f)) (q (w 0x1c19580311082 0x20040f881bc8063 0x1b7c371817b090a 0x6944124037806a) (w 0xdc01f81f70096 0xc436586af0dbe 0x6da018c007006a 0x3542dc80490076))) (q (q (w 0xc3c2b0815100ba 0xcac420832f0b1a 0xee0188056806f 0x158401d80370089) (w 0x1c01a8031061e 0x1c02086ba800f 0x10c003403180be 0x4402f80570062)) (q (w 0x6a40ab8530800f 0x1bc401586a88063 0x32c016845a8057 0xfcc16e86510756) (w 0xb635d800703e6 0x12c2ab850f091d 0x19443f1803f08b6 0xf7449180290046)))) (q (q (q (w 0x1c18c86bb005a 0x155c0258180805b 0xe84079845b007e 0x1bc1ee83d90192) (w 0x1b5c35d8319005a 0xf8c1b9402d800e 0xf74064802e806f 0x159a017c6ad006e)) (q (w 0x32c006809304fa 0xb7400789190756 0x1c0f983f300de 0x8c3f184ce806f) (w 0xbc01b83dd0052 0x1c18c8007005a 0xbe01586ba805b 0xc4201bc02d00b9))) (q (q (w 0x3c1d580cb0126 0x7cc1f9806f05ba 0x9dc0d8403b800e 0x2f41e681fd0402) (w 0x8e405d869f0416 0x119c491800f0196 0x5040124041800e 0xec02086cd0d36)) (q (w 0x119c016802f006e 0x160088005006a 0x168a012c0290501 0xc142ab80cb043e) (w 0x8bc00f84ce8053 0x4400380ad000a 0x5b200fc05d000f 0x1a7c337823100f6))))) (q (q (q (q (w 0x32c0148b5d05ea 0x15341058ad9030a 0xc3c281832f0a02 0xbe1048080805b) (w 0x6dc00f802d002e 0x1c00283050aae 0x1e0f183e8800b 0x7e35d81d70d6d)) (q (w 0xf82002c0110009 0x1ac132402d8126 0xb443f3816303b6 0xf4194884f0026) (w 0x7f410081b0806f 0xfc1658ab88077 0x68c0e1846e8083 0xc10e80308087))) (q (q (w 0x2d740a681d9037e 0x14040cd82f5091e 0xc61878503065e 0x14643a6800902e1) (w 0x1064227804303ee 0x18c4315861d0c5e 0x10e5bc803e8013 0x46c30b83c304c1)) (q (w 0x10f2023c20b03e2 0x13240ac84570b96 0x5ac2b88321063a 0x11c37e84850832) (w 0x82c3fa873b0b62 0x1bc433f86f90662 0x1f9c12f84ee808f 0x24641d482d106d6)))) (q (q (q (w 0x9a419280ed014a 0x174442785c509ba 0xc141948455075e 0x12626186b50692) (w 0x5c1e18af90515 0xc3c2818031001e 0x9dc1388269030a 0x1784272842f0a9a)) (q (w 0x82c02384c3060a 0x9f4272800d090a 0x130c182854d0bc2 0xc600280470092) (w 0x26ac10c836b049d 0x213c197858d007a 0x7744d540478652 0xc440f480930093))) (q (q (w 0x2a8c118803a8097 0x1e442ab81970562 0x107c09885110a1e 0x157a01dc0d50bb6) (w 0x51c00e40538a02 0x1cd432882410486 0x29641b582811122 0x2bac4d5858d0372)) (q (w 0xf401f85450abe 0x24c029810d15ae 0x40c26986170076 0x3543788467000a) (w 0xcdc00a86bb0dc6 0x87c2a6401d8062 0x1ec0ef40538d52 0x65c14782af0562)))))) (q (q (q (q (q (w 0x144428787910aae 0x74c4af405781aa 0x24c02b810d007a 0x119c00e86d70076) (w 0x14c12686f10062 0x7635d86e301aa 0x2de4028836f03dd 0xfc56486050372)) (q (w 0x16d442783c308aa 0xee35a83050652 0x51420a817f0041 0x18a4052843f077a) (w 0xec06a854d04fa 0x6340818337002a 0xfc5b186048077 0x14bc2f4807903e2))) (q (q (w 0x14601b80a501da 0xf0c029c1cd007d 0xee081803b04b2 0x24c01f80470219) (w 0xcbc18880bb0a02 0x47c19b86b50d5e 0x14018801d0076 0x1404028810c808f)) (q (w 0xec35a86ad065e 0x1401d8047023e 0x145201dc031003a 0x11e1828557072e) (w 0xe5c1e6827b0065 0x2ec05a820b055e 0xc142ab84f908ce 0xce01d801d008e)))) (q (q (q (w 0x4f418481d30699 0x1a5c04b8623087e 0x4e049801305b2 0x9f4337807b013d) (w 0x4c15783970706 0xf40018033008a 0x14040238311021a 0xec182832f0aae)) (q (w 0x69a009c01d0062 0x1214516854f03fa 0x1adc35a86b10786 0xc142ab84f90b6a) (w 0x181200ec6af0d76 0x80c01f8353153e 0x28b4517849903e2 0x7412c848508aa))) (q (q (w 0x1adc35a86bb0206 0x200ec3050b6a 0x28d403e816507ca 0x434001858d0606) (w 0x6188832f0a02 0x24c00080370d59 0x210400e8311021a 0x1adc197832b0a02)) (q (w 0x19c435d86b50d5e 0x60188013000a 0x30406280b90041 0x63408183bd028a) (w 0x9a413e8629014a 0x47c06a86e30a9a 0x7602e80018002 0x8628a80d50739))))) (q (q (q (q (w 0xc026815f0d39 0x121c10f814f00f6 0x7fc1888383021a 0xabc4bf80ab0042) (w 0x6dc1978501003a 0x400983050aae 0x294076854c8003 0xc400080c90342)) (q (w 0x1400080310096 0xfd418c82508007 0x9f42a640138ca2 0x6ec0528013001a) (w 0x3240ee81a10556 0x10c421784e48027 0x140658012803b 0x4e00180010062))) (q (q (w 0x108c26089750111 0xa34108812f044a 0x860ee87910f66 0x1b5a019c3371355) (w 0xe440378033000e 0x84288810b0126 0x74110400783ba 0x178413b807b037e)) (q (w 0xc441c183cd030a 0x1c10583050a9a 0x140018013049a 0x71a001c0010062) (w 0xe5c16885570e1a 0x6ec20b806f0672 0xc40008005047e 0x32400186970d76)))) (q (q (q (w 0xef431140078622 0x1c04980970722 0xc34b80010062 0x108c2138ad8800f) (w 0x1534059823f0052 0xc40008003000e 0x95a000c011000a 0xca427e82a5148a)) (q (w 0x17f40c7860a8007 0x1aec0d986e2800b 0x4e0ba803e800f 0xfa00ec1b9007d) (w 0x6d401f402183de 0xc60bd803e8053 0xfa019c05b007d 0x79c01f403780aa))) (q (q (w 0x116030803e8077 0xfa023c207007d 0x1fcc01f404b840a 0x14641e803e809b) (w 0xfa02ac7cf007d 0x265401f405786ee 0x1864f8803e80b7 0xfa031c753007d)) (q (w 0x1ddc01f40658a4a 0x1a654f803e80cf 0xfa035cb57007d 0x24ec01f406d8f9a) (w 0x1c63c2803e80df 0xfa03ac9f3007d 0x148c01f407783ca 0x1ee526803e80f3))))))) (q (q (q (q (q (q (w 0xfa03ec495007d 0x33401f408183d6 0x21e087803e8107 0xfa044c20f007d) (w 0x34401f408b934e 0x23e08e803e811b 0x222001c003007d 0x44104403f849a)) (q (w 0x25600883c28113 0x224000866b007e 0x176126805c807f 0xaa03dc13b00f5) (w 0x174126854d04e2 0xfc01a801108ce 0x2c015c011005e 0xbe091820a8017))) (q (q (w 0x264201ac19f00fd 0x8aa01fc02b0002 0x58c168814300b2 0x15844278a43087a) (w 0xc3c19484550832 0x433586670cca 0x284004405d80a6 0x82c0c2827704fa)) (q (w 0x3c00f854d000e 0x16342f0884f1082 0xc14194832b0a06 0x1ec0f4830f065e) (w 0xfc015805d008a 0xd4c034400780a6 0xd0c420823b03e2 0xcac22a820b1446)))) (q (q (q (w 0x433586670cca 0x74c2a9400980a6 0xfc0038009014e 0x11541e2839a800f) (w 0x1e00880068013 0x7c41e280590815 0x43358a23037a 0x14c003803f0062)) (q (w 0x2a0c2098070803f 0x7c02280210116 0x44003803f0062 0x1b2003c0110786) (w 0xc41f080a701ce 0x7e00380a706aa 0xd52022c0a70091 0x10433381c902c6))) (q (q (w 0x4332866b08aa 0x10600383e1007e 0x104240827d0b7d 0x433583050ba2) (w 0x7c01f4041807e 0x85c302401f8082 0x1c35d86ad0d6a 0x1060538064807f)) (q (w 0x82c0fe80350501 0x198432c802b009e 0x1fd456485ff061e 0x19ac32e833108aa) (w 0xd600f80070002 0xd601a80010cc9 0x1c01580450165 0xd2003c035003e))))) (q (q (q (q (w 0xcc44c401f8016 0x82c0f88261003a 0xfe020803e8067 0xbc15882030009) (w 0x178418785030ac2 0x16197858d060a 0xac403e80370049 0xcc43fa803f000a)) (q (w 0x1c019830f0ac2 0xf0c01a801f00f6 0xac02f8656800b 0x12000c0050002) (w 0x44000800b00be 0x2002c17d0003 0x208c4ee40078052 0x174435286fd14ae))) (q (q (w 0x15c000400b860a 0x9610d8000803f 0x2014c0eb0001 0x37c000402b8526) (w 0xce14b8000805f 0x201ac29b0001 0x8a40004037853a 0x1060268000807f)) (q (w 0x2022c0550001 0x64000404980c6 0x1360c380008033 0x2027ca770001) (w 0x1bc000405381de 0x15e1f5800080ab 0x202ec2150001 0x1dc000405f80ea)))) (q (q (q (w 0x19653c800080c7 0x2034c0810001 0x21ec000406d8106 0x1c6043800080df) (w 0x203ac1290001 0x6c0004077811a 0x6e028815c8003 0x6a028c4450c05)) (q (w 0xb418840198032 0xb61d886568037 0x16fa03dc2cb0085 0xa241ed407d839e) (w 0x13c211407f87de 0x13e03f81dd05a6 0x13a00cc06f0031 0x75c005404f803e))) (q (q (w 0x2e03d800700da 0x752016c02d0cd5 0x24dc001406f926a 0x124c16182e10162) (w 0x267400b800500ce 0x9ac01a8211011e 0x2c00380370086 0x51417c84148007)) (q (w 0x544d580a9077a 0xc01d899f00f2 0x13c000804304d6 0x2c0038035006e) (w 0x18f42fc869a8007 0x2e34e80170d4a 0x14197858d0412 0x1b402780030162)))))) (q (q (q (q (q (w 0x560148003800e 0x6a01dc07d0cd5 0x5400280030192 0x6e18285d10076) (w 0xee001802300ed 0x100a021c06f0065 0x24417080c31626 0x10c012802b00aa)) (q (w 0x2c0e0897b087e 0xc440868093007a 0x324197858d0a02 0x1400a80070006) (w 0x2e00d803b0846 0xdac11184c10265 0x197432f80d702ca 0x1634211801b0016))) (q (q (w 0x5418285d1065e 0x1401d80030192 0x19ac03180088007 0x4400140058cca) (w 0x45402b400380ea 0x600e80030002 0xbc01c84ed09fd 0x6000882f0596)) (q (w 0x4410581f10081 0xbcc02e89308013 0x25ec13282e10026 0x9f400680a5077a) (w 0x1b401a854d04d2 0xc00880b7000e 0x2941f0400b8012 0x442a6827d001a)))) (q (q (q (w 0x132006c05700da 0x32009c0470096 0xc004800b000e 0x164086823a8013) (w 0x82c0f88403007a 0xc42005c32f0a02 0xabc13484790eba 0x24064830f0ac2)) (q (w 0xbc004400d8006 0x340028127001e 0x1600083050b6a 0x2406480110015) (w 0x2074208400b800e 0x24c01483e0801b 0x2c00480c90622 0x40028211001a))) (q (q (w 0xc6c02140058022 0x108c0018005007e 0x603a80070002 0xda001c22f078e) (w 0x2abc0284005800e 0x1c40028211061e 0xbac00c805302c6 0x2600380350396)) (q (w 0x7c44ce83b1002d 0x94004815d00b6 0x640388035000a 0x440008007003e) (w 0x18dc1f3880c800b 0x26178865f103a 0xeb2005c0290009 0xcac049881f1396))))) (q (q (q (q (w 0x1244c7802d0622 0xcc03281f10422 0xf4131400d80be 0xef405440158042) (w 0xb2413682fd075a 0x1840e582a70926 0x240648015131e 0x14003802f105e)) (q (w 0x1c064800d0016 0x26002882f082e 0x16bc00740038006 0xf420181f1005e) (w 0x1c00280c9021a 0x18da006c32f0a02 0x197c32e8073005e 0x2c001800d0cce))) (q (q (w 0xe00280c90012 0xa004c4ff0009 0x13b400440038022 0x2401780388013) (w 0x1132001c003000a 0x1052002c06b168e 0x1143fd89c3020a 0x99c19d83a3004e)) (q (w 0x7c401a81cb14d6 0x1a41758013010a 0x141178049003a 0x8c00080030062) (w 0x14018822f0092 0x1a2004c0010006 0x14004803f000e 0x25403a80010006)))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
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
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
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
  have u48 := (R u112 Z2435 112)
  have u120 := (R u56 Z2859 56)
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R u127 (R u112 Z3296 112) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2460996 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R u56 (R u32 Z1200 32) 56),(R u63 Z2402 63),Z3900⟩,⟨(R u1 Z424 1),Z1423,(R (R Z2752 u119 119) u125 125),Z4017⟩,⟨Z723,Z1854,Z3337,Z723⟩,⟨(R (R Z967 u67 67) u81 81),(R u34 Z2122 34),Z3703,(R (R Z967 u67 67) u81 81)⟩⟩,⟨⟨(R u69 (R u65 Z227 65) 69),Z1259,Z2525,Z3923⟩,⟨Z544,Z1534,Z2912,Z4043⟩,⟨Z777,(R u34 Z1922 34),Z3495,Z777⟩,⟨Z1027,(R u107 Z2200 107),Z3784,Z1027⟩⟩,⟨⟨Z308,(R u82 Z1325 82),(R (R Z2619 u55 55) u59 59),Z3947⟩,⟨Z614,(R u34 (R Z1729 u2 2) 34),Z2965,Z4088⟩,⟨(R u112 Z812 112),(R Z1982 u55 55),Z3564,(R u112 Z812 112)⟩,⟨(R u18 Z1083 18),Z2276,Z3833,(R u18 Z1083 18)⟩⟩,⟨⟨Z346,(R (R Z1389 u95 95) u123 123),Z2671,Z3973⟩,⟨(R u69 Z653 69),(R (R Z1795 u67 67) u97 97),(R (R Z3096 u59 59) u64 64),Z4130⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u112 Z2042 112),Z3619,(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R Z2328 u111 111) u125 125),Z3873,(R (R Z1153 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z1230 u96 96) u120 120),(R u128 (R u112 Z2475 112) 128),Z3906⟩,⟨Z472,Z1447,(R u62 (R u56 Z2767 56) 62),Z4024⟩,⟨Z735,Z1881,Z3424,Z735⟩,⟨Z995,(R u34 Z2134 34),Z3735,Z995⟩⟩,⟨⟨(R u69 (R u65 Z237 65) 69),Z1274,Z2541,Z3930⟩,⟨(R (R Z559 u67 67) u73 73),(R (R Z1552 u96 96) u126 126),(R (R Z2934 u59 59) u61 61),(R Z4048 u124 124)⟩,⟨Z782,(R u98 Z1942 98),Z3506,Z782⟩,⟨(R Z1046 u5 5),(R (R (R u107 Z2219 107) u111 111) u123 123),Z3792,(R Z1046 u5 5)⟩⟩,⟨⟨Z318,(R u82 Z1332 82),(R (R Z2641 u119 119) u123 123),Z3954⟩,⟨Z618,(R u98 Z1739 98),(R u62 Z2971 62),(R Z4099 u124 124)⟩,⟨(R u112 Z821 112),Z1991,Z3578,(R u112 Z821 112)⟩,⟨(R u82 Z1109 82),Z2294,Z3841,(R u82 Z1109 82)⟩⟩,⟨⟨Z386,Z1394,Z2710,Z3978⟩,⟨Z660,(R u34 Z1810 34),(R (R u62 (R (R Z3201 u30 30) u61 61) 62) u64 64),Z4143⟩,⟨Z926,(R Z2060 u120 120),Z3635,Z926⟩,⟨(R (R Z1177 u95 95) u119 119),(R u62 Z2348 62),Z3877,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨Z184,Z1235,(R u128 (R u112 Z2480 112) 128),Z3912⟩,⟨(R (R Z510 u66 66) u73 73),(R (R Z1473 u31 31) u61 61),(R (R Z2801 u120 120) u126 126),Z4029⟩,⟨(R Z750 u31 31),(R u69 Z1888 69),Z3462,(R Z750 u31 31)⟩,⟨(R u82 Z1000 82),(R u98 Z2151 98),Z3745,(R u82 Z1000 82)⟩⟩,⟨⟨(R u69 Z275 69),(R u18 Z1290 18),(R u34 (R u18 Z2561 18) 34),Z3935⟩,⟨Z586,(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),Z2947,Z4057⟩,⟨(R u32 Z789 32),(R u98 Z1949 98),Z3524,(R u32 Z789 32)⟩,⟨(R u69 Z1057 69),Z2239,Z3806,(R u69 Z1057 69)⟩⟩,⟨⟨(R u69 Z329 69),(R (R Z1363 u31 31) u59 59),(R (R Z2646 u119 119) u123 123),(R Z3959 u124 124)⟩,⟨Z628,Z1746,Z3001,Z4108⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2010 u111 111) u119 119),Z3595,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u82 Z1121 82),(R Z2302 u61 61),Z3858,(R u82 Z1121 82)⟩⟩,⟨⟨Z401,(R u32 Z1401 32),(R (R Z2724 u55 55) u61 61),Z3985⟩,⟨Z703,(R u98 Z1828 98),Z3319,(R Z4149 u124 124)⟩,⟨Z938,(R Z2086 u43 43),Z3668,Z938⟩,⟨Z1182,(R u112 Z2357 112),Z3882,Z1182⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z1247,Z2499,Z3918⟩,⟨Z520,(R (R Z1496 u95 95) u125 125),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z4036⟩,⟨(R (R Z773 u95 95) u111 111),(R u69 Z1898 69),Z3488,(R (R Z773 u95 95) u111 111)⟩,⟨(R u82 Z1010 82),(R u98 Z2160 98),Z3763,(R u82 Z1010 82)⟩⟩,⟨⟨Z287,(R u82 Z1316 82),(R u98 (R u82 Z2587 82) 98),Z3941⟩,⟨Z595,(R u34 (R u1 Z1666 1) 34),(R (R Z2960 u123 123) u125 125),Z4062⟩,⟨Z805,Z1959,Z3540,Z805⟩,⟨(R u69 Z1065 69),(R u107 Z2253 107),Z3828,(R u69 Z1065 69)⟩⟩,⟨⟨Z336,Z1369,(R u56 Z2654 56),Z3965⟩,⟨(R u69 Z646 69),(R u107 Z1777 107),Z3091,Z4125⟩,⟨(R u82 Z909 82),(R u56 Z2021 56),Z3615,(R u82 Z909 82)⟩,⟨Z1132,(R (R Z2323 u111 111) u125 125),Z3862,Z1132⟩⟩,⟨⟨(R u1 Z417 1),(R u32 Z1411 32),(R (R Z2747 u119 119) u125 125),Z4005⟩,⟨Z719,(R u98 Z1838 98),Z3327,(R Z4156 u124 124)⟩,⟨Z952,Z2096,Z3686,Z952⟩,⟨(R u56 Z1192 56),(R u112 Z2370 112),Z3886,(R u56 Z1192 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R u56 (R u32 Z1202 32) 56),(R (R Z2404 u43 43) u48 48),Z3901⟩,⟨(R u1 Z426 1),Z1428,Z2753,Z4018⟩,⟨Z724,Z1866,Z3339,Z724⟩,⟨Z970,(R u34 Z2125 34),Z3706,Z970⟩⟩,⟨⟨(R u69 (R u65 Z231 65) 69),Z1262,(R (R Z2537 u81 81) u97 97),Z3924⟩,⟨(R u107 Z545 107),(R (R Z1548 u96 96) u126 126),Z2921,Z4044⟩,⟨Z778,(R u98 Z1932 98),Z3496,Z778⟩,⟨Z1032,(R u107 Z2205 107),Z3786,Z1032⟩⟩,⟨⟨Z309,(R u82 Z1328 82),(R (R Z2620 u55 55) u59 59),Z3949⟩,⟨Z615,(R u98 Z1735 98),(R u62 Z2966 62),Z4091⟩,⟨Z814,(R Z1983 u55 55),Z3572,Z814⟩,⟨(R u18 Z1089 18),Z2277,Z3835,(R u18 Z1089 18)⟩⟩,⟨⟨Z380,(R (R Z1390 u95 95) u123 123),(R Z2696 u120 120),Z3974⟩,⟨Z654,Z1799,(R (R u62 (R Z3198 u61 61) 62) u64 64),(R Z4131 u124 124)⟩,⟨Z917,(R u112 Z2046 112),Z3620,Z917⟩,⟨(R (R Z1154 u31 31) u55 55),Z2329,Z3874,(R (R Z1154 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨Z146,(R (R Z1232 u96 96) u120 120),(R u112 Z2476 112),Z3908⟩,⟨Z497,(R (R (R Z1469 u30 30) u31 31) u61 61),(R u62 (R u56 Z2768 56) 62),Z4026⟩,⟨(R Z747 u31 31),(R u69 Z1882 69),Z3434,(R Z747 u31 31)⟩,⟨(R u82 Z997 82),(R u34 Z2137 34),Z3738,(R u82 Z997 82)⟩⟩,⟨⟨(R u69 (R u65 Z238 65) 69),(R (R Z1282 u73 73) u81 81),(R u34 (R u18 Z2551 18) 34),Z3932⟩,⟨Z565,(R u32 Z1623 32),(R (R Z2935 u59 59) u61 61),Z4051⟩,⟨(R u32 Z783 32),(R u98 Z1943 98),Z3510,(R u32 Z783 32)⟩,⟨Z1051,(R (R (R u107 Z2221 107) u111 111) u123 123),Z3800,Z1051⟩⟩,⟨⟨Z320,Z1337,(R (R Z2642 u119 119) u123 123),Z3955⟩,⟨Z621,(R u98 Z1740 98),(R u62 Z2977 62),Z4104⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2005 u111 111) u119 119),Z3579,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u82 Z1113 82),(R Z2297 u61 61),Z3848,(R u82 Z1113 82)⟩⟩,⟨⟨Z392,(R u32 Z1395 32),Z2719,(R Z3979 u124 124)⟩,⟨(R u69 Z664 69),(R u34 Z1811 34),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4144⟩,⟨Z934,Z2064,Z3639,Z934⟩,⟨(R (R Z1179 u95 95) u119 119),(R u62 Z2349 62),Z3879,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨Z185,Z1236,(R u128 (R u112 Z2481 112) 128),Z3913⟩,⟨Z512,Z1479,(R (R Z2805 u120 120) u126 126),Z4031⟩,⟨Z751,Z1892,Z3464,Z751⟩,⟨(R u82 Z1007 82),(R u98 Z2152 98),Z3749,(R u82 Z1007 82)⟩⟩,⟨⟨(R u69 Z276 69),(R u18 Z1297 18),(R u98 (R u82 Z2577 82) 98),Z3937⟩,⟨Z588,(R (R u32 (R Z1631 u31 31) 32) u64 64),Z2948,Z4058⟩,⟨(R u32 Z791 32),(R u98 Z1950 98),Z3536,(R u32 Z791 32)⟩,⟨(R u69 Z1059 69),Z2243,Z3823,(R u69 Z1059 69)⟩⟩,⟨⟨(R u69 Z330 69),(R (R Z1364 u31 31) u59 59),Z2647,Z3961⟩,⟨Z631,Z1752,(R (R Z3017 u124 124) u126 126),Z4109⟩,⟨(R u18 (R Z900 u2 2) 18),Z2011,Z3596,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1126,Z2307,Z3859,Z1126⟩⟩,⟨⟨Z402,Z1404,(R (R Z2726 u55 55) u61 61),Z3993⟩,⟨Z707,(R u98 Z1829 98),Z3321,(R Z4150 u124 124)⟩,⟨Z941,(R Z2088 u43 43),Z3680,Z941⟩,⟨(R u32 Z1187 32),(R u112 Z2359 112),Z3883,(R u32 Z1187 32)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z1248,Z2511,Z3919⟩,⟨Z524,(R (R Z1497 u95 95) u125 125),(R (R u56 (R Z2881 u55 55) 56) u64 64),Z4038⟩,⟨(R (R Z774 u95 95) u111 111),Z1905,Z3489,(R (R Z774 u95 95) u111 111)⟩,⟨(R u82 Z1011 82),(R u98 Z2161 98),Z3765,(R u82 Z1011 82)⟩⟩,⟨⟨Z288,(R u82 Z1319 82),Z2594,Z3943⟩,⟨Z599,(R u34 (R u1 Z1668 1) 34),(R (R Z2961 u123 123) u125 125),(R Z4063 u124 124)⟩,⟨(R u112 Z807 112),Z1962,Z3543,(R u112 Z807 112)⟩,⟨(R u69 Z1069 69),(R u112 (R u107 Z2254 107) 112),Z3829,(R u69 Z1069 69)⟩⟩,⟨⟨(R u69 Z340 69),Z1375,Z2656,Z3967⟩,⟨Z647,Z1778,(R (R Z3092 u59 59) u64 64),Z4126⟩,⟨(R u82 Z910 82),(R u56 Z2027 56),Z3616,(R u82 Z910 82)⟩,⟨Z1135,(R (R Z2325 u111 111) u125 125),Z3864,Z1135⟩⟩,⟨⟨(R u1 Z420 1),(R u32 Z1412 32),(R (R Z2748 u119 119) u125 125),Z4007⟩,⟨Z720,(R u98 Z1839 98),Z3328,Z4159⟩,⟨Z961,(R u107 Z2102 107),Z3688,Z961⟩,⟨(R u32 Z1196 32),(R Z2380 u126 126),Z3895,(R u32 Z1196 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z1211,(R u112 Z2472 112),Z3902⟩,⟨Z460,(R (R Z1442 u96 96) u124 124),(R u62 (R u56 Z2755 56) 62),Z4020⟩,⟨Z725,(R Z1877 u5 5),Z3341,Z725⟩,⟨(R u18 Z981 18),(R u34 Z2128 34),Z3725,(R u18 Z981 18)⟩⟩,⟨⟨(R u69 (R u65 Z232 65) 69),Z1265,(R (R Z2538 u81 81) u97 97),Z3926⟩,⟨(R u107 Z548 107),(R (R Z1549 u96 96) u126 126),Z2922,Z4045⟩,⟨Z779,(R u98 Z1936 98),Z3500,Z779⟩,⟨Z1038,(R u107 Z2211 107),Z3787,Z1038⟩⟩,⟨⟨Z310,(R u82 Z1329 82),Z2630,Z3951⟩,⟨Z616,(R u98 Z1736 98),Z2968,Z4093⟩,⟨(R u112 Z816 112),(R Z1984 u55 55),Z3575,(R u112 Z816 112)⟩,⟨(R u82 Z1103 82),Z2278,Z3837,(R u82 Z1103 82)⟩⟩,⟨⟨Z383,(R (R Z1392 u95 95) u123 123),(R (R Z2699 u120 120) u124 124),Z3975⟩,⟨(R u69 Z658 69),(R u34 Z1800 34),(R (R u62 (R (R Z3199 u30 30) u61 61) 62) u64 64),Z4141⟩,⟨Z922,(R u112 Z2052 112),Z3632,Z922⟩,⟨Z1156,(R u62 Z2335 62),Z3875,Z1156⟩⟩⟩,⟨⟨⟨Z158,(R (R Z1233 u96 96) u120 120),(R u128 (R u112 Z2477 112) 128),Z3910⟩,⟨Z498,(R (R (R Z1470 u30 30) u31 31) u61 61),Z2789,Z4027⟩,⟨(R Z748 u31 31),Z1886,Z3451,(R Z748 u31 31)⟩,⟨(R u82 Z998 82),(R u98 Z2145 98),Z3739,(R u82 Z998 82)⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),(R (R Z1285 u73 73) u81 81),(R u34 (R u18 Z2557 18) 34),Z3933⟩,⟨Z572,(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R (R Z2938 u59 59) u61 61),Z4053⟩,⟨(R u32 Z785 32),(R u98 Z1944 98),Z3517,(R u32 Z785 32)⟩,⟨(R u69 Z1052 69),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3801,(R u69 Z1052 69)⟩⟩,⟨⟨(R Z323 u5 5),Z1341,(R Z2644 u123 123),Z3956⟩,⟨Z622,(R u98 Z1742 98),(R u62 Z2978 62),Z4106⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z2008 u111 111) u119 119),Z3589,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u82 Z1115 82),(R Z2299 u61 61),Z3849,(R u82 Z1115 82)⟩⟩,⟨⟨Z398,(R u32 Z1399 32),(R (R Z2721 u55 55) u61 61),Z3981⟩,⟨(R Z667 u73 73),(R u98 Z1826 98),Z3317,Z4147⟩,⟨Z935,Z2070,Z3641,Z935⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2351 u48 48),Z3880,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨Z187,Z1239,(R u112 (R Z2483 u111 111) 112),Z3915⟩,⟨Z515,Z1481,(R u56 Z2872 56),(R Z4032 u124 124)⟩,⟨Z755,(R u69 Z1893 69),Z3465,Z755⟩,⟨(R u82 Z1008 82),(R u98 Z2154 98),Z3752,(R u82 Z1008 82)⟩⟩,⟨⟨(R u69 Z277 69),(R u18 Z1303 18),(R u98 (R u82 Z2583 82) 98),(R Z3938 u124 124)⟩,⟨Z590,(R (R u32 (R Z1632 u30 30) 32) u64 64),Z2958,Z4059⟩,⟨(R u32 Z794 32),Z1955,Z3538,(R u32 Z794 32)⟩,⟨(R u69 Z1063 69),(R (R Z2245 u43 43) u48 48),Z3826,(R u69 Z1063 69)⟩⟩,⟨⟨Z334,(R (R Z1366 u31 31) u59 59),(R u56 Z2652 56),Z3963⟩,⟨Z634,Z1765,Z3085,Z4111⟩,⟨(R u82 Z906 82),(R u56 Z2014 56),Z3613,(R u82 Z906 82)⟩,⟨Z1129,Z2309,Z3860,Z1129⟩⟩,⟨⟨Z403,(R u32 Z1406 32),Z2732,Z3997⟩,⟨Z716,(R u98 Z1836 98),Z3323,Z4153⟩,⟨Z948,(R u107 Z2091 107),Z3682,Z948⟩,⟨(R u32 Z1190 32),Z2362,Z3884,(R u32 Z1190 32)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z1254,Z2512,Z3920⟩,⟨Z529,(R (R Z1499 u95 95) u125 125),(R (R u56 (R Z2883 u55 55) 56) u64 64),Z4040⟩,⟨(R (R Z775 u95 95) u111 111),(R u34 Z1910 34),Z3491,(R (R Z775 u95 95) u111 111)⟩,⟨(R u82 Z1012 82),(R u98 Z2163 98),Z3773,(R u82 Z1012 82)⟩⟩,⟨⟨Z300,(R u82 Z1322 82),(R (R Z2615 u55 55) u59 59),Z3944⟩,⟨Z606,(R u34 (R u1 Z1669 1) 34),(R Z2962 u123 123),Z4079⟩,⟨Z808,Z1971,Z3553,Z808⟩,⟨Z1076,(R u112 (R u107 Z2256 107) 112),Z3830,Z1076⟩⟩,⟨⟨(R u69 Z341 69),Z1381,(R u56 Z2664 56),Z3969⟩,⟨Z648,(R u107 Z1780 107),(R (R Z3093 u59 59) u64 64),Z4127⟩,⟨(R u82 Z912 82),(R u56 Z2030 56),Z3617,(R u82 Z912 82)⟩,⟨Z1141,(R (R Z2326 u111 111) u125 125),Z3866,Z1141⟩⟩,⟨⟨(R u1 Z421 1),(R u32 Z1413 32),(R (R Z2750 u119 119) u125 125),Z4011⟩,⟨Z721,(R u98 Z1841 98),Z3333,(R Z4160 u124 124)⟩,⟨(R (R Z964 u67 67) u81 81),(R (R Z2115 u73 73) u97 97),Z3697,(R (R Z964 u67 67) u81 81)⟩,⟨(R u56 (R u32 Z1197 32) 56),(R u63 Z2396 63),Z3896,(R u56 (R u32 Z1197 32) 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z1214,(R u128 (R u112 Z2473 112) 128),Z3904⟩,⟨Z471,(R (R Z1446 u96 96) u124 124),(R u56 Z2756 56),Z4022⟩,⟨Z729,Z1880,Z3385,Z729⟩,⟨(R u18 Z985 18),(R u34 Z2131 34),Z3733,(R u18 Z985 18)⟩⟩,⟨⟨(R u69 (R u65 Z233 65) 69),Z1268,(R (R Z2539 u81 81) u97 97),Z3928⟩,⟨(R u107 Z557 107),(R (R Z1550 u96 96) u126 126),(R (R Z2933 u59 59) u61 61),Z4047⟩,⟨(R u32 Z780 32),(R u98 Z1937 98),Z3505,(R u32 Z780 32)⟩,⟨(R Z1044 u5 5),(R (R (R u107 Z2217 107) u111 111) u123 123),Z3789,(R Z1044 u5 5)⟩⟩,⟨⟨Z317,(R u82 Z1331 82),Z2636,Z3953⟩,⟨Z617,(R u98 Z1737 98),Z2969,Z4097⟩,⟨(R u112 Z818 112),Z1985,Z3577,(R u112 Z818 112)⟩,⟨(R u82 Z1107 82),Z2281,Z3839,(R u82 Z1107 82)⟩⟩,⟨⟨Z385,(R (R Z1393 u95 95) u123 123),Z2700,Z3976⟩,⟨(R u69 Z659 69),(R u34 Z1802 34),(R (R u62 (R (R Z3200 u30 30) u61 61) 62) u64 64),Z4142⟩,⟨Z924,(R u112 Z2055 112),Z3633,Z924⟩,⟨Z1161,(R u62 Z2339 62),Z3876,Z1161⟩⟩⟩,⟨⟨⟨Z159,(R (R Z1234 u96 96) u120 120),(R u128 (R u112 Z2478 112) 128),Z3911⟩,⟨(R (R Z509 u66 66) u73 73),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R Z2800 u120 120) u126 126),Z4028⟩,⟨(R Z749 u31 31),(R u69 Z1887 69),Z3460,(R Z749 u31 31)⟩,⟨(R u82 Z999 82),(R u98 Z2148 98),Z3741,(R u82 Z999 82)⟩⟩,⟨⟨(R u69 Z244 69),(R (R Z1286 u73 73) u81 81),(R u34 (R u18 Z2560 18) 34),Z3934⟩,⟨Z584,(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),Z2946,Z4055⟩,⟨Z788,(R u98 Z1948 98),Z3521,Z788⟩,⟨Z1053,Z2223,Z3803,Z1053⟩⟩,⟨⟨(R u69 Z328 69),Z1344,(R (R Z2645 u119 119) u123 123),Z3958⟩,⟨Z625,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2989,Z4107⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z2009 u111 111) u119 119),Z3591,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u82 Z1120 82),(R Z2300 u61 61),Z3854,(R u82 Z1120 82)⟩⟩,⟨⟨Z400,(R u32 Z1400 32),(R (R Z2722 u55 55) u61 61),Z3983⟩,⟨(R Z694 u30 30),(R u98 Z1827 98),Z3318,Z4148⟩,⟨Z937,Z2083,Z3644,Z937⟩,⟨(R (R Z1181 u95 95) u119 119),(R u112 Z2356 112),Z3881,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z1241,Z2488,(R Z3916 u124 124)⟩,⟨Z518,(R (R Z1495 u95 95) u125 125),(R u56 Z2878 56),Z4034⟩,⟨(R Z772 u111 111),(R u69 Z1894 69),Z3467,(R Z772 u111 111)⟩,⟨(R u82 Z1009 82),(R u98 Z2157 98),Z3756,(R u82 Z1009 82)⟩⟩,⟨⟨(R u69 Z282 69),(R Z1311 u30 30),(R u98 (R u82 Z2586 82) 98),Z3940⟩,⟨Z594,(R u34 (R u1 Z1663 1) 34),(R (R Z2959 u123 123) u125 125),Z4060⟩,⟨Z804,Z1958,Z3539,Z804⟩,⟨Z1064,(R u112 (R u107 Z2250 107) 112),Z3827,Z1064⟩⟩,⟨⟨Z335,(R (R Z1367 u31 31) u59 59),(R u56 Z2653 56),Z3964⟩,⟨Z637,(R Z1768 u43 43),Z3086,(R Z4112 u124 124)⟩,⟨(R u82 Z907 82),(R u56 Z2017 56),Z3614,(R u82 Z907 82)⟩,⟨Z1130,Z2311,Z3861,Z1130⟩⟩,⟨⟨Z405,(R u32 Z1407 32),Z2736,Z4002⟩,⟨Z718,(R u98 Z1837 98),Z3325,Z4155⟩,⟨Z950,(R u107 Z2093 107),Z3684,Z950⟩,⟨(R u56 (R u32 Z1191 32) 56),(R u112 Z2368 112),Z3885,(R u56 (R u32 Z1191 32) 56)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),Z1256,Z2513,Z3922⟩,⟨(R Z536 u43 43),Z1532,(R (R u56 (R Z2884 u55 55) 56) u64 64),Z4042⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 Z1916 34),Z3493,(R (R Z776 u95 95) u111 111)⟩,⟨Z1023,(R u107 Z2198 107),Z3774,Z1023⟩⟩,⟨⟨Z307,(R u82 Z1323 82),(R (R Z2616 u55 55) u59 59),Z3945⟩,⟨Z613,(R u34 Z1719 34),(R (R Z2964 u123 123) u125 125),Z4083⟩,⟨(R u112 Z810 112),(R Z1979 u55 55),Z3559,(R u112 Z810 112)⟩,⟨(R u18 Z1077 18),(R u107 Z2258 107),Z3832,(R u18 Z1077 18)⟩⟩,⟨⟨(R u69 Z342 69),(R Z1388 u95 95),(R u56 Z2665 56),Z3971⟩,⟨(R u69 Z652 69),(R u107 Z1789 107),(R (R Z3094 u59 59) u64 64),Z4128⟩,⟨(R u82 Z914 82),(R u112 Z2039 112),Z3618,(R u82 Z914 82)⟩,⟨(R (R Z1151 u31 31) u55 55),(R Z2327 u125 125),Z3868,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z423 1),Z1414,(R Z2751 u125 125),(R Z4013 u124 124)⟩,⟨Z722,Z1852,Z3335,(R Z4165 u124 124)⟩,⟨(R (R Z966 u67 67) u81 81),Z2117,Z3699,(R (R Z966 u67 67) u81 81)⟩,⟨(R u32 Z1199 32),(R u63 Z2398 63),Z3897,(R u32 Z1199 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
