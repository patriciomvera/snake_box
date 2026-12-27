import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s2577496 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 15906349229) (lf 1761433) (lf 3391851)) (node (lf 113809185431687) (lf 7852171315) (lf 66527500754985) (lf 128653061865496)) (node (lf 50029725442067) (lf 846779546229620890) (lf 2007157) (lf 119858981978166)) (node (lf 56628540203047) (lf 58829979639883) (lf 3211559) (lf 15704342629))) (node (node (lf 4765048839) (lf 96768768688270) (lf 1794205) (lf 3408249)) (node (lf 3422740499) (lf 1396146674501828630) (lf 59930564976683) (lf 126454307012636)) (node (lf 981886983818403978) (lf 12617973936) (lf 16712114361) (lf 128655343566906)) (node (lf 8486322021408760414342) (lf 1679563) (lf 3408183) (lf 136355548954736))) (node (node (lf 900812294652502150) (lf 11879686289) (lf 8929260084949279064226) (lf 3539327)) (node (lf 98966248267922) (lf 66524279136297) (lf 7315742797) (lf 14362632278)) (node (lf 1288081172622163990) (lf 1679561) (lf 25636634718) (lf 16107044931)) (node (lf 32438747504683) (lf 7583948873) (lf 3293509) (lf 32438747504683))) (node (node (lf 24740957921293) (lf 92487031301390908245950482) (lf 1612345848116297766) (lf 133050571571216)) (node (lf 118209782145159) (lf 16711622809) (lf 132506990739632) (lf 13087653934)) (node (lf 10773348927599370633250) (lf 127007486173319) (lf 3383707) (lf 14362124374)) (node (lf 8633859947400709554314) (lf 1089990970954113218) (lf 3359067) (lf 8633859947400709554314)))) (node (node (node (lf 1597575) (lf 26941189316623) (lf 1646745) (lf 3285391)) (node (lf 783705509597364358) (lf 12416622771) (lf 136905372803303) (lf 10469269532)) (node (lf 3959644171) (lf 4094124061) (lf 8121131061) (lf 128655075131446)) (node (lf 88859811120682653817520134) (lf 120410416455883) (lf 3244331) (lf 16241279077))) (node (node (lf 13355786375) (lf 26941189365777) (lf 6376087639) (lf 3187075)) (node (lf 5570453523) (lf 101717107957911) (lf 1630362445917274154) (lf 136349911810076)) (node (lf 10478020867438799962124) (lf 1507504) (lf 1990875) (lf 13825065027)) (node (lf 7046832169) (lf 1695823) (lf 3211577) (lf 7046832169))) (node (node (lf 2885902347) (lf 16174686377) (lf 860261) (lf 95667175669776)) (node (lf 3691192343) (lf 11511025036863824265240) (lf 110016382146554406048989228) (lf 15436374118)) (node (lf 2214830105) (lf 1630279) (lf 3162371) (lf 16643981379)) (node (lf 58827831894059) (lf 1728595) (lf 3244363) (lf 58827831894059))) (node (node (lf 1140973575) (lf 133602945179827) (lf 128108608643239) (lf 10939990040)) (node (lf 963870386017198214) (lf 33539064422427) (lf 1990771) (lf 11677769774)) (node (lf 1417385) (lf 8486466154191170060422) (lf 3375385) (lf 131955757547606)) (node (lf 3288703019) (lf 1761367) (lf 3318163) (lf 3288703019)))) (node (node (node (lf 1335443) (lf 1360113478899384334) (lf 50033349713947) (lf 3457393)) (node (lf 97316511015053) (lf 12416622741) (lf 136904835915945) (lf 102265050841116)) (node (lf 120407060603027) (lf 12685107373) (lf 136355885383860) (lf 12482797626)) (node (lf 100616656707719) (lf 129207314800843) (lf 3457327) (lf 128658296356966))) (node (node (lf 11208417415) (lf 62125695672337) (lf 778327) (lf 3416479)) (node (lf 14161207443) (lf 101167352135846) (lf 15906726091) (lf 12215148598)) (node (lf 12684861581) (lf 811075) (lf 1794235) (lf 14631329882)) (node (lf 15637749927) (lf 113813078204559) (lf 3473723) (lf 15637749927))) (node (node (lf 10403045515) (lf 1466419) (lf 1908965) (lf 113259361976336)) (node (lf 5838659603) (lf 12416639145) (lf 132507057627309) (lf 16107462768)) (node (lf 319523) (lf 56630151012359) (lf 3293443) (lf 13825253454)) (node (lf 90068884478223274941366282) (lf 63228026216531) (lf 3490127) (lf 90068884478223274941366282))) (node (node (lf 43433863553039) (lf 133602945163411) (lf 1044962122311188646) (lf 10201096216)) (node (lf 10330428900450345598984) (lf 1414163272302936090) (lf 1666395641519685682) (lf 131953073193006)) (node (lf 1876141) (lf 1646791) (lf 3473695) (lf 15369715802)) (node (lf 7315365933) (lf 1540282755446259734) (lf 3342691) (lf 7315365933)))) (node (node (node (lf 1543626759) (lf 97318524477583) (lf 12765570287405265141786) (lf 3424627)) (node (lf 96766755192972) (lf 1499191) (lf 8855486620552901755048) (lf 117658213859356)) (node (lf 120409073868947) (lf 12685058205) (lf 13872528070710125199416) (lf 119859250413626)) (node (lf 127005338427527) (lf 1679437) (lf 3277107) (lf 131957099724906))) (node (node (lf 40133852274697) (lf 11879702697) (lf 106993846205060452603936802) (lf 3408255)) (node (lf 15944596496403) (lf 1515577) (lf 1062978719843958954) (lf 1597603)) (node (lf 2214780943) (lf 1859779) (lf 1711438234930479164) (lf 15435874371)) (node (lf 12416524425) (lf 13893189774) (lf 3547567) (lf 12416524425))) (node (node (lf 13624369291) (lf 32439284424723) (lf 57731273482311) (lf 15369109520)) (node (lf 118207768879251) (lf 12416622745) (lf 7584161841) (lf 16644333688)) (node (lf 1368227) (lf 127007486189767) (lf 3449251) (lf 131955220676686)) (node (lf 102816082649227) (lf 102158438002440724053245970) (lf 3424599) (lf 102816082649227))) (node (node (lf 5301723143) (lf 8929061900174174208146) (lf 1908841) (lf 119856968712216)) (node (lf 1269787) (lf 103916399583387) (lf 16309313747) (lf 12214362166)) (node (lf 30239724216359) (lf 1646729) (lf 3195173) (lf 133055537627226)) (node (lf 12685025453) (lf 14430036119) (lf 3539303) (lf 12685025453))))) (node (node (node (node (lf 1138823) (lf 15906218125) (lf 16711868617) (lf 3457387)) (node (lf 113811198713999) (lf 4094107701) (lf 66528037642313) (lf 131951596797976)) (node (lf 50031738724379) (lf 1548349) (lf 8121131123) (lf 12214640694)) (node (lf 56628003266567) (lf 50033081278475) (lf 3309863) (lf 15705350250))) (node (node (lf 79187223900077411688054791) (lf 96768768655502) (lf 14698520733) (lf 3424633)) (node (lf 5570224147) (lf 1396146674501730326) (lf 58830516477995) (lf 128653330300956)) (node (lf 1286173) (lf 12617973936) (lf 16712016057) (lf 131953878499386)) (node (lf 3825541159) (lf 15906480331) (lf 3424567) (lf 136355683172466))) (node (node (lf 1812062219) (lf 16174686381) (lf 8929278099347788546210) (lf 83572547584016)) (node (lf 1237015) (lf 66524279136281) (lf 7315742765) (lf 14631067738)) (node (lf 1288081172622163982) (lf 1876169) (lf 1056889) (lf 16107724912)) (node (lf 58827026571307) (lf 7583948817) (lf 3342661) (lf 58827026571307))) (node (node (lf 86321394720907) (lf 92487031319405306755432466) (lf 1612345848116068390) (lf 136349106503696)) (node (lf 819738705199775878) (lf 9150418326558640242840) (lf 16175169712) (lf 113261375242286)) (node (lf 1384611) (lf 127008023044231) (lf 3522823) (lf 15369683030)) (node (lf 8633913990596238000266) (lf 981902380672499858) (lf 3391835) (lf 8633913990596238000266)))) (node (node (node (lf 1204363) (lf 25841409253391) (lf 2039961) (lf 3375473)) (node (lf 927820697673220230) (lf 12685058227) (lf 132506789404873) (lf 10940022812)) (node (lf 6107127819) (lf 4094074909) (lf 112434528969722038816768052) (lf 131953610063926)) (node (lf 100617059377319) (lf 129206509478091) (lf 3309867) (lf 16242221170))) (node (node (lf 10134610055) (lf 62125695688749) (lf 6376087631) (lf 3219847)) (node (lf 12013707411) (lf 101717107859607) (lf 1630361895557480490) (lf 11677319203)) (node (lf 10537361549) (lf 581699) (lf 1990843) (lf 13826023502)) (node (lf 7046897705) (lf 5302214671) (lf 3359035) (lf 7046897705))) (node (node (lf 5033385995) (lf 132503030800529) (lf 893029) (lf 100065222246416)) (node (lf 5838675991) (lf 12416639157) (lf 132507057873101) (lf 15704342563)) (node (lf 2214830097) (lf 47834058006599) (lf 3187075) (lf 16644595832)) (node (lf 58827026554891) (lf 50033618231379) (lf 3260747) (lf 58827026554891))) (node (node (lf 25839664226311) (lf 102816485367955) (lf 128108608413863) (lf 95667712540696)) (node (lf 1253401) (lf 32439015923739) (lf 64329148424243) (lf 15369355310)) (node (lf 1482921) (lf 1646665) (lf 3391773) (lf 133055269191766)) (node (lf 4094009387) (lf 47834326425623) (lf 3514795) (lf 4094009387)))) (node (node (node (lf 1597587) (lf 1360112928808026126) (lf 1558297154224275530) (lf 3482023)) (node (lf 97316511015049) (lf 16443187381) (lf 136905372803273) (lf 10469531676)) (node (lf 102814874558603) (lf 12685107357) (lf 2039929) (lf 13087752250)) (node (lf 127005875314855) (lf 120410416439435) (lf 3506479) (lf 131956831289446))) (node (node (lf 13355901063) (lf 11879702701) (lf 778319) (lf 3441021)) (node (lf 12013756563) (lf 101167352135830) (lf 15906726059) (lf 12482723875)) (node (lf 846763051944411276) (lf 1630403) (lf 133056612221114) (lf 1876035)) (node (lf 12416589993) (lf 13893189830) (lf 3506491) (lf 12416589993))) (node (node (lf 11476787339) (lf 32439284441139) (lf 1941733) (lf 117657408552976)) (node (lf 3691175943) (lf 12416639129) (lf 1067481769849749676) (lf 16241279011)) (node (lf 352291) (lf 56630687883271) (lf 3326211) (lf 15369617486)) (node (lf 90068884532266470469812234) (lf 50033618214931) (lf 3293523) (lf 90068884532266470469812234))) (node (node (lf 3154239499) (lf 6863008549520194945170) (lf 1044962122311188646) (lf 13087473688)) (node (lf 101715094462601) (lf 1414162721943142426) (lf 1666395090623021106) (lf 133052584837166)) (node (lf 1876149) (lf 15638012103) (lf 3490079) (lf 126458467762266)) (node (lf 11879686315) (lf 12617996332616565440534) (lf 3359079) (lf 11879686315)))) (node (node (node (lf 2617368583) (lf 96218744414351) (lf 1794251) (lf 3342709)) (node (lf 96766755192968) (lf 31339772698647) (lf 9150634525732254580904) (lf 119857237147676)) (node (lf 120409073868939) (lf 12684992669) (lf 1693423836756607032) (lf 12483076154)) (node (lf 127005875298439) (lf 630859) (lf 3309875) (lf 133056611369066))) (node (node (lf 84122371432583) (lf 11879702673) (lf 106994141352965631956762658) (lf 3441023)) (node (lf 46731190542357) (lf 31339772813337) (lf 1941613) (lf 13825064995)) (node (lf 1812127759) (lf 11953940565911115726914) (lf 208915800162364) (lf 15436636262)) (node (lf 15637881001) (lf 13893157006) (lf 3178821) (lf 15637881001))) (node (node (lf 13624500363) (lf 63225878470707) (lf 57731273482279) (lf 126453501706256)) (node (lf 100615582834823) (lf 16711622837) (lf 13577380161132188991536) (lf 100067235512366)) (node (lf 1400995) (lf 113812943986823) (lf 3482023) (lf 133054732320846)) (node (lf 129205167055019) (lf 133605361377491) (lf 3473751) (lf 129205167055019))) (node (node (lf 5301985295) (lf 1482805) (lf 66528037642343) (lf 10201374744)) (node (lf 1946378251) (lf 12685107371) (lf 16309313715) (lf 13087719478)) (node (lf 56628003282983) (lf 15638012041) (lf 3227941) (lf 136354072559706)) (node (lf 11879686285) (lf 118211594469526) (lf 3178857) (lf 11879686285))))) (node (node (node (node (lf 1204359) (lf 1433647) (lf 16711868569) (lf 3539307)) (node (lf 113811198697611) (lf 7852204085) (lf 66528037642281) (lf 133051108442136)) (node (lf 3959644179) (lf 4094124085) (lf 66528306159669) (lf 15369420854)) (node (lf 56628540137479) (lf 99739700883462732043010058) (lf 3326247) (lf 16107044965))) (node (node (lf 9597689991) (lf 96218677297294) (lf 1679517) (lf 3449251)) (node (lf 3422773267) (lf 1396146124410372118) (lf 1630362445917470794) (lf 131951865233436)) (node (lf 33537319477275) (lf 1540280) (lf 136905574121656) (lf 133053390143546)) (node (lf 7046766631) (lf 1941709) (lf 3506487) (lf 7046766631))) (node (node (lf 2885804043) (lf 132503030833297) (lf 1876069) (lf 85771570872336)) (node (lf 1677910035) (lf 66524279119897) (lf 7584194637) (lf 1876003)) (node (lf 1288081172622131214) (lf 1876173) (lf 1056881) (lf 16241279043)) (node (lf 58827831877675) (lf 7583932433) (lf 3211591) (lf 58827831877675))) (node (node (lf 95118293082253) (lf 102816619602099) (lf 1612345298024710182) (lf 85772107743256)) (node (lf 963853893275631750) (lf 1531963) (lf 16175136944) (lf 117659421818926)) (node (lf 1417379) (lf 7896134315035445444742) (lf 3375377) (lf 126458199326806)) (node (lf 8633913991695749628042) (lf 1089990970752647314) (lf 3490139) (lf 8633913991695749628042)))) (node (node (node (lf 1335435) (lf 1360113478899417126) (lf 136353804779672) (lf 3408241)) (node (lf 927837190347636870) (lf 16443154611) (lf 132506789404841) (lf 95667980976156)) (node (lf 6107389979) (lf 4094009373) (lf 136905641320629) (lf 133053121708086)) (node (lf 96218610196615) (lf 113813212455051) (lf 3408175) (lf 16643981413))) (node (node (lf 11208351879) (lf 62125695688745) (lf 778331) (lf 3375485)) (node (lf 10403111059) (lf 100617327796375) (lf 15906726115) (lf 11678277678)) (node (lf 10537312397) (lf 614467) (lf 1925339) (lf 14362001475)) (node (lf 11879653543) (lf 43435743043599) (lf 3391803) (lf 11879653543))) (node (node (lf 5033517067) (lf 16174686353) (lf 958565) (lf 102264245534736)) (node (lf 47832447000599) (lf 101717107974297) (lf 132507057873069) (lf 15704809578)) (node (lf 2214797329) (lf 56630687948871) (lf 3195139) (lf 117661569302606)) (node (lf 58827831861259) (lf 63227757764691) (lf 3342667) (lf 58827831861259))) (node (node (lf 3154255887) (lf 102816619585683) (lf 127558852821190) (lf 100065759117336)) (node (lf 31337759301641) (lf 1414163272303001642) (lf 1666395641519816786) (lf 126455514972206)) (node (lf 1876137) (lf 7047028807) (lf 3408159) (lf 136353804124246)) (node (lf 7315234859) (lf 1540282755446358086) (lf 3162467) (lf 7315234859)))) (node (node (node (lf 873787397950750854) (lf 97318524510375) (lf 1558297154224275482) (lf 3359091)) (node (lf 792713258540826760) (lf 12685058197) (lf 136905372803241) (lf 13087506460)) (node (lf 120407060603019) (lf 103916399665309) (lf 66528306077753) (lf 113262180548666)) (node (lf 100617059360903) (lf 129206509461643) (lf 3522863) (lf 133056342933606))) (node (node (lf 13356032135) (lf 97318524526737) (lf 1859683) (lf 3359103)) (node (lf 14161240211) (lf 101167352037526) (lf 15772442827) (lf 12483584058)) (node (lf 2214813711) (lf 1663171) (lf 8658002029) (lf 1597541)) (node (lf 11879653513) (lf 113813011087502) (lf 3522875) (lf 11879653513))) (node (node (lf 13624270987) (lf 63225610018867) (lf 2007269) (lf 119856431841296)) (node (lf 5838921751) (lf 16711622839) (lf 1974385) (lf 16241680498)) (node (lf 417827) (lf 98530627489893313900199942) (lf 3350935) (lf 126457662455886)) (node (lf 102816082665643) (lf 63227757748243) (lf 3359063) (lf 102816082665643))) (node (node (lf 5301723147) (lf 8929061901273753084066) (lf 127558852591782) (lf 113259898847256)) (node (lf 12416393353) (lf 103916399648939) (lf 16443662515) (lf 136351119769646)) (node (lf 1026919682631073954) (lf 13490512009) (lf 3522847) (lf 128657491050586)) (node (lf 12684992683) (lf 14430134471) (lf 3424615) (lf 12684992683)))) (node (node (node (lf 4764852231) (lf 792729753094504590) (lf 14698569931) (lf 3252619)) (node (lf 96766755176584) (lf 30239992635415) (lf 9150666052578913616040) (lf 10469810204)) (node (lf 981870491076804746) (lf 851282596235411612) (lf 1693423836756508728) (lf 15369453626)) (node (lf 6715398561535624495238) (lf 7315497035) (lf 3326259) (lf 136355146301546))) (node (node (lf 92919001391241) (lf 16174686383) (lf 133606435250403) (lf 3473791)) (node (lf 86321931657363) (lf 66524279136309) (lf 7584194667) (lf 13825761358)) (node (lf 6375563279) (lf 1646787) (lf 208915800096828) (lf 15704342595)) (node (lf 15637749897) (lf 113813011087502) (lf 3227973) (lf 15637749897))) (node (node (lf 7453250302387237781643) (lf 63225610002451) (lf 57731273252903) (lf 128652524994576)) (node (lf 118209782161559) (lf 12416524441) (lf 132507057856689) (lf 102266258800686)) (node (lf 1466531) (lf 127008023109831) (lf 3514795) (lf 136353267253326)) (node (lf 6862972516324592599178) (lf 120410953375891) (lf 3490135) (lf 6862972516324592599178))) (node (node (lf 113809185431691) (lf 3825639475) (lf 62129454243881) (lf 15369175064)) (node (lf 3959660571) (lf 12685107355) (lf 16309182643) (lf 113261912113206)) (node (lf 56628540153895) (lf 1663051) (lf 3309861) (lf 15435874405)) (node (lf 15906250925) (lf 1761481) (lf 3342697) (lf 15906250925))))) (node (node (node (node (lf 1335431) (lf 26941189349415) (lf 2040009) (lf 3260781)) (node (lf 113811198697607) (lf 7852171285) (lf 108807751488355205353373736) (lf 136349643374616)) (node (lf 6107127827) (lf 4094124077) (lf 8121131093) (lf 126456051843126)) (node (lf 88859811084653856798556166) (lf 99740291179273090748661770) (lf 3162411) (lf 16108003440))) (node (node (lf 11208302727) (lf 1450033) (lf 14631403676) (lf 3539321)) (node (lf 5570256915) (lf 101717107957927) (lf 1630362445917470762) (lf 133051376877596)) (node (lf 10478020867438799962132) (lf 1540272) (lf 1990891) (lf 136351925076026)) (node (lf 3825606697) (lf 1679501) (lf 3522871) (lf 3825606697))) (node (node (lf 5033287691) (lf 11879653521) (lf 827491) (lf 10939924496)) (node (lf 1677910023) (lf 66524279021593) (lf 7584194605) (lf 15435874339)) (node (lf 1288081172219478030) (lf 125358017413314) (lf 8658034801) (lf 16241942642)) (node (lf 32438747488267) (lf 7583899665) (lf 3342663) (lf 32438747488267))) (node (node (lf 1171471) (lf 100617462112403) (lf 128108608643271) (lf 10200834072)) (node (lf 963870386017198226) (lf 33539064487963) (lf 132506990739632) (lf 119858445107246)) (node (lf 1482915) (lf 8486430125394151096454) (lf 3490065) (lf 128657222615126)) (node (lf 1417261) (lf 5704933397) (lf 3539291) (lf 1417261)))) (node (node (node (lf 1597579) (lf 1360113478899417102) (lf 1794139) (lf 3441009)) (node (lf 82208726765350394861289480) (lf 12685090997) (lf 136904835915977) (lf 100066027552796)) (node (lf 102814874558611) (lf 12685107381) (lf 134706416615604) (lf 136351656640566)) (node (lf 127005338443943) (lf 129206375243915) (lf 3440943) (lf 16644874360))) (node (node (lf 13355835527) (lf 62125695688721) (lf 6376054863) (lf 3391869)) (node (lf 12013723795) (lf 828762948696850582) (lf 130307900334283) (lf 12214255651)) (node (lf 12684861589) (lf 680003) (lf 1925307) (lf 14362894422)) (node (lf 12416524455) (lf 12322848423038629232654) (lf 3440955) (lf 12416524455))) (node (node (lf 11476770955) (lf 8855234388183685070992) (lf 1876195) (lf 13087408144)) (node (lf 3691175955) (lf 136901614297269) (lf 130307900154029) (lf 16107044899)) (node (lf 18143888220177) (lf 47834057990151) (lf 3260675) (lf 119860592590926)) (node (lf 90067113590792198824411146) (lf 63228026200147) (lf 3457359) (lf 90067113590792198824411146))) (node (node (lf 5301739535) (lf 133603213631667) (lf 127558852821158) (lf 102264782405656)) (node (lf 10330428900450345598996) (lf 1414163272303001626) (lf 1666395641519816754) (lf 128654538260526)) (node (lf 1482925) (lf 860233) (lf 3440927) (lf 14630559834)) (node (lf 7315267629) (lf 1540282755446358038) (lf 3309923) (lf 7315267629)))) (node (node (node (lf 1105927) (lf 97318524510351) (lf 1558297154224209946) (lf 3391859)) (node (lf 79724123619464) (lf 16443220149) (lf 132506789159081) (lf 113260167282716)) (node (lf 120409073885339) (lf 103916399599773) (lf 1693423836756607080) (lf 117660227125306)) (node (lf 127005875364007) (lf 8634058123378647646346) (lf 3162419) (lf 136354877866086))) (node (node (lf 13745036271623) (lf 132503030849709) (lf 63229100089443) (lf 3383707)) (node (lf 7748434236364146507923) (lf 100617260679318) (lf 15772442795) (lf 1597475)) (node (lf 6375612443) (lf 1728707) (lf 208915800162412) (lf 1876163)) (node (lf 15637815465) (lf 113813011087502) (lf 3350935) (lf 15637815465))) (node (node (lf 11476885643) (lf 63225878454323) (lf 1892455) (lf 9664503824)) (node (lf 100615582834835) (lf 136901614297257) (lf 7584194665) (lf 16643981347)) (node (lf 811043) (lf 118211393167559) (lf 3416479) (lf 128656685744206)) (node (lf 129204361732267) (lf 63228026183699) (lf 3408215) (lf 129204361732267))) (node (node (lf 3154239495) (lf 8929043885775664726162) (lf 127008761233574) (lf 117657945423896)) (node (lf 828746454143238280) (lf 12685107379) (lf 134706483716275) (lf 102266795671606)) (node (lf 1368103) (lf 1908937) (lf 3178789) (lf 131956025983066)) (node (lf 15906218155) (lf 14430134423) (lf 3457383) (lf 15906218155)))) (node (node (node (lf 4764917767) (lf 96768768688294) (lf 1794253) (lf 3375481)) (node (lf 3422724115) (lf 1396146674501828646) (lf 1925227) (lf 15369207836)) (node (lf 981886983818403986) (lf 12685090993) (lf 16712114409) (lf 126456320278586)) (node (lf 8486285992611741450374) (lf 7315496973) (lf 3359031) (lf 133057014022256))) (node (node (lf 900812294115631238) (lf 132503030849681) (lf 8634112179769926238370) (lf 3506559)) (node (lf 99516339626131) (lf 31339772715033) (lf 62129722712109) (lf 14362001443)) (node (lf 6375530511) (lf 1679555) (lf 1056863) (lf 15705071722)) (node (lf 1400875) (lf 7583948877) (lf 3260741) (lf 1400875))) (node (node (lf 15944059559947) (lf 92484965266054652776169490) (lf 1612345848116297798) (lf 131951059927056)) (node (lf 118209782145171) (lf 16711622825) (lf 16175169768) (lf 11677491246)) (node (lf 1859747) (lf 118211393151111) (lf 3547567) (lf 119861129461846)) (node (lf 8633913991695816810658) (lf 133605092909203) (lf 3539287) (lf 8633913991695816810658))) (node (node (lf 96216999387271) (lf 4094074931) (lf 66527500755017) (lf 126454038577176)) (node (lf 6107144219) (lf 12550758555) (lf 1099011914909499570) (lf 117659958689846)) (node (lf 30239724199943) (lf 50033081294923) (lf 3326245) (lf 15436914790)) (node (lf 12684992653) (lf 2040023) (lf 3359083) (lf 12684992653))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e960a8815708c1 0x163a2f9c6370be5 0x1ea62fa87a78c4a 0xee23d5c10d0281) (w 0x189431147ad8106 0x188c312860e8f5f 0x1ec621e846c8c47 0x1c7a3d9c47b0a2d)) (q (w 0x15023dac773021a 0x187a3dbc5610c6a 0x18dc31a47b98c6e 0x117c2f9861e8c6b) (w 0x16aa3ddc47b0f66 0x17a42be47bd8c6e 0x1efe19d81610b82 0x11942fbc55b0bed))) (q (q (w 0x18d631a861e8f83 0x1f163d987c38a82 0x167a3e3c61f0a31 0xd241d947b98f72) (w 0x1f2e1ae83b28f93 0xee23e6c1b10939 0x157c2ba47cf8716 0x159e2f585668aeb)) (q (w 0x15023e8c1810419 0x15cc2ae87d38c7e 0x164430985708fab 0x1f661a483ba8faf) (w 0x83a3edc10d0285 0x18a42cb47dd8392 0x165e0b082610aee 0x1f7e1b9846b0935)))) (q (q (q (w 0x14423f0c38d0765 0xc1429c47e38526 0x136a3f2c5430a12 0x136a3f3c22d090a) (w 0x12f423d851d0c46 0x1f5c0a147e98a86 0x1cbc36080148fd7 0x173e30985ce8fdb)) (q (w 0xca23f7c40b0f1d 0x17ac2e847f18492 0x15662ac85a28ba3 0x45608881150029) (w 0x16ca2f0c6370bc1 0x18c42d647f38aba 0x17923fbc56d0feb 0x45438c47f38fe6))) (q (q (w 0x5208ac7130d6a 0x44c361c7310d86 0x45608a8117021e 0x522f0c5e10c59) (w 0xc7235ac7130d6a 0x1fe6192832903f2 0x15022e1c5550b85 0x156c2c8463b8c76)) (q (w 0x484005811e8ff7 0x10cc218874c823f 0x167e31b859e8243 0xa8c3fec55d0b49) (w 0x18942ec47ff8ae6 0x20061f8856f0bb3 0x15ba2eac6370ba9 0x1ac400a48038ab2))))) (q (q (q (q (w 0x184c31e46b18df6 0x844402c5410b22 0x16562af8594900f 0x8cc19348098422) (w 0x20360cb82b69017 0x15ca407c6310c5d 0x8e40ba48118aba 0x1d8c36086e5061e)) (q (w 0x5d2409c1f90e2e 0x15742c948158466 0x5d22aec5730422 0xcea2b9c7630d82) (w 0x15542bf46c18b76 0x8e440a455582c2 0xccc19b83fa8aff 0x205e11e8322902b))) (q (q (w 0xbbc40cc7f50b41 0x18c42f1481b854a 0x105440fc5d7103b 0x208e1ae83ba9043) (w 0x1d92412c5cf0ae1 0x11d2413c7690912 0x176a414c18f091a 0x1e9c2d1482b8bee)) (q (w 0x1e9e12183268b47 0xac2416c5450d05 0x1b92417c15902ba 0x15404448318862) (w 0xda2419c3bb0766 0x10c43b148358666 0x20e61d08346906f 0x20f61d9883b866a)))) (q (q (q (w 0x16442ad85710289 0x20fe14582b08b23 0x172400c8010289 0x1761d0841f023e) (w 0x20bc0cb883f0afd 0x20be21986e28aff 0x20fe218842d0ebd 0x2106042838d0771)) (q (w 0x1dca421c4310e5d 0x11da422c79507a2 0x87a423c3330672 0x212611b84e303ee) (w 0x118a425c42d0ef5 0x10cc3ae484d88f6 0x2146218876c909f 0x1ab635686e10029))) (q (q (w 0x1af639586bd0029 0x12e22c8c5910421 0x133e1c581d7099e 0x1a820cfc159033d) (w 0x18fa429c71f01fa 0x1f540a2463f8bd6 0x114422a852490ab 0x21661bb84e490af)) (q (w 0x17fa308c55b0c21 0x216e30f85ff8c6e 0x139242ec3610775 0x724178485f88f2) (w 0x5bc17148618612 0x189430c486382d2 0x185631b86148c33 0x146231bc4bb09c5)))))) (q (q (q (q (q (w 0x6ec272486590be 0x21a61af83ba90cf 0xeca435c0870775 0x1dca436c333066a) (w 0x18b2437c7010302 0xa3c18e48718bfe 0x21d630f851c90e7 0x12ec25e84e30ed1)) (q (w 0x21e622984d290ef 0x188243dc0330775 0x168c109487d901e 0x2206314854890ff) (w 0x220e0b080010aee 0x1462442c1c30396 0x18c430b488788f2 0x222e0e482129113))) (q (q (w 0x14e2446c4bb09bd 0xde401f488f8606 0x224e1be84a49123 0x15262a585490001) (w 0x18322a5c3930771 0x8f42724895901e 0x226601a83ba912f 0x147244dc50309e1)) (q (w 0x78a3dcc2a30f72 0x18c42c6489d83e6 0xc8a450c5ad113f 0x5ac451c249063a) (w 0x72437a48a582d2 0x96c17948a78e4e 0x157e2af85b49153 0x11922dac5030a75)))) (q (q (q (w 0x113c22048ab8302 0x1ef4316444182be 0x21d623d8874915b 0xeca457c25b09e5) (w 0x227c30b48b186ae 0x184e30986028c2f 0x7e411048b38b62 0x6b411048b583ea)) (q (w 0x22e612d82ee916f 0xbc245dc1c90951 0x1802459c4a91166 0x157c17648bd8c62) (w 0x230624584de917f 0x272300c89f0c01 0x12f429e489f86f2 0xfec1ab83469187))) (q (q (w 0x17d631285f4918b 0xd1a312c35d0779 0xd41fd48c7883e 0x6dc24d48c98062) (w 0xd1a465c4df09c6 0xd7c1fd48cd87fa 0x168e2d1820c919f 0x129a468c407068d)) (q (w 0x180c26d820d08b6 0x155c2ad860b0b1a 0x16ac2d685b10ac2 0x14fc18484bd05e2) (w 0x140c28d45578392 0x158640c82a08ab7 0x136a2d5c6130951 0x6bc0cf45ad88b6))))) (q (q (q (q (w 0x52301c2b70566 0xca2334c6730cd2 0x96c2b04819844e 0xa3c19345619152) (w 0x22042dd48a98652 0xdc2ddc33b0002 0x3c405d80b90072 0x220a01cc14f01de)) (q (w 0x144205dc25304b2 0x58c00a40ef852e 0xc940d982e281e3 0xf0c3bb4163864e) (w 0xd0420648818caa 0x235623c852491a7 0xc9246bc2d10649 0x1b9a46cc32903f2))) (q (q (w 0x10fa46dc6e50852 0xdc41b2443f889e 0x237e1c883b291bb 0x502470c23b0441) (w 0xaca471c4310196 0x18c42b6426784ce 0x150431a851a91cb 0x18e2473c5030c6b)) (q (w 0x150420988e9903a 0xdfc1c185ba8827 0x238c3fb82f086ff 0x200c0a248eb81fa) (w 0xe9426948ed8542 0x23be12484e089a7 0x102478c4bd0949 0xa60dc802906ea)))) (q (q (q (w 0x178a1bac48909c9 0x105c3d585e391ca 0xf2c2dd48e5821a 0x10241a348f387a6) (w 0xe0407f841691eb 0x137c0fe84d291ef 0x3f40a048f989ca 0x190c0a5866491f7)) (q (w 0x264012804091fb 0xd741fd4099813a 0x22de45b822491ff 0x24061dd802d1065) (w 0xe1c2a985b70b99 0x1ff42ee45cd8002 0x502481c2a10ffb 0x241e07f89058faa))) (q (q (w 0x504401c8030541 0x242e03788549213 0xca21dbc067076d 0x6b40cf490d848e) (w 0x150431f85dc921f 0x1eaa488c3f10c7f 0x18e42a049138faa 0x245e3178631122b)) (q (w 0xc4c19249198a6e 0x18bc31886389237 0x18e606a89108c5f 0x14f22eec5eb0bb9) (w 0x1902488c5410c5e 0x1504179891d8abe 0x169e2dc85a6923f 0x24862a082a10c82))))))) (q (q (q (q (q (q (w 0x1a32491c0cd0586 0xc2448849258612 0xee401783b2924f 0x150431785389253) (w 0x24ae18482ee8c5f 0xca2496c2b90651 0x24c6272892f8376 0xda2499c5a70549)) (q (w 0x67a1b4c3b31252 0x24d615882b30062 0xac249bc0d50281 0x64c237493985a2) (w 0x16f419d493b8922 0x11bc01a83648b7b 0xd8423b493d88da 0x11b43e6847686c3))) (q (q (w 0x24fe1be83688f9b 0xbca4a0c2d50569 0xe2c1b44943821a 0x12624a3c347128b) (w 0x32c33549498362 0x105a4a5c40b07e2 0x170419d494d821a 0xcec2e185848b83)) (q (w 0x170e31e85408b0b 0x117c23281a5090d 0x17962f585e4834b 0xa822f5c91d0a81) (w 0x1f14378463d81aa 0x17ac177491d8dda 0x15044748414929f 0x254624484de91d3)))) (q (q (q (w 0x238a4a9c06f0285 0xce422049558292 0x10fe0af843e8883 0x67213cc15d04f1) (w 0xcdc1f1419d82b2 0x143e22a850e87c7 0xd92221c15f0885 0x57413b43658666)) (q (w 0xf9619b83e484ef 0x77a0eec15b03b9 0x56c0f141df82b6 0x7860ad81e083c7) (w 0x6821f0c33707c1 0x11443ef41a182b2 0xd9e19983668fbf 0x9ca13ac15d04e9))) (q (q (w 0x11543f1427382ba 0x144622a85108fc7 0xe5a0f2c15b03c9 0x114424c4397866a) (w 0x1276228849c8933 0x227224dc4510935 0xccc46e489d82b6 0x7460a981d091bb)) (q (w 0xe1a3d9c5470f65 0xcb41c24387865a 0x74e0a981d2870b 0x142a243c449090d) (w 0x554131450b889a 0x9860aa826084c7 0x132212fc15504bd 0xcbc1ec44c98896))))) (q (q (q (q (w 0x73e0a981ce87b3 0x61a0c4c1510311 0xcac1aa418782a2 0x10ee0ab843a86ab) (w 0x1eaa21cc1570871 0x151c3f347ab885a 0x1eee2a387ba8fcf 0x15fa2cbc1550b2d)) (q (w 0xcb42e6457f863e 0x176212805c8b9b 0x2212462c8151189 0xcb41bf488582a6) (w 0x23ce19788f286ff 0x252a4abc3411079 0x5343d5494b8862 0x15462a8800092b3))) (q (q (w 0x22a9c5530001 0x153c000454d8a9a 0x8e2b180228003 0x5822a7c57702c1) (w 0x15ec0b045638af2 0x5862be81608aef 0x150219dc5bf0675 0x18c42b545418c82)) (q (w 0x8e2dc80228ad7 0x161a2bcc6290bd9 0x18ac2a6457b8c52 0x158e31585628a9b) (w 0x16f22bbc61d0aed 0x18242e5457d8c3a 0x16e630486068b0f 0xcea000c6090001)))) (q (q (q (w 0x17a42e9433b8c12 0x15462f485508b7b 0x16722dfc5e90b81 0x16dc2a9459d8b6e) (w 0x5660ac80148aa7 0x520b3c1670029 0x56c00a415f82be 0x5760ae801482b7)) (q (w 0x520b2c1650029 0x1b5400a45b78d92 0x172e36880148b83 0x522e9c68b0029) (w 0x1b3400a45e98db2 0x5632380148bdb 0x5d2003c00702e9 0x440ba400d801a))) (q (q (w 0x5d635c81748023 0x10e221dc3310875 0x111c21d44398662 0x10e622384388877) (w 0x110a303c339087d 0x6c43ef4443889e 0x3be22a80ee8c13 0x5d20afc33902bd)) (q (w 0x1cec2db41758e6e 0x17063a385c08b6f 0x174a2e5c7430b95 0x1d2c2f445d38d2a) (w 0x17b639f85ec8bd3 0x24da00ac64f0029 0x10b4472461d8862 0x1761d3805c8c53)))))) (q (q (q (q (q (w 0x18e2315c14911d5 0xd144ab46318862 0x5a424d84e48c73 0x232c320c87903fa) (w 0x1a2e081892a8c8f 0x1ae637086eb068d 0x1b26006800702b9 0x1fd434584250d19)) (q (w 0x1b74128842d122a 0x1b8421f84ff0a56 0x1b3629386e70d72 0x1a32368c42d0dcd) (w 0x1b5621284150206 0x10b41e487d30bca 0x1ae4366852b0dba 0x207448a46cd8dce))) (q (q (w 0x104e1c084128db3 0x90c192828b0639 0x109447c84e30a46 0x150c37886f5074a) (w 0x1bac27f852b0a8a 0x40c2ba89548e6f 0x109436a868d0bce 0x1b94335852b0dba)) (q (w 0x150c37a83ff0816 0x1b3429f87370792 0x1b9c35c86e1087e 0x10b448e443f8a4e) (w 0x12043df46cd8dce 0x10b448c447f88fe 0x1bd436688cb0976 0x10fc28086e70dd6)))) (q (q (q (w 0xf642de859a8d9b 0x249429d43d984c2 0x1edc31684250b7b 0x14ac36e83ff11b6) (w 0x10fc28086b90d9a 0x1cde17484a88d9b 0x1fe23efc5430de9 0x143429584250a42)) (q (w 0x50a290c6b90fbe 0x15442cd47df8bc6 0x10fc29086cc91b7 0x18fc06583ee887f) (w 0x10fe294843e8a43 0x50a366c38906d1 0xe5a412c3af104a 0xeec1d988e580aa))) (q (q (w 0x13940fe887891d7 0x1b6420b41fd89be 0x105a495c103124b 0xc24081853d0bc2) (w 0xd3c1a585ba926f 0x255618d83268b77 0x1bc4488c4bd1221 0x256e128894e92af)) (q (w 0x7824aec0b107c5 0x225429c495f80a6 0xe043e586e2912b 0x1c356496186fa) (w 0x90c356c00d0022 0xc9419382dd05b2 0x3fc47149638dd6 0x255e4ab86ee92cb))))) (q (q (q (q (w 0xa5427f895d01ed 0xc7c01f831d0516 0x119c121824d01de 0x23e42718963091a) (w 0x234c1d9892912ae 0x1bac1c089610dc6 0x149c377840f087e 0x1a3418483a1074a)) (q (w 0x14ac36e86b9084a 0x10943468103124a 0x3be35c852b0dba 0x255c492c48911f1) (w 0x1bac212868d0612 0x258625e89368d1b 0x14ac36e868d01dd 0x3be35c843f0a4e))) (q (q (w 0x1b9a346c3c907dd 0xac2077c0ef0a52 0x1f544714963835a 0x259e1b183fa8fab) (w 0x3be07785290da1 0x1bc42a189250de9 0x10fc29386eb0a8a 0xc0c19340ef81de)) (q (w 0x207c1f74969844e 0x25ae1e880cb082a 0x1ab24b6c2b90649 0x25be37582db05be) (w 0x2462496c2271259 0x40c4744971897a 0x1a2c275841492e7 0x133427149758a76)))) (q (q (q (w 0x242612d890892ef 0x5624bcc93d0dd9 0x184c2ed497b805a 0xd3421b83ed094a) (w 0x23c22edc3d10702 0x140c21b87b310b6 0x18be25e862e90b7 0x24ba4bec14d11c5)) (q (w 0xe742e6492f836e 0x131c26287be873b 0xc940fc824e8b9b 0xc0c192497f8652) (w 0x90c18883269303 0x261606588549307 0x10524bac10312e9 0xb4c192498781fe))) (q (q (w 0x262e11383269313 0x14ea4c6c02f07f5 0x239c40782b91302 0x1bcc37a8503122a) (w 0x1bac356498f81de 0x14de25e85368d5b 0xc9a4c8c4791119 0x9342724993849a)) (q (w 0x265e1268328932b 0x14da4b3c0e112cd 0xdcc23745378a06 0xa2c13b499988ee) (w 0x1054173853a9337 0x186440e880f09e2 0x16f2173c63b122a 0xddc0fe45bd8842)))))))) (q (q (q (q (q (q (q (w 0x245440785bc933b 0x16f637a86f30a06 0x16f437383d105cd 0x1b9437a86f30a06) (w 0x16f629482e78dba 0x26724cfc52705cd 0xb9c07789a18682 0x1cdc20b42e7933e)) (q (w 0x1bbc4ab8381097a 0x16f437386dd133e 0x1bc448a88bd103a 0x16f629782e785ce) (w 0x104a39bc53105cd 0x1bbc39b86e707a2 0x16f637986e50b7a 0xb9a39bc34d07d9))) (q (q (w 0x263a173c5bd0a56 0x122c0fe45bd87fa 0x16f417349578682 0x16f621c84ec85cf) (w 0x51a4c7c26f0561 0x108c1a3499f80ea 0x268e16a83228847 0x11bc23680350339)) (q (w 0xad41448278934b 0x132c26f49a7856e 0x26ae24983469353 0x24f2247c48f08d9) (w 0xca24d6c46d06e2 0x15ec0e749af85c2 0x1864276457b8a9e 0x4244cf49b18c76)))) (q (q (q (w 0xf341ea86c10a92 0x252c1f7834f0696 0x1ba429886dd0196 0x19ac1cc86ab0dbe) (w 0x1f4c2ee88110816 0x1b9c37086eb11a2 0x1bcc17383ff0dca 0x1aae13682b68697)) (q (w 0x1cda360c47908c5 0x1484335473787a2 0xffc37283d10816 0xd2e1a586f305ce) (w 0x502290c63f0e6d 0xc44191494b8192 0xd2c20380ee933f 0xdf43e442e785ce))) (q (q (w 0x1f2618489748697 0x11b24bac37d0765 0xdc41b449b386ba 0xe4c1d949b58766) (w 0x26e61ac83b2936f 0x11824ddc3c907f5 0x5124dec48102fa 0xd2422f49bf81aa)) (q (w 0x270e016819c9383 0xc8c23c822709b5 0xb5419249c58a4a 0x272623c8474938f) (w 0x137a346c0c30d19 0xd044a249cb8746 0x1f2c47283ba928b 0x3543d548e586ba))))) (q (q (q (q (w 0xd041ab88ea939b 0x19061d18640939f 0xc9a4e8c28b04e5 0x275627189d38402) (w 0x43420a49d78486 0x272e4e581fc93b3 0xef2320c6411195 0x123447749db86fa)) (q (w 0x23ac1b981fc93bb 0x277e1a085290a4e 0x97a3e1c7c30a39 0xdbc22f49e18b32) (w 0x24e049803e86df 0xd824f1c0c31209 0x2b447f49e58336 0xddc3e649e7816a))) (q (q (w 0xd6424749e988da 0x27ae0d6819c891f 0xfba1adc35b0775 0xf441f649ed87a2) (w 0x117c4c884a493df 0x26464c286e488bf 0x1bcc48ec5031239 0x1bd429384b513d2)) (q (w 0x1bac17386e30766 0xddc1b888eb132a 0x109435c88d10842 0x1b8437582e70dc6) (w 0x21d63db887493e3 0x233447a89910cd5 0x1ae41b883bb00ce 0x1bac17386e3084a)))) (q (q (q (w 0x23d4335814d0dc2 0x27c432486e10dd6 0x18fc4f74649884a 0x1bd4465891c8c7f) (w 0xb9c37183ff06ba 0x18fc372466b8dd6 0x18e41d283490cd6 0xb9c37184270682)) (q (w 0xbc231fc6490dce 0x107c466466b8fe6 0x264620d83b2923b 0x1b8c20f86b906e2) (w 0x2642173c63f05ce 0x1924213463f86b2 0xb9c37980ef0682 0x3be17386f30a52))) (q (q (w 0xac2173c37111d5 0xc3c36e464984a2 0x175c40e83250daa 0xffc37283d10e6e) (w 0x1bb437586e111a2 0x124c244843f0de6 0x1bd424a86ad12de 0x3bc2a286f10a86)) (q (w 0x1b9c2718243087f 0x3bc2a286f10dc6 0x2344268843e8baf 0x151437886eb0dc2) (w 0x175c07785430dea 0x25e221fc6e30dce 0x1bcc37784430bb6 0xffc28689a90dca)))))) (q (q (q (q (q (w 0x1ab4292840711a2 0x12ec121824912de 0x1b8421f84df09ca 0x1bc437186e70dd6) (w 0x3bc2a186f50a8a 0x175e06488ec887f 0xbc22edc7df11ed 0xe9426f46d58abe)) (q (w 0x25444da46dd868e 0xffc1d086e3874a 0x1bd437586e111a2 0x3bc2a286f10a86) (w 0x1224236443f887e 0x1cde20f88d08dcf 0x1bac37085430dea 0x1492077c43f01de))) (q (q (w 0xa5c292443f8a1e 0x142428385cc8dc3 0x1f7e08184148dd7 0x192a476c2f70561) (w 0xc2429e496f8786 0x26460df822092f3 0x27c624184850b99 0x27ce08281090aa5)) (q (w 0x27d6083810b0aa1 0x1ac24fbc425068d 0x27e63828011001a 0x27aa4fdc50309d9) (w 0xeda4f5c02d0432 0x1c4fc43b786fa 0x1fe03f822293f3 0x8924fec0850779)))) (q (q (q (w 0x20824ffc8b70342 0x892410c9ef07a2 0x2002500c223113a 0x26a446848018196) (w 0x28160c7846e9407 0x27e2503c4b309c5 0xb7419449f98e0a 0xc92505c2471413)) (q (w 0x283e18c8a0d85b2 0x23d2508c24112a9 0xc641924a13884a 0x6f41bd8098942b) (w 0x6c40d04a17813a 0x286e0c7821e9433 0x2876188830f13f1 0x50a4b7c96f0e15))) (q (q (w 0x230a50fc0ff085a 0x22b61848861115a 0x1902510c1770421 0x96c277499d933a) (w 0x28862ca8a209447 0x1ee2512c28d04ed 0x11b423b847902ee 0x8de11b84e28f73)) (q (w 0x572513c595041d 0x130c29c4a29815e 0xd9e1b883669457 0x225a516c3dd07f6) (w 0x65c15a48978912 0x56c0ac8224945f 0x11dc0d8819c9463 0x2284178419d88da))))) (q (q (q (q (w 0x83c45082ec9467 0x180630084a89143 0x11da51ac37708e9 0xd740ce4a3786ba) (w 0x6bc13c82b29473 0x28ee4d3819f02d6 0x220a51ec3e507f5 0x19320bdc18302f6)) (q (w 0x215c3c74a3f845e 0x290e44484f09483 0xa7a522c5950419 0x26cc3bf4a4784b6) (w 0xeea4d9c44f08a2 0x111c44143f587ea 0x90c4cf4a498662 0xfec01783669497))) (q (q (w 0xb4017847686cf 0xbb40bb8648805f 0x19262ca855f041a 0xeea43ec87d0a71) (w 0x11ba1b9c1fd06e6 0xc141764a4d8912 0xd6451a4a4f84a6 0x294625e8538946b)) (q (w 0x17e02f80611105 0x18608080b9024d 0x193205cc43709dd 0x1942080c7150786) (w 0x3ba529c07b00da 0x2014109482f905e 0x295e03d885494ab 0xfba403c181100d)))) (q (q (q (w 0x3f434b4a5981aa 0x3f43524a5b8e2a 0x22fc2a04a5d8e46 0x19bc2058726917f) (w 0x73c2a8858a94bf 0x298e11d866094c3 0x1e2c00680070b81 0x8e4119800694cb)) (q (w 0x8e411986c894cf 0x87c0fa81e294d3 0x3400386b494d7 0xe044b04a6d8e3a) (w 0x56c0ac821e92c3 0x29be0ba800d000e 0x88410f805112f5 0x29b60088a6c92f7))) (q (q (w 0x29c6180852b04ed 0x87a537c01114dd 0x7dc2714a7385f6 0xd964cc836494eb) (w 0x87a53bc43d08ed 0x11da53cc1b3035e 0xf0c2e54a7b8692 0x29fe1bb849a94fb)) (q (w 0x682540c1010e45 0x17c421d4a83835e 0x10944664a858aaa 0x2a260ca82b6950f) (w 0x2a2e16d82df000d 0x1e6a546c5030eb5 0x140c3304a8f8a06 0x28f62958a3c9523))))))) (q (q (q (q (q (q (w 0x1c1a549c52f03c1 0xc3c1924a95886e 0xc3c1358300952f 0x85c11982390022) (w 0x2a6e17d8a789533 0xca254ec341084d 0x14c43804a9f85be 0xbc0cc82229543)) (q (w 0x1fe0c6807e9547 0x14bc295844308dd 0xac0188222831b 0x12e42938440954b) (w 0x14941bb8948954f 0x78a287c50f1293 0x5a453c822300a6 0x136a554c1b3035e))) (q (q (w 0x12242704aab88f6 0x2abe24a84e4955b 0x1272558c381082d 0x148c0dd8ab386ee) (w 0x2ade0e484a6956b 0x1ec61bb83710f61 0xd1a55cc49108dd 0x267a55dc4cb0916)) (q (w 0xe844754abd85aa 0xac255fc369106a 0x1f042e14ac185aa 0x80427147c1886e) (w 0x2b1616883289587 0x9e2563c053043d 0x2b2615a82b1015e 0x2b22563cac70445)))) (q (q (q (w 0x6c411148ed91da 0xd041b94acb836e 0xd041cb83b886e7 0x252e0a4894a872f) (w 0x17b2566c2e10649 0x1e0c545800d0022 0x246a545c2df05b6 0x20e43714acf85c2)) (q (w 0x92412189f88dc7 0x2b4607e868e9073 0x2b4e120824713f1 0x110a56ac07b0df9) (w 0xfdc4ae44438672 0x134e22984d287ef 0x1b224a6c42d1299 0x150c2da46c98022))) (q (q (w 0x230e2a288c28b6b 0x27b252cc43114b1 0x38454449ed8852 0x23de21588f69513) (w 0x254a4c3c42d130d 0x10b43ed49538866 0x25960a489648fb7 0x29224dfc431137d)) (q (w 0x114c55d4a4982ae 0x25ae214896a9577 0x22b2290c42b0a41 0x54c53048ad8a8a) (w 0x252642b894894c3 0x239a3e2c5470f89 0xd0436648e78a86 0x173622585cc8d9b))))) (q (q (q (q (w 0x1baa4f8c44913e1 0x5440bd444b8896 0x11fe224847e82f7 0x3a2375c4311001) (w 0x1b22073c0e7000a 0x10a44f740e982ea 0x20062988a3c8d93 0x104a29bc5470a6d)) (q (w 0x10a441044138856 0x208638e8a6c8853 0x11824c6c02b1319 0xe441dc49ef886e) (w 0xd42358a18947b 0x2b1c0fb81e294db 0xd0443c4ad7843e 0x2b6e14582b295b3))) (q (q (w 0x1ab616882cb0d59 0x9e613c8005033d 0x138256ec28b11da 0x138a56fc45108a6) (w 0xac15a4ad795ae 0x2b6656c849a95c3 0x20d2571c1971291 0x16c1dc4ae5872e)) (q (w 0x340ba815880b7 0x2ba657182b495cf 0x1272575c4b70885 0x198a4ccc46f1332) (w 0xb22576c75d0786 0x772577c5630b52 0x6b45644af183e6 0x1e5423d87a295e7)))) (q (q (q (w 0x2bde0088a3095eb 0x8e40ba8a67001a 0x442db4af98466 0x8e41198a67001a) (w 0x2bf63bf82cb15f7 0x1c00680110bd1 0xb2c16a8aff8f1e 0x11da580c1b30466)) (q (w 0x112c29e436586ca 0x140c3b54b038a76 0x2c1e1c084aa960b 0x472584c86705c5) (w 0xdec0204b0b815a 0xc441878a6e8083 0x2af61218abc86f7 0x2c0568a930601))) (q (q (w 0x2c3629784429527 0x13b2587c0dd0565 0x125c2724b1187a2 0xf1e1e385cc892f) (w 0x1e2a2e6c30d02c1 0x2992589c78f0a06 0x3400885e90a06 0x1d6a58acb13000e)) (q (w 0x1e7c58bc6610786 0x34008815e9633 0x266258dc44f000e 0x9940744b1d832e) (w 0x2c860088158963f 0x267a591c175001a 0x140c3cf4b258466 0x2ca610a8322964f)))))) (q (q (q (q (q (w 0x1c3a2bdc1eb0af5 0x8e41914b2b8a06 0x32c4f64b2d85be 0x26d419983b2965f) (w 0x2cc611f8220936b 0x2cce189810f0601 0xc40c88b1f0565 0x2b860168ae08323)) (q (w 0x2cd61ff840b01c9 0xaca59bc1950449 0x2ce61368301015a 0xaca56ccad909c9) (w 0x14c02d4b3b81be 0xad40c98b1e967b 0x245c2da4b3f8566 0x9242714b418a86))) (q (q (w 0x2d1624a843e9687 0x9245a3c48d09c9 0x2d2e11c8a1a9693 0x10fa5a6c11912f5) (w 0xa82248c2df0922 0x17441d74b4f84b6 0x10c433b4b518fa6 0x107c339867d119a)) (q (w 0x2d4c216867896a7 0x34008866896a7 0x19a633e80070cfa 0x4400680070bd9) (w 0x1c0ad4b558f06 0x1c35e4b578022 0x2d663a98011001a 0x1a6a5adc3b90ead)))) (q (q (q (w 0x50c3ed8b5d81fa 0x1f725b0c55d16bf 0x2692300c1c90c02 0x185c1064b638912) (w 0x16543ee461789de 0x114422984de96cb 0x22ce0e488b296cf 0x2d725b4c4370ee5)) (q (w 0xe043144b5d821a 0x2dae18f84e08c53 0x1d6a5b6cadf14dd 0x32433b4b6f80e2) (w 0x7243844b7181aa 0x90c2714b738dee 0xb40f1822096eb 0x3fc3484b778006))) (q (q (w 0x19bc065871696f3 0x19b406586fe96f7 0x32433f4b7d96e2 0x1f5c3ed4b7f8302) (w 0x3400a4b81841e 0x4400385b69707 0x2e1e3bf8b85801a 0x1972532c01114c9)) (q (w 0x1b45c04b8980da 0x291652285409703 0x1f725b2cb650a81 0x10cc4124b8b80da) (w 0x2e362a285c2904b 0x252a5c7c0d50545 0x168c14f4b9181fa 0xa140b045a38302))))) (q (q (q (q (w 0x16425c9c44d0346 0x178c4c34b9580f6 0x146422d8a46972f 0x1edc2a0861f0b4e) (w 0x142c2ce861a9733 0x2ada285c28104c2 0x1cbc47a459d897a 0x10043b18699084a)) (q (w 0x2ade11d83268c37 0x105a5cdc241064d 0x2df4484466b8cd6 0x5dc4cc49098dfe) (w 0x2e7e0368142973b 0x7245c04ba1821a 0x2e8e296883e9703 0xd825d2c5ef0875))) (q (q (w 0x6c0c443618332 0x26620c4c20d041e 0x1552565c46f1596 0x14625d3c2c1057a) (w 0x145429c4ba9960a 0x2c14511451589b6 0x20442e4a238ed6 0x217618183208103)) (q (w 0x15225d5c613094d 0x12242924bad8212 0x2ae60c78ab8975f 0x2e325d8c47908dd) (w 0x15025d9c4bd1756 0x21c429c46d58daa 0x28642724871894e 0x2ed610f8221005a)))) (q (q (q (w 0x2ede0908391107d 0x1d7c41f810d129d 0x2eee0bb82a49773 0x128629e84a1082d) (w 0x283c0338af9064d 0x194a5decb7d0fb6 0x15ca5dfc7690786 0x2ef43d54bc18636)) (q (w 0x19c4c84bbd8ec6 0x15ca4c8c14305e2 0xca418d8bc385ba 0x1a625e2ca0f064e) (w 0x2f2607e8bc78842 0x26425e5c177043d 0x230a4c8c5750abe 0x15144884bcd901e))) (q (q (w 0x2f025e7c23d0ed2 0x2f4619388a9153e 0x25341ba89df127d 0x2f4434c88f70e9a) (w 0x150c2a2876d0ed2 0x2f3c4c885e70a82 0x1d7c08687670e5e 0x150249fc5270a52)) (q (w 0xc9c11e87690a8a 0xc2434c8bbd0aea 0x1d7c41f893f0606 0x21ca49fc7170a52) (w 0xc9c5e28329116a 0x1eac4d78b7c9323 0x1db43b48811047a 0xbbc2a185450b66))))))))) (q (q (q (q (q (q (q (q (w 0x277e3af810d1772 0x283c11c82330ae5 0x205c3b44bbd978a 0x242448282b90a8a) (w 0xc2434c8bbd16fa 0x20fc08689df0606 0x242637f825b0ebe 0x2f024efc1770439)) (q (w 0x18b44614bbd8632 0x1a6407e82ef0f7a 0x14943b64bc1941e 0x11e415c82c30a02) (w 0x18b426d8b4f0a72 0x16bc3de86110ab2 0x2df45e482ef0b62 0x151425e8bc10cee))) (q (q (w 0x8e411987690ae6 0x1bfc12d8227047a 0xca45548bbc9783 0x7d45e54bcf864e) (w 0xca415c8873053e 0xbbc2d78559064e 0x2f3c5e5c69901fa 0x1bfc3b5825b1782)) (q (w 0x2f1a5e0c7670e2e 0x14b45e08bc78612 0x1c5c49f876b1212 0xbc43fb81469213) (w 0x19dc5078698927f 0x194c2b9814d0296 0x2f0611c823b0466 0xc9c1818bcb0e2d)))) (q (q (q (w 0x1d342f288f69797 0x20fc3b380830fa6 0x14a429389910ebe 0x1db40a585430ca6) (w 0x2f045e289af0d32 0x2f243af49919212 0x149c5e74bc9821a 0x264433b81490d32)) (q (w 0x2f2a4c8c9091782 0x4dc4904bc5978a 0x1fd43b682ef0a86 0x2d3c34c85a117a2) (w 0x2f1433b8b7d0292 0xae44c8876b04b6 0x2f0419383290606 0x4de38b86ff1212))) (q (q (w 0x13922d0c6111719 0x34c2a449098916 0x2f06210883e9323 0x22425e2c529107d) (w 0xa3c14a80f7004e 0x22460168a18804f 0x139224bc497068d 0x96c4a744938926)) (q (w 0x1da441384e49433 0x2f3e1c088b29797 0x1184232836d090d 0x21641d28346890f) (w 0x285c2734bd189c6 0x221a50bc3a5074e 0x255c1a348878f5e 0x7244c5820c97a7))))) (q (q (q (q (w 0x96448f498b8606 0x5e44c54bd5820a 0x84c09d82a49317 0x5fc0bc8a4897af) (w 0xbb4084830717ae 0x16545278bd5123e 0x2f562a0855f0b4e 0x29225dcc52d1771)) (q (w 0xa9416080cf01a6 0x15042d381811732 0x5e45234a4984b6 0x10e42f88ba70aaa) (w 0x127c5dc83051492 0x15042d386bf0ec2 0x96c5ea81c1038e 0x84c14e81469493))) (q (q (w 0x2e660828bac853b 0x1d9a5d3c4bd09b5 0x153a5d6c1c90a4e 0xc1c0bf81791732) (w 0x247c1768a4f17ae 0x15042af85a70b2a 0x1fd45e289149773 0x2f24178876d0a86)) (q (w 0x262c05d4bc58e2e 0x1d9c14e807300ee 0x247c40885950a4e 0x1d8439687d30a82) (w 0x4dc37286ff0d7e 0xc1c3b685431792 0x1a645e08717178a 0xa7638b8bc50612)))) (q (q (q (w 0xa724c5c0cf1321 0x1c5c09b86e5175a 0x89c0c08bca853b 0x2f424c8c20f0426) (w 0x26440368653049a 0x1fec48a85450ed2 0x1cbc3b185b10fea 0x2f162058b7c9783)) (q (w 0x10944684bcb828e 0xbc4184869917ab 0x1bfc39787631782 0x1cdc41f4bc19792) (w 0x1cbc3b18bc117af 0x5fc0bc80ba9783 0x25da5ecc1c1038e 0x2b345be49778486))) (q (q (w 0xa745d68bc097b7 0xa7609b86e50e2e 0x1ec3a687cf11a1 0x2eb6397876300ce) (w 0x14e429688770ecd 0xbb411387bd0c5a 0x2f1c2a1825b1142 0x21de20f88f48f7b)) (q (w 0x4f42b082c30cee 0x2ee441f87bd027e 0x1d843968543160a 0x96c39786bf0ec6) (w 0x1fec4c8413d8ed6 0xee209fc6ff0b62 0x2eb43a683731076 0xbcc09f806700f6)))))) (q (q (q (q (q (w 0x96c3b187691792 0x2f5c5dc413f8dfe 0x4f43b6813f0a8a 0x1afc3b187610e5a) (w 0x1bfc3b5825b0e5e 0x292430c8a22827b 0x2c142a1876b0c76 0x25b45a7413f9746)) (q (w 0xbbc18186ff17b6 0x15b42b787f50ab2 0x1dac12d8bc91796 0x1bfc09f876d175a) (w 0x1b9409e81c90ece 0x4f40e487671746 0x4dc3728717053a 0x4f616d8324826f))) (q (q (w 0x72445f413f8ae6 0xbce31685b4853b 0x58421c850509dd 0x1cc2a845058bde) (w 0x1544282456180ee 0x1ef63eb820e8a0b 0x138c27284d11355 0x1f5e0e482ec89a3)) (q (w 0xac45638aa51451 0x2eca450c197145e 0x1b432948bf886e 0x2524146850e9323) (w 0x2b1c0f1821e9357 0x29262fe84869447 0x2a96145828f0561 0x22ea5d1c07b0fb5)))) (q (q (q (w 0x28cc3ee48bb8702 0x9c1574a338392 0x15ca013c28b02d6 0xb2c1688bbd1736) (w 0x91c5de42af826e 0xabe15783250652 0xb54244823d1269 0x2f0628186a6975b)) (q (w 0x88a131c8db04c5 0xcbc1f948db810e 0x2941314bc78656 0x200c30e426382aa) (w 0x21445b480381aa 0x2f2e1a688aa9793 0x2ab2125c24b155d 0x2152556c20103f2))) (q (q (w 0x21c1124bd780da 0x2f761e8898697b7 0x8d60ea82350441 0x5125efc3e916f9) (w 0x2f8e0658be180f6 0x2d5e0ba800d16ad 0x476008800d0239 0x842532c78b14c9)) (q (w 0x5641584be58536 0x1a9407f877697cf 0x288651082b497d3 0x24125f5c575143d) (w 0x296c4824bed81fa 0x30c5104bef94ae 0x1a5a510c8550a82 0x2b225f8c74f0206))))) (q (q (q (q (w 0x112428b4bf38326 0x3543804bf5889a 0x204450f4bf78ebe 0xce4199846c97f3) (w 0x1c0088b8297f7 0x2ff614680e89707 0x2f9a5ffc10d0ded 0x229c3ce4be782ba)) (q (w 0x24199819c914f 0x9a45874c018672 0xcb441242cd859a 0x21fc1524c038656) (w 0xf601e80f690ff 0x16da602c34d08c9 0x1d62603c00f0026 0x174a604c757097a))) (q (q (w 0x174e00680070022 0x3400380110b95 0x96c1e884f29817 0x250e0e48942981b) (w 0x2d5a270c20109c1 0x6044f74c0f83e6 0x304e03d87569823 0x19725f5cbeb0bcd)) (q (w 0x194260ac7211742 0x3f44304c179742 0x306e39386a91833 0x307638a87dd0ead) (w 0x307e39181c90f31 0x1502610cbeb11ed 0x5bc1274c238c92 0x1ec38a4c2582d6)))) (q (q (q (w 0x28fe51f8722984f 0x19463ac822f0ca1 0x194a568cad10ded 0x3f43224c2980e2) (w 0x30ae52e822f0c9a 0x2e6a60acc150ee9 0x3e44f14b9b8622 0x27c1f3850a93c7)) (q (w 0x1a2c4c387c90a76 0x1fd440e880f024e 0x52c50f856d0ad6 0x194a04fc30900da) (w 0xb2c57f43e797ae 0xc9412082470a17 0x1c3614bd7864e 0x302a616c011001a))) (q (q (w 0x2e8c32a4c0b8f0e 0x4343934c2f8c9a 0x1dc46164c318ef6 0x2e0e32c8b82985b) (w 0x512619ca5310a9 0x9346054c3580da 0x32c61a4c378482 0x238c0368642986b)) (q (w 0x2e7c3294c398286 0x6dc4c7843e973f 0x263e168816b035a 0x29923f8c2d10fe1) (w 0x2a945644c3b91ce 0x50c2f18ab0987b 0x30606081328bc7 0xac4159819b01c9))))))) (q (q (q (q (q (q (w 0x29040744c3f926a 0x310e12083209883 0x311618d831914c9 0x311e351895516a9) (w 0x312618d83191859 0x296a625c34d0dd5 0x31360a2814100f6 0x37c4db815f13d1)) (q (w 0x26de4b388ff06ba 0x313e12184e10645 0x31461218ac31345 0x23943e583a309c5) (w 0xc9418c8ae698a7 0x1f41dd4ae791b2 0x273c27c87cc98ab 0x115c47f835d1366))) (q (q (w 0x43432644f98a4e 0x5140a0806d0caa 0x37c070815e98af 0x189603e862498b3) (w 0x1e7261dcc3b15fd 0x305c3a74c1b9836 0x239c3cf4c178e2a 0xd744d989e898b7)) (q (w 0x2f043d986a098bb 0x317622b8c5c9783 0x1e7445388bf0f41 0x2fca45fc7a30f2e) (w 0x11442364bf382d6 0x316e62d87a098bf 0xc8c0b5819311d9 0x2d12630c2d10492)))) (q (q (q (w 0xc8a631c2d102d6 0x14bc3ce4c6585ee 0x5d40038b2098cf 0x4343a74b21801a) (w 0x504634c07b184e 0xf6c4db4c6b828a 0xc240368a3287b7 0x1e6452e86a50cbe)) (q (w 0x56456049b78e46 0xfe446e4c6d8022 0x10d45ce48dd8066 0x31be0e48bb3148a) (w 0x31c634880ff0e31 0x27a06bc0d704cd 0x198c354877b01fa 0x17ac60d409f8e4e))) (q (q (w 0x17ae3fa886084cf 0x31ce61282971345 0x2b2263ac2270641 0x24d2287c8570a1e) (w 0x14b433c4c778516 0x25fc579832898f3 0x24d413c8ac895e7 0x13c02b813284f3)) (q (w 0x197c25e8aaa809f 0xa7432e40578cba 0x31d45554c7b8c9a 0x1edc14e860b0606) (w 0x2d54410877f097a 0x9a462080e91816 0x31d6102893504a2 0x31f638f829d0f21))))) (q (q (q (q (w 0x31fe393829d0f39 0x32061218ac30645 0x1e7c3cc8b270171 0x2a3e25e8a8e964f) (w 0x1e543c8850314a1 0x91c2e94c838f26 0x23ec3d5869a990b 0x32260368a20990f)) (q (w 0x322e0c981b708dd 0x174a3f5c7eb041d 0x2e43bf45d38d3e 0x310e1888c42991b) (w 0xca418783111909 0x321648d869f064a 0x2f9a451c1691145 0x322a1cac335072a))) (q (q (w 0x22ec34b4be789f6 0xc9a45dc69b0d46 0x172a270c24309c2 0x322e2db85e910ea) (w 0x1aa43d187c90ef5 0xc6c3d34c8f8e4e 0x198c038875c8f4f 0x2dbe5b786609923)) (q (w 0x2e4a020c1bd0081 0xa645ef41bd82a2 0x2f7e1238c369727 0x1b3257dc77f15f5) (w 0xcfc4a246cd867e 0x2a4e0578a92928b 0x2e52248c16b0921 0x12545d64b958866)))) (q (q (q (w 0x2aae2a38aaa975b 0x15ea56dc28f15b5 0xa3c013457b82a6 0x2f660aa8bd8804f) (w 0x2b72217c42f17c5 0x55405d4add85ee 0x13460b884d08177 0x10fa52bc43314ad)) (q (w 0x10ac5a84be385aa 0x26ae42b89aa96a3 0x2e82215c42b1561 0x2b7c5e84ab1885a) (w 0x91612284d09743 0x2d545328b151919 0x1eca268c25101d2 0x2f463ac8755151a))) (q (q (w 0x2c9e3d08b270f25 0x7824c6c3e51319 0x91c5624c3783e6 0x141c16383c6958b) (w 0x145c28e84db0a12 0x166c2b08144878f 0x9f4159825f0186 0x26c427783d504a2)) (q (w 0x18642a085750532 0x197a12fc2b90c76 0x26121eac683186a 0x1914332898580da) (w 0x19744c28680986b 0x15d41ea8537191b 0x324e3db85410c5a 0x325632d89850cfd)))))) (q (q (q (q (q (w 0x14bc64bc52d0e31 0x30d407f80fd1933 0x324c2a085751872 0x19844c286849927) (w 0x23a649cc931937 0x31416282c700be 0x239c2b280ed018e 0x1b411787b707ce)) (q (w 0x1a643b586530ed2 0x19dc35f87610e5a 0x26143b643e79926 0xf9c2b2c6630d0e) (w 0xcbc0aa825e87cf 0x18ec30c89b109de 0x89c09d821084bf 0x5dc1a484e507e2))) (q (q (w 0x10dc64a846f08da 0x170c3fd8443191a 0x15d461c863b0bb2 0x3f412f8c990a82) (w 0x11e461a8c3901fe 0x187c2ba86350a2e 0x97e3db85410a06 0x214c3b9896b0cfd)) (q (w 0x326c12f83e692d7 0x8a407d888284bf 0x204402f808f173e 0x31c06280ed0ace) (w 0x21543e982c5058e 0x1cb43b086bf11ce 0x1a643b5865300da 0x323a02fc25f0cee)))) (q (q (q (w 0x32c47d408f8a5a 0x8a623c8ba681db 0x72460f822f0cb9 0xc0c2b687f505e2) (w 0xb165f9897e84bf 0x1032163c2cb152d 0xc0c5a04567953a 0x220e11383270d7f)) (q (w 0x2d024c2c7c90eed 0x2d043b64b9f8612 0xf444b94ba78606 0x2bfa4b9c77b0e4e) (w 0x1aa261acb150c6a 0xddc206497392e6 0x2cca61cc20109ce 0x5342b24b3384da))) (q (q (w 0x1a122b2c6630d0e 0x2c1454888e712fa 0x2ccc06080f90c6a 0xb2c15c88d3084e) (w 0x32363e98811064a 0x324e340814d0cb9 0x7ec0f98c8d0ac9 0xc9c1688205049e)) (q (w 0x2cbc2b94c8d864a 0x9046168a650cd2 0xc9c31d85d9191a 0x323619282cb05a2) (w 0x325632a814d0cf1 0x1a143b589650d4d 0x326e0a686449933 0xf9c64a8b411931))))) (q (q (q (q (w 0xf9e3e988110aca 0x19a42b989650ba5 0xc3c1f38ac5185a 0x204418183110626) (w 0x287a4b2c7d3191a 0x1a9c0368c8d8296 0x1dea64ec6610ef2 0x2d043b686a917ba)) (q (w 0x204448a881d193a 0x262418183130fa6 0x2f742b94c9d92ca 0x2b146428c2d14ca) (w 0xb4c48a881d193a 0x25944c4830f0622 0x3216065895892cb 0x1c5c3af814d1561))) (q (q (w 0x1de2558c6770ca6 0x1a143308725190a 0x9042b28ab111ce 0xae416882cb186a) (w 0x20444b28325064e 0x8145794ab18fa6 0xae41688c3495e7 0xc6418d8af3190b)) (q (w 0x2ac4181896507ce 0xc6418d8afe87cf 0x2bce5d386bf12e6 0x2bcc3bc8c451931) (w 0x204455883e7158a 0x28ca1f3c9650fa6 0x284c4b94ab1821a 0x2e9c35f878f0e96)))) (q (q (q (w 0x25941f382d3064a 0x10244a3875a95e7 0xb4c16286610786 0x2e9e3cf87470f16) (w 0x161c19d83c1070d 0x2a426282610b32 0x261c4bc84170796 0x284c53286a704f6)) (q (w 0x71c3cd8ba7158a 0x43436a894f0392 0x1dac392879f0ef2 0x1d143c587470f12) (w 0xca418181f915e6 0x259414c8205064a 0x1edc31683e705a6 0x14c419dc915103a))) (q (q (w 0xf9e0a486a4870f 0xae416582411875 0x13165628325064e 0x161e188830f15fd) (w 0x2596188830f14c9 0xc94579c2b911cd 0x2e9e2b286bf0aca 0x13165d386bf0989)) (q (w 0x2bfa622c14911f5 0x327e5088c9d8632 0x32c6228ca18d52 0x1db4343872717ae) (w 0x20445d38ac5098a 0x1a9a262c3870fa6 0x1c940658c450842 0xcec26286850ed6)))))))) (q (q (q (q (q (q (q (w 0xe1e1c387d31022 0xc943db830305e5 0x21da179c38705a6 0xcec179878f0e96) (w 0x1d1c43b42f3870e 0xe1c17984c58f16 0xb2c61d42f38676 0xc9c121833b8572)) (q (w 0x326a1c3c7f1064a 0x17c5d3c8fd0292 0x31244f68a6480bf 0xc6433480cb0842) (w 0x7e43f8805f177a 0x9342b282f3049a 0xbcc1c3863b0bb2 0xca461c8c8480bf))) (q (q (w 0xbcc1c3805f1152 0xe1e0a588fa80bf 0xc3c5328b4115fd 0xe1c35345658606) (w 0x30c5a087250cc2 0x20444cb831d004e 0xca40fc85650fa6 0xb4c19283030fe2)) (q (w 0x29921c3c2f300be 0xe1c50785659682 0xc9419481f90606 0xbcc3f8805f05a6) (w 0x30c0a58854870f 0xc64013806d0d52 0x7e41c38aff0cc6 0xb4c4cb83250652)))) (q (q (q (w 0x17e17987f100be 0x3104003800d18d9 0x144c187898f02ea 0xbce0fc82d510ae) (w 0xe1e0b581b717c5 0x2b24003801115cd 0x23404b498f863a 0x2c46883a70c72)) (q (w 0x10442b8c3f0026 0x11ac16a840b0a4a 0x2a9449a85250336 0x25fc4c7828b052e) (w 0xbcc0fc8857040a 0xb541948387138e 0x2eb4292404180be 0x23616a828b052e))) (q (q (w 0x2345f1848904f1 0xca417983870082 0x81402f82d5138e 0x27b41a687728083) (w 0x5341ea405f87e2 0x2d7a1eac65f0d06 0x16125d6c7d31022 0x12a40c4839b0662)) (q (w 0x62625e81c90b3a 0x141c0c4852716a9 0x1124242847b0906 0x1f0c31a87fb0c26) (w 0x2bfc6058821171a 0xb2c15c80410532 0xb9e173840c8737 0x121424183c50f7d))))) (q (q (q (q (w 0xf1c2c2c5090a0e 0x1acc391864d0a36 0x19bc393871b0e22 0x1efe3db861f0c16) (w 0x11ec24185070311 0x1f0c31a8bf5090a 0x245445e87b70c3e 0x16720c4c5c30ff6)) (q (w 0x6243cb84bd0b5a 0x1edc30581c9148a 0x1e422d6c915117a 0x16b62d6879d10ea) (w 0x2a125dec4bd1555 0x16743f387e5088e 0x16143e147e7897a 0x1b2c39e87810a36))) (q (q (w 0x16b4637879d0cba 0x16163db861f0532 0x1efc2c283d50ed1 0x149c1eac7d31022) (w 0x89c1cd81e70482 0xc9415c82d30a56 0x161602088d7064e 0xada173c8d305cd)) (q (w 0x1962346c4ff0d1a 0x1f7434680e900da 0x14042ec87fb02ee 0x18d431d85c3148a) (w 0x15cc4108b550392 0x89c1218aff1636 0xc9419382b90596 0x1614293852b1326)))) (q (q (q (w 0x18322c2c04111ae 0x1c8425e8aab179a 0x187c1e346598606 0x1b2c39e86810c16) (w 0x11ec32c829d0f6e 0x31ec63f822718fa 0x6b449c8251158a 0x161418180410a56)) (q (w 0x1040d6893917ce 0x1c8c14e8798878f 0x1a3646187208cb3 0x43439f88770ee9) (w 0x20440a3868d053a 0x1edc3e9806d0c5a 0x30c63d8659078e 0x6b449c82b504a2))) (q (q (w 0x14ac181816d158a 0xf1e0208585063e 0x14ac18189110e41 0x2d6a346c0410b0a) (w 0x40c20b837d0756 0x14a4108877500ce 0xc6455286a302ee 0x1fec32481c916aa)) (q (w 0x24542e18541103a 0xf1c11383030d1a 0x1042c281f9063e 0x1c8c60f8c228757) (w 0x14ac11383030756 0xeae0208585063e 0x2c0a1e3cbc70e59 0x149c1d5468d86d6)))))) (q (q (q (q (q (w 0x14a42b343ab8082 0xb44410831b05a6 0xeac194852b1152 0x1f9a2b3c0410b0a) (w 0x2623dfc29d02aa 0x1cf43e184850d1a 0x18b430587bf0d96 0x115c48a88bd0f6e)) (q (w 0xa641ea82670b5a 0x7fc0f382b909d2 0x159c168839b0636 0xca416980410a56) (w 0xf562c283030756 0xf5460f8a5d05e1 0xb44181839b0636 0x14ac2b389150fea))) (q (q (w 0x1042c283ab0652 0x29422385968737 0x724178859d0fca 0x25e214ec4bd053a) (w 0x142428387c313e2 0x1b2c39e8c470a36 0x1edc316861f053a 0xa7648a88bd0fea)) (q (w 0xb4457f831b04cd 0x8b4115829d0a56 0x22a418184e90532 0x161419482d10572) (w 0x6a42cb429d8082 0x79c28480a50f86 0x1964605851b05e2 0xa743d08785183e)))) (q (q (q (w 0x245430f87f50736 0x13a414c85670f6e 0xb4415c88a90606 0x16141d583290a56) (w 0x227c04c429d8082 0xa721d5c1ff0737 0x241a14ec0410a4e 0x14a406187190296)) (q (w 0x9a418c82b30d22 0x7e412688210c9a 0x1fc429585850652 0x20821eac041053a) (w 0xb2c169831f1872 0x1fc4295858507aa 0xe721eac041053a 0x1f7c495897907a6))) (q (q (w 0x1dd4108807100d6 0x2a94351852902ee 0x1d9c5aa865d0632 0x19240a981c9038e) (w 0x1504316881d0ff6 0x1043db89150b86 0xca40fc82270606 0x149c2c28329049a)) (q (w 0xf54020829d0fe2 0x30e443c84e2873b 0xa74020852711a6 0x16141ce831f05a6) (w 0x340088c8a8083 0x40c3b9429d800e 0x62c476439d8d42 0x2aac31187b287ab))))) (q (q (q (q (w 0x161643e87b28acf 0x1d9425e843710e1 0x2c143b587690ece 0x12f428185668b2f) (w 0x600089e08acf 0x2bd22d6cbbd15f5 0x1de2311c7c311ce 0x1c7a32cc5031932)) (q (w 0x1c8439287230ace 0x1a3607e88e28acf 0x1f123dfc3091905 0x1efc3f2caab151e) (w 0x297447148719782 0x204443887690d06 0x1f4c305861f0c5a 0x2fb22b3c5670f6e))) (q (q (w 0x21e635488718196 0x187c2ea89ed192d 0x1c7c5bd85030f66 0x1c9c38b87250e46) (w 0x204429686588bab 0x25aa32cc7c50fa6 0x19643ca87650a5a 0x203c296898490fb)) (q (w 0x25f42b687f5103a 0x197c3418a5d0d4a 0x175443e879f0ed2 0x1db443c868690fb) (w 0x175629785d510fa 0x18cc3d787b3170d 0x2c5460584bd0a72 0xc0c187831116aa)))) (q (q (q (w 0x12f4281858490f3 0x1c8439287230e3e 0x16a407682c88b0b 0x2a4414282310ac6) (w 0x2fd45e081a7160a 0x1edc30f86230f8a 0x11ec3d287d31022 0x1a920d3c63b0bea)) (q (w 0x69c3b4868301da 0x1f4c31688111906 0x21e42b385850f6e 0x2fb439340ed8606) (w 0x1aa434380cb0b0e 0x1754076c0ed0eda 0x65c42388a0834f 0xb2656c84e28463))) (q (q (w 0x158e29788790b0d 0x110c0c6892f1331 0x159e2978197108e 0x8e415c82cb1869) (w 0xb2c19245858466 0x113c58d857f0b53 0x15fe1198239163a 0x302a2eac04101dd)) (q (w 0x2c0457e8b550fd2 0xc9429782b90596 0x1e961198239044e 0x158e2ea82390ac6) (w 0x159c35c85311539 0x158e02088d30ac6 0x2d5425e88951555 0xc0c1138afb0a5e))))))) (q (q (q (q (q (q (w 0x7e418782391816 0x8e42c38b150ace 0xc940fc830f0baa 0x1e922b1c56305a6) (w 0x158c18980ef0ace 0x14bc43c45638082 0xb443568aff0ace 0x22a419383290622)) (q (w 0x23f22b1c0410ac6 0x320c02b80ed029a 0xc0c3db860b0c5a 0x19640a486a081db) (w 0x3b40d388fd07ce 0xc9414c82390476 0x104077857f0b0a 0x53c0d340ed844e))) (q (q (w 0x3b435486870cc6 0xc9411d82390532 0x104077857f0b0a 0x2bfc58a87c481db) (w 0x3b418c8afb1816 0x8cc11c8585064a 0x3b602080ef0afe 0x26d40d3c4091075)) (q (w 0x2a4430f83c317a2 0x24122b3c7c50f6e 0x197c52e85858296 0x16122b3c5670d4a) (w 0x159c350865b10a6 0xc740b980270186 0xb4c19282330476 0x159c18c85648acf)))) (q (q (q (w 0x3bc2bf82330472 0xc9418180410ac6 0x2fb22b3c0ed05a6 0x9c35480c30296) (w 0x297c57f86630632 0x3ac16983250ace 0x8e411d823301da 0x9e020856301de)) (q (w 0x1e72076c62318b5 0x1edc316852d1186 0x1e8c3b687a112e6 0x158c642831b01da) (w 0xae419383031152 0x87a2b1c0270652 0x158c58e819715d6 0x3bc013832905a2))) (q (q (w 0x22a45b640278082 0x158e3f880ef047a 0x9e020802713ae 0x1c8c34189590eed) (w 0x174a2b3c47b00ae 0x20842b9866910e2 0x20442b385168b0b 0x1f4c280860b0c3e)) (q (w 0x2c430384ff0f6e 0x30c07285290a4e 0x9a415882b3032a 0x1f52058c2270b0a) (w 0x2c43b2867f10a6 0x203c18188c28163 0x14741138621064e 0xa722b3c47b0fd2))))) (q (q (q (q (w 0x1dfc57e858592aa 0x8ec11980b08bab 0x14ac07783290472 0x25e2058c0270082) (w 0x1ce438f86a10896 0x21d424284830d8e 0x2c415c851d0a36 0x14ac3db862d0c3e)) (q (w 0x12f44bc444b804e 0x120e393879d0d52 0x1edc31685270896 0x2d52225c0270a56) (w 0x8e411983190b5a 0x16b61948325044e 0xb4416582b90ba9 0x3bc2d682b910ea))) (q (q (w 0x17563db860b0082 0xc9411c82331939 0x2c042c246218652 0x188415c82cb05a2) (w 0x112c2c2c5d50f1e 0x9c02080ef0a4e 0x11fc26089788897 0x1474284850703ce)) (q (w 0xb2c168851b053a 0x187c35280b10572 0x1d0436787b70c5a 0x1e6439187930f0e) (w 0x1e84013852b0a4e 0xc6460540b18896 0xca419282390466 0x11fe18d880a83cf)))) (q (q (q (w 0xae416582d1053a 0x1e1c05885d583ce 0x2c602080ef0896 0xacc27f852912b9) (w 0x8cc18e829704d2 0x149c3038329064a 0x9c020852b01de 0x7fc1cd865a8897)) (q (w 0x1a8414e8327029e 0x21d43bf8afd0cfe 0x1edc31685270906 0x9c020852b01de) (w 0xb4416582b90162 0xf9c341429d8896 0x2c6058829d07cf 0x9c07785270b0a))) (q (q (w 0x1e1c2ea429d8082 0x10407780b1053a 0xc9c5638a6a8163 0xf8a14ec57f032e) (w 0x9a406b84ff0a52 0xf8e1698325052e 0xc745c686110b59 0x8cc1f18c0b15fe)) (q (w 0xb4c19483250472 0x149c14e86070162 0x9c020852b01de 0x229456182c88163) (w 0x29ba1f1c23d102e 0xf8c16582d113aa 0x288a1f1c23d15be 0x112e27282c90362)))))) (q (q (q (q (q (w 0x8f422587a707c5 0x149c020852b01de 0x2b5a1f1c0270162 0x14ac077823d032e) (w 0x2c4293804107c6 0x2e245104027804e 0x2c664486628083 0x196a1f1cc890cbd)) (q (w 0x2f7c1f1444b9912 0x1f941f343e3844e 0x120c3f283e28907 0xc3c18182271906) (w 0x1edc316860b064a 0x2b140a480b087c7 0xf8c34385870d52 0x3b2058c227064a))) (q (q (w 0x24743bd43e38572 0x1f4c0368811143e 0x1aa45eb8663029e 0xf8c3c7874b0d0e) (w 0x2c601380b1063e 0x68c02682830af5 0x129425385390a32 0x17fc40787af08c2)) (q (w 0x182c306860f0be6 0x12f421b850309b6 0x1bb437986ef08f6 0x13637886e90dea) (w 0x3b43c7874b13ed 0xc4c19282b907fa 0x9c113804d0162 0x2c54317404d85ca)))) (q (q (q (w 0xb4460580b196aa 0xc9c19483030622 0x14ac297804d1152 0x3b657687a0809b) (w 0x161a241c3c30cb5 0x2ef460543d587aa 0x8e41138afb16aa 0x1edc3058a970af7)) (q (w 0x2c545284585964a 0x23b40c58b551816 0x16141918303061e 0x161659287b70c5a) (w 0xacc180814d13c5 0x8ec58f85870cc6 0xf522d6c78f0472 0x6fc2d68323061e))) (q (q (w 0x1e7421b84bd094e 0x1e8c3d087970d0e 0x22f40268b250b0a 0x8cc2bd43d5922a) (w 0x16161f183d48af7 0x16145808587064d 0x14ac02683d505a2 0x13601384010a5e)) (q (w 0xf5656481ad04f1 0xc941ea816b18ed 0x16842bd45858652 0x15ee11982391816) (w 0x168638f87bf0d41 0x11841b685c706a9 0x1f04485806913e6 0x1e4c32f8723086e))))) (q (q (q (q (w 0x17d43cf87410f32 0x16b648288550c76 0x12f4604854b0bd9 0x16b22eacaab0786) (w 0x30c2ea86cf07ce 0x5dc10c80570a66 0x320c54482b31676 0xc0c1458319154a)) (q (w 0x1edc305862d064a 0x8ec11383e90af6 0x16b6013804d0b0a 0x14cc2e4840f0709) (w 0x7140e6847d0aee 0x184c26d84a5078a 0xf0c13d8bb30c16 0x10dc3db8b8d097a))) (q (q (w 0x1c9c3ce8aff0cc6 0x1b5c3c687a10f2e 0x8ec11985ad0f46 0x1342c282270472) (w 0x2c9c2ea8056870b 0x182c31688890b42 0x35c50787b7122a 0x94411d82270af6)) (q (w 0x14cc10c8195161e 0x16141c280dd056a 0x35e02680270652 0x35c57f828b1419) (w 0x8e41198385161e 0x13401385850652 0x22fa06ec3e301af 0x35c02680dd1602)))) (q (q (q (w 0x25e44aa86a8870b 0x2bfc3db862d097a 0x3743d087270f3a 0x35c16582d1070a) (w 0x206455540d7809a 0x109418e40dd897a 0x1e0c19281f9119a 0x5ac63a43858e7e)) (q (w 0xc9419481f9070a 0xe163db860b01ba 0x1a041e2c0c312b1 0xb3402b82b30eea) (w 0x15ec11d82690a52 0x3741948721044e 0x15d4305838501de 0x13401385410f6e))) (q (q (w 0xc1c324405781ae 0x19fa06ec1c90fce 0x196c1598773078a 0x8ec1348529059a) (w 0x89c06e80ef15f6 0xca42ba86c709d2 0x1edc30886130c5a 0x1c7c3c88b8d0a82)) (q (w 0x35c026802700ae 0x3760e4864880af 0xf14341438581de 0xb3432f82b30eee) (w 0x15ec11d82690a52 0x260406e43c58e46 0x1e6411383c501de 0xca439185410aea)))))))))) (q (q (q (q (w 0x35c026802700ae 0x1c7c0c4879080af 0xa642bd80ef10ea 0x89c16582b9009a) (w 0xae443a418980ae 0xc6c5c243c580ae 0x18b44bc86a1064e 0x1c7c3c884bd0f6e)) (q (w 0xb2c02683c50efe 0x6260c4805705a2 0x1ddc08184a10da9 0x18b43cc83090a52) (w 0xf1648a881d0f6e 0x89c1198b8b01dd 0xc6c508865f064e 0x15042ca83c50d4a))) (q (q (w 0x6243cc87231816 0x13402b82cb05a2 0x25e4354405781ae 0xc0c113838481af) (w 0x150419283290c42 0x116c52241898e4e 0x136c07788a70b3a 0xc6c19382270466)) (q (w 0x62416582d115fe 0x1844309862d01ae 0x12f43938b8d0f6e 0x15c3cb87a10f3a) (w 0xe2c4664057809a 0x59c1c788cc81af 0x14f425d84b9066a 0x8540b987b70c5a)))) (q (q (w 0xa2c59d89351512 0x30f40fc81ad063a 0x9c19283290606 0x149c026844100ae) (w 0x15c29383e300ae 0xc6c11983228313 0xf5411c8564870b 0xca4181831b0632)) (q (w 0xe3e0268189064a 0xe3e1c782b90c45 0x79c1e2c31907a9 0xf8c02683250652) (w 0x15c2938189071e 0x157c04780568313 0x20743db862d0a82 0x79e0c4804d122a)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(17,130868802688602808906743815),(19,1117010367614025822),(20,109413823348873),(23,127008760782983),(28,381132867843024945416319464148066944294922),(30,6789163011584847675537),(32,38883651293205441620593586181220196384),(38,74962256289193120330940510),(39,846770748727132299),(43,74962256307231158340419678),(45,113810930253963),(46,923340189602005131),(47,846820508149126330985944309782),(48,85837090770293658317168659),(63,792729753027223687),(64,127007485730951),(70,9187564020133684224177),(71,517286693199934869030625448842441423519838),(73,7379494858986439647366),(76,7379490355387416322188),(79,41210489895186836158535692127419416623),(88,41210976791866822158137877538966061116),(92,13651113095330943262770),(93,2028404386284037923462673126735878),(96,56826155056903920744022156),(107,8670996653569922916546),(110,1072111691360831840131811246127),(115,117659959230615),(116,1026919683100868776),(118,1117024662808821880),(119,11677712430),(120,873791246241448070),(128,927843787484307514),(138,707150362641645626),(142,68916815309192502525001883),(143,119859250954395),(144,14362984543),(155,117660227911766),(158,16711647413),(159,9187442422393251102806),(172,873790146729820294),(173,873792345753075846),(174,873796743799586950),(175,124804368777350),(176,14905419600110310195234),(177,1116996073896181912),(178,873793445264703622),(179,873797843311214726),(186,107214464712872),(189,2089335797133173826439968242941962),(195,10847144907794660253702),(196,74962256289190917616640094),(198,1044962120163614886),(200,68915671629080378624761991),(206,8523413684433464967302),(207,1035923583082487942),(208,1035927981128999046),(210,7302553858654636807934968194465862),(211,15302484121),(222,1819518574713471015),(231,10994520702001000833034),(232,10994736874783114616842),(233,10994736881380184383498),(238,837765199746654346),(239,1053944579064430763),(240,1053937981860438154),(241,1053944578930204810),(242,1053944579064422538),(243,614091408353108385325699301470),(254,132506856521932),(276,13577853047339735670832),(280,1040432681274704047),(282,842269349196734606),(283,132506990272685),(290,1121528811386937489),(293,136905372278929),(303,47690922706501800334697931714337300506),(304,11289920813158069854226),(305,282270278373146871828672757766),(307,614088988508887499495306936367),(313,837769598330101906),(314,1089973376620331187),(315,1089971177462849682),(316,599232499111769452597506064552),(334,74962256307231708298010799),(343,963872585375948886),(354,599235523086534463553514356880),(355,12550856885),(356,74962293200719305290121384),(358,1094492919233421465),(371,9150639022733872717976),(377,1121500223614935217),(413,74962329873505232176349278),(421,13892149319),(426,12027664488512367419398),(429,113812943519879),(432,1040455772629491847),(434,8523413693231168536710),(435,8486470663288824971407),(436,8486466158039662133442),(439,1612345298024734790),(441,1085496166949920910),(442,136905372786864),(445,8412566580757278351528),(447,2028466290842674116885172300431366),(450,101166815223965),(451,1121529360404586665),(458,71032029768737871476441222),(459,8634058125027780444298),(461,792725903595675788),(462,8486484144393913065499),(469,6973661988515659055249),(475,113812741644303),(482,4908912633630383511871285496234141),(483,1540348726613663766),(492,282276323961615250046836957202),(493,5030639293108779559533449582338231),(496,133055538446547),(498,133055538421906),(499,1080949682677350433),(506,118211661652110),(507,14631461015),(521,576519582283087951),(529,1026941124987076765),(532,517963990765715482),(533,1558304301049831450),(535,10551929466763308433433),(540,194620672491619),(541,194621209362531),(543,1121529363692978356),(544,16242229475),(545,16242262243),(549,38219037295312983684123668252570542112),(559,896376796195283413657660768326),(575,11745468573),(577,1035907086716551247),(579,891425031574052344718489354278),(583,1121523315976560841),(584,136905439895721),(585,136905372541104),(587,8892357576406250946729),(588,1080992019110232232),(589,1117020816129196200),(590,1117024664621220008),(592,7708172342584394498538489896067098),(610,133055605055602),(612,13429734148749316948012),(615,8670987641972487217325),(616,7505105644759249804315276436930728),(617,15906717868),(624,16175136941),(636,614091710584567811828033904790),(642,276877924064535709366595629264373272119742924759056390),(645,9150418327107859185784),(647,616567288431679147526644490420),(648,16645005492),(650,7708226811946639649682388093968432),(656,4722884453457749270607),(667,1711434386572714091),(672,28992077918),(676,14351864145614343323654),(677,120410415939723),(678,14499438098204019736582),(679,14315123789751604543522),(680,14942159955973048975366),(681,15089733908562725388294),(682,15089887040847405711394),(683,2292177235514390831474343319674906),(684,3449143),(685,1693423836756598840),(686,1292559484488826894),(687,3547451),(688,14942159963120948363279),(689,1085468127053725742),(691,4722911480554145505336),(693,3416349),(697,963869287847886934),(698,3547423),(700,3187043),(702,14647165200672710262850),(703,9150666051476381900975),(707,1116996623987441784),(712,28411527860064937077555214),(714,3547439),(715,40214015230224041072210711570341658666),(718,13355951674954057474095),(719,3383607),(721,31131906138138427236147242),(723,3547447),(724,12617965749),(725,1914089222441615402),(730,208915330392124),(731,1035908187906162790),(732,3285357),(733,16617114724944771795730637837180223498),(734,111838699131638170830815314),(735,14942313105852063088706),(736,1089951383434608754),(737,28455207006),(741,1080944184179867760),(742,122105197404640455812202525),(743,3481935),(744,3514703),(745,810742502202245148),(747,28411823044005510519136270),(748,3449175),(749,264947581521495545993851256846),(750,3514711),(752,3121499),(753,32342234072448186766802958),(754,3514715),(756,1116972981198831736),(757,15385066475072642064410),(758,1053922586415644778),(761,3383655),(762,3449191),(763,3481959),(768,32644945066125572801159182),(769,8486326530506415587462),(771,15705358563),(772,136355079839911),(776,3481969),(777,3481963),(778,3383667),(779,287236849347309189185243791398),(780,3449203),(781,10268360732),(782,1288077325875019802),(784,1116993874402975864),(786,8523364149786708156555),(788,3948013102774603743254),(789,3210003717241516040217),(792,70374583222327),(794,576527280542302264),(795,16174678125),(796,13893214406),(797,28186771550),(798,1396163716999209010),(799,127008291545289),(800,74962293200719308780036296),(803,74962293200719308780044488),(808,8855364976073895190575),(820,810742502202212376),(821,28413114401664562478006298),(837,1414180314733232157),(838,10551929455767185498137),(853,842273746773524627),(856,819735405792378934),(858,837749804301860922),(862,927821796849270862),(863,103911969939550),(864,1612416766616059942),(865,981864992377716826),(868,1540294300586926150),(870,1035948325181448397),(872,119858445148206),(874,4722789854223926640666),(876,23287824478),(878,1085495068847571138),(880,1121523863249158325),(881,616566985757430340052565164226),(883,1121528813870399686),(885,391851652635893774),(923,136904500273346),(979,16174653597),(980,2941231),(981,1288079525166710806),(982,113813010899089),(983,3449209),(984,133606435250377),(985,1693419988130340967),(986,1035947773545725979),(987,27717009502),(988,571996609764141094017264181270),(989,4464634545523806453830),(990,1292559484488859662),(992,38689869460746878073749542),(993,576527279736995896),(994,544999334170386526),(995,15200693644017212915768),(996,7708172398800219968447085843800093),(997,127008023109834),(998,74962256293719262832951494),(999,129206509478030),(1000,11142297321521979711530),(1001,28723642462),(1003,11585037196439035723823),(1004,13892698183),(1005,1288079525166710798),(1006,11142315338119512449038),(1007,12765570287405265018909),(1008,113813212414091),(1009,16645005497),(1013,28411527860067136100843534),(1014,963850593868234838),(1015,15369183352),(1016,16174735529),(1017,2842939),(1018,3416379),(1019,2580767),(1020,102266930888860),(1021,3481903),(1022,2810167),(1023,1292563883072208918),(1024,968382784086392978),(1025,3209985700644520198170),(1026,20335034462),(1027,38689426680315922522431502),(1028,1950085030084919310),(1030,1040432131183337622),(1031,3416445),(1032,3514655),(1033,7896057741189812011054),(1034,14430003350),(1035,132503769120943),(1036,1507377),(1037,18136064257745605194104854),(1038,3416411),(1039,2842967),(1040,837768498281513018),(1041,127008023109774),(1042,2914918868503589240846),(1043,9187528005075795230806),(1044,1085494517078286505),(1045,2941271),(1046,131951596937240),(1047,13825851438),(1048,117659421892654),(1049,932353986194964614),(1050,1035945575462789254),(1051,15369683039),(1052,1085467577835462710),(1053,15302484168),(1054,125358218739910),(1055,14631485535),(1056,113813212225675),(1057,14362894431),(1058,8929260079443331440723),(1059,15503745190),(1060,132502896615590),(1061,136354072559711),(1062,13208413754460270542886),(1063,136353267253343),(1064,136353804124255),(1065,1035930179346415643),(1066,576512431497592846),(1067,16711983288),(1068,16174882992),(1069,4464630041924447559754),(1070,12349472829),(1071,16174678121),(1072,11585037195888474431514),(1073,1116994424628682904),(1074,113647919167122581708767288),(1075,132503567728809),(1076,118211392684167),(1077,113812742463623),(1078,1695939),(1079,8486484158686758821927),(1081,851282596570955932),(1082,4722911480553876996152),(1083,125359023997081),(1085,113809588076679),(1087,16624574905800796888285198),(1088,1080983767000760399),(1089,66528171769905),(1090,2170465435547780508135207559380998),(1091,15533207919153485086776),(1092,3416435),(1093,11142315338119445266446),(1094,16175136877),(1095,1711471770840498284),(1096,1049465169229701263),(1097,1630414672786972770),(1099,136905372786863),(1100,113810661818503),(1101,1666398390298755122),(1102,1053944579265749130),(1104,8523269561548874842287),(1105,8892168414225845526684),(1106,1085469777127088284),(1107,9150639005139001606187),(1108,1482928),(1109,13208332681418425950255),(1110,4169446078257234681882),(1111,13651108582383788974135),(1112,118211393175753),(1113,32644945066126123295170586),(1114,103915594293390),(1115,96218677321870),(1116,11585073225236054728730),(1117,7342811698354348181614135569932316),(1118,3416427),(1120,132506990731465),(1121,208914793455676),(1122,8412683686994054316182),(1123,125359024046274),(1124,118211594215559),(1125,9150670557827942875336),(1126,125358755643586),(1127,968389382498336903),(1128,136904500150466),(1129,136353804820632),(1130,136905573728361),(1132,1507501),(1133,932341891634348167),(1134,13826056343),(1135,129207314800838),(1136,96218677125262),(1138,8634116677871190270156),(1139,66528171769912),(1140,576512435457507354),(1141,1053962173465329862),(1143,132506990739625),(1144,1630365194696540234),(1145,2028466291749516060052333485178886),(1146,125358017364121),(1147,1558304301049831453),(1148,132506856521956),(1149,10551960980964577091606),(1151,1040449725517127830),(1152,932353986195153040),(1153,1544765462205054998),(1154,576512431497625622),(1156,132506654941360),(1158,12349415569),(1159,1035925232752582790),(1161,4722789871266356789270),(1162,27918336094),(1163,25569525854),(1164,70376529690718),(1165,12550865053),(1166,125359024169154),(1167,4722789853673566847002),(1168,4722789852024635015190),(1169,38690090763120168722120729),(1170,1121528814071767268),(1171,576520132240039965),(1172,13893189767),(1174,466993),(1176,16174678185),(1177,1950088878576943126),(1178,8486331036855090659496),(1179,38689611147776452572176413),(1180,100617260703910),(1181,1121523315976364201),(1182,70126220951341723301773506),(1183,28411970635968100255842318),(1184,136901479940246),(1185,11585037213481465954351),(1186,1058472370632253645),(1187,71032878431571747085549762),(1188,9187577558973266985127),(1189,10551960978765352484889),(1190,190221619118139),(1191,4722789854223926706202),(1192,136905372827879),(1193,1288072926284955665),(1195,132506856513737),(1197,6604510890821396422682),(1199,1053937981860438159),(1200,316946806159488083820259270685),(1201,828762948696940713),(1202,1089975026223218802),(1203,1040449725516931207),(1204,499761),(1206,1540153),(1207,1080963975791370294),(1208,576524531562012766),(1210,13893156939),(1211,16175161517),(1212,1711438234393206813),(1213,7158129430352400441490),(1215,1080965077316993168),(1216,1507389),(1217,16174768301),(1219,190221619183645),(1220,12617965721),(1221,14351864157160289263626),(1222,8929206034601488801927),(1223,4908907681870226370350186101047464),(1224,963849490866233359),(1225,16174776465),(1226,16175136913),(1227,16174743697),(1228,9150666051479267508390),(1229,1089975025887764626),(1230,74962293200719308780044491),(1231,102816686669997),(1232,16175153353),(1233,136901815623856),(1234,8560329705972183711912),(1235,8929061901822569136274),(1236,132506923630797),(1237,75264561576132708304052391),(1238,8560329705974331457730),(1239,16711549081),(1240,4722888963654916227154),(1241,125908511481958),(1242,126458200187082),(1243,594281947880321423892476723247),(1244,127007486197961),(1245,118210788769875),(1246,13208413748962376736809),(1247,1288077325875019790),(1248,1612398074985767010),(1249,819750800968704143),(1250,911199133549168778855748345964),(1251,16711647415),(1252,127006881923177),(1253,132506856521931),(1254,10551947485560669921312),(1255,1053962174002225353),(1256,851282596369686674),(1257,15906242733),(1259,1974445),(1260,1558297154224275515),(1261,113812742193227),(1262,132506990731433),(1263,792729753094307879),(1266,1040455772629557383),(1267,1040449725315375251),(1268,9150666051479402201286),(1269,100067437764751),(1270,1540294300586926102),(1271,13208386729564038815782),(1272,299615645683329272013247643682),(1273,15089733922307694616582),(1274,14942272563556993163270),(1275,125357748928669),(1276,819754099772031030),(1277,1666398390298886226),(1278,932356186829086859),(1279,8486322025257252274310),(1280,8633913992245169733770),(1281,9187564045425740382402),(1282,1044962122311000233),(1283,132506923172011),(1284,11812544665),(1285,11342651537),(1286,12617949337),(1287,12147990681),(1288,11611119761),(1289,125357345972377),(1290,12349513885),(1291,1085480221950541969),(1292,38689869402176441069002778),(1293,1040428282691272873),(1294,851283146125410358),(1295,1288079523354746894),(1296,455617247536057158073672007694),(1297,8633913992795529773222),(1298,1103514961828012178),(1299,1950085030084952078),(1300,873796744135131270),(1301,14020102020550418202669),(1302,69521315270132641979064454),(1303,1040432681274695830),(1304,7158124910807975280774),(1305,32340979549718945017839630),(1306,127007486189734),(1307,1040455773166624934),(1308,69823804979453883109982342),(1309,599232499111764944048062873734),(1310,129207314800782),(1311,8855274904080005603375),(1312,15369437304),(1313,1878064824006098994),(1314,4722789847626051567654),(1315,11437499272096421175334),(1316,1010267275345448851108805279782),(1317,132503702012077),(1318,1121528813870399654),(1319,1414162722278776874),(1321,113259361722383),(1322,4722789847075960176654),(1323,576504186167099414),(1324,188022327492663),(1325,927843788289327131),(1326,1080966175620202523),(1328,163425616307353245215308726278),(1329,1089968428347703312),(1330,1089970077414260850),(1331,1026919682966675591),(1332,68915929865480813361356946),(1334,128106460790951),(1335,8412526042313250930856),(1336,56826413423925238221193362),(1337,851283145722814630),(1338,132502963724459),(1339,1094503917571063974),(1340,101716571013289),(1341,127008760971335),(1342,8855094756801476419601),(1343,136355080093864),(1344,1080977172750008378),(1345,1035929631335964806),(1347,125358755561629),(1349,1121524962492252266),(1350,1089984367642452046),(1352,1089950282781990928),(1353,6936818040514165268627),(1354,8486321992267675230262),(1355,12550865077),(1356,68915671597550781978534031),(1357,851283146326794409),(1358,14631379100),(1359,16711549097),(1360,102816551747638),(1361,1040455770549117063),(1362,103916131229862),(1363,1062978720112394410),(1364,1053944579802652841),(1366,1121528813870096557),(1367,136905372336297),(1368,32342123252361162018643982),(1369,136355549880488),(1370,16108036281),(1371,12617900177),(1372,1121523315976298665),(1373,8892398125847945208002),(1374,1121528810917257389),(1375,579425459663930110100834369670),(1376,136901480038566),(1377,132503836164269),(1378,12282306705),(1380,8929061902373466046630),(1381,74962256293718159898493070),(1382,16711647385),(1383,136901748301977),(1384,837769596718465051),(1385,819754100107386934),(1386,927841582420713487),(1389,103916131229846),(1390,599232499222449917039696265384),(1391,16175112368),(1392,101167351849095),(1393,75264635363083714307678375),(1394,4746653365566915461945481910894726),(1395,68915560876549545229697158),(1396,75264635363083714307678358),(1397,16242204843),(1399,247605237042488134778759692312),(1400,837766849148313738),(1401,101712946683998),(1403,4624869764775942602002249773301894),(1404,1026919682966675598),(1407,1116991675178483832),(1410,1089988765688963158),(1411,13355924648408021327914),(1412,74962292980016535538368664),(1413,981870491076845706),(1414,16242204859),(1415,968375087236792473),(1416,13651113095330339184727),(1417,136355684065397),(1418,9150675030637351862389),(1419,1089984369185931377),(1420,1090003065044598898),(1421,124806650757288),(1422,74962256293718160435437736),(1423,8412557571359201657000),(1424,1026919682631073959),(1425,8412526040113757872262),(1426,102816686661805),(1427,916150591401302634678472015922),(1428,846777896760860839),(1429,1116992770998689846),(1430,136901815558313),(1431,1540294300586926105),(1432,1085463728873414798),(1433,842273747042017427),(1434,136899332292742),(1435,824254950485901447),(1436,6936818046012461760659),(1437,968375087236792467),(1438,13892935819),(1439,69823878640316744065187990),(1440,66528171769916),(1441,16175169705),(1442,9187568552320681017513),(1443,132506654736553),(1444,16175128745),(1445,127005338452137),(1446,66195846802871445708161179),(1447,11437499272096421175318),(1448,4722776353871411855374),(1449,10201325592),(1450,1053941280395296874),(1451,1026919682631098536),(1452,927840490828922958),(1454,119857236893723),(1455,86446239585475346231984142),(1456,4421951559300254884009375827230734),(1457,75264524642109965081100456),(1458,38689574254270711222099982),(1459,1974501),(1460,8486484121854260568154),(1461,1085497268139172025),(1463,8929151952371149299727),(1464,117657945169943),(1465,8633913996085943459883),(1466,16175169709),(1467,70729023428980979902242951),(1468,837755298705260571),(1470,117659959230487),(1471,8486186851289478258711),(1472,32342123247851515010088977),(1473,810742502202146832),(1475,1035926881885814886),(1478,28455084126),(1479,1396163716999208998),(1480,10551960980966120595481),(1481,83568722632727),(1482,2914801762269296590870),(1483,157786026164253),(1484,14351864159359312551942),(1485,12550774929),(1486,9150666051479267508263),(1487,544998783139143709),(1488,16174825648),(1489,10551947481162623344672),(1490,222109000056931),(1491,85772108693537),(1492,931004057450475642616636162104),(1493,1914089222441812010),(1494,65892213129660720711204878),(1495,1121530463808970936),(1496,127008760971369),(1497,508965588342390826),(1498,8892366571509669814442),(1499,129206979223647),(1500,21269676406271695972141966920209743906),(1501,1396207697397170198),(1502,13577348635934730281008),(1503,1080981567977472079),(1505,7896039728446342111318),(1506,136903560445975),(1508,932341341543014539),(1509,108202661326189092844003375),(1511,267427390608980069483643527194),(1513,8892384612849704075458),(1514,136904500068509),(1515,1116996073963004024),(1516,247607957310063223079140941863),(1517,932341341542989959),(1518,1558308699096408093),(1519,98967925956720),(1520,10551960991960700026902),(1522,91276002557453276517949454),(1523,8966158051954092548265),(1524,1080983767806246939),(1525,1562799100624347150),(1527,510087516992149416944947429398),(1528,8043708243427744768027),(1529,8929264565456276480169),(1530,206716776947813),(1531,981902378725490711),(1532,1932094270068727822),(1533,15571148995),(1534,1103507265045233832),(1535,837769592356388891),(1536,127006680727726),(1537,355821206349496334),(1538,13208332681419566997542),(1539,126456924520550),(1540,1080992567254687822),(1541,1080962878159519856),(1542,111829881506892948957519927),(1543,1026919682966642856),(1544,108203104088588605979025455),(1545,1053955569616281615),(1546,5801348568476083305586903398866976),(1547,5801308950768048714567620959264800),(1548,1414189110826229789),(1549,94909827478753528008081455),(1550,747786513489713412628992614414),(1552,3948013102772791779342),(1554,1080963428250927248),(1555,927843781712404495),(1556,7895855029178331422735),(1557,72542412068313880431288347),(1558,981883686357368922),(1559,708167595791243871732478771216),(1560,1117012566838542363),(1561,62264992948959063352541206),(1563,1053939631262097546),(1565,74962329850981186456502328),(1566,8929075414271926919334),(1568,6789212565475876470904),(1569,102816686645393),(1570,10551960980964375732246),(1572,981888633891168346),(1573,3800421135784605851662),(1574,708163969013839079286820306966),(1575,132506721910957),(1576,136905372393645),(1577,72846414748459278966317232),(1578,113812742217867),(1579,708167595791243879978815979542),(1580,1022435325195247754),(1581,9150675063618673557560),(1582,9150666051479267893455),(1583,127008962789574),(1584,1090003616478453929),(1585,1121529364296949929),(1586,102816686694576),(1587,136351992184938),(1588,8043708259918338547727),(1589,708167596529302794111547605014),(1592,981886983817609243),(1593,75264672256571311836741776),(1595,69520208325863988654358696),(1596,129202817548312),(1600,16174743725),(1603,86446239585475346231984150),(1605,5030631862443092946351995080130616),(1606,1288079523153321998),(1607,517286693199934869029998259543935298764894),(1608,9150512881256066572303),(1609,1053925885352951841),(1610,981868291314892833),(1615,9150436333259024638072),(1616,9150436333258219126812)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577496,get4 s2577496 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577496 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x188419283c50651 0x1f6c210877a871f 0x198c077806d029a 0x2bfc3438a1108fe) (w 0xe3c16582d305a2 0x1c9c2a0857503ce 0x15c2938189009a 0x198429b865c809b)) (q (w 0x8bc5ce821080af 0x1edc2ca862d00ae 0x62652984430a82 0xd7462e84b50765) (w 0x296c1e1805683cf 0x1edc2ba862d0286 0x110c62e8a530a82 0x305c1e18c2e80af))) (q (q (w 0x2fca1e2c5410aea 0x3f417743d585a2 0xfe423943e38612 0x5b40c981b7167e) (w 0xc9419481f912fe 0x103c56280b0881f 0xc3c19481f90606 0x1342978443064a)) (q (w 0x2f7c20740b1804e 0x2c4192830f0652 0x9c026852f0886 0x309c0a48a208163) (w 0x842207c6910cde 0x3762ca80dd1826 0x116e34281490d4d 0x317420780dd0a81)))) (q (q (q (w 0x3162239c0ef0886 0xe5662e83950c4a 0x1ec34b87c90e9d 0x157c316881d0422) (w 0x15043db89150b2a 0xe542078bef08b6 0x2cec06184730a5a 0x66c1458adb161e)) (q (w 0x3bc61e831d02ee 0x89c0fc80b1058a 0x9c19283290606 0x62462d40b1809a) (w 0x2c407782d10572 0x134297844318ba 0x2e6c61d4189804e 0xb4416582b90312))) (q (q (w 0x15c62d41898162 0x1ec5194057974e 0x208418480fd0337 0x9042e98b5516b2) (w 0xeac4394395844e 0xb4c1658395064e 0x31741cac0ef05a2 0xae402680570886)) (q (w 0x3bc01380b105a6 0xce446640578312 0xd744d98c5d0c72 0xf1462d440f88ae) (w 0x14b415c840f174e 0x29945cf8820878b 0xeac193440f8ba6 0xb4c165840f0482))))) (q (q (q (q (w 0x3bc02b83c505a2 0x9c05882d30312 0x18e42134057809a 0x5245ca40b186ba) (w 0x1d5a0c4c66f0e2a 0x31345ca856d0bd6 0x66c33a43ab81fa 0x3f41d581490d02)) (q (w 0x12f435241898312 0x1a8c06e86051176 0x30c05881890d22 0x2a94159852902ee) (w 0x7e418e8269059a 0xc941948303044e 0x13e206ec0ef0a4e 0x26cc1ed84750556))) (q (q (w 0x26620c4c45706ba 0x30cc06182b709f6 0xc9c12f8b5e8337 0x97e1138a3f1856) (w 0x66c080817716c1 0x294c5d3825f136e 0x12740c48529072a 0x37416982d107fa)) (q (w 0x376293852b01de 0x15e026802700ae 0x87c17d81f510e5 0x65c2bf8329064e) (w 0x1af202bc04d00ae 0xf944b3801514fa 0x2ccc06081170226 0x262412781fb03e6)))) (q (q (q (w 0xc9419382d10596 0x284461d40c18626 0xae416582d10182 0xc4c2218c5d064a) (w 0x134013852f0a56 0x121428240c180ae 0x14640e381c105d6 0x3143ee820f0286)) (q (w 0x187c44482b9018e 0x288442a85950aea 0x140c2a087b7122a 0x1cf43c0879b0d02) (w 0x324a062cb650d96 0x294c08080c516ca 0x220c1178660818b 0x316c07780c5018f))) (q (q (w 0x9c22b844318ba 0x30416282d30572 0x113c54340c5809a 0x8420cdc999108e) (w 0xf540cd8177018e 0xae44028c5b01de 0xb1406281e714a6 0x13402b80c101de)) (q (w 0x1ec40440c5804e 0x5dc62e87530a82 0x30f41138b1b131e 0xf5419283290632) (w 0x2c5431a40c79422 0x284406382b90596 0x13401383d5018a 0x31606080ef00ae)))))) (q (q (q (q (q (w 0x25fc0c98be71271 0xd0447240c78652 0x26cc1ed8189093a 0x2d520c4c52708ae) (w 0xc0c18d8c491562 0xaac4238a868327 0x79c40a8a8683cf 0x64c193824f02e2)) (q (w 0x14a452982cb0202 0x9c06382d10312 0x406077804d0a4e 0xc0c25e810d179d) (w 0x8bc193865d0caa 0x4041138a3f0ca2 0x31c16881890a52 0x3bc0268527004e))) (q (q (w 0xc9c1138b808203 0x197c3bb831b029a 0x1c8c3cc8c0b0d06 0xb4c16885290202) (w 0x149c07780c70596 0x3a415840c7809a 0x38406f831915ce 0xf6c0c484f9064a)) (q (w 0x284456284571366 0x1ec29481928203 0xc64113882116b2 0x62650883250652) (w 0xe0445989690c01 0x30b425e807b021a 0x20846058b5516b2 0x4040c482cb0a52)))) (q (q (q (w 0x149c0638ac51422 0x9c06080ef018a 0x228202bc057009a 0x87a060c2d10472) (w 0x2c7422184b70afe 0x65c42380c1018b 0xa72063c057009a 0x31c080c43d0a56)) (q (w 0x65c42380c1163a 0x161a02bc04d00ae 0x31740768bd7158a 0x22b2063c52f0886) (w 0x198c5eb8ca101fa 0x1e7462e875d0786 0xf5437a87a10886 0x66a076c0c70e4e))) (q (q (w 0x1fec647821102ee 0x15c43fa881d101e 0x4340a681430ada 0xb4c117806d0d0e) (w 0xf543d082c50cc6 0x14b43bd80c70e4e 0x9c02686f501da 0x1004343418980ae)) (q (w 0x1d7403d8bad0292 0x13439386a90162 0x2f5c64f8057004e 0xf54076852d0312) (w 0x1bd40268027018e 0x1f2c3ae40b180ae 0x1b430083c306fa 0x2c2063c4bd045e))))) (q (q (q (q (w 0x327c013804d01ba 0x31c3318bd7158a 0x149c295879d0e4e 0x13401386f50162) (w 0x312058c0570f42 0x15c3a580c1032e 0x2664080804d0162 0x1d2c05881970182)) (q (w 0x1342026c04d00ae 0xcec1928935061e 0x1fc44c189151112 0x10202bc04d0a5e) (w 0x222428184ef086e 0xf8c3924041922a 0x89c22580410d4e 0x9e4128828b0646))) (q (q (w 0x15042af88a5126a 0x140c432404181de 0x1e6a058c7b70c3e 0x30635387251832) (w 0x2d52062c2cb1429 0x90c41085d31832 0x10415c82cb0162 0x3bc0608ba701de)) (q (w 0x10435f89928083 0x10043f880ef0182 0x24d2020c5410abe 0x103c165832515ba) (w 0x14b454e849b09c2 0x9c02687f10082 0xc6413c404180ae 0x1e9c02b833b064a)))) (q (q (q (w 0x10602687f10082 0x260c2c385a915fd 0x23c13340578fe2 0x1e9c285838e811f) (w 0x18b42f2855f011e 0x15c3db87d30a82 0x13402086f50fe2 0x19c4118a528083)) (q (w 0x89c56f8b3e811f 0x292c42a8a210186 0x31e1be87ca8163 0xc741fd846b189d) (w 0xc8c278828b0792 0xacc15a822704a2 0x30c48a88891442 0x14241ec40dd90aa))) (q (q (w 0x1844c3853b0a0e 0x3041f1852d0ef2 0x15ac3fa881d101e 0xc2407e81430ada) (w 0x3b634286a70e4a 0xb2c2e98a1f1859 0x2c63e980b11022 0x2c41818993011d)) (q (w 0x100433481491682 0xb1c53285d30a62 0x372058cc611306 0x2e9c076850315e6) (w 0x10041f48299011e 0x80c43940dd8162 0x2424194809909c6 0x37404cc993049a))))))) (q (q (q (q (q (q (w 0x10463080b10802 0x1462058c04d004e 0x84430f81771762 0xae411387b70b2a) (w 0xc941938541011e 0xc4c2218b151326 0x3184013852f058e 0x256a06ec04d0f4e)) (q (w 0x2bcc19282b30606 0x1f4c40881470186 0x9345d040ed821a 0x30b2047c08f0203) (w 0x31441080ed0842 0x5d4532808f0f4e 0x2c43d380dd018a 0x9c026804118c2))) (q (q (w 0x14b420f8bd28163 0x100404c809e81bb 0x9c06e80570532 0x15e026878f0e96) (w 0x15c3d380c515fd 0x10463080ef0162 0xb444514041809a 0x1b450f405782d6)) (q (w 0x26638c86910c9a 0x1b409d88610c89 0x305462b809916be 0x1f4c2a088110abe) (w 0x804439409f974e 0x264c126832909c6 0x14a40778401013e 0x104026852b0a4e)))) (q (q (q (w 0xfe415b409f804e 0x19c52981770776 0xc9c11387dd148a 0x1b5412883031326) (w 0x724026810d1286 0x9c2a0855f0b2a 0x9c2948c2c804f 0x1e9c062882116aa)) (q (w 0x14ac07787f1013e 0x9e02680410a4e 0x23dc20b80c70e29 0x26407f856d103a) (w 0x10638c86910e42 0x98426485b90b31 0x14ec0e0839f050e 0x4a409380610a7a))) (q (q (w 0x1a0418483e305e2 0x274c2b140618d46 0x9c11e820509c6 0x258c49a4027809a) (w 0xc0c0df82ec809b 0x27e11c83288133 0x2d5a058c1771401 0x9c459d40c783aa)) (q (w 0x49e57283ba81db 0x1d3a094c4fd056d 0x1aaa0c4c7151226 0x2142a5419381be) (w 0xd141d188ca8337 0x79e47583b30682 0x79a0f9c4cd046d 0x10dc58341fb8692))))) (q (q (q (q (w 0x269c0158a008407 0xc29485310a5a 0x1d9a127c195000a 0x1b34468425f8862) (w 0x279409088370012 0x484294852d0886 0x1d3a133c83f07fe 0x99a13cc42d0866)) (q (w 0xd6c320426787fe 0xc242cb42879252 0x1c5c296853f0d32 0x10c438b81c90842) (w 0x99c4288837050e 0x484296825f1062 0x14a422189e50a52 0x269a133c1210a5a))) (q (q (w 0x99c016802b0a52 0x93e298824f000a 0x2332133c4330ea5 0x10cc3aa42878012) (w 0x99c20f8286853b 0xb162198758850f 0x88c11281b3018d 0x233c20e8928818f)) (q (w 0x93a163c24f01c2 0x11da127c2c7050e 0x93c41f42878886 0x8bc5ae8556858f) (w 0x1dd438c869b0caa 0x1dca166c42d0eee 0x4a4467433b885a 0xfd2094c2c701c2)))) (q (q (q (w 0x3844678129005a 0x1446783e5058e 0xb1c070824f04f2 0x93e21687708253) (w 0x1af2163c0051319 0x10b4361435b8866 0xe562168776871f 0x23321cfc3f90765)) (q (w 0x93c00783f90fc2 0x9e409480df071e 0xb321d1c529107e 0x1f8a166c6d1084a) (w 0xf7c07684ff07fe 0x210430140ed84e2 0x9c640a84fd068e 0xee4042807d0599))) (q (q (w 0xe3c13888c5071a 0x14ac293860701da 0xff4094833b049e 0x9e4294883f0746) (w 0x10c43b2407d8a52 0x9c6218876881db 0x14fc31987af0a2d 0x10b43bc42cd88f6)) (q (w 0xe8e2168774871b 0x1e3c166c2cd0a6d 0x1e1c3c587831626 0x10cc3ad43ab8efe) (w 0xf562198756878b 0x26d2166c5030599 0x10c43b5885b06fa 0x3b4138825f10a2)))))) (q (q (q (q (q (w 0x3b6296807d0242 0x10dc42d834b0f75 0x1e3c3c587831626 0x106c1d98333118e) (w 0x172a12fc3fd0a5a 0x1e1c463800f0026 0x97e1fe812904be 0x97c3bf8c07118d)) (q (w 0x3b403e812907fa 0xf14166884e81db 0x3b414e82c507aa 0x2342076c52d00fa) (w 0x107c1ff8843106e 0x4c1c740ed81da 0xb44008425f801e 0x2c0948089099e))) (q (q (w 0x1eb4578809c84e3 0xadc014828904e2 0x56c4268177056a 0xd2455385f300a6) (w 0xe9c1dc839f0c3e 0x20ec28b8639074a 0x4a429f8401119a 0xe8c297850308f6)) (q (w 0xff4094825f059a 0x9e41ca824f071a 0x1104076883f0676 0xffc425402980fa) (w 0xa6076883f0052 0x23444da8bb71339 0x20fc36688371086 0x11444e540538052)))) (q (q (q (w 0x1144323407d8c82 0x232c1d280ed83fa 0x3b2138c1e706ae 0xa41ff83fd083e) (w 0x232a14ec52d00a6 0xffc1fe82b7874a 0x97c1278029119a 0xa60298129053a)) (q (w 0x37c51640538242 0xd6c007891c81bf 0x4a4133827901be 0x1c52014c0530052) (w 0xd1a029c69712f2 0x210c41f841f0c7e 0x37e0148121106e 0x20ea090cc5f13d1))) (q (q (w 0x115c4d987cb07fa 0xd6a014c0df0052 0x247414ec00f0026 0xa406f812904ce) (w 0x14e604805281bf 0xa601480df04f1 0x4da06fc0090539 0x1c02094c0290862)) (q (w 0x35a14ec029085a 0x1c6206bc7cb066a 0x2412f42c5885a 0x37c13388cc84bf) (w 0xccc41e40df883e 0x2d9c20f83fd119a 0x4c071881484cf 0xd1a1a5c8cd0012))))) (q (q (q (q (w 0xffc1fe878f0e96 0x1f2c1c8844286af 0xeac1a5435b98ba 0x10041ff841f0052) (w 0xffc133835b0a5a 0x4a2014c52901be 0x2392014c0290a62 0x9c406fc7cb0742)) (q (w 0xa41278279107e 0x3174166833a8253 0xe8c2218129072a 0x20fc13c838d1096) (w 0x1f2c46542678052 0x20fc1a383a1074a 0xa413c824f04be 0x169c06482a084bf))) (q (q (w 0x1ecc5a986270586 0xa414e883f0802 0xa7429782c504b6 0xa41ca833b0a06) (w 0x97c425824f01ae 0x20fc13c83fd04ce 0xcea06bc029071a 0x2d4c3e582c30ace)) (q (w 0x9e429f84011076 0xe8c41f884b053a 0xa41278129072a 0xa413c883f139e) (w 0x4a429380d68253 0x4a659e81dc81af 0xa441f83ff01ad 0x56407889988053)))) (q (q (q (w 0x1a3c43086f681af 0x12244d640f18e12 0x11bc0d68aae83bb 0x27fa127cb630912) (w 0x218c439425f83b2 0xd1a133c329064e 0x1eda138c7870e86 0x150c28c42798052)) (q (w 0x23dc2a286d8853b 0x1c5439086910e46 0x1a2a162c0290e32 0x1e043ba86a30176) (w 0x5e40e081c71806 0x1fac60e87dd02fe 0x15b43fa8b5d0422 0xa45af85710ff6))) (q (q (w 0x150c0308774859b 0x2d7441788a70392 0x150c2a287a080c3 0xd2e01480270677) (w 0x14c1adc5450eb1 0x19d44b0867880a7 0xa40a483e70d02 0xcec48b8052871b)) (q (w 0x18a43c140538052 0x19521c7c7710ea6 0xa4489885500de 0x1c14064867c8723) (w 0xa41c88188872b 0xe4601489d88313 0x4f21cfc0290fa5 0xa436c413d8632)))))))) (q (q (q (q (q (q (q (w 0x40c184866a8747 0xe8a1d5c3810052 0x12f449343c58676 0xa419d87770d36) (w 0x10ac17488c287ab 0x184c2f2862d0952 0x15145c687d30f6e 0x1821ecc029097a)) (q (w 0x15ac3fa880f059a 0x2d7c5ae856d0fd6 0x8f424d882f011e 0x2e844fb82270492) (w 0x10041fe8b6711f2 0x14ac29384e907fe 0xf52030c02909aa 0x23e5ae83c50856))) (q (q (w 0xd2c38480c91225 0x23c3ba86810676 0xe52166c02900a6 0xb344fb838f0696) (w 0x1841ff840107fa 0x2e9a030c52b0a4e 0x2d9c5d089f7049a 0x1a8a166c40107fa)) (q (w 0x14c19d808f071a 0x1e0c1c083d880a7 0x27dc13887710ea6 0x10041fe8053084a) (w 0x149c03082cd07fe 0x10446540538a56 0x13741bb83ff13ee 0xa438e88f91742)))) (q (q (q (w 0x2e84126823d105e 0x14c2958527059a 0xff44fb82c48083 0x149c02980410e3a) (w 0xb0c3dc40418a56 0x9e014802680a7 0xb0c02980ed1915 0x150c33980270d62)) (q (w 0xd5c06183ff0802 0x3c009833f102a 0xce4004833d0666 0x10601485270082) (w 0x2952029c249153d 0x10aa030c0290302 0x2a7a047c8c30bc2 0xb7404f40ed8472))) (q (q (w 0x283c23f8b1b013f 0xb361448324858b 0x26921c6c38111e1 0xe3e227816d08a2) (w 0xe5601487ff0281 0x261a1e2c247153d 0x52433a43d597d6 0x3fc4a543d98d2e)) (q (w 0xa434386a90e1e 0xf7e4c3869687b7 0xa43cc8be90bb5 0xfe603d806087eb) (w 0x103e32d81810c95 0x178a216c0291009 0x1940f044318052 0x66423b406580c6))))) (q (q (q (q (w 0x43c35e436386c6 0x7640ad44338226 0x1e4c0c0870a887b 0x1e4c1fc870a8883) (w 0x112e037864c87f3 0x23a2239c0290c75 0xfdc159447d8052 0x1216546875c87ef)) (q (w 0x5120a0c0290281 0xa41f641458052 0x50e014814287db 0x105a0a3c029028d) (w 0xa420a44178052 0xfc601483f0882b 0xfba1f9c02907e5 0xa420c43ef8052))) (q (q (w 0xebe01483ae8833 0x164224ec02910a9 0xa447344a98052 0x12de01488fa896b) (w 0x248a264c0291241 0xa431a44cf8052 0x13e6014854089a3 0x170a27dc0291229)) (q (w 0xa448f44fd8052 0x142e01489048a0b 0x3ba29ec029126d 0xa43ef40ef8052) (w 0x150601487c08a7f 0x1f122a5c0291361 0xa44a545578052 0x159e01489188acb)))) (q (q (q (w 0x2d022b5c02916bd 0xa44a745718052 0x15ee0148b908aef 0x12822bfc0291765) (w 0xa45dc44a18052 0x1646014893e8b0b 0x201a2cbc0291489 0xa436a45998052)) (q (w 0x16b601485d68b43 0x1faa2dcc0291431 0xa443a45c38052 0x17560148c5a8b93) (w 0x17a2ebc02912e1 0xa4643405f8052 0x17860148c448bb7 0x1f0a2b1c0290ac5))) (q (q (w 0xa45f745e38052 0x17ce0148c4c8bd7 0xf1a2ffc02918d5 0xa448943c78052) (w 0xa60148be08c03 0xe7a301c02b166d 0xe8c47b460597f2 0xffc37188d08747)) (q (w 0x183620387470f16 0x3fc307c5310ef1 0x188e1ff876a8c43 0x1bcc3ca8b6f1895) (w 0x1a14126823d12a2 0x23442058ba1074a 0x188c3ad87470f16 0x102c22d460d8c1a)))))) (q (q (q (q (q (w 0x2992306c60d0246 0x1a9c02987a7027a 0x17741f8413d8c1a 0x177c2ba85f28c1b) (w 0x240c1f745f387de 0x9a61348c408c47 0x9a41fbc3f709fd 0xb54292849518a2)) (q (w 0x772312c5290a26 0x21fa0eec6e70666 0x134c27346298302 0x17ca317c1690366) (w 0x13fc1e48b7d174e 0x4dc19287f90516 0xc640ba45f381de 0x90c11e85f313ee))) (q (q (w 0x18941948325049a 0x26d4303851f0a46 0x14c49288f91076 0x4f4293852b16ce) (w 0x4f6205840707fe 0x29ba0d0c02d0341 0x88228fc2df05b6 0xf7a2f9c21f1122)) (q (w 0xf7e3a6874f07a2 0x5060a087ab16f1 0x179e2f3855f0d15 0x4418788171525) (w 0xacc560819101ca 0x2af46318857163e 0x1514605460785aa 0x18ce16f82db0c4b)))) (q (q (q (w 0x1a943b483d107a9 0x5121eac5450eee 0x1b40a2463580de 0x18fe44b8b628c77) (w 0x1d6a143c52f050d 0x1906033807b0776 0x191e3bc85310e49 0x512324c0fd0285)) (q (w 0x2c07246518f7a 0xf7447f40e58006 0x19ae0dd8a648cb3 0x1e52095c12b012d) (w 0x91c532468b8922 0xb7416c8a648d57 0xf601e8a648d5b 0x4ca355c6ab0651))) (q (q (w 0x4aa048c091063e 0x1e2c3a389f706f2 0x43408582628257 0x20442e08147002e) (w 0xa241cf84c9016e 0x1bcc532864104f6 0x18c096823b048e 0x1de41f080970136)) (q (w 0x27dc210837906e2 0x1c3407388630256 0x32c3a28547004e 0x1e8c34288cd0ed6) (w 0x1e2c3a3842511a2 0xde420640178572 0x5c3cf824d0136 0x1d1c21288d1119a))))) (q (q (q (q (w 0x4c419340178f16 0x3e40a34063813a 0xa441cf80911022 0xde4031824714ca) (w 0x1a143b580cb081a 0x9c431801700ce 0x2334080879f0a8e 0x1d1c21288d10f46)) (q (w 0x15d427c40178f16 0x299204bc1470123 0xde40318247142a 0x234400b88d9081a) (w 0x1d1c3c58425119a 0x18e5ec82a2802f 0x1a1400b814d0cc1 0x52c330401788b6))) (q (q (w 0xe9435384e3049a 0x1d1c3c588f513ee 0x18b2095c0170812 0x94049412d84f2) (w 0x96532829501ee 0x3dc0a5812f0d4d 0x5c12381b50cc2 0x1702049c3250652)) (q (w 0x168405b81bf00ba 0xec20f83e1023e 0x23d42048661004a 0x3f40a585450802) (w 0xa5439286a701ee 0x29944b283190516 0xc9418181f90126 0x5c3a3878b0652)))) (q (q (q (w 0x1a9a012c12b0f3e 0x90421286610296 0x1d1c3c588f50d5a 0x274330403b802e) (w 0x7fc18d86a70296 0x1ab407a803b064e 0x25a012c017004a 0x52c330809500ce)) (q (w 0xc6c39286a701fa 0xec193831103fe 0x1ab407987a30a8e 0x4ac3cf801705c2) (w 0x23d201dc0250186 0x19c03d875b0f9e 0x20442af81470182 0x1c941cf84f901fa))) (q (q (w 0x151412386f312ca 0x1a9c0a5866114c6 0x1e7c00b87470f16 0xc9401280c30256) (w 0x1e2c509803b0652 0x141200bc0170e8e 0x102c01340258392 0x15bc2ac8b8e8077)) (q (w 0x24e3ec83f080bb 0x56204ac08502b9 0xad4159819504da 0x3ce0cb84768183) (w 0x10c208fc3d108f9 0x1e72095c0ff00de 0x1c57b412f886e 0x354254415d801a))))))) (q (q (q (q (q (q (w 0x7844af805a852b 0x118441583ee80b7 0x10aa0f0c181019a 0x96c30b43e18bca) (w 0x12245fd44318302 0x185e12d86228b83 0x52311cbfb1279 0x77a00ac00f0026)) (q (w 0x1b40a141df8a62 0x1ae61e884148c83 0xfca35fc0670939 0x50438c46d187a2) (w 0x19c45a41418bb6 0x1b5630c84728bb7 0x142a36cc0cb07dd 0x17741f946e381aa))) (q (q (w 0x1ba62d384f88dcf 0x13ea096c12d0a71 0xf4420946ed9486 0x1bd603d81468ddf) (w 0x10640a383ad07e5 0x1e0607f85648e2f 0x50a3d2c313156d 0x28241bd47a79322)) (q (w 0x1ece0a486768f5f 0x93434c832905a6 0x1eca169c137055e 0x15cc3d9c69905ba) (w 0x264c45483290626 0xb4e169824d1736 0x4dc0a4803b0ced 0xabc3b485450d32)))) (q (q (q (w 0x2c142eb403b85a6 0x151c297852b0ece 0xb6c3b682d30ed2 0xabe01d830f064a) (w 0xc9c19483130f65 0x2e6c1578573048e 0x16ac27e403b8076 0x48e091861a855f)) (q (w 0x194c091814b0d31 0x53433b41238076 0xee01d86530246 0x15ca091c28f0dc1) (w 0xc8a169c30f0622 0x184c27e45ab85b6 0x12f42a2812c8c37 0x4da370c501025b))) (q (q (w 0x2df424e47b38a56 0x8840d0821e8f6f 0x1ee62fb84fc8343 0xca412382d30649) (w 0x1d8c39788768f77 0x246c34c8a1f0ebe 0x13e424e857516fa 0x264409b803b0a8a)) (q (w 0x1a6609b87bb0dca 0x63422181af1349 0xb645e147bb8a5e 0x89c4c885988f7b) (w 0x1efe37283271736 0x2c1423988870f75 0x1cbc3df87650f66 0x4dc2a282b90dfe))))) (q (q (q (q (w 0x1a64170876d0f7a 0xec10487b68f7b 0x82637287bd0a8a 0x14bc3dd82290ecd) (w 0x184434c872f026e 0x1ecc104854509fa 0x1b9437f81810eca 0x2df437482a28413)) (q (w 0xae437f87bd0412 0x1daa104c5450d32 0x2a7c3b687b30ae2 0x824181831f05a6) (w 0x1daa104c699026e 0x14bc09b42298a56 0x1a661a485408c23 0x2b32374c19917b5))) (q (q (w 0x14dc461876d0606 0x1bfc1518b7d0ece 0x9e431684730ab2 0xb9440983248f67) (w 0xae41948137040a 0x8a42a282090f66 0x8a609b852f026e 0x1dac3b385370ed9)) (q (w 0x151430882790c5a 0x87a3d9c1370a56 0xb6c2b981d50466 0x2cb42eb8501138a) (w 0x9e430584bd0f66 0x5dc09b82090a8a 0x140630887670452 0x204c114817714e5)))) (q (q (q (w 0xb9410482050a02 0x27ac1dc4209826e 0x26b427282299396 0x1db4244846f0e5e) (w 0x4dc29782090ed2 0x82411e87688a03 0x1ede13c87c68f67 0x1eda3dec2790c3d)) (q (w 0x11e416988170572 0x2c143d98b4709ca 0x1da409b85010a86 0x11e43db45018412) (w 0x1ece11e854309ca 0x19da3dfc23d1769 0x1ecc16482c31412 0x8f43df81db03aa))) (q (q (w 0x8243b481370dfe 0xc8a33bc5010a26 0x754557851f05a6 0x1ece3df823d0ec6) (w 0x1da409b86770eda 0x4da33bc5010412 0x1db410487690f66 0x1dac28086770a06)) (q (w 0x1342280c137161a 0x2c3409b44d18586 0x934614820e8cef 0x2ea43b647b3844e) (w 0xc8c15c82db0f7f 0x223a3e0c57305a6 0x6ec3b68323160a 0x137423c87c1092a)))))) (q (q (q (q (q (w 0x29c3d344958976 0x2d8c12e876d1136 0x5e40bf8765110a 0x1c413d82110b32) (w 0x9243d986530ae6 0x1d841138243049a 0x1da437f803b0e5a 0x165433b876b0412)) (q (w 0x11cc30c84f90aea 0x1efa053c5010dca 0xe042528437104e 0x267c15c85310ebe) (w 0x138c23c84bb092a 0x8243b480a709ca 0x18b430f87670ed6 0x184427e861304f2))) (q (q (w 0x632053c1370e9a 0xd041dc836913d6 0x1cbc09b81fd1396 0x8243b484e5014e) (w 0x27ac1dd40a7893e 0x14bc3b3436988e2 0x1eda053c137014e 0x12243b68479160a)) (q (w 0x123416983230572 0x4dc1048769014e 0x26445f28144891b 0x187c2ca85750a32) (w 0x1db401d827909f2 0x1234113824d160a 0x11e428086e50dfe 0x1da405384890eda)))) (q (q (q (w 0x1ee4608448d8412 0x1d94297876b0ece 0x4dc0538479091a 0x29e28086e50dfe) (w 0x260c02982d3027d 0x4dc05385430eda 0x4dc29582090ed2 0x4de1c082ae814f)) (q (w 0x106209fc0910285 0x1c24104c3d10702 0x303a157c7010dfa 0xb4e19383250366) (w 0xd34246c60d073d 0x14062818566892b 0xee41dd83711075 0x22d40d78b568a33))) (q (q (w 0x88411183291152 0x197c378823b156e 0x19c3c3806f00f6 0x159c28c87588acf) (w 0xcea2b3c0670f0e 0x2f5419d461187fe 0xcea329c7870e86 0x1e1c3a188c7080e)) (q (w 0x18e41a486ea8cef 0x102c468868307ce 0x1da419d87870e86 0x1e7a372c6530c22) (w 0xf9c1ea83f50a4e 0x1a9433b840b0eee 0xfa42b386e50eb2 0x1d0c19d8bd50676))))) (q (q (q (q (w 0x14ac3dd43d58f0e 0x18441ea876887eb 0x302c14782b287ab 0xc440c58787163e) (w 0xb3c15c85d48acf 0x1e1c58f8c0b0566 0x2c9c19d86d4859f 0xc0412882a71356)) (q (w 0x14ac29782cf03aa 0xa9e2b381970316 0x11f41a489bb0ed1 0xcea167c541023e) (w 0x44c2e545d585aa 0xb3c3cc4611821e 0x46429785d50eee 0x3e43c981771672))) (q (q (w 0x14ac0cb879f054e 0x8822b3c56703aa 0x172c02881d50466 0x6560ca82a70ace) (w 0xacc3cc85d5059d 0x1ddc295879f0a5e 0xb3e07c87930236 0x302c16782cb0181)) (q (w 0x1e1c3a18195163e 0xa9c0c5819702ee 0x6565948b388183 0x87c53c81f91815) (w 0x25041a542a7851e 0xb4460540c18182 0x14458542cf8596 0xa9c30183010c22)))) (q (q (q (w 0xaac3c38531018e 0x7540b780c10552 0x1bbc3bb4051859e 0x65414b8c0a818f) (w 0x172c158818b15c6 0x2c9406087431452 0x8720cac0510696 0x2c7c5348b2d05ea)) (q (w 0xc401582b104ca 0x1d0c5928195000a 0xd2c02880c10f0e 0x1d0c534821e8183) (w 0x3040ec800b0f0e 0x30602882b104ca 0x2c94605830f138d 0x1441a580c10316))) (q (q (w 0x30614b89c680a3 0xb540cac50f15c6 0x12aa028c0510696 0x2fdc1f842a78c36) (w 0x253434842ab8d92 0x10b410842cf8d36 0x1c3400b89be85eb 0x1ddc0868722885b)) (q (w 0x80610084d28acf 0x14122eac93309f1 0xb0c331461184b6 0xbcc194461b8c86) (w 0x1e02179c2d5138e 0x1fdc1f14677972e 0x1b9612d857b0dab 0xf8c07e87f7028d))))))))) (q (q (q (q (q (q (q (q (w 0xcc4252873c8de3 0xddc24c46ff865a 0x143c292816b0ebf 0x354411876a8ecb) (w 0x1e7c09e87a28ecf 0x29923d3c5450a86 0x18023d9c2430492 0x1b42e147b78192)) (q (w 0x1d9e3b387948b87 0x12a23dcc07b075d 0x14a41fb44a980da 0x9bc3af843e87ef) (w 0x9b459a475f84ca 0x1efe51384f88f77 0x1d7a3e0c2a918c9 0x181c3e08387050e))) (q (q (w 0x38406d82ad04de 0x36e15487bb0066 0x1dd2070c34d0da1 0x13c41e887790172) (w 0x17e02f874e850f 0x26aa154c2d71689 0xb5c15482b5167e 0x36c132826f01d2)) (q (w 0x9be11e8ade84cb 0x1caa154c0910fb5 0x8ec19442d790da 0x17062e0874289e3) (w 0x26aa303c0cd07e1 0xacc5748a2f09ea 0x13d601382d5056a 0xab410e80670de1)))) (q (q (q (w 0x2b8a10ec0c304a2 0x1d5c10e8ac10dc2 0x1a5c18181f50a4e 0xe1411883230a1e) (w 0x9c16a816f0466 0x8763ac871509ea 0x62c57180c116b1 0x30610e802705aa)) (q (w 0x11dc57586031669 0x237429283770932 0x8e45348269051a 0x1cac16a88570a26) (w 0xca40138ac1015e 0x9c16a821d0182 0xb5419440c189ea 0x65210ec0270317))) (q (q (w 0x65601382d5032e 0xeec0198b3d02b5 0xac04a4033844a 0xa343b288470066) (w 0x6545608ac9015e 0x2be2015c02705aa 0x2b0457182190a1a 0x8e4119802b04d2)) (q (w 0x144c27a80c1043a 0xae01382d510ae 0xce19983350779 0x149404ac46b0775) (w 0x2c8c0fc89c68183 0x9c16a8857035a 0x9c16a83290062 0x87607e850a832b))))) (q (q (q (q (w 0x9c4e380950245 0xc40ca816b033e 0xb544878328812b 0x1f2c07241958062) (w 0xc404480550816 0x11ac41e4055832a 0x67c072c12306ee 0xc416a885702d6)) (q (w 0x2c8a0cac027138e 0x8c6562832903f2 0x25402a89c7032a 0x9c16a88570062) (w 0x30f40fc826880ab 0x144c56289c70652 0x12da04acac105aa 0x2b8443d41958daa))) (q (q (w 0x2bc134c2d5166a 0x15602a80271582 0x9a60578269004d 0x6b4146c1f91881) (w 0x271c14585130652 0x9c16a82b3056a 0xa2c146405580aa 0x144c4e38329158a)) (q (w 0x2f5418e428d85aa 0xb5442b89c703f2 0x9c01580550e56 0xac013818b184a) (w 0x1d3c5f8811e8317 0xffc3ad874d083e 0x48c468846907ee 0x1345ac80c5052e)))) (q (q (q (w 0x254562828d03f2 0x1c540c589c70652 0x215c01580550e56 0x132015c02705aa) (w 0x271c194823101ca 0xacc018885709e2 0xac1ad8ac105aa 0x136015833b051a)) (q (w 0xac3fc85450ca5 0xaa02ac2d102d6 0xb5446c40958676 0x65c286805081cb) (w 0x652028c2d515c6 0x2b0415a82510186 0x11ac480418b85aa 0x14463985251292))) (q (q (w 0x1a940a782d50316 0x102c341865f018a 0x1d6439180e51816 0x151404a8055009a) (w 0x2a944e3402b8056 0x1346408c40809b 0xac28982d51582 0xb2c5528324809b)) (q (w 0x1562a18afe80a3 0xb5c5d0824300a2 0xad2026c02b009a 0x9c16a8ac104d2) (w 0x2ab4591404d809a 0x25615989350062 0x268c04a8ac31881 0x25616a88570a26)))))) (q (q (q (q (q (w 0x215c04a82431641 0x234194409585aa 0x25616a8095138e 0x20f41d2846b09bd) (w 0x3740628a9d084e 0x1464016890f1646 0x20f206ec24316ce 0xb4258819f12ae)) (q (w 0x138c30483bb0766 0xb5c5b380dd09ca 0x1fc4015804d012a 0x3f42e1402d8056) (w 0x2562a1875c809b 0x90c5ac40dd804e 0x1fc44e38329011a 0x37601580dd05aa))) (q (q (w 0x106c0f3402d805a 0x18240cb84cd0766 0xb54272884909c6 0x2b7c16582d114de) (w 0x8f406e8329047a 0xd2a015c02b005a 0xad2016c02b05e6 0x36e16a8ac101b6)) (q (w 0x2cd206ec52b0055 0x2c8c18788171526 0x64415980dd18c6 0x215c06d8abd04ca) (w 0x36e016802b05aa 0x16a406ec5430b0d 0x1fc44c180e580aa 0x36c016802b004e)))) (q (q (q (w 0xb662a88328057 0x36e12382dd0641 0x156a0c5c1490d19 0x2d9c47c41918a86) (w 0x67e5b388ca832f 0x18ba0f3c341056d 0x5d40ae42318376 0xb6001802c82bb)) (q (w 0xaaa132c5450bad 0x52c095426987d2 0xa36319833a8257 0x79a155c5470b91) (w 0x150c28041e7868a 0xade11e80ee855b 0xb4a168c07b01dd 0xbc41142dd941e))) (q (q (w 0xc1c51542f39472 0x2dac63b87f887d3 0x15c4ab820106ee 0x1521fbc0270676) (w 0xc9419382cb0486 0x150c013441b8676 0x15c1fb841a884f 0x1e3c3a583470a62)) (q (w 0xcec20f8421084e 0x1d2c5d04057804e 0x9c19d8057047a 0x15e29680270a86) (w 0x198a1fbc5430ef5 0x22d42b144278a86 0x3bc2138ab70676 0x19c015807b00de))))) (q (q (q (q (w 0x8cc45a832688d3 0x11a623480268963 0x1c9a25bc055004d 0x150c35444cd8a86) (w 0x51a27ac3f70206 0xacc06181770aba 0x89c165846900a2 0x106c14585631152)) (q (w 0x39426684f500aa 0x15c01389d70fe2 0x9c06284b6804f 0x1a6a013c7f113ae) (w 0x9c1a540578296 0x310459082b0804f 0x9c16a85131482 0x3962a283d4818b))) (q (q (w 0xaa158c5450d49 0x14457180ef00f6 0xca40fc80c5052e 0xbd401389c705aa) (w 0x5dc14b8ae301de 0x271c0fc80c500a2 0x9c16a8329044e 0x12543c9405181ca)) (q (w 0x125424142978ed2 0xa5c5628bbf0056 0x6dc29284f71276 0xad406183871582) (w 0xffc16a8329035a 0xac072802700a2 0x7e404680c48057 0xb544e380530652)))) (q (q (q (w 0x2112013c02b004e 0xae3768889050e 0x14633c80c90e01 0x286a046c31302c5) (w 0x1c52062ca05036e 0x1dea0d6c74f021a 0x75c0d042878586 0x15ac6388142852f)) (q (w 0xad63db86748567 0xb2e002800b0115 0x1c5216ac0c90939 0xad63a786fd056a) (w 0x2da17ac07b0eb1 0xa0c2e640d981b2 0xa943fe83f28697 0x106e01380a6870f))) (q (q (w 0x22e20d3c1a70f59 0x1a42234c53f0fe6 0x31c2241c0ff021a 0x52c35144b796ba) (w 0x254c32545018cba 0xe7c06a88110dfa 0x7242d0450d8a16 0x14965ff87008a1f)) (q (w 0x13f22adc6130949 0x614232455d8b9e 0xb6c54b418586a6 0x260c0298b830ac7) (w 0xe8c21385450cbe 0x14f424484268747 0x138c27284bb0be6 0x23c077865f047a))))))) (q (q (q (q (q (q (w 0xc2408181bf0392 0x9c1d1864d0756 0x68c230408f8702 0x10dc38f43a38356) (w 0x2a5438443ab8e42 0x15ae03385ac8a7b 0x2f2a2d4c5d1075d 0x18423984a30bea)) (q (w 0x128e1a6855d075e 0x4340e9c58b03a5 0x25c0f4810b13ea 0x15022aec0610b32) (w 0x184c22f45c38fb2 0x172623c89c088bf 0x1d8203ec07d0771 0x111c3b787891622))) (q (q (w 0xac27d4447889a 0x1736036865e8057 0x1e8c3bd8b2f0d0d 0x14ac58645d78eda) (w 0x18261d089288c07 0x97a317c5dd07dd 0x2b2a12fc003010a 0x2662319c02f0332)) (q (w 0x1a6a329c46f0376 0x10e42a583cf0a5a 0x131c4f885550be2 0x1a742b882ad0506) (w 0x1a8c2a386930d12 0x145c0d5850304ca 0x140c2ab85470a36 0x131e35485470f7a)))) (q (q (q (w 0x2e9228dc81f0829 0x7243ee87d10ac2 0x1584030843a8aab 0x8b42a781610af2) (w 0x7242ce85550456 0x15561e886168457 0x16765908b1b1499 0x28dc51c89c310d1)) (q (w 0x37c3d8883a8c2f 0x1a36020835d0766 0x23e32a808f0c89 0x191618c831b0021) (w 0xc9a349c47f1041 0x6ec53746d18f5e 0x2b7c19488a91306 0x87c0bb83948dab))) (q (q (w 0x1bb653a85f28dc3 0xb9a3a6cb6f0f7d 0xc3c506852f01be 0x119c55d84b88ebf) (w 0x28d441e883b0dba 0x24943af44678a66 0x16643ca84670a5e 0x1e2c28c806713d6)) (q (w 0x1c3411387a70e8e 0x87c07744678f66 0x1d861e584128973 0x151424e85990ecd) (w 0x8bc03680270e1a 0x1ab42d686848ecb 0x1ecc4c183290572 0x9c38687650f3e))))) (q (q (q (q (w 0x1a2a3b2c01700da 0xc9415289650302 0xae43d1856f0ab2 0x3242d682c30052) (w 0xca2014c0270e1a 0x3dc1bc803f036a 0x1ab44c18b18807f 0x5c0148685007e)) (q (w 0x22403687650eb6 0x1412886f30cc2 0x2ac13580af0016 0xfe5cd86ac8053) (w 0xf601f8c430079 0x26a01fcc430d55 0x234342845b0ad6 0x299412382df0372))) (q (q (w 0x2e6c013870d0572 0x2ac014803d007e 0xa612880af04d6 0x9dc144899b0649) (w 0x13e2014c0270052 0xf62ba87a30a86 0x1ab4192890d12c9 0x5c320403f9736)) (q (w 0x1bcc01e803f0cc2 0xc4c16e8300807b 0x23431086a6811b 0xa401e80f90f16) (w 0x60414a876a807b 0x25942488795080a 0x1c344d78325044e 0x1a9c0a582e1004e)))) (q (q (q (w 0xfc330806d159e 0x1c3201ec6f3007a 0xf4342802705aa 0xfe00b879f0a8a) (w 0xc9403282910265 0x3e4180852f05a6 0x1e0435383130a16 0xa43c584f90aea)) (q (w 0x1984013870d0192 0x1bcc01f801700da 0x14c43bc803d0d0a 0x257a014c79f0a8a) (w 0x2e8428c84670a5e 0x9c37987470f16 0x295a014c0291306 0xa43ad80170192))) (q (q (w 0x1a14013870d0de6 0xa63d38531007a 0x2e8a01ec30312d9 0x1c941cf8811002e) (w 0x19c154403f8ef2 0xfc3ad80170a32 0xa439286f30f16 0x178a01fc7a70ef2)) (q (w 0x14ec284850713e2 0x1084353830912f2 0x203c3a286d30f3e 0xb0c39287a709f6) (w 0x1a14013870d0f46 0x196014803f098a 0x33426780630e99 0x99c3b58227049a)))))) (q (q (q (q (q (w 0x1d1420f8421119a 0x1e9c27c85a70f12 0xb0c3c587470e4a 0x1a14013870d0f46) (w 0xfc1d484c500ca 0x1e2c39b86f30052 0x13e2031c03f0e8e 0x1b40a285750f4e)) (q (w 0x9c38686f30192 0x293c1154065802e 0x1fec30987f5020a 0x151427e84fb0a16) (w 0x1d14369879f0192 0x5c013870d0f12 0x19aa046c79b0392 0x264c4ca89970632))) (q (q (w 0x1a9c51e8a11011a 0x1c340a2857b00ce 0x3240488017004e 0x1bcc03286610f4e) (w 0xa439280270e1a 0xa6031875b007e 0xfc01484c50d09 0xfe3a38ba08053)) (q (w 0x1c32031c2c30545 0x42c3074065804e 0x236172874504c6 0x26e1e980d10e2d) (w 0x2992055c0670859 0x8f401440af9152 0x2c5c1ae863881a3 0x1d1c3c5823b119a)))) (q (q (q (w 0x3443cf876b0052 0x281207bc03f01a3 0x299455a8a7915d6 0x344454847f0652) (w 0xb8a07bc02901ee 0x22a419482671536 0xa407b8027064e 0x1dac20083ff01a2)) (q (w 0xe7c40889cc81a3 0x1e8c2a380270e1a 0x14b43bc8725002e 0x5c3db40f781a2) (w 0x1a1403287a70ef2 0x14b439280f70816 0x2e3a07bc52f0f3e 0xfc07b413382ee))) (q (q (w 0x3de07b8029047a 0x6d607e80ff0c8d 0x6d4353847f015d 0x63c19482b9072a) (w 0x354014801702ee 0x6d6013870d01a2 0x87c05781f5064d 0x1e7a057c029036a)) (q (w 0xfc42a383491052 0x5c55c87a3093a 0x1c3406a80f70886 0x19c216856f0bb2) (w 0x9c01481b50446 0xc92057c0af01a2 0x2bc014823912ca 0x1e9c10e41b58572))))) (q (q (q (q (w 0x6e600b83190d4e 0x1c3406880d5064a 0x8e41198a65004e 0x1c9415c8029015e) (w 0x1a404641b5836a 0x1e9c28584c9093a 0x9ec013870d002e 0x169c0998470811b)) (q (w 0x151c24684f90692 0xc9416d87a31566 0x35404687250372 0x1c34531844301a2) (w 0x8e41198a65004e 0x2bc014823d0f3e 0x1a12046c1b501ee 0x2ac064876b0802))) (q (q (w 0x15d414c80170d7e 0x8f401f401789f2 0x5c1dc403f8052 0x230c1818ab7162e) (w 0x20ec3d382790c5a 0x1e7c3cd80290f16 0x1bb41644017807e 0x8f40fe8493092e)) (q (w 0xb0c155403f8682 0x1e8c04687950157 0x23414c803f0f3e 0xd0447a86850052) (w 0x23443c58747002e 0x1e2c3a380170682 0xa411e8858802f 0x23d40558684807f)))) (q (q (q (w 0xfc3cf88d10f46 0x1e543a3878b0682 0xaac3ca403f811a 0x12cc53c40af811a) (w 0xca453281bb11de 0x8f400b81f31152 0x2be057879f0052 0x1e7c2008947162d)) (q (w 0x1a142788329047a 0x1d1c3c582b90586 0xfc00b808d0052 0x48c19240af815e) (w 0x299407bc2db01a3 0x8f411c82330932 0x1e8c01f808d0052 0x75c28f403f815e))) (q (q (w 0x2343c583290342 0xa6401f8a9f0052 0x5e05787a3002e 0x192014c4dd0be5) (w 0x53431a4017802e 0x1960868146807f 0x23601384d11541 0x155a057c1250b69)) (q (w 0x6d634381338a06 0x6d40dcc527002d 0xe2c3e581b58cfe 0xffc33e8673119a) (w 0x1f6c33741bb8cea 0xff41d2819e83af 0xffc33e8673119a 0xaac49684da83e7)))))))) (q (q (q (q (q (q (w 0x7cc341847b097a 0x1a042a182790c16 0x7ce1ff86870cfe 0x28dc629802713d5) (w 0xffc274844318ba 0x7cc3e583891046 0x19f433988cd0cea 0x19bc3ee82b6843b)) (q (w 0x314c11386810a56 0x87400b882300ce 0x1f2c1c484f90b2a 0x19cc466867503e6) (w 0x10d4478421d8cfa 0x184c10e86830242 0xd7434083ff09fa 0x19d40f987cb06fa))) (q (q (w 0x7ce2a186868243 0x1a0a090c3ff0242 0xe2c3e581e70376 0x23341ff86750242) (w 0x6d2090c67d0ce6 0x79c34141b587fe 0x19cc46683ff036a 0x1ef428b41b58cfa)) (q (w 0x149c00b85030a86 0x26a423c83ff0d0e 0x6ee33e8673119a 0x153c1e785790b79) (w 0xab428181f113e2 0x19ec33886670506 0x6ac2a384730c32 0x9e431685030a76)))) (q (q (q (w 0x187c28b8c790a8e 0x5c28184b504f2 0x151c0da8457093e 0x6ec34183ff0d0e) (w 0x1bc32141b58a4e 0x2d443dc80ef09e2 0x145c23c846d0692 0x13f415c861f0b9e)) (q (w 0x12d42a1838104f2 0x5c22186790a06 0xffc343852b0a62 0x6ee09081b50d02) (w 0x14e423c888d0d05 0x5a0f3c517025a 0x79c28181f18a52 0x18b430f83ff0d0e))) (q (q (w 0x79e0da868104f2 0x79c18484250cc9 0x19cc0dd866f119a 0xffc34385430cfa) (w 0x5c184857083cf 0x19f44fb868d0cca 0xffc34383fd0ce6 0x6ee0f381bb0cde)) (q (w 0x102096c5030259 0x4840f3c3a90a52 0x1a1c0998682843b 0x19fc10e801707fe) (w 0x95c57741338376 0xfa41d184ef04b6 0x11cc31685f50c32 0x150c25a850304f2))))) (q (q (q (q (w 0x19ec3338017086e 0x19bc0f386870cfe 0x6d434081210376 0xe042ad41e787fe) (w 0x19e427e84bb086e 0x14ac298819f002e 0x1a1c2a186810cfe 0x4cc0dd812107fa)) (q (w 0x4861ff81b503ce 0xe32099c52b002d 0x7242c241b5886e 0x94c12c822a83cf) (w 0x79c2ca861304b6 0x1bf210ec4f909fa 0x1d72115c64b00de 0x1c2a129c66300de))) (q (q (w 0xd9212bc683019a 0x33405342598006 0x40c18483ff1036 0x1e440c08bd50d46) (w 0x102c3ba824f0d02 0x13a412d87370886 0x9c3848205027a 0xa0e3cc87830e7e)) (q (w 0x1c841418543114d 0x2a2c54b4295840a 0x1e74029898316aa 0x15143cc82950a86) (w 0xaae2a1874a852b 0xb260b9816d00a9 0x32443ae814f1841 0x67c3af85430d52)))) (q (q (q (w 0x9241268055084e 0x107c1d283f709c6 0xaac16488cd084a 0x4841fe833b1306) (w 0x53e14a83ff0802 0x28340cfc9a10819 0x8c419442d5861e 0x260c16a80550492)) (q (w 0xf440f042d58676 0x14c40cb8c2d08f2 0x25443348b87086e 0x9c09e80531072) (w 0x236426980e503c3 0x9c05382950652 0x3960a782d50816 0x8142a285c107e9))) (q (q (w 0x53c16a8523004e 0x167c2b442dd81ca 0x110415880390546 0x1c2c341865f04ae) (w 0xe601387850e82 0xe9401c898303c1 0x72c0a98399084a 0x102c01380a7052a)) (q (w 0x39415c814f05aa 0x7f4138403997be 0x39429184070072 0xb742a2814f05aa) (w 0x804273828c8073 0x148c01c83270622 0x158c0a782d501ca 0x219a01cc14f05aa)))))) (q (q (q (q (q (w 0xcec4c180550492 0x53e2a2865e81cb 0x78612e82551109 0x7f601385450e15) (w 0x8062d285dd13d9 0x6141a980230bf1 0x2214326806b006e 0xaec15f825d132e)) (q (w 0x80415182a50572 0x724388871b019a 0x102c33740238302 0x1c7439b87190046) (w 0x1c7c266813d0e26 0xffc05340238392 0x93c1d58023006f 0x1c8c09e84e90886))) (q (q (w 0xe45b984cd0a8a 0xa540e48205004e 0xe62a287428047 0x110a035c0c90241) (w 0x150c38741858a56 0x1f443d48c108403 0x2ff214ac8d504e3 0x168c5c342bb88aa)) (q (w 0x20e458d8055049e 0x81401382b90512 0x92411382510046 0xf9a15fc3250486) (w 0x1ac05342d58a8a 0x163c2ac863d0542 0x53c013806d041e 0xc9415c828d0482)))) (q (q (q (w 0x2b340fe822704a2 0xa8615f833b0046 0x276a026c14b0099 0xa8419342bf8692) (w 0x2ebc27b84428543 0x102c1cd42dd849e 0xd062a2879285c3 0x1ec1ad8397157d)) (q (w 0x8c1a0862900ce 0x200a1a0c03903fa 0xca416a84b70572 0xe40fe833b17aa) (w 0x29c5be8341071e 0x2c29483ff0816 0xbdc4e88275000a 0x94410280270676))) (q (q (w 0x1fe21a0c2a10516 0x19421a9c28b17aa 0x9c036814b16fa 0x53c19d83ff0816) (w 0x91c1a983130562 0xcec01c862502da 0xd04113831f03f2 0xd06150828b0046)) (q (w 0x4f427482f704e9 0xd04150828b004e 0xa2c561805486a7 0xd4e1a983410542) (w 0xd4a100c0270401 0x2e1a1a9c3411262 0xaec09e82dd052a 0x92441c805516aa))))) (q (q (q (w 0xd4c113831f03f2 0xa2c0118205004e 0x291a14ac3410542 0x1fec2ac87d1125a) (w 0x96c17685b10b5e 0x9c58442a18302 0xa8456189f88577 0x9c15d813d05be)) (q (w 0xa8614783030046 0x2d2415dc5430f2d 0x2c6c12742dd81ba 0xc3c16e8053170e) (w 0xc7216ec0270622 0x2e82072c16901ca 0xc7e4548ac302ea 0x22a4194805301c9))) (w 0xe5863e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,107212048482320),(11,1982578),(17,128651517878315),(18,4722848400468722704410),(19,183),(20,72846525437937515333279914),(21,4908922549543367785345734207529010),(22,113812742455435),(23,127008760782983),(25,13893132430),(27,16711598166),(28,16107724929),(29,14362001441),(30,499769),(31,1288072925815160849),(32,133605294268622),(38,2176931999321182937105),(39,846770748727132299),(40,981884784526180375),(41,16712081577),(42,1116991675178483841),(43,981870486713802769),(45,1053956123936522411),(46,1292580925569687590),(47,846820508149536170097108508694),(48,4722830383870988599310),(49,11437526291493953937430),(50,1288079525166628878),(53,118207700983831),(62,74962293200719307370725518),(63,792729753027223687),(64,127007485730951),(70,6899658810847914573849),(71,8043483056851252797456),(72,2351232),(73,1540344881544355862),(74,136353267327054),(75,70370489188366),(76,1414234198319259698),(77,856757880895007686586643202067),(79,11745435801),(83,14362787926),(85,544997684231462937),(87,14020070494798304485403),(88,8633913992243559088167),(92,13651113095330943262770),(93,2028404386284037923462673126735878),(96,75264635322563962112106638),(98,1040455770481967273),(99,594277110037035987648226451535),(104,136904768422069),(107,614090803558139176332473483398),(108,64987511238522682488291475),(109,103365435662481),(110,1116996623987441793),(111,1053969321029198031),(112,103367400792108542871592982),(114,1085471425857552513),(115,117659959230615),(116,1026919683100868776),(118,16711540905),(119,1425454),(120,777497073694674804761036185626),(121,1040455772025577647),(123,16712007861),(128,16174825617),(138,707150362641645626),(142,68916815309192502525001883),(143,576523980329639962),(144,14429650968),(145,136904768463029),(147,579425459663930110096941596806),(148,932347389125427371),(149,481935193209544721),(150,544998784414605372),(151,9150638968851158327395),(153,1532018),(155,4722852930459380867114),(158,16712081522),(159,70370891874318),(160,10552519497145680920598),(161,157232310468622),(162,157232310435854),(163,157231907782670),(167,131951060066320),(172,873790146729820294),(173,873792345753075846),(174,8412526041763293757582),(175,124804368777350),(176,14905419600110310195234),(177,1116996073896181912),(178,873793445264703622),(179,873797843311214726),(186,107214464712872),(189,2089335797133173826439968242941962),(194,15705333947),(195,10847144907794660253702),(196,539804123670973337397513945110),(197,1288077326143430681),(198,1044962120163614886),(200,206716307136568),(201,968376736504135827),(202,265739867953274902),(203,16175153384),(205,120410416210059),(206,8523413684433464967302),(207,1117025214444257432),(208,8486322025807343861928),(210,7302553858654636807934968194465862),(211,1026934526239252625),(214,981897980947316763),(218,109412029935226482185691215),(220,1925234),(221,127008022659096),(222,1819518574713471015),(231,10994520702001000833034),(232,10994736874783114616842),(233,14905446625006609326090),(235,86445058975838579231752206),(238,9187564043226314358990),(239,1053962721006289067),(240,19109822904843713564198842739080888326),(241,1053944578930204810),(242,1053944579064422538),(243,2596413378661401611970153546113058),(248,1794162),(249,136349643448344),(253,74962293200719308108980295),(254,16107184182),(256,16644055094),(257,109412029908202684592807978),(260,104576326629737570555781146),(270,2596428236058747630983462391242786),(276,72846414752956829064896679),(277,927841588460568591),(280,132506856136873),(282,842269349196734606),(283,132506990272685),(290,1121528811386937489),(293,136905372278929),(295,9187564043226314096814),(297,1117005966950203407),(299,8855256894083166822423),(300,8523413693231168536715),(303,8486434621845811880075),(304,11289920813158069854226),(305,282270278373146871828672757766),(306,7785554027),(307,9150422830157999079576),(308,12618554831199376433222),(311,16175112367),(312,284758551638698822890219233322),(313,837769598330101906),(314,1089973376620331187),(315,1089971177462849682),(316,3383424),(321,9187532452599926579247),(323,9150566894760553275417),(326,131953811882113),(330,128654873993263),(331,71032878224385271357874344),(334,1693419988130267192),(336,40047739924865099325075843873480597551),(339,576519582752784426),(340,576510784042172430),(341,16644595841),(342,8121114732),(343,7018293144695921571928420030791706),(344,131951865372700),(345,10552519497145680920590),(346,539804123671144487382124445728),(347,16174686254),(349,136354877939814),(351,113808983547975),(354,124806315090073),(355,1089990971020664967),(356,136354811183233),(357,113259563843727),(358,12617949363),(359,12766128785990827458588),(360,11677589519),(361,125356943507627),(362,1080949682677489697),(363,1597518),(366,8892181926673592098918),(368,1121493075513974924),(371,9150639022733872717976),(377,8523413693780991590574),(378,1080977167783157775),(399,132503836164264),(413,16644964481),(421,122105197404643204591271965),(426,12027664488512367419398),(427,14430077048),(429,131955220815950),(432,1040455772629491847),(433,1040455773166362759),(434,8523413693231168536710),(435,8486470663288824971407),(436,70126220951337874474057905),(439,1612345298024734790),(441,1085496166949920910),(442,136905372786864),(445,8412566580757278351528),(447,2028466290842674116885172300431366),(450,101166815223965),(451,26297162157928486757777430),(455,127008962429102),(456,190221619183675),(459,8634058125027780444298),(462,8486484144393913065499),(463,3506304),(465,1612345298024603689),(469,8634112156672665083962),(471,1504245711217672206),(475,113812741644303),(482,16711491729),(483,188030850195478),(490,16107184240),(492,927827295346475041),(493,86447346507247450219020379),(495,104580127140965141401460814),(496,1932103070121582618),(497,172627285393437),(498,133055538421906),(499,1080949682677350433),(502,188022327492678),(503,188022327492630),(504,188022327394326),(505,1540278906820018198),(506,70126220807211690409509038),(507,136354072633434),(508,594280738806801738289658585130),(519,8486322008206566809616),(521,576519582283087951),(522,190221619183642),(523,190221619118106),(524,1558295504352788506),(525,1753174),(529,1026941124987076765),(531,136349106577424),(532,517963990765715482),(533,1558304301049831450),(535,10551929466763308433433),(536,2353044271366085089298874074783786),(537,7600900817820719300686),(540,194620672491619),(541,194621209362531),(542,7158178969948368552070),(543,1121529363692978356),(545,16242262243),(547,1666464917665529957),(549,837748700830187535),(559,1052357241145241328294950420550),(564,284753715123569972545816076314),(569,3440768),(574,70374851756058),(575,11745468573),(577,102265051111451),(578,1117025762320228430),(579,891425031574052344718489354278),(582,70374583222294),(583,1121523315976560841),(584,136905439895721),(586,576517382991372310),(588,1080992019110232232),(589,1117020816129196200),(590,70370891841550),(592,940939006663134092408526299162),(593,316944992623153177490748727310),(596,1771099121151471960081),(600,11745468558),(602,8121114680),(603,119859250954267),(604,96768433111086),(611,1116978477213294620),(612,576491542320398358),(614,136351925149754),(615,4722911466257004249113),(616,576527280541982745),(617,15906717868),(624,16175136941),(632,12349464721),(634,9150566931049268863003),(636,3539072),(637,3408000),(638,3473536),(640,1053928084376207393),(642,576493191252230170),(645,70370891874326),(646,62266394973584953698418714),(647,4722848401019082498074),(648,16645005492),(650,7708226811946639649682388093968432),(652,15302516878),(653,188572351741978),(655,9187505471139035340972),(656,4722884453457749270607),(658,981886985562406939),(667,1711434386572714091),(670,8634112154473641828406),(671,1558295504352665629),(672,4722884455657577693222),(676,14351864145614343323654),(677,576524531696156754),(678,14499438098204019736582),(679,14315123789751604543522),(680,14942159955973048975366),(681,15089733908562725388294),(682,34759975013187610843996182),(684,3449143),(686,174242186223778157641141144502577655824390),(687,3547451),(688,14942159963120948363279),(689,16711639221),(690,1288059731944095769),(691,1080983769819512859),(696,8121114684),(697,963869287847886934),(698,3547423),(699,576493741612089370),(701,1288061932712206361),(702,14647165200672710262850),(703,62129588420650),(706,2596396037224723877487777549729826),(707,1116996623987441784),(712,2213875024314650247182),(714,3547439),(715,576487143736950822),(716,4722830383871055749134),(718,75264524642111064458494120),(720,576493741612023834),(723,3547447),(724,1932087675817869326),(725,136901815607472),(730,208915330392124),(731,1035908187906162790),(732,4722884429816101527578),(733,16617114724944771795730637837180223498),(735,14942313105852063088706),(736,136904701403248),(737,62567150616897974707216422),(740,1612416773058781282),(741,1080944184179867760),(742,1080943082922696719),(744,3514703),(745,810742502202245148),(746,576490992228941846),(747,103372308252102325328609400),(748,3449175),(749,103915594293263),(750,3514711),(752,1288061930967343126),(753,70376865202232),(754,3514715),(755,1562799102436458525),(756,1116972981198831736),(757,62266542601580736218923030),(758,1053922586415644778),(761,8597218666330316988586),(762,3449191),(763,3481959),(767,86446239810705904330080278),(768,576510784042172438),(769,1859771),(770,576510782230208526),(771,1540278906014588953),(772,13893214343),(774,235851083202582),(776,4722884429266077171738),(777,3481963),(778,3383667),(779,69823804979453883109982376),(780,3449203),(781,9150269686871960772624),(782,1288077325875019802),(785,8560329705974331457736),(786,1080962878159519873),(789,3210003717241516040217),(791,235851083300886),(792,70374583222327),(793,9150666051479267565703),(794,1288072926284922897),(795,16174678125),(796,13893214406),(797,1288055334098878481),(798,1396163716999209010),(799,9187564043226314096808),(802,1026924630164873363),(804,1288061931168702478),(809,9150666051479267647654),(812,8523382168583599734931),(820,810742502202212376),(827,409872649758679065),(841,6862999539571422896186),(844,7342380665317805056038),(856,819735405792378934),(858,837749804301860922),(860,1558308699096408090),(862,927821796849270862),(863,78623671582742),(864,1612416766616059942),(865,981864992377716826),(868,1540294300586926150),(870,1035948325181448397),(872,1026923531190263961),(874,1085495615851724975),(876,188022327492633),(878,1085495068847571138),(880,435807790605207213669982879766),(881,576508584750481434),(882,517946396431851545),(883,1932092074401251350),(884,1040445325121503367),(885,391851652635893774),(887,4722884455656772526159),(888,265739867751890958),(890,1288072927291588630),(895,199027308986435),(923,136904500273346),(944,4722848418063392088143),(978,102816082534545),(981,1288079525166710806),(986,1035947773545725979),(987,4722776342875020197913),(988,1504245711217672239),(997,127008023109834),(998,74962256293719262832951494),(1000,11142297321521979711530),(1003,11585037196439035723823),(1004,13892698183),(1005,1288079525166710798),(1006,11142315338119512449038),(1014,963850593868234838),(1015,15369183352),(1018,3416379),(1021,3481903),(1024,968382784086392978),(1030,1040432131183337622),(1031,3416445),(1032,3514655),(1034,14430003350),(1035,132503769120943),(1036,1507377),(1038,3416411),(1040,837768498281513018),(1041,127008023109774),(1042,2914918868503589240846),(1046,131951596937240),(1050,1035945575462789254),(1052,1085467577835462710),(1053,15302484168),(1054,125358218739910),(1058,8929260079443331440723),(1059,15503745190),(1065,1035930179346415643),(1070,12349472829),(1071,16174678121),(1077,113812742463623),(1079,8486484158686758821927),(1081,851282596570955932),(1083,125359023997081),(1087,16624574905800796888285198),(1088,1080983767000760399),(1090,2170465435547780508135207559380998),(1093,11142315338119445266446),(1097,1630414672786972770),(1100,113810661818503),(1102,1053944579265749130),(1108,1482928),(1109,13208332681418425950255),(1111,13651108582383788974135),(1112,118211393175753),(1114,103915594293390),(1115,96218677321870),(1116,11585073225236054728730),(1118,3416427),(1120,132506990731465),(1121,208914793455676),(1123,125359024046274),(1124,118211594215559),(1126,125358755643586),(1128,136904500150466),(1129,136353804820632),(1133,932341891634348167),(1135,129207314800838),(1136,96218677125262),(1141,1053962173465329862),(1144,1630365194696540234),(1145,2028466291749516060052333485178886),(1146,125358017364121),(1147,1558304301049831453),(1151,1040449725517127830),(1158,12349415569),(1186,1058472370632253645),(1190,190221619118139),(1193,1288072926284955665),(1195,132506856513737),(1206,1540153),(1207,1080963975791370294),(1210,13893156939),(1211,16175161517),(1213,7158129430352400441490),(1215,1080965077316993168),(1216,1507389),(1217,16174768301),(1221,14351864157160289263626),(1226,16175136913),(1228,9150666051479267508390),(1234,8560329705972183711912),(1236,132506923630797),(1239,16711549081),(1241,125908511481958),(1242,126458200187082),(1244,127007486197961),(1246,13208413748962376736809),(1247,1288077325875019790),(1252,127006881923177),(1253,132506856521931),(1257,15906242733),(1259,1974445),(1262,132506990731433),(1263,792729753094307879),(1267,1040449725315375251),(1270,1540294300586926102),(1271,13208386729564038815782),(1273,15089733922307694616582),(1275,125357748928669),(1277,1666398390298886226),(1278,932356186829086859),(1279,8486322025257252274310),(1280,8633913992245169733770),(1281,9187564045425740382402),(1283,132506923172011),(1284,11812544665),(1285,11342651537),(1286,12617949337),(1287,12147990681),(1289,125357345972377),(1290,12349513885),(1291,1085480221950541969),(1294,851283146125410358),(1297,8633913992795529773222),(1298,1103514961828012178),(1304,7158124910807975280774),(1305,32340979549718945017839630),(1307,1040455773166624934),(1309,599232499111764944048062873734),(1310,129207314800782),(1315,11437499272096421175334),(1316,1010267275345448851108805279782),(1321,113259361722383),(1323,576504186167099414),(1324,188022327492663),(1326,1080966175620202523),(1328,163425616307353245215308726278),(1331,1026919682966675591),(1334,128106460790951),(1335,8412526042313250930856),(1336,56826413423925238221193362),(1339,1094503917571063974),(1340,101716571013289),(1341,127008760971335),(1343,136355080093864),(1344,1080977172750008378),(1345,1035929631335964806),(1347,125358755561629),(1349,1121524962492252266),(1352,1089950282781990928),(1355,12550865077),(1356,68915671597550781978534031),(1357,851283146326794409),(1361,1040455770549117063),(1363,1062978720112394410),(1364,1053944579802652841),(1367,136905372336297),(1369,136355549880488),(1371,12617900177),(1372,1121523315976298665),(1382,16711647385),(1383,136901748301977),(1384,837769596718465051),(1385,819754100107386934),(1386,927841582420713487),(1391,16175112368),(1399,247605237042488134778759692312),(1407,1116991675178483832),(1411,13355924648408021327914),(1418,9150675030637351862389),(1421,124806650757288),(1424,1026919682631073959),(1426,102816686661805),(1427,916150591401302634678472015922),(1429,1116992770998689846),(1432,1085463728873414798),(1441,16175169705),(1444,16175128745),(1445,127005338452137),(1446,66195846802871445708161179),(1447,11437499272096421175318),(1450,1053941280395296874),(1451,1026919682631098536),(1452,927840490828922958),(1459,1974501),(1460,8486484121854260568154),(1464,117657945169943),(1465,8633913996085943459883),(1466,16175169709),(1467,70729023428980979902242951),(1470,117659959230487),(1471,8486186851289478258711),(1473,810742502202146832),(1475,1035926881885814886),(1479,1396163716999208998),(1481,83568722632727),(1484,14351864159359312551942),(1485,12550774929),(1488,16174825648),(1491,85772108693537),(1493,1914089222441812010),(1498,8892366571509669814442),(1501,1396207697397170198),(1502,13577348635934730281008),(1506,136903560445975),(1508,932341341543014539),(1514,136904500068509),(1517,932341341542989959),(1518,1558308699096408093),(1519,98967925956720),(1524,1080983767806246939),(1530,206716776947813),(1531,981902378725490711),(1536,127006680727726),(1538,13208332681419566997542),(1540,1080992567254687822),(1541,1080962878159519856),(1542,111829881506892948957519927),(1544,108203104088588605979025455),(1549,94909827478753528008081455),(1555,927843781712404495),(1558,981883686357368922),(1560,1117012566838542363),(1563,1053939631262097546),(1572,981888633891168346),(1582,9150666051479267893455),(1587,136351992184938),(1588,8043708259918338547727),(1600,16174743725),(1606,1288079523153321998),(1610,981868291314892833)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577496 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28243cb82a10e4d 0x2d242a1832900a6 0xc9c0728313063e 0xc6402686a081cb) (w 0x2e1c16d871f064a 0x39411382430492 0x13a4221824f0046 0xa861028027027a)) (q (w 0x9245c382db152e 0x110c127840f0486 0x814013813d09d2 0x1a3a18fc0e5049a) (w 0xc3c18c86f7009a 0x60441c82db064a 0x934113840f063e 0x110c127802301ca))) (q (q (w 0x814013813d09d2 0xd241d986fc809b 0x1194380837d0702 0x1c1c29e87370956) (w 0x9c38286fb0e12 0x2a5c390431f827a 0xa0e5aa8a8b0506 0x158c5ac8b071859)) (q (w 0x14d421843418a62 0xecc1a080f71042 0x119423c837d0692 0x10dc13884ab094e) (w 0x17d42c688bd027a 0xc92138c20d0b1e 0x196c16d82a105ba 0xc7c1418271170e)))) (q (q (q (w 0x16342c788bd0bea 0x110c127804d041a 0x814013813d09d2 0x89c121824909aa) (w 0x13601180e5049a 0xd2461b80030339 0xe0407c83af0602 0x1e72001c0270856)) (q (w 0x1744001420d8a86 0x83c2c68593103a 0x103430b809500e2 0x834213802712ae) (w 0x2834011824d044e 0xfdc295844300aa 0x90c12480dd0a62 0x13414a820501ca))) (q (q (w 0x11940fd80948007 0x163c45e85f5160e 0x6043e884370b1a 0x5c1fb80030576) (w 0x89c011852b0a62 0x134106820101ca 0x92453f81968007 0x10aa0cbc04d01ca)) (q (w 0x231c4fb83f709ea 0x83c2c6881d0556 0xb24011822700e2 0x39412684270486) (w 0x13400184cd041a 0x28ca011c19712ae 0x13d403382d91302 0x27dc28c80df11a6))))) (q (q (q (q (w 0x8c04a8347118e 0xc266819712ae 0xaac1648055041a 0x89c1248243009a) (w 0x1514391400381ca 0x1362a287988047 0x1c60a783c307a9 0x1dda001c00307a9)) (q (w 0x151412b40958a8a 0x7fc17040df804e 0x65e15f846481cb 0x1892001c5450005) (w 0x7ee0b9816d02e2 0x3341a683d1070d 0x96c0c083ff014e 0x1cc400b873b05ae))) (q (q (w 0x14b4293819d0e26 0xccc37d86730a5e 0x81401383390012 0x18342d241ff8006) (w 0x3340c0834d054a 0x1052106c027014e 0x27dc350839d0bce 0x1dfc3b98845080e)) (q (w 0x2f5429f869684af 0x1d4c2d283d10bca 0x60410682a50e9e 0x14b4066825b04ae) (w 0x29c0018527002e 0x40c214420d804e 0x1c1c1a68bd50d1e 0x83438286fd0e02)))) (q (q (q (w 0xc29380170a5a 0x1a42106c027014e 0x1c641e88bd50cee 0x7fc106871d0dee) (w 0x149c00b852d0a5e 0x83601380a70006 0x9c244838f1405 0x234212bc003040a)) (q (w 0xc106894516ce 0x8361ff81ff04ae 0xc0c17781030561 0x177c192855f17aa) (w 0x7ec2aa89ed0572 0x37c04a81fd04b6 0x83401183ff014e 0x14bc2968527002e))) (q (q (w 0x37e0ff8003004e 0x1994081830908d1 0x19b42978bd50cde 0x19f439b867907a2) (w 0x4f40138121014e 0x20b406f81ff0006 0x1b9401140df81be 0x3240a684a8827b)) (q (w 0x89c19d824d084e 0x37c10081f31152 0x83626e8ba083ff 0x81401384ad134a) (w 0x60415d80030556 0x95e06f81ff0402 0xaac37289f70d51 0x7cc100817301be)))))) (q (q (q (q (q (w 0x122c29784cd01be 0x60415d8527002e 0x137c06f80030402 0xcec0ff854304ae) (w 0x25dc02a41f381be 0x37c00181f30676 0x7cc1248ba083e7 0x37e06f82ab0676)) (q (w 0x260c06e8a0d00a9 0xf4420080a681bb 0x22e42d985e5082a 0xc0c27a8527002e) (w 0x8040138a0d141e 0xfdc4ee80dd099a 0xc155833b10ee 0xcec4ee805501be))) (q (q (w 0xb2206ec33b16ea 0x132c47a41f382e2 0x37c0f9833b01ba 0x23d206ec0030556) (w 0x92450441f383e6 0x126c4d481f283ff 0x37400182ab0812 0x102c06f833b03fe)) (q (w 0x1ec032400381be 0x1ae0358b7080cb 0x3761ff89ed014d 0x2d0a06fc6d509c9) (w 0x8f415584e5041a 0x7ce00180ef0676 0xcec11e89d300a9 0x8dc0f9800301de)))) (q (q (q (w 0xcec11e88a900aa 0x1560f9800301de 0x3bc11e823b00e1 0x2ed2038c35b0006) (w 0xc077823d004e 0x3bc11e805506ea 0x3f437041f38006 0xc4415882d50046)) (q (w 0xae4146806b08fe 0x3bc1948327135e 0x7cc0fe80550006 0xa3406880548403) (w 0x8e40f982330c4a 0x34600180ef0402 0x8640f983bb00e1 0x29b4100800301de))) (q (q (w 0x2a5a038c0d1004e 0x7cc1198625051a 0xc07782010472 0x7f400b813d01a3) (w 0x285209ec1f3105a 0x7cc1198625051a 0xc07782010472 0xc0c566813c841b)) (q (w 0x19242b687f51172 0x52c038822500ce 0x7f4100823b029e 0x8c10682b101fa) (w 0x1540f9801701a2 0xd6a068c00301de 0x29dc02686390256 0x20b405386eb0692))))) (q (q (q (q (w 0x25420583ff11a2 0x89403380d10a52 0xe402a802700e2 0x834158814b03f6) (w 0x3bc100823b029e 0x189201cc1f30006 0x101c24c82330246 0x3bc100823900aa)) (q (w 0xc940f980390006 0x3bc1008233051a 0x147a01cc1f30006 0x154194832703ea) (w 0x3bc11e8adf0072 0x18ac011404d8006 0x7d416940238562 0x7ec194828d05b6))) (q (q (w 0xc64187802280e3 0x29c01c81bf0606 0x154205882d004e 0x15402680708047) (w 0x8c192404d8072 0xa3401c823916ae 0x1541ff81fb0466 0xc077804d047a)) (q (w 0x27f2011c0910007 0x279c1ae85e900b2 0x8940ec85e88073 0x1504633404d8326) (w 0xc05a83fb0692 0x27f434c879c80ab 0x1542f480590a5e 0x14ac00b804d02ee)))) (q (q (q (w 0xe600180390f2e 0x20d2026c06713fd 0x27fc1dd83970072 0xe7c408814300ce) (w 0x2c00280f90a5e 0xc22b8119015a 0x1a1c0d386628017 0x1aa43c781490296)) (q (w 0x2e087800b0073 0x20343b686e30e1d 0xe4005879713ce 0x3e405680b3021e) (w 0xd4435400b8006 0xc35f403997b6 0x1e3c0058a9880ab 0x22dc5e480870bd2))) (q (q (w 0x25d44784059843e 0x150427e83490c26 0x13943ce87a1086e 0x8640d887970a5e) (w 0x5c02c8177031e 0x16600188b70a56 0x2c9457f40718b0e 0x164038830104d6)) (q (w 0x8cc36840718016 0x9b41358aff05c6 0x161c18040918f1e 0x2c02c80710122) (w 0xe601c85e88017 0xc04285c30f2d 0xe7c2ee83ec80b3 0xd241ae876d07a2))))))) (q (q (q (q (q (q (w 0x8940bb80590776 0x5c3ce8039010a 0x14c4295852f0ef6 0x104a005c0030016) (w 0xdbc2be40398006 0x73c530858906a2 0x11cc2fa8381054e 0x12421540598006)) (q (w 0xe41eb83cf00b2 0x184c25284c10986 0xe7c27e82a70bca 0x14c421b877b0702) (w 0x14ac00b852f0f3a 0xb943c687490f2e 0xc005875d040a 0xc03d813e80b3))) (q (q (w 0xc063879880e3 0x25611e80de8123 0x54c0aa815110fd 0xf44281854a8167) (w 0xe0c20c40c78006 0x41c04d40d18216 0x96c10585d48137 0x1caa06fc0030c22)) (q (w 0x13fc00b412380f6 0x4f627484428257 0xf9209fc4e904ed 0xc28e414f89d2) (w 0x63e001851682ab 0x14e20c9c00309b5 0x13a429941a78006 0x73e27482748363)))) (q (q (q (w 0x13220f9c0030939 0xc26741fb8006 0x806001863083fb 0x13e2106c00304f1) (w 0xc23942198006 0x95e00184fa846f 0x13f2136c003073d 0xc28242718006)) (q (w 0x9de001850a84eb 0x28ea13cc0030a41 0xc2a0428389d2 0xa562748a90851b) (w 0x1242150c4e91629 0xc2bb42ab89d2 0xaee00184a08563 0x165a15fc0030b09))) (q (q (w 0xc5fa42c98006 0xb76001859885ab 0x1682170c00314ad 0xc2dc431f8006) (w 0xd062748b268677 0x17aa1a3c0030bc5 0xc30043538006 0xb1e27482c686b7)) (q (w 0x18200bc041002d 0xc23e40418006 0x626001818880c3 0x12121b7c00307f1) (w 0xc08f438389d2 0xe1e2748a24823f 0x1eda1c4c0030c21 0xc24a438d8006))))) (q (q (q (q (w 0xe5e00186ee872b 0xa9a1cdc0030c09 0xc09b42a78006 0x25e0018096826f) (w 0x10fa1cec0030919 0xc286439f89d2 0x960018024874b 0xaa21e7c00309a1)) (q (w 0xc15a42a98006 0xf4e001850e856b 0x128a1eac0030ab9 0xc01543d78006) (w 0x13a4223402b89d2 0xfa627485d687cb 0x2321f6c0030ec1 0xc28a408d8006))) (q (q (w 0x79e00181e687ef 0x8da001c0030439 0xf84136421d8ab2 0xfe642f829c87c3) (w 0x40c18482bb05e1 0xaee12d81fa8207 0x103e13884371755 0x129a209c7550eae)) (q (w 0x9c4309813716d2 0x12cc0fb84d2882b 0x109606a82a483ef 0xa3438f442784b6) (w 0x184c13844298e42 0x10b62ee826c8857 0xf4413685dd14b1 0x10fe03c81468863)))) (q (q (q (w 0x1c3c25a803d0ae1 0x178437b444187fe 0x1a3c205866d0a62 0x17744f687011022) (w 0x2f1422080a704da 0xc3457744438882 0x1c0c06585b50616 0x6ac316868f0d5e)) (q (w 0x2cac106861f031e 0x1c3c25a8441014e 0x23437b430b8886 0x2044347866d0316) (w 0x27b4221870f1656 0x29c13685dd0616 0xd2c2da408d8882 0x23447a83990b7e))) (q (q (w 0xe741f7836d079a 0x12d40c781ab0616 0x1774221870f1656 0x834136861f0c5a) (w 0x1c0c3478441014e 0x1bec38286f90d5e 0x20e426b870a811b 0xc0c18c81a70652)) (q (w 0x187c316818f064a 0x140c25a820d0572 0x2f54387418b811a 0x23437d87050316) (w 0x62e21689ec811b 0x2872078c1b901e1 0x13c436d80f1121a 0x157c07f808d064a)))))) (q (q (q (q (q (w 0x1c1443b87010432 0x524336814b0c96 0x272078c6fb0d1e 0x3c416c80f515a6) (w 0x19b432588f5074e 0x1bec38281490296 0x1bec50940f18d1e 0x58a07ac0f10e0a)) (q (w 0xde4569809d0262 0x1bec38289f7080e 0x192a04ec0f501e2 0x3d4336809d029a) (w 0x1c3c15c84b4813b 0x3c418c832505b6 0x22a404e4131813a 0x10d45b9857e834f))) (q (q (w 0x1c241e4812b0266 0x9b42ee81b90db2 0x1bec3828a87014e 0xc9414982890262) (w 0x1b6c0d3824d0e16 0xc640a6864b156e 0x3c404e80f50cda 0x3bc3d286f6813b)) (q (w 0x274065842f0f56 0x32e13688110cda 0xeec0338b7d03e5 0x29c04e80cb0dfa) (w 0x103421083710e02 0x1c145098a8717aa 0x19c04940cb8df6 0x27413681f30bba)))) (q (q (q (w 0x1c1454380a716fa 0x2340f840f18df6 0x1c1450980f081eb 0x32c11540f18df6) (w 0x3c437b809d0fb6 0x32c07a87008197 0x8e04681330046 0x9da065c06d05b9)) (q (w 0x604164413181aa 0xa2606f8096834f 0x7ec0c5825b0e31 0xf4428d89ec8527) (w 0x5e411682108617 0x4e609c898b0a9e 0x6f621c81bd09dd 0x188a116c28b039d))) (q (q (w 0x8da145c34308a2 0x113c145430d8c32 0xd0e373826c8517 0xd2e461880f04ad) (w 0xd5a1bcc4bd081d 0x8bc0654345868a 0xf8c210869e8197 0x1c7412d82190abe)) (q (w 0x9c382853103e2 0x26cc0be854e845f 0xc140e687631316 0xa7c31e81fb060e) (w 0x1b1422282b104ea 0x8642d387050e66 0x8bc3b8810d004e 0x4ac1e4839082fb))))) (q (q (q (q (w 0x1dc422a844f04a2 0xe4612b881d045e 0xe44158803d02f9 0x1dc4172810d0362) (w 0x3720bec49f045e 0x1e3c1a287ef16fa 0x5f438e8133055a 0x1dc401382370bb2)) (q (w 0x2d9c3c384bd045e 0xc0c4b6829c82fb 0x5cc0dc833b0542 0x1c74382817102da) (w 0x83430f878f0a5e 0x26cc1a2847b004e 0x1e1c08f876307fe 0x1c7408681b916ce))) (q (q (w 0x1dc40be87830a5e 0x27bc0f8417d845e 0x6c601387050302 0xf54117c40100d5) (w 0x1c1439986c506a2 0x3bc0be875300f6 0x9c1c78b87093e 0x1d8c0b9816d02e2)) (q (w 0x2e1c0be8753069a 0x5b40b88027071e 0x139c3c3434582e6 0x114c228846309b2) (w 0x89c0c082370bea 0x1d4c03d870505ba 0xe4601380ef02fa 0xe441a2852d0ee1)))) (q (q (q (w 0x5b40b9838f170e 0x13ba1a2c02702e2 0x120422c82a103c2 0x5b40b981b103e2) (w 0x1c14399844502e2 0x9c11b86190bea 0x1e3c0be875306a2 0xc4c19341b187fe)) (q (w 0x1dc447b869f03c3 0x89c3b1871d0362 0xf5c02083911116 0x1ec382818105ba) (w 0x95c40e82190b2a 0x5f43a9802701de 0x1dfa0d8c3450f06 0x114422781b1134a))) (q (q (w 0xb8a0d8c02702da 0xf0c5c184f10802 0x5b40b9826f0f0e 0x5f43a9802702e2) (w 0xa2a0d8c3ff0362 0x1c12137c1b102fa 0x9bc5c3834d0402 0x5b40b981710ae6)) (q (w 0x5f40d880270ea6 0x5b447a8ba682db 0x5ce3ec83f282e3 0x9da02ac0550775) (w 0x18ec32e417d896e 0x9be52e82768363 0xa2e380835b0ded 0xa860778a53012d)))))))) (q (q (q (q (q (q (q (w 0x20f21a2c16d150d 0x5b43e6435182da 0xe460b688d0871f 0x421ccc16d11e9) (w 0x5b4006401182da 0x1e0b68006801b 0x3a21d3c16d0845 0x5b453340e982da)) (q (w 0xf360b6883a8793 0x29ba1eac16d1531 0x5b41bd43d782da 0xf8e0b68a1286f7) (w 0x4721f7c16d17a9 0x5b45ab411d82da 0x108e0b688c6880f 0x572217c16d13ed))) (q (q (w 0x5b428f415d82da 0x110e0b688cc8883 0x2c82169c16d05a5 0x5b436e444582da) (w 0x113e0b68518888f 0x1672228c16d0da1 0x5b4322445382da 0x11660b6887688ab)) (q (w 0x18a0b6c16d0e6d 0x2aa41eb4063819a 0xfda22dc8a90652 0xca419282270606) (w 0x10ac47843f78572 0x6160c286168857 0x61439680d5078d 0xcb419587b90e52)))) (q (q (q (w 0x27ea0c2c2050532 0x1c421e3c32f0662 0x17442ee81c9030a 0xcb45a4826d054e) (w 0xfe20c2c49f0662 0xdec40b861f0572 0xf1c36f8615047a 0x4cc5a481850a06)) (q (w 0x4cc09e863e830b 0x1d2424f8b490532 0x7241534185830a 0x1c44198832d01de) (w 0x22f431b86fe8393 0x72411e849f04ae 0x11fc22d4185830a 0xcbc19888ae8393))) (q (q (w 0xf1e2978710865f 0xfe60c2852f0e79 0x6160c281b90e79 0x614186c30d065d) (w 0x6141fc8710830b 0xf1c18681b8830b 0x9c42fa845e861b 0xcc4196832b046e)) (q (w 0xc3439e81850e72 0xc34215873c830b 0x6143a08331065a 0x61401386f8830b) (w 0x1af451882d0830b 0x281c01442d180ce 0xa5a014c4e309ca 0x804053429782d2))))) (q (q (q (q (w 0x552186c34906ba 0x3014363432b88f6 0x16ea196c15102ae 0x101462e432f830a) (w 0xf1e013870a8663 0xac21fcc2770192 0x1c8c07c825b0612 0x1c2c08886a50232)) (q (w 0xf9a088c1f1004e 0x10ae210830988b2 0x73a137c30904dd 0x9c0f8822d059a) (w 0x8b621581f2839f 0x1076033841d0771 0x35420e80130459 0xf743b480270e16))) (q (q (w 0x1e1436781e6845b 0x1c2c12d81850e46 0x1e640f880ef004e 0x7c20f3c7230a5a) (w 0x1a0c06487230576 0x8b40e780b7017a 0x3b4605441d8222 0xae416187a1070a)) (q (w 0x2fc05e8683083a 0x73c1168111016e 0x100c1d340b783ce 0x1a0c07382c30f42) (w 0x2fe05b82990026 0x2fc192809f08a9 0x30c15d81e70572 0x2de39181f1016e)))) (q (q (q (w 0x192205fca5d07f1 0x9d440881bf009a 0x3540ca404d84da 0x4f402683310ed2) (w 0x1c8c12d82990a5a 0x297405f86830d4a 0x4c00280b70612 0x14c41e381e703e2)) (q (w 0x2de29881ce809b 0x9ba05fc52d0279 0x9c38580d50842 0x39e3b485310026) (w 0xc820e7c30305d9 0x1a9204cc21f0132 0x2044341857b068a 0x2ada0f3c70b04da))) (q (q (w 0xac432f80ef0606 0xc2452e895300e2 0x96c0f380d9017a 0x9b440880270e16) (w 0x1343ac81110026 0x2dc0f885310e46 0x18a026c0e707ba 0x11d43c940b78302)) (q (w 0x5dc23c834908ba 0xb0c03181550c0e 0xd141f787690f42 0x9b430f85a70bba) (w 0x2f6009820d0432 0x1a0a06cc4010ed1 0xf1c00980bd07c6 0x39e17a8096817b)))))) (q (q (q (q (q (w 0x1d62088c3490c71 0xd241da8417075a 0x9b410080670bca 0x35420483cd012e) (w 0x1ddc06c80270e16 0x36602680bd17d2 0x1a0a0aac06b04ed 0x2fa406c83e707f2)) (q (w 0x2212026c0bd009a 0x6142a840bd830a 0x79e0c2855281b3 0x1532116c1850a91) (w 0x6144f9426f830a 0xaee0c28a6084eb 0xafa0bdc18502f5 0x6142b042bf830a))) (q (q (w 0xc260c2898a85eb 0x2e6205dc1850175 0x6141314385830a 0x60c2800084c7) (w 0x4e2001c1850005 0x9c0b14139830a 0x6165bb8a2282c7 0x622133c02704cd)) (q (w 0x53c47f418985ca 0xba6174820e874f 0xc72016c3590059 0x8ec55b88a90392) (w 0x3c016842286b3 0x107c0b8402d8336 0xe4c4da419b8842 0x3c21188b1005a)))) (q (q (q (w 0x3540f9402d8726 0xeb612e82a48727 0x2c1c25281ed0575 0x13ac31741ed8702) (w 0x3341e781fb04da 0xc242a740cd8586 0xbb402482ee8577 0x1d74161867485df)) (q (w 0xf76116854e878f 0x283c23f809f1705 0xc6c18c8b8287f3 0x100e0ed819c8637) (w 0x14442e084bd026d 0xcc13986bd0256 0x17b4361821b02de 0x7c40ce847703c6))) (q (q (w 0xcdc0af81bf0372 0x106a095c15b0666 0xa9406180d5102a 0x1ad412d82370ab2) (w 0x56c199847702ee 0x9c37d413782be 0x4de0ad813703c7 0x4ac07981b903c9)) (q (w 0x56c199815f026e 0x38a09bc5310257 0x102640a82738802 0x1af41cb841d8fda) (w 0x11dc2f6821b0776 0x1b0c1998403033a 0x4ac0138133026e 0x3ba095c15f02b6))))) (q (q (q (q (w 0x80c36141378246 0x86e29785310bda 0x1d0a09bc3a9026d 0x1040f1440389c6) (w 0x192215c03300ce 0x10437d82830186 0x79429686c3026e 0x10ac35e821b0d6a)) (q (w 0x9b413888110c26 0x16dc077815b037e 0x4cc0f241378256 0x56a09bc1370372) (w 0xde420141e585ae 0xa6406a841c8437 0x13c454182228507 0x4ac201c0270476))) (q (q (w 0x56c037864f026e 0x86a09bc06703ca 0x7dc29685ed113a 0x16dc0ad81bf03e2) (w 0x9b210dc5310256 0x4ca20ec34d0b52 0xe040df82a7086e 0x17b40f2812b0b6e)) (q (w 0x4ae10d86c30a5e 0x1ac40868283028d 0x204409586b5004e 0x4dc10d86c304da) (w 0x324170412b82b6 0x56e1268266826f 0x7ea0f2c503079d 0xf612d833b007a)))) (q (q (q (w 0x165418281c70271 0xa2410c833b0712 0xcea09cc027013a 0x9c04e8139060e) (w 0x8b4226854e8273 0x96c0e081c709de 0x79439341c782a6 0x9243e58a7e83cb)) (q (w 0xff41ff8447079a 0x86e1d482d71742 0x392116c33f06ad 0x8ec18e826702d2) (w 0xd142788ab7051e 0x52454d85d281cb 0xa3c09080e51736 0x5a61a284f1156e))) (q (q (w 0x4ac2898a7905c5 0x240078013045a 0x13c455b828f02d2 0x5343274169804e) (w 0x4342108654845b 0x88c0df80670b22 0xc4c3268303043e 0xc6c11c8329035e)) (q (w 0x4841168344835f 0x5a60b4821f974e 0x1022116c2f502c1 0x9c1a280090026) (w 0xe140e0854e8507 0x27412d8139057e 0x131c0dc4139804e 0xafe14181210292))))))) (q (q (q (q (q (q (w 0x131c00181330d21 0x3bc34e8689013a 0x524351802702d2 0xffc14182bf0242) (w 0x93450b844282d3 0x52434a816907ce 0x5a610f81210506 0x1a9210fc26f0b89)) (q (w 0x10040b44283898e 0xa24613809682d3 0xc1604180ee857f 0xeea11fc23f01dd) (w 0x206416e4307861a 0x7de0fb84e28637 0x169c03380b10549 0xa32058c21903e6))) (q (q (w 0xa9a18ec01b003a 0x3ba025c0490096 0x18cc07741d583aa 0xd5e3138190867f) (w 0xa5a02fc18b00bd 0x160a14bc0270466 0x9621c2c18701b2 0x1c0212cc0b102ee)) (q (w 0x1a3a1e6c709072e 0xf9e011870117ba 0xff60a981510425 0xd92204c0230d1d) (w 0x1c1b2442b888a 0xabe30e82ae8887 0x3ba02ec05d137d 0x19438f44478442)))) (q (q (q (w 0xb543c640658ee6 0x113608588f285ab 0x166a22ac0030ee9 0x28da130c26105ea) (w 0x18e447542f582b2 0x3641a786c888b7 0x26c06884390bde 0x17742f28397018e)) (q (w 0x1c9c10c826d0aea 0x31e1e886b30e2a 0x3460e880d90b15 0xa92079c0f301dd) (w 0xd141a941d185d6 0x1176210828285d7 0x2d3a20ac4150825 0x100420d445f80d6))) (q (q (w 0x1196408814288c7 0x1f2233c3e30d21 0x19c0a3407d86e6 0x51e1a483eb0776) (w 0xd3420e841107e5 0x205420280e2869b 0x1b2a1b9c0090026 0x55e0a981570afe)) (q (w 0x6ec22f838d050d 0xa1e11b85590802 0x100414381e50375 0x2d3c15c84f083cb) (w 0xa1e11b85590312 0xa1c1f5c18b0e31 0x106c06a85ff01de 0x234136881103ca))))) (q (q (q (q (w 0x1cc41a241e5804e 0x5a1c6c38d07e7 0x624326401783ca 0x3bc23f841186b2) (w 0x12dc0d685ff0c6a 0x35413682771022 0x7940dc80170836 0x14941f08708802f)) (q (w 0x5c20ec7010dfa 0x5e01381e50372 0x7960d181510709 0xae407784f10c35) (w 0x1ac22f8137007e 0x9b440884010376 0x117a01fc2370ab2 0x156401f8401078e))) (q (q (w 0x1164072403f846e 0x7cc077806f0c9a 0x1ac38a871305d6 0xfe00b803f0802) (w 0x48c1708459078d 0x68c1378581030e 0x41421381510036 0x7cc13b85590086)) (q (w 0x35412d81fb046e 0x1164066866e826f 0x4dc3938713019b 0x5c22b803f0836) (w 0x5c0f88027011a 0xfe2108352802f 0x8c34780fd00e1 0xfba09bc6fd0dee)))) (q (q (q (w 0x17fc07782870e26 0xffc20d80d50282 0x61e00b826d1022 0x61c0d1c0270119) (w 0x18d42588410830f 0x17fc03381ad01de 0x106c06a89bf0c3a 0x5c136881107fe)) (q (w 0x1a5a0ddc1870372 0x1a42137c7570206 0x6ec20e428791ee 0x61e01381870372) (w 0xffc00b41bb83e2 0x48c1f7835285d7 0x96c12c8426870b 0x106c06a82370ab2))) (q (q (w 0x12c41ac4259827a 0x96438a86350c9a 0x19c1c280ef0a5a 0xbac20d80d5137e) (w 0x61c00b826d1022 0x9c0dd808d0376 0x61e1fc8642802f 0x2d3c08281e50549)) (q (w 0xd1415941bb84b6 0x19c40a826d1022 0x30c06a841b1046 0x57c17a41e5802e) (w 0xbc46f813c84b3 0x794016865904b2 0x106c1ae88151046 0x79600b80c301aa)))))) (q (q (q (q (q (w 0x19c41180930835 0x5c13681f30bba 0xd7402a409383ca 0x796033844e80ab) (w 0x19c183425983e6 0x19c0eb80508567 0x32420d8823080a 0xcc1f7405181aa)) (q (w 0x24e04981a283af 0x6e434781030e11 0x157c0f8870101e2 0x9b410c862d0bca) (w 0x1bdc0498017041a 0x24c0f840f1804e 0x5dc4e4834685d7 0x19e403182c3061a))) (q (q (w 0x9dc2ac84b707c6 0xd6c398877b046e 0x35401382eb002e 0x98a17ac0f10836) (w 0xf3c03182810036 0x120c1f1866f03fa 0x7cc13b85590086 0x1c4c3938719046e)) (q (w 0x24c20d80d505ea 0x48200dc2eb01e2 0x8bc02a40438802 0x6e00b801b01e2) (w 0x9dc03381d7096d 0x5c20d80d503e6 0x156175801b01e2 0x9b40f9881100a1)))) (q (q (q (w 0xbac1ae83bb00ce 0x6c02a802701e2 0xf8c1734017802e 0x2d3c2d383568037) (w 0x1a6c1f186790586 0x1cc406a825b032a 0xe3a02ac77b00a3 0x24e19c833d0666)) (q (w 0x203c40e87f504dd 0x9c186847681e3 0x156409e842702ee 0x2740b4803b046e) (w 0x1c820cac027002e 0x65439387230a6e 0x656296820d0c5a 0x6dc25b810d1891))) (q (q (w 0x11c41948325007a 0x2d3c15c842702ee 0xec06a82370ab2 0x9c00b809d02d2) (w 0x17741a483f083af 0xa1409c41fd84da 0x10d460684ef0eee 0x5fc0bc81fd03ae)) (q (w 0x96c2138b4f02a2 0x18641f2855901aa 0x2740b4803b046e 0x3541f58027002e) (w 0x5a401d8027013a 0x4e60778195002e 0x9c09c8c0102d9 0x37c35c8718832b))))) (q (q (q (q (w 0x35413680970bca 0x30040ca83ef096e 0x5a401d80ef0272 0x37e0138017013a) (w 0x35401e80fd08b9 0x5a401d8027013a 0x12f41fb84b48273 0x656106860b0c5a)) (q (w 0x1c9c391852d0e42 0x109a09cc0170272 0x1564389884702ee 0x4e424782370846) (w 0x9c04e81690076 0x325205fc017017e 0x43419c84f107c6 0xf40eb82b9096e))) (q (q (w 0x37c06a81fd169e 0xec05f82370ab2 0x9c00b809d02d2 0x9c04e80d507d6) (w 0x2fc00b81690076 0x20e041844e817f 0x19541f1814b0505 0x5d206fc731192a)) (q (w 0x11fc1f18a0f013e 0x52c233866e8273 0x5d6389864d029a 0x12dc086873107dd) (w 0x19541f7805683af 0x10e40e340578e62 0x8dc30c820f0fba 0xc820e3c2190b2a)))) (q (q (q (w 0x73e1138207039e 0x71c21c828509dd 0x9d42f881cf0fba 0x2cc213817f02f2) (w 0x18642ca855f0572 0x7ec09a81050ab2 0x96c15f82370432 0x9c04e80d508ae)) (q (w 0x2fc00b81690076 0x5a4066803a838f 0x3363898027013a 0x1c620fec017038e) (w 0xec22b81fd018e 0x1c9c05f801702d2 0x5b425b40c7838e 0x1c4c06382bf07de))) (q (q (w 0x9c04e80d5038e 0x2fc00b81690076 0x6ec010839c817f 0xf42ac8109084e) (w 0x5a401d80d5046e 0x5c22b8027013a 0x283c3494021817e 0x52c3378691013e)) (q (w 0x5b439340c7829a 0xae41498713019a 0x84063864d09e2 0x27406a80bf01de) (w 0x5c0b4803b004e 0x3642f881bc8043 0xbb408282750382 0x96c19d87d705de))))))))) (q (q (q (q (q (q (q (q (w 0x8642af82370c32 0xba205fc17f02a2 0x73c05f8289026a 0xae410c855f0b2a) (w 0x109c12d80d503f6 0x5a401d82370ab2 0x26205fc027013a 0x5dc05f80ef047a)) (q (w 0x15642af82b9084e 0x35411b821903f6 0x27412d81690076 0x43418540cd804e) (w 0x1bc41f1869a820b 0x113c0338105192a 0xec06a8ba1049a 0x9c04e825b02d2))) (q (q (w 0x5c22b80cc820b 0x108434840218042 0x1c4c22c866f0292 0x9c218809c819b) (w 0xec01080cd0e32 0x5d2010c01702d2 0x7c2066c7130202 0x1dbc22a41098042)) (q (w 0x4d408685670166 0x2ce0b4803b01aa 0x1bd40ab87510005 0x204406a80b301ce) (w 0xe0b4803b04da 0xa9415c81770131 0x157c11b855903f6 0xae442e40998432)))) (q (q (q (w 0x6fc15182f101cf 0x19c111822102ee 0x8dc2ac80d5012e 0x5a401d82190abe) (w 0x25a0a8c027013a 0x27406a80b30566 0x7c407781690076 0x55e0138021002e)) (q (w 0x2cc00186f50ead 0xec136881101aa 0x1bd41ec400382d2 0x42400140b3896e) (w 0x5c04e80ef02ae 0x79404b4109804e 0x27406a8139096e 0x7c401381690076))) (q (q (w 0x29620abc0170042 0x32540868201028e 0x9b440885dd02ae 0x9c0b4803b013a) (w 0x424041802103e2 0x5343344157802e 0x27406a8319035e 0x11fc0b4803b004e)) (q (w 0xb141e4842a829b 0x27c0e4847f141e 0xb5400e80ba82ff 0x5dc15182c10402) (w 0x6fc0e681c5044a 0x94c18182f10562 0xd642058a0d0a02 0x25c03384b102ba))))) (q (q (q (q (w 0x35404f817f096e 0x83430f802103e2 0x8642af82370ab2 0x5c04e81690076) (w 0xa44027401d804e 0x5dc0ae8a01044a 0xae404b8b8f00ce 0x53464a8325021a)) (q (w 0x72423f82390476 0x156401081f101aa 0x2740b4803b046e 0xd62027c027002e) (w 0x2e9c04b8ab70bb6 0x55c00e804f096e 0x27406a810903e2 0x5c0b4803b004e))) (q (q (w 0x7601081b90042 0x2744ab830d06a1 0x3c43a7404f804e 0xf8c25b86f50177) (w 0x9b4408825701aa 0x7c404e803b01de 0x740138c01009e 0x3c600b81690042)) (q (w 0x255c1f781690819 0x20440f880f10166 0x3bc600804f04da 0x5a401d809d01aa) (w 0x9c00e8021002e 0xc9c4eb8872809f 0x13c11e81c90652 0x7601081b9003a)))) (q (q (q (w 0xecc25e84351125 0x5d4040830d033a 0x95c45e801d0e42 0x13e0138017013a) (w 0x108434881251185 0xcbc1e58a588103 0xe0408583bf0f72 0x1bd404087190136)) (q (w 0x354077804f0e2a 0x7439086b30e36 0x1744408820d0c5a 0xec13685e50bba) (w 0x9c00b809d02d2 0x1c540e48286809f 0x193438c80830476 0x179402780c703e2))) (q (q (w 0x8400b872104da 0x840dc801d0e46 0x5e00b801d019a 0x27405f8181084d) (w 0x7601381690076 0x342010c0d50079 0x33c0a9804503d6 0x6600c833b0712)) (q (w 0x4ec027c2b90635 0x1ed443782a5148e 0x15640778027021a 0x20612d8017046e) (w 0x2ce077821d0039 0x2fe0c081d10081 0x5dc18f80e70545 0x15641108223037e)))))) (q (q (q (q (q (w 0x9840a140d1846e 0x9dc40880a104fe 0x96136802507a6 0xec06a823d0131) (w 0x2cc013809d02d2 0x266013809d04b6 0x34c067821f06a9 0x3640e940b381aa)) (q (w 0x10416e804903d2 0x12606780d30276 0x39e06a846300d5 0x19ba078c0270dee) (w 0xf8c084c7270156 0x19c51e814107de 0x1c7c38980f103e6 0x9c13688110dee))) (q (q (w 0xa3c1eb413b802e 0x8ec55b829700fe 0x3bc326840309e2 0x7cc170863500ce) (w 0x204409d871501e2 0x1fe391801704da 0x4ee01380e70119 0x53608683f3096d)) (q (w 0x1fc296813b04ee 0x1561ad805482af 0x106c02a81d704ed 0x4ec296807f02ae) (w 0x9c296813b0516 0x1fe073827680ab 0x1ed461880ab0cf1 0x2ae13b835b0ace)))) (q (q (q (w 0xbb202ac0550371 0x5dc11281bf1302 0x96c5a782a50572 0x8642af82370ab2) (w 0xcaa09dc1f300ce 0x1d643aa875d078e 0x9c11e802882af 0x5d607882588053)) (q (w 0xb5c1cc806b0345 0x14420d417f8752 0x14940eb814d0ef6 0x3ba028c027021a) (w 0x5fc13b414d902e 0x146296817500a2 0x138c55382430251 0x144265838b0052))) (q (q (w 0xa60dc8055002e 0xf8c32680e50835 0x3bc0a0863501c2 0x3c417088110bba) (w 0x1c7c38a871904da 0x146014852d002e 0x1004090838d02f9 0x156028852d045e)) (q (w 0x9dc0f98c6901dd 0x15420d80d50276 0x23402880290a5a 0x1c400c4051804e) (w 0x1bec08682770552 0x144389872b0e62 0xa4296849f004e 0xfac01d40198372))))) (q (q (q (q (w 0x20c06f402982d2 0xa408681d70102 0x2740b4803b01aa 0xa401e8019004e) (w 0x5a401d80d50a5a 0xa60138019013a 0x35438f83950e29 0x9c0b4809d0076)) (q (w 0x38438a4051802e 0x6b202ac71f0e32 0x84278810d1102 0x2d3c00e82b901de) (w 0x17742d3852d00aa 0x5c014826d0432 0x2740b4803b01aa 0x332010c0270032))) (q (q (w 0xa600c852d020a 0x14b404c842d00a9 0x35400b80210052 0x6404e81690076) (w 0x1932010c1b9004e 0x195c1bf4029818e 0x1844a6806f0796 0xcb41b58097087e)) (q (w 0x55c206810d0136 0x5a401d80d5192a 0x9b42f285dd1022 0x8dc2fa820d0c3e) (w 0x55c1ca806480ab 0x9b440880d507c6 0x1861f7820d0c3e 0x6e401e810d0e61)))) (q (q (q (w 0x5a401d80d50a5a 0x1c4c0138019013a 0x12fc44940198042 0xe8c1a48161077a) (w 0x36413183ab0852 0x9f4278864d00d2 0x28040bb82a30572 0x7cc05280fb00ce)) (q (w 0xb407380b104ee 0x8dc2fa82190b4e 0x1acc38d8257117a 0x9c37b80170e3e) (w 0x612010c0190e42 0xf611d84030962 0x18d40f9864d00ce 0x1a44010871501ce))) (q (q (w 0x204437b87230842 0x9c00c801704da 0x2c412d81f08043 0x3d4016801901ce) (w 0x7c2016c021004e 0x19601080e70276 0x1924033803d0455 0x108401680650d1e)) (q (w 0x5c13688110042 0x99a010c0270032 0x5c422c816d0476 0x86010841f0842) (w 0x1a3c04680fd0049 0x3c407386af0e12 0x1084013801904b2 0x19ba012c02101de))))))) (q (q (q (q (q (q (w 0x306c42980bf016e 0xeec210814700ce 0xe441008a590692 0x27436680d50732) (w 0x204401281690076 0x157c2d3826d0bba 0x5c01380190432 0xfa012c02101de)) (q (w 0x9401080ef01ce 0x840778027026e 0x740f8402d804a 0x3bc012802d00a2) (w 0x7610c85a70042 0x116410d816d033d 0x9600e80190043 0x50a016c23d04cd))) (q (q (w 0xd4c529806b15a2 0x5b40ad802d01de 0x9b4408801d08b2 0x962108027004a) (w 0x945d3816d02b5 0x7600e84590842 0x9638f81090e45 0xfbc1f1834505cd)) (q (w 0xf600c801d005b 0x1c2438081030d1d 0x157c31680f100fe 0x86410682770bca) (w 0x12dc013801904da 0x19e201fc03d003a 0x105c16783990292 0xd241da837d0742)))) (q (q (q (w 0x12dc04b80670402 0xec04e80d5003a 0x9c0b4826d0bca 0x9201ec03d007e) (w 0xf8c1f78b7d0156 0x9c011801d068a 0x1ed40a8403f802e 0x3bc1ca80250476)) (q (w 0xf8c1f7806102ae 0x83430f803d003a 0x5a401d80d5002e 0x960138023007e) (w 0x283c60583c316b1 0x3ac23f809f030e 0x294c05f87b480a3 0x8642d380ef0542))) (q (q (w 0x1441f7805480c3 0x3540128a8100c2 0x8c01f81690076 0xf400b801d004e) (w 0xfe25b807e804b 0x1bf2028c01d004a 0x144384870107c2 0x12dc01e8019004e)) (q (w 0x277a028c01d004a 0xae443982a303ea 0x1562788ab70476 0x1540778003184d) (w 0x25c03382190b4e 0x5a425b803b01aa 0xf400c8027013a 0xe028801d004a))))) (q (q (q (q (w 0x2a0405d806f011d 0x95c04b80030a02 0x5a401d809d01aa 0xf401284b700a2) (w 0xe00e80270032 0xc9c118828f05c5 0xf8c013824d0652 0x624225402587de)) (q (w 0x6b201ec2b503e6 0xec09a87b5069a 0x344014405182d2 0xa652980ef047a) (w 0x3254028809700ce 0xb413685dd007a 0x8c1f1806b004a 0x740138019002e))) (q (q (w 0x40400140258006 0x113c1d889b4805b 0xfa01ec21b08b6 0xaa201fc01d004a) (w 0xfc37b87010456 0xc01e8027005a 0xb600b8019003a 0x25c03381010051)) (q (w 0x5a401d809d01aa 0x6400b803d005a 0x9425b8003004e 0x108434a4003803a) (w 0x5e08680fd0e62 0x5c013807f0df5 0xca00cc0030e26 0xec06a809700ce)))) (q (q (q (w 0x9c37d801902d2 0x660018713002e 0x76389801700fd 0x1bc07788e10c9d) (w 0x24009812b0dea 0x1caa012c067001e 0x35404b80250032 0x5c00e81690076)) (q (w 0x1c4c37d826d1022 0x114a001c0270006 0x14c24484e101ee 0x1d7428180b8802f) (w 0x8ec07740198eaa 0x86010803c803b 0x3ba012c15f01ad 0x21c077402983b6))) (q (q (w 0xce0cc80ee805b 0x3ba01ec2050111 0x894077403f8446 0x1560ec80ee80a3) (w 0x3ba030c23901dd 0x85c0774065810a 0x1fe10a80ee80d3 0x3ba040c23301dd)) (q (w 0x22dc0774085916a 0x226102897e810f 0x3ba047c2051349 0x28c4077409993fe) (w 0x2ae1e480ee813f 0x3ba058c97b01dd 0xf5407740b794f2 0x2ee59880ee8173)))))) (q (q (q (q (q (w 0x3ba05fc37b01dd 0x2f6c07740c7969a 0x34611a80ee819b 0x3ba06bc205049d) (w 0xd8c07740df9572 0x39e2f980ee81cb 0x77a02dc20500b5 0x57407740eb840a)) (q (w 0x3d622080ee81e3 0xfd207bc1a101dd 0x1ba407740fb840a 0x40e10282f281fb) (w 0x3ba062c0c501dd 0x2a8c077410588a2 0x43612f80ee8213 0x3ba090c8db01dd))) (q (q (w 0x2c077405980b2 0x4a621e80ee8017 0x3ba09ac36101dd 0x100c0774095812a) (w 0x4ee5a580ee826f 0x3ba09cc13901dd 0x3b407740838106 0xee0b4803a81db)) (q (w 0x272a077cb1b0885 0xeec1dc83490d82 0x122411483748283 0x4f41ff81dc828f) (w 0x55e4e583b882a3 0x17a0adc6350cb9 0xa0aec26d0bba 0x14bc001415f85ca)))) (q (q (q (w 0x5f6298800282eb 0xa0bfc26b0005 0xc540014185861e 0xa60148002830f) (w 0xa08dc11b0005 0x45c00141198232 0x62617e8002822f 0xa089c1130005)) (q (w 0xc4c001419985fe 0x43e0878002833b 0xa0cfc3010005 0xbec00141338266) (w 0x68e0ea80028343 0xa02ac0550005 0xbdc00141ad8622 0x6e618b8002835f))) (q (q (w 0x4520ddc2f90005 0x2004001411582be 0x7065388002837b 0xa0c6c18d0005) (w 0x2b3c00140b98172 0x2fe05f8002838b 0xa0e3c6030005 0x34400140c7818e)) (q (w 0x7262c3800281a3 0xa0e6cb9b0005 0x3ec00141cf8866 0x416082800281f7) (w 0x2086c10d0005 0x158c001400182be 0x16602c800283a3 0xa005c00b0005))))) (q (q (q (q (w 0x78400141298252 0xe04a800283a7 0x12204ac15f03d9 0x21c078404982be) (w 0x28c29e84f2810f 0x13b2050c0cf0142 0x1e5a051c53d1656 0x226409040f1825e)) (q (w 0x53c4644121805a 0xfe00282c7007e 0x1d62097c3790e0d 0x57e3c987770406) (w 0xc2405985fb0349 0x69660484128167 0x39e15b80e709c9 0x2abc07a80bf0299))) (q (q (w 0x17240ab40bf856e 0x43c0b340f58776 0xc1406841578226 0x75621b80f481a3) (w 0x75e3b983790ee9 0x3fc13b822f0119 0x28a0ecc3450506 0x49c1e88067137e)) (q (w 0x18641368811014e 0x7640eb4127846e 0x75c09381bf009a 0x1540df8129009a) (w 0xfc202ac17d02ea 0x2832093c0a716fa 0x2ae05581d9830a 0xeec1a4835f024e)))) (q (q (q (w 0x177402a802d0242 0x1a40fb405584da 0x1560ba805500fa 0x56c31a81b50cb5) (w 0x184c1368811045e 0x4dc4b7812184e2 0x1340eb8055034a 0x5f40ba81bf0252)) (q (w 0x414035868e824f 0x1a40a2839b068a 0x9b4408812700ce 0x6fc094804d03ae) (w 0x27b2082c17d02ea 0x29c1e880a301aa 0x186413685dd020a 0x4a402681d7046e))) (q (q (w 0xc0be8175037e 0x4160eb8776809b 0x1ac0ad812102bd 0xfc00e80ab12de) (w 0x9c4309826d1022 0x5d40df8105034a 0xe5c13c8790807f 0x694082803f014e)) (q (w 0x1340018175037e 0xca201fc17d00aa 0x172a026c0f7016e 0x2e42db85ed177a) (w 0x182c04c804d044e 0x33202ac10d041a 0x15401680b79132 0x340ec8b7c805b)))))))) (q (q (q (q (q (q (w 0x740a7808b06ce 0x13405c808100c2 0x26403381450186 0x17a02ac26d1022) (w 0x2ac0de80a716fa 0x1442238031006a 0x2ac5be4031800a 0x19c1638145009a)) (q (w 0x16401680550062 0x9b42ee8811007e 0xfc073817d02ea 0x2fdc07f8408805b) (w 0x29c0f98143137e 0x1bf2018c26d1022 0x8c384868f11ee 0xb409940358e02))) (q (q (w 0x1c24097870a805b 0x19741bc865a807f 0x1660cc802c809b 0x1c3c384812d0e15) (w 0x26605b809880c3 0x264033846504d9 0x16401680b781f2 0x2e611780a680b3)) (q (w 0xabc01a80cd84ee 0x1794408802d01f2 0x5f402c817504da 0x187401a402d8266) (w 0x29c13685e51022 0xf44034817280b3 0x684082832701aa 0xc13685dd037e)))) (q (q (q (w 0x4e40c58c9481cf 0x35404b80af0506 0x83431680830076 0x39c005809900ce) (w 0x5f404e803b0006 0x2be099802d02ea 0xec06a817d02b9 0x4cc057802d013a)) (q (w 0x2ae0558ba6805b 0x101a057c01d088d 0xb40d181d101da 0x3de033803081cf) (w 0x6b40e040998132 0x26402a8005000e 0x39c1ff81d101da 0x16099802d02fa))) (q (q (w 0x2b3405f8155007d 0x6fc01481a30376 0x2dc00280f9005a 0x10140354007800a) (w 0x179401a827700b2 0x5d407c800704da 0x4cc016800502fa 0x3841cb8790800b)) (q (w 0xe72003c105034a 0xe445be815d0222 0xec016816d0816 0x9c099800502d2) (w 0xc9c03f8652800b 0x4f400281a1064a 0x1112016c13302ea 0x111201ac185035a))))) (q (q (q (q (w 0x266202ac1b9030e 0x67c0e380c5006a 0xc9a02cc005005a 0x1ae0bf80110102) (w 0x6bc03582cd027d 0xb4002813b00b2 0xf3437e402d8266 0x1a3c07f83e080b3)) (q (w 0x1ae38486fd0e02 0x1ae2016c0030059 0x6640164099903a 0x2fe0988058816f) (w 0x2b605680b507f5 0x4c438581950e11 0x140058c5d014e 0x4f405b802d01f2))) (q (q (w 0x8bc11540b582ea 0x44c01240e1803a 0x111a012c005021e 0x50c053806701c2) (w 0xb407c8277055e 0x1794408817d016e 0x2d60ba80b504da 0x31a045c08b013d)) (q (w 0x264380409f856e 0xae40a1805d0ada 0x279c0538189029a 0x111c058817700ce) (w 0x27c00280f90972 0xadc01680b7016a 0xe94053405d816a 0x31c11f808b01ca)))) (q (q (q (w 0xb407c81190236 0x4f400280b7016a 0x265204cc05d02ea 0x2c425c80ad08d6) (w 0x2fc053409f800a 0x111c05882cb013e 0x2d405b802d01f2 0xadc04c805d02ea)) (q (w 0x99432f405d816a 0x52c04182950a02 0x2c0ba80250506 0x17405b800501fa) (w 0xcfc012400b805a 0x740454025800a 0x20e08c811b018e 0x25c32a8067015d))) (q (q (w 0x3e406a814b023e 0x2aa045c09d0076 0x22c0638083003a 0x4f405b80250506) (w 0xb40ba805d0016 0x73c10485ec8017 0x3e40878113022a 0x4cc001800a803b)) (q (w 0x10b41344003804e 0x101c0d085aa8017 0x1400181a301be 0x29a012c029027a) (w 0x5f4005402d8016 0x4f403f84770692 0x1a441180a70052 0xd92005c005004a)))))) (q (q (q (q (q (w 0x9403f800b07fe 0x140018029027a 0x1ddc25e81928017 0x3541a183d10eea) (w 0xd24106860b00b2 0x5f4053822708f2 0x394084846f08ee 0x4f40028033026a)) (q (w 0x38a005c00b0052 0x592012c3a70662 0x2d52014c08500ca 0xc0c0148c0b0696) (w 0x71c06281750382 0x302014c0050016 0x61416d819f070e 0xa40b3806500a2))) (q (q (w 0xa600580050006 0x111a02ec3ff0005 0x174040806581ee 0x5d409e80c50022) (w 0xa40be800b000a 0xd2401a84768023 0x71c0cf805d005a 0xa4008816b02fe)) (q (w 0x460be800b000a 0x192014c42500b1 0xd94222819f03f2 0x314008817d00ba) (w 0x2c0028175027a 0x1661288028805b 0x29c1b28177005a 0x4f410c805d0b4e)))) (q (q (q (w 0x440be800502ea 0xd940bb8028805b 0x8642d3805d014e 0x140c3819f04a2) (w 0xb40ba81c702fa 0x2eea014c0110016 0xffc205836516fa 0x169c0c2819f04a2)) (q (w 0x5d40e3806b0432 0x5f4008802d0052 0x4600580050006 0xf9a012c9e70049) (w 0x9b440885e50c3a 0x4f40be8025014e 0x4407c800502ea 0xe0453d8824804b))) (q (q (w 0x73c0ac85ed05a2 0x140878113022a 0x204223402981f2 0x9b4408814300ce) (w 0x4f40628029023a 0x9407c800502ea 0xa6005801102fa 0x9b4408861d006d)) (q (w 0x55c0ba80f900d6 0x44012817d0052 0x71c01740118006 0x21a012c03300a2) (w 0x2e9a014c0d1060a 0xc01483ef0816 0x15402c819e8053 0xec10c85a702ee))))) (q (q (q (w 0xd45668ba6805b 0x1114016802f839a 0x3140be802906ca 0x440b48175027a) (w 0x14001800b004a 0x179400e802e805b 0x3141b2826d088a 0xb40ba813d0052)) (q (w 0x94008803b02d2 0x74400280030016 0x542005c1330006 0x12240ba818d028e) (w 0x14001800b0266 0xf6c3bd4003804e 0xb4c0d6805a800b 0x1052005c00302ea))) (w 0x1043c884bd02fa 0xfc0d2836f00f6 0x2c0df800302ea 0x17))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16322417255883433553510406),(1,1589294),(2,86447346669391330724216952),(3,56829365177535489631433529885989355542),(5,72544035552950052225114227),(6,98967590600843),(10,107212048482320),(11,16712081639),(12,916150590958427589092915658802),(13,74962034874235885306003613),(16,1085496168493473986),(17,12215099446),(19,183),(21,70730646931578211273465906),(24,981902378725015566),(28,58829979664463),(29,704545),(30,648596970684858415),(31,72544183289032224123830314),(32,463901001343385614),(33,1761304),(36,32040334496790677607899159),(37,58830448975883),(38,70730646598311288957648912),(39,463902101391925262),(41,16712081577),(43,1121516163647094817),(45,1053956123802296367),(47,103371644061222677013782550),(48,74962256307204765497393206),(49,11437526309087280939033),(56,43433863675930),(62,9150670556728431075470),(68,1080965076914143279),(70,12214755382),(71,8560329705972183662639),(72,72544183234952194754797647),(73,136355549864131),(74,7342497225312352008637223834566662),(75,1745010702),(77,104584702257691367991533587),(78,12214255649),(80,111834272426507672301527059),(81,916150591106109664907825397814),(83,14362787926),(89,3991996744684384869592983750995567674436804618),(92,100061329940503),(93,1085460978416599086),(94,264949393471234821048244518918),(101,508963386433069073),(102,819702414872674330),(107,9187564043226314096687),(108,1823976541990764550),(109,103365435662481),(110,12618694442787824951318),(116,98968060395688),(117,1053962720872063023),(119,69823362217048873356296358),(120,9150639029324633497699),(121,1040455772025577518),(122,108207753240108960928555106),(125,8560329688380199059503),(128,16174825617),(129,8523413693780991590447),(139,14698127515),(145,113262784274447),(149,94018043199622),(153,114),(158,15705333875),(160,108207753240108960928555046),(161,157232310468622),(174,8486484171882576404502),(176,14905419600110310195234),(177,136352059785368),(180,1761313),(184,918840987081637921),(186,235),(189,255045873156951779398740230154),(190,219),(194,1548469),(197,63228026216470),(199,206716307144808),(200,206716307136568),(203,108206498447123605403295782),(205,120409543540769),(206,1548445),(207,103366039781530),(211,463901001410535466),(214,1548461),(216,86446829827249105673650198),(218,109412029935226482185691215),(222,118210788769938),(226,16711393433),(227,227),(228,136352126795896),(230,1417361),(232,2039989),(233,1441949),(234,886437914542972607927528808551),(236,1482905),(241,1597494),(242,1695759),(243,1841990940500246534),(249,2147663886),(253,30790016974870),(255,16174620825),(262,413),(268,432),(278,247603725626923168463912583183),(283,420),(290,1121528811386937489),(293,136905372278929),(299,416),(310,428),(312,424),(313,968373985577418886),(315,2147696662),(321,1117024659453141020),(326,517972787932479526),(334,1693419988130267192),(339,58830449360938),(341,136904701190259),(342,8121114732),(349,247604632505755320172889169930),(356,26391433527334),(358,12617949363),(366,463901001410535438),(389,517963990765355030),(398,517972787932028935),(407,2028456387322359838346022978994186),(416,916150591327488634579128811570),(417,47834259308566),(421,7584178236),(426,12027664488512367419398),(436,70126220951337874474057905),(441,136903627661494),(449,1117005965138223182),(457,47832447057934),(459,517972787127312463),(463,1121523862913581171),(465,1612345298024603689),(470,11437499269896189689875),(471,1504245711217672206),(475,113812741644303),(482,16711491729),(487,66528238559257),(492,927827295346475041),(494,247603725516224686323537100806),(495,104580127140965141401460814),(497,13020405913),(499,12766128783789052846134),(500,103372308144013731087450227),(502,481935193746874447),(503,16711696541),(510,166029410197518),(519,517973337956999210),(524,1558295504352788506),(535,13423362205),(541,194621209362531),(546,98967590600871),(550,2028466291749516060052333485318150),(551,1695886),(556,14698430617),(579,891425031574052344718489354278),(602,8121114680),(667,1711434386572714091),(670,8634112154473641828406),(684,3449143),(690,1288059731944095769),(696,8121114684),(698,3547423),(723,3547447),(725,136901815607472),(741,1080944184179867760),(742,1080943082922696719),(744,3514703),(750,3514711),(754,3514715),(762,3449191),(763,3481959),(772,13893214343),(780,3449203),(782,1288077325875019802),(860,1558308699096408090),(890,1288072927291588630),(988,1504245711217672239),(1000,11142297321521979711530),(1021,3481903),(1032,3514655),(1079,8486484158686758821927),(1108,1482928),(1109,13208332681418425950255),(1118,3416427),(1120,132506990731465),(1121,208914793455676),(1144,1630365194696540234),(1226,16175136913),(1239,16711549081),(1244,127007486197961),(1246,13208413748962376736809),(1247,1288077325875019790),(1259,1974445),(1285,11342651537),(1316,1010267275345448851108805279782),(1321,113259361722383),(1369,136355549880488),(1382,16711647385),(1386,927841582420713487),(1429,1116992770998689846),(1444,16175128745),(1450,1053941280395296874),(1452,927840490828922958),(1470,117659959230487),(1471,8486186851289478258711),(1473,810742502202146832),(1475,1035926881885814886),(1479,1396163716999208998),(1481,83568722632727),(1488,16174825648),(1491,85772108693537),(1519,98967925956720),(1524,1080983767806246939),(1540,1080992567254687822),(1544,108203104088588605979025455),(1558,981883686357368922),(1600,16174743725),(1606,1288079523153321998),(1610,981868291314892833)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577496 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x462e6806d0099 0x763cb80cb0cc5 0x5f40028a0b0391 0x20441818571033a) (w 0x904074400584da 0x67c0b180db064e 0x15c400e4005800a 0xa6646865e804b)) (q (w 0xa0c01285cd0eee 0x2044181819d00c2 0x74595402584da 0xf3c021401d8a06) (w 0xac29e80f1014e 0x9441a0801d09de 0x5f40028025033e 0x5d411b86190016))) (q (q (w 0x82c00840058006 0x29c1f38031054a 0x230c5aa401196fa 0x760d68303078a) (w 0x1a942b289af0d05 0x743858be917be 0x91c191401d833a 0x2dfc0fd402585be)) (q (w 0xae11b8559053e 0x67c01281cd01d1 0x18b41368811003a 0x760be8175041a) (w 0xffc5be834b0361 0x674181840b174e 0x1a92012c26d1022 0x942e687770052)))) (q (q (q (w 0x961368811033a 0xb7c19181b7073d 0xae401580228053 0x42011c1c50112) (w 0x15642f28ba707fe 0x8c566826d046e 0x940cf82510052 0x140ba817d003a)) (q (w 0x50a002c0030016 0x196a005c1f30092 0xff400540118496 0x9c43fd826d1022) (w 0x95415e829e8017 0x26f42248160803b 0x70c21b8c1101b2 0x2c05080d30396))) (q (q (w 0x1fec0f983fd0082 0x7430c82710bee 0x8e11b85590302 0x9613885f70281) (w 0xb240f786bb0459 0x9744de80bd081e 0x1d5c00c8751086e 0x19c03b807b004a)) (q (w 0x9c42fb801d0046 0x60411b86190ab2 0x79c52440198006 0x28406981a90396) (w 0x18640f982dd0082 0x17dc0c08461046e 0x2654331402384e2 0x118423c802300da))))) (q (q (q (q (w 0x6436b80f10f3a 0x9c42fb84d50302 0xa6c25a40198006 0xb040d4829c8053) (w 0x741088213017a 0x7cc05080d30052 0x9c43fd820d0c3e 0x1df411b86190ab2)) (q (w 0x1d5200ec5030f22 0x74033807b00fa 0x6600180190f2e 0xc74261804707b9) (w 0x76020840f054e 0x2a4000827f0ae1 0x60c00f828c8003 0x7cc0a1804b0002))) (q (q (w 0x1864277826d1022 0x1f456a4001846e 0x2cac384800100ce 0x1c1c051853d0e1e) (w 0x8dc30c80190d5e 0x7e002800302ea 0xdb41aa81ab171d 0x6044558461090e)) (q (w 0x4603680108053 0xff400584370045 0x92005c2710ff6 0x8e00180670302) (w 0x9f41d180bd0039 0x9dc15182a5014a 0x3044146836d0166 0x1d5c3a886bb086e)))) (q (q (q (w 0x1dc03d80730046 0x144c26a81810016 0x8dc2ac82710bee 0x101433f400b8006) (w 0x7cc4df80c9014e 0x76005826d1022 0x4432d8245170d 0xc005801d00da)) (q (w 0x2e002801f02ea 0x4603381d515a9 0x2e0a005c00b0119 0x3204194824d0492) (w 0xa8c15c804f00da 0xec04e80d50302 0x7600182370ab2 0xca43cb82b90321))) (q (q (w 0x275c5c3824900a6 0x14106861f003a 0x89c45440058016 0xb340cf400b8fa2) (w 0x1fec00581bf003b 0x1e42005c18504e2 0x83431687930a6e 0x2340e8800b0f2e)) (q (w 0x2e002800302ea 0x7e13887fb041d 0x16aa011c0cf0759 0x5e415d4025830a) (w 0x8440f981c30396 0xae13887fb003e 0x196c016c24d0049 0x9ec001802b00da)))))) (q (q (q (q (q (w 0x92015c77d0d8e 0x640158025844e 0x5d43c8800b000a 0x10dc016865c8057) (w 0x79c2e385fd0052 0x8c03b807b00da 0x54c289818109aa 0x140d382dd008a)) (q (w 0x8dc2ac82710bee 0x5d400c80030056 0x1400c80250016 0x5ea00cc1750016) (w 0x7cc0e581c30142 0x9c43fd801f0422 0x4200fc2370c32 0x4638482710bee))) (q (q (w 0x1c3c0518b2b0001 0x9ec008801f004a 0x1c0c35782370c32 0x64384853d0e0e) (w 0x14001800b02ea 0x845c9805e8003 0x61419282d902fa 0x5d413685dd0076)) (q (w 0x2e000809d000a 0x1a008c1850039 0x6fc07580d500b6 0xec002816f0022) (w 0x9b42ee8001013a 0x6001800b02ea 0x161e281cd16b1 0x9b4408861d0199)))) (q (q (q (w 0x65a003c00101f2 0x1c2c01f88f10416 0x95c45e82370bea 0x19c38487070a7a) (w 0x50c37e806701ea 0x1c29e870700e2 0x86411b85750bea 0xc000817501f2)) (q (w 0x20444df80b8800f 0x12008c1f304da 0x44529807b03a2 0x302415640058006) (w 0x14008807b0eba 0x63a002c00302ea 0x83430f808f08f2 0x1ec1c1875d1692))) (q (q (w 0x1c00280d70022 0x160ba8003027a 0x40c05381e50725 0x140018175027a) (w 0x16013808d000e 0x1a6a003c3bf065d 0x1dd2008c6a3072e 0x4407f81251186)) (q (w 0x5a41ef80910dea 0x18b413685e51022 0xfbc008c03b041a 0xec0ba809d01aa) (w 0x660be8003000a 0xc940d98ab301f5 0x64008819d03a6 0xec04e80d502fa))))) (q (q (q (q (w 0x460ba8003000a 0x7fc0ec844501dd 0x664eb8169174e 0xc94217848b01f5) (w 0xc0808019033a 0x25a008c011000a 0x45c22c83d900f6 0xc01d809d01aa)) (q (w 0x44000815d01f2 0x1401d809d01aa 0xedc20c4011804e 0x6613685e5012e) (w 0x15c00ec1cd1859 0xaac06e801f83a2 0xec013809d01aa 0x282c00e4021800a))) (q (q (w 0x7633c865503b2 0x3fc1a183490031 0x5240a5801d07a2 0xec013809d01aa) (w 0xae425a83e88033 0xa0c0ce83e3064a 0x9b42ee80210032 0x14008817d02d2)) (q (w 0x15c1e2801e8033 0x7200fc03b0d72 0xec437877b00c6 0x7c0c58027013a) (w 0x35407c809700da 0x169c013809d0002 0x6413682190bca 0x1401d800302fa)))) (q (q (q (w 0x764006803c8003 0xc0b88ba70c12 0x230425783688007 0x5a400b801b1372) (w 0xddc1b88ba1004e 0x3e4005400d885e 0xf8c64a830b001a 0x354124819b0006)) (q (w 0x2745d0844f0202 0x44000802713ae 0x609980050076 0xcdc00040038012) (w 0x261998000800b 0x2005c00f0001 0xcd4000400d8026 0x4635b8000801f))) (q (q (w 0x4aa009c7350001 0x5e0058003001a 0x407983730125 0xfea00cc009038e) (w 0x14001800d04e6 0x1c3dc40058012 0x5d439f838107da 0x25c2e881070216)) (q (w 0x1439780d504da 0x4439885cb0532 0x3400580010026 0x1cac09181e30006) (w 0xe2002c00102fa 0xf041df834f089a 0x3541c08097075e 0x4c008826d0ba2))))))) (q (q (q (w 0x17c41cb843a800f 0x1d403c809503ce 0x179445e809b000e 0x9b412b88110bba) (w 0x6439f86fb0e5e 0x1cc4002817501e6 0x115c2e5872b02fa 0x2400180110002)) (q (w 0x16006800b038e 0x5f439881b50265 0x5d439f8257117a 0x1439d85cb0e56) (w 0xc005800d0002 0x1e05d8014800b 0xec0f980c30379 0x4004800d0e5e))) (q (q (w 0x19c03780068017 0xc00080050e56 0x48c0054003802e 0xe5c09940058002) (w 0x5d439f872b000f 0x140be87310002 0xc00540058002 0x1c3984003800a)) (q (w 0x5d439f800302fa 0x3c1d980010e56 0x12 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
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
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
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
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h15 h31 h40 h55 h59 h61 h62 h79 h80 h95 h96 h112 h125 h126 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u110 := (R (R u112 (R (R (R Z2485 u80 80) u104 104) u111 111) 112) u128 128)
  have u108 := (R (R u112 (R (R (R Z2486 u80 80) u104 104) u111 111) 112) u128 128)
  have u106 := (R u110 (R u108 (R u98 Z2154 98) 108) 110)
  have u44 := (R u108 Z2223 108)
  have u46 := (R u110 Z2329 110)
  have good : Claims4 f s2577496 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1120 82),(R u112 (R u108 Z2256 108) 112),Z3803⟩,⟨Z333,(R u18 Z1297 18),Z2656,Z3935⟩,⟨Z625,(R Z1494 u95 95),Z2965,Z4040⟩,⟨Z935,Z1866,Z3500,Z4143⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1179 u95 95) u119 119),(R u112 (R u110 Z2359 110) 112),Z3859⟩,⟨(R u1 Z420 1),(R (R Z1364 u31 31) u59 59),Z2710,Z3955⟩,⟨(R Z668 u79 79),(R u96 (R (R Z1653 u80 80) u95 95) 96),(R u108 Z3113 108),Z4060⟩,⟨Z967,(R u110 (R u98 Z1936 98) 110),Z3574,Z4163⟩⟩,⟨⟨(R Z191 u66 66),(R u96 Z1222 96),Z2538,Z3886⟩,⟨(R (R Z509 u66 66) u106 106),Z1403,(R u62 Z2761 62),Z3996⟩,⟨(R (R u15 Z747 15) u31 31),(R u98 Z1735 98),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4095⟩,⟨Z1025,(R u40 Z2017 40),Z3639,Z1025⟩⟩,⟨⟨Z261,Z1259,(R (R Z2616 u55 55) u59 59),Z3915⟩,⟨Z558,(R u96 Z1439 96),(R (R Z2907 u119 119) u128 128),Z4021⟩,⟨(R u18 (R Z900 u2 2) 18),Z1791,Z3341,Z4116⟩,⟨Z1072,(R Z2111 u106 106),Z3733,Z1072⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1135,(R u112 (R u108 Z2267 108) 112),Z3823⟩,⟨(R Z347 u79 79),(R u82 Z1316 82),Z2678,Z3941⟩,⟨(R u15 Z632 15),(R u62 Z1510 62),(R u62 Z2978 62),Z4045⟩,⟨Z941,Z1880,Z3521,Z4147⟩⟩,⟨⟨(R u65 Z118 65),Z1185,(R u63 Z2394 63),Z3866⟩,⟨(R u1 Z426 1),Z1370,(R (R Z2724 u55 55) u61 61),Z3959⟩,⟨(R Z695 u46 46),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R u127 (R u125 Z3162 125) 127),Z4079⟩,⟨(R u18 Z983 18),Z1958,Z3582,(R u18 Z983 18)⟩⟩,⟨⟨(R u1 Z211 1),(R u96 Z1226 96),(R u34 (R u18 Z2557 18) 34),Z3900⟩,⟨(R u15 Z518 15),(R Z1415 u32 32),Z2776,Z4006⟩,⟨(R u15 Z778 15),Z1746,Z3317,Z4099⟩,⟨Z1038,Z2064,Z3665,Z1038⟩⟩,⟨⟨(R u15 Z305 15),Z1265,Z2624,Z3921⟩,⟨(R Z563 u79 79),Z1455,Z2912,Z4026⟩,⟨(R u82 Z906 82),Z1796,Z3432,Z4120⟩,⟨(R u18 Z1077 18),Z2170,Z3756,(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1154 u31 31) u55 55),Z2294,Z3829⟩,⟨Z382,(R u82 Z1328 82),Z2682,Z3945⟩,⟨Z651,(R u96 Z1528 96),(R (R Z3017 u106 106) u126 126),Z4051⟩,⟨Z951,Z1892,Z3540,Z4153⟩⟩,⟨⟨(R u65 Z128 65),Z1198,(R u63 (R u15 Z2401 15) 63),Z3875⟩,⟨(R u65 Z447 65),(R (R Z1389 u95 95) u123 123),(R u125 Z2734 125),Z3984⟩,⟨(R u110 Z717 110),(R u34 (R u1 Z1669 1) 34),(R u127 (R u125 Z3166 125) 127),Z4084⟩,⟨(R u82 Z1000 82),Z1997,Z3594,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1235,(R u98 (R u82 Z2583 82) 98),Z3906⟩,⟨(R u15 Z525 15),(R u96 Z1425 96),Z2795,Z4010⟩,⟨(R u18 (R u1 Z833 1) 18),Z1765,Z3325,Z4106⟩,⟨Z1046,Z2076,Z3686,Z1046⟩⟩,⟨⟨Z310,Z1277,(R Z2643 u119 119),Z3926⟩,⟨(R Z590 u44 44),(R (R Z1471 u31 31) u61 61),(R (R Z2935 u59 59) u61 61),Z4030⟩,⟨(R u82 Z912 82),(R u108 (R u98 Z1827 98) 108),Z3464,Z4126⟩,⟨(R u18 Z1094 18),(R (R Z2195 u44 44) u59 59),Z3774,(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1161,(R Z2302 u61 61),Z3837⟩,⟨(R (R Z403 u80 80) u104 104),Z1341,Z2696,Z3950⟩,⟨Z663,(R u96 Z1538 96),(R Z3093 u59 59),Z4055⟩,⟨Z962,Z1905,Z3559,Z4158⟩⟩,⟨⟨Z159,(R u96 Z1213 96),Z2511,Z3882⟩,⟨Z460,Z1394,(R Z2749 u119 119),Z3992⟩,⟨(R u15 Z729 15),(R u98 (R u65 Z1695 65) 98),(R u62 (R Z3199 u61 61) 62),Z4091⟩,⟨(R u82 Z1010 82),(R (R (R Z2008 u104 104) u111 111) u119 119),Z3620,(R u82 Z1010 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1247,Z2597,Z3911⟩,⟨Z542,(R u96 Z1432 96),(R u40 Z2878 40),Z4014⟩,⟨(R u82 (R u65 Z859 65) 82),Z1778,Z3333,Z4110⟩,⟨Z1063,Z2088,Z3719,Z1063⟩⟩,⟨⟨(R u15 Z318 15),Z1286,Z2647,Z3930⟩,⟨Z618,Z1481,(R u125 Z2955 125),Z4036⟩,⟨Z922,(R u108 (R u98 Z1840 98) 108),Z3489,Z4130⟩,⟨(R u82 Z1113 82),(R u108 Z2205 108),Z3792,(R u82 Z1113 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1121 82),(R u108 Z2257 108),Z3806⟩,⟨Z336,(R u18 Z1299 18),Z2664,Z3936⟩,⟨Z628,Z1500,(R u62 Z2966 62),Z4042⟩,⟨Z936,Z1867,Z3505,Z4144⟩⟩,⟨⟨Z113,(R (R Z1180 u95 95) u119 119),(R u110 Z2364 110),Z3860⟩,⟨(R u1 Z421 1),(R (R Z1366 u31 31) u59 59),Z2719,Z3956⟩,⟨Z671,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R u108 Z3117 108),Z4061⟩,⟨(R u18 Z972 18),(R u98 Z1937 98),Z3575,Z4165⟩⟩,⟨⟨(R u1 Z205 1),(R u96 Z1223 96),Z2539,Z3895⟩,⟨Z512,Z1404,(R u62 Z2762 62),Z3998⟩,⟨(R (R u15 Z748 15) u31 31),(R u98 Z1737 98),(R u63 (R u62 Z3265 62) 63),Z4096⟩,⟨Z1027,(R u40 Z2021 40),Z3641,Z1027⟩⟩,⟨⟨Z275,Z1260,(R (R Z2619 u55 55) u59 59),Z3916⟩,⟨(R Z559 u79 79),Z1444,(R (R (R Z2909 u104 104) u119 119) u128 128),Z4022⟩,⟨(R u82 Z901 82),Z1792,Z3349,Z4117⟩,⟨Z1074,(R Z2112 u106 106),Z3735,Z1074⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1141,(R u112 (R u108 Z2268 108) 112),Z3826⟩,⟨(R Z348 u79 79),(R u82 Z1319 82),Z2679,Z3942⟩,⟨(R u15 Z633 15),(R u62 Z1519 62),Z2989,Z4046⟩,⟨Z948,Z1881,Z3524,Z4148⟩⟩,⟨⟨(R u65 Z125 65),Z1186,(R u63 Z2396 63),Z3868⟩,⟨(R u65 Z440 65),Z1375,(R (R Z2726 u55 55) u61 61),Z3981⟩,⟨(R u110 Z706 110),(R u34 (R u1 Z1663 1) 34),(R u127 (R u125 Z3163 125) 127),Z4080⟩,⟨(R u18 Z985 18),(R u40 Z1962 40),Z3589,(R u18 Z985 18)⟩⟩,⟨⟨(R u1 Z212 1),Z1227,(R u34 (R u18 Z2560 18) 34),Z3901⟩,⟨(R u15 Z519 15),(R u96 Z1421 96),Z2782,Z4007⟩,⟨(R u15 Z779 15),Z1751,Z3318,Z4100⟩,⟨Z1039,Z2065,Z3666,Z1039⟩⟩,⟨⟨Z306,Z1267,Z2630,Z3922⟩,⟨Z565,Z1464,Z2922,Z4027⟩,⟨(R u82 Z907 82),Z1799,Z3452,Z4121⟩,⟨(R u18 Z1081 18),Z2185,Z3763,(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1155 u31 31) u55 55),(R (R Z2297 u46 46) u61 61),Z3830⟩,⟨Z385,(R u82 Z1329 82),Z2690,Z3947⟩,⟨Z652,(R u96 Z1529 96),Z3071,Z4052⟩,⟨Z952,Z1893,Z3542,Z4154⟩⟩,⟨⟨(R u65 Z129 65),(R u96 Z1210 96),(R u63 (R u15 Z2402 15) 63),Z3876⟩,⟨(R u65 Z449 65),(R (R Z1390 u95 95) u123 123),(R u125 Z2735 125),Z3985⟩,⟨(R Z718 u80 80),(R u98 (R u65 Z1689 65) 98),(R (R u125 Z3175 125) u126 126),Z4088⟩,⟨(R u82 Z1007 82),(R (R (R Z2005 u104 104) u111 111) u119 119),Z3595,(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1236,(R u98 (R u82 Z2586 82) 98),Z3907⟩,⟨(R u15 Z529 15),(R u96 Z1426 96),(R Z2804 u126 126),Z4011⟩,⟨(R u18 (R u1 Z836 1) 18),Z1766,Z3327,Z4107⟩,⟨Z1048,Z2077,Z3704,Z1048⟩⟩,⟨⟨(R u15 Z314 15),Z1282,(R Z2644 u123 123),Z3927⟩,⟨Z599,(R (R Z1473 u31 31) u61 61),(R (R Z2938 u59 59) u61 61),Z4031⟩,⟨(R u82 Z914 82),(R u98 Z1828 98),Z3465,Z4127⟩,⟨(R u82 Z1103 82),(R Z2196 u59 59),Z3784,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1167,(R u125 (R u110 Z2310 110) 125),Z3849⟩,⟨(R (R Z404 u80 80) u104 104),Z1349,Z2697,Z3951⟩,⟨Z664,(R u96 Z1540 96),(R (R Z3094 u44 44) u59 59),Z4057⟩,⟨Z963,(R u40 (R u34 Z1906 34) 40),Z3560,Z4159⟩⟩,⟨⟨Z172,(R u96 Z1216 96),Z2512,Z3883⟩,⟨Z472,Z1397,Z2753,Z3993⟩,⟨(R u15 Z735 15),(R u34 (R Z1729 u2 2) 34),(R u62 (R (R Z3200 u46 46) u61 61) 62),Z4092⟩,⟨(R u82 Z1011 82),(R (R (R Z2009 u104 104) u111 111) u119 119),Z3632,(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1248,Z2598,Z3912⟩,⟨Z546,(R u96 Z1433 96),(R Z2881 u55 55),Z4017⟩,⟨(R u82 (R u65 Z862 65) 82),Z1779,Z3335,Z4111⟩,⟨Z1064,Z2102,Z3721,Z1064⟩⟩,⟨⟨(R u15 Z320 15),Z1288,Z2652,Z3932⟩,⟨(R u15 Z620 15),(R u125 Z1482 125),(R u125 Z2956 125),Z4037⟩,⟨Z924,(R u98 Z1841 98),Z3491,Z4131⟩,⟨(R u82 Z1114 82),(R (R Z2222 u111 111) u123 123),Z3793,(R u82 Z1114 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1129,(R u108 Z2259 108),Z3809⟩,⟨Z342,(R u18 Z1303 18),Z2665,Z3937⟩,⟨(R u15 Z630 15),(R u62 Z1507 62),Z2969,Z4043⟩,⟨Z937,Z1874,Z3506,Z4145⟩⟩,⟨⟨(R u65 Z115 65),(R (R Z1181 u95 95) u119 119),(R u112 (R u110 Z2370 110) 112),Z3861⟩,⟨(R u1 Z423 1),(R (R Z1367 u31 31) u59 59),(R (R Z2721 u55 55) u61 61),Z3957⟩,⟨Z674,(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),(R (R Z3119 u123 123) u128 128),Z4062⟩,⟨(R u18 Z974 18),(R u110 (R u98 Z1948 98) 110),Z3578,(R u18 Z974 18)⟩⟩,⟨⟨(R u1 Z206 1),Z1224,Z2541,Z3896⟩,⟨(R u15 Z513 15),Z1410,(R u62 Z2767 62),Z4002⟩,⟨(R (R u15 Z749 15) u31 31),(R u98 Z1740 98),(R u63 (R u62 Z3266 62) 63),Z4097⟩,⟨Z1032,(R u40 Z2027 40),Z3644,Z1032⟩⟩,⟨⟨Z287,Z1262,(R (R Z2620 u55 55) u59 59),Z3918⟩,⟨(R Z560 u79 79),Z1447,(R (R (R Z2910 u104 104) u119 119) u128 128),Z4023⟩,⟨(R u82 Z902 82),Z1794,Z3392,Z4118⟩,⟨Z1075,(R Z2115 u106 106),Z3739,Z1075⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1151 u31 31) u55 55),(R u108 (R Z2273 u106 106) 108),Z3827⟩,⟨(R Z352 u79 79),(R u82 Z1323 82),Z2680,Z3943⟩,⟨(R u15 Z634 15),(R u62 Z1520 62),Z2995,Z4047⟩,⟨Z949,Z1882,Z3538,Z4149⟩⟩,⟨⟨(R u65 Z126 65),Z1189,(R u63 (R u15 Z2398 15) 63),Z3873⟩,⟨(R u65 Z443 65),Z1381,(R u125 Z2731 125),Z3982⟩,⟨(R u110 Z715 110),(R u34 (R u1 Z1666 1) 34),(R u127 (R u125 Z3164 125) 127),Z4081⟩,⟨(R u82 Z997 82),Z1971,Z3591,(R u82 Z997 82)⟩⟩,⟨⟨(R u1 Z213 1),(R u96 Z1228 96),(R u34 (R u18 Z2561 18) 34),Z3902⟩,⟨Z522,Z1423,Z2783,Z4008⟩,⟨(R u15 Z782 15),Z1763,Z3319,Z4103⟩,⟨Z1043,Z2067,Z3670,Z1043⟩⟩,⟨⟨(R u15 Z308 15),Z1273,(R (R Z2641 u119 119) u123 123),Z3923⟩,⟨Z573,(R (R Z1469 u31 31) u61 61),(R (R Z2933 u59 59) u61 61),Z4028⟩,⟨(R u82 Z909 82),(R u34 Z1802 34),Z3462,Z4122⟩,⟨(R u18 Z1083 18),(R (R Z2191 u44 44) u59 59),Z3765,(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1156,(R (R Z2299 u46 46) u61 61),Z3833⟩,⟨(R Z400 u80 80),(R u82 Z1331 82),Z2691,Z3948⟩,⟨Z653,Z1532,Z3086,Z4053⟩,⟨Z960,Z1894,Z3543,Z4155⟩⟩,⟨⟨(R u65 Z130 65),Z1211,Z2488,Z3880⟩,⟨(R u65 Z450 65),(R (R Z1392 u95 95) u123 123),(R u125 Z2743 125),Z3986⟩,⟨(R u15 Z726 15),(R u98 (R u65 Z1692 65) 98),(R u62 Z3188 62),Z4089⟩,⟨(R u82 Z1008 82),(R (R Z2006 u104 104) u111 111),Z3596,(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z233 65),Z1239,(R u98 (R u82 Z2587 82) 98),Z3908⟩,⟨(R u15 Z531 15),(R u96 Z1427 96),Z2859,Z4012⟩,⟨(R u18 (R u1 Z838 1) 18),Z1768,Z3328,Z4108⟩,⟨Z1051,Z2080,Z3716,Z1051⟩⟩,⟨⟨(R u15 Z315 15),Z1283,(R (R Z2645 u119 119) u123 123),Z3928⟩,⟨(R u108 Z611 108),Z1478,(R u125 Z2945 125),Z4032⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1829 98),Z3467,Z4128⟩,⟨(R u82 Z1107 82),(R u108 Z2198 108),Z3787,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1176 u95 95),(R u125 Z2319 125),Z3854⟩,⟨(R (R Z405 u80 80) u104 104),Z1355,Z2699,Z3953⟩,⟨(R Z666 u79 79),(R Z1551 u126 126),(R (R Z3096 u44 44) u59 59),Z4058⟩,⟨Z964,(R u34 Z1911 34),Z3561,Z4160⟩⟩,⟨⟨Z184,(R u96 Z1217 96),Z2525,Z3884⟩,⟨Z486,Z1398,(R u62 Z2755 62),Z3994⟩,⟨(R u15 Z739 15),(R u98 Z1730 98),(R u62 (R (R Z3201 u46 46) u61 61) 62),Z4093⟩,⟨(R u82 Z1012 82),(R (R Z2010 u111 111) u119 119),Z3635,(R u82 Z1012 82)⟩⟩,⟨⟨Z244,Z1251,Z2604,Z3913⟩,⟨Z548,(R u96 Z1437 96),Z2898,Z4018⟩,⟨(R u82 (R u65 Z864 65) 82),Z1789,Z3337,Z4112⟩,⟨Z1070,Z2103,Z3722,Z1070⟩⟩,⟨⟨Z330,(R u18 Z1290 18),Z2654,Z3933⟩,⟨(R u15 Z621 15),(R u125 Z1483 125),(R u125 Z2957 125),Z4038⟩,⟨Z926,Z1852,Z3495,Z4141⟩,⟨(R u82 Z1115 82),(R u112 (R u108 Z2254 108) 112),Z3800,(R u82 Z1115 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1130,(R u112 (R u108 Z2266 108) 112),Z3814⟩,⟨Z345,(R u18 Z1308 18),Z2673,Z3938⟩,⟨(R u15 Z631 15),(R u62 Z1509 62),(R u62 Z2977 62),Z4044⟩,⟨Z940,Z1875,Z3517,Z4146⟩⟩,⟨⟨(R u65 Z117 65),Z1182,(R (R u110 (R Z2380 u106 106) 110) u126 126),Z3864⟩,⟨(R u1 Z424 1),Z1369,(R (R Z2722 u55 55) u61 61),Z3958⟩,⟨(R Z694 u46 46),(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),(R u127 (R u125 Z3161 125) 127),Z4063⟩,⟨(R u18 Z981 18),(R u110 (R u98 Z1949 98) 110),Z3579,(R u18 Z981 18)⟩⟩,⟨⟨(R u1 Z207 1),(R u96 Z1225 96),(R u34 (R u18 Z2551 18) 34),Z3899⟩,⟨(R u15 Z517 15),Z1414,(R u62 Z2768 62),Z4005⟩,⟨(R (R u15 Z750 15) u31 31),(R (R u98 (R Z1745 u66 66) 98) u106 106),(R u63 Z3269 63),Z4098⟩,⟨Z1037,(R u40 Z2030 40),Z3651,Z1037⟩⟩,⟨⟨Z300,Z1264,Z2623,Z3920⟩,⟨(R Z561 u79 79),Z1453,(R (R Z2911 u104 104) u128 128),Z4024⟩,⟨(R u82 Z903 82),Z1795,Z3397,Z4119⟩,⟨Z1076,(R u34 Z2126 34),Z3741,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z1153 u31 31) u55 55),Z2276,Z3828⟩,⟨Z374,(R u82 Z1325 82),Z2681,Z3944⟩,⟨Z650,(R u96 Z1527 96),(R (R Z3016 u106 106) u126 126),Z4048⟩,⟨Z950,Z1888,Z3539,Z4150⟩⟩,⟨⟨(R u65 Z127 65),Z1192,(R u63 Z2399 63),Z3874⟩,⟨(R u65 Z446 65),(R Z1388 u95 95),Z2732,Z3983⟩,⟨(R u110 Z716 110),(R u34 (R u1 Z1668 1) 34),(R u127 (R u125 Z3165 125) 127),Z4082⟩,⟨(R u82 Z998 82),(R Z1984 u55 55),Z3593,(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z226 65),Z1231,(R u98 (R u82 Z2577 82) 98),Z3905⟩,⟨(R u15 Z524 15),Z1424,Z2789,Z4009⟩,⟨Z788,Z1764,Z3323,Z4104⟩,⟨Z1044,Z2070,Z3684,Z1044⟩⟩,⟨⟨(R u15 Z309 15),Z1274,(R (R Z2642 u119 119) u123 123),Z3924⟩,⟨(R Z588 u44 44),(R (R Z1470 u31 31) u61 61),(R (R Z2934 u59 59) u61 61),Z4029⟩,⟨(R u82 Z910 82),(R u40 (R u34 Z1811 34) 40),Z3463,Z4125⟩,⟨(R u18 Z1089 18),(R (R Z2193 u44 44) u59 59),Z3773,(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨Z88,Z1158,(R (R Z2300 u46 46) u61 61),Z3835⟩,⟨(R (R Z401 u80 80) u104 104),(R u82 Z1332 82),Z2692,Z3949⟩,⟨Z654,Z1534,(R (R Z3092 u44 44) u59 59),Z4054⟩,⟨Z961,Z1903,Z3553,Z4156⟩⟩,⟨⟨Z146,Z1212,Z2499,Z3881⟩,⟨Z455,(R (R Z1393 u95 95) u123 123),(R u125 Z2744 125),Z3990⟩,⟨(R u15 Z728 15),(R u98 (R u65 Z1694 65) 98),(R u62 (R (R Z3198 u46 46) u61 61) 62),Z4090⟩,⟨(R u82 Z1009 82),(R (R Z2007 u104 104) u119 119),Z3613,(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1242,Z2594,Z3910⟩,⟨Z541,Z1429,(R u40 Z2871 40),Z4013⟩,⟨(R u18 (R u1 Z840 1) 18),Z1777,Z3331,Z4109⟩,⟨Z1053,Z2083,Z3718,Z1053⟩⟩,⟨⟨(R u15 Z317 15),Z1285,(R (R Z2646 u119 119) u123 123),Z3929⟩,⟨(R Z612 u80 80),(R u125 Z1480 125),Z2947,Z4034⟩,⟨Z917,(R u108 (R u98 Z1839 98) 108),Z3488,Z4129⟩,⟨(R u82 Z1109 82),(R u108 Z2200 108),Z3789,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1177 u95 95) u119 119),(R u112 (R u110 Z2357 110) 112),Z3858⟩,⟨(R u1 Z414 1),(R (R Z1363 u31 31) u59 59),Z2700,Z3954⟩,⟨(R Z667 u79 79),(R u96 Z1643 96),(R u108 Z3111 108),Z4059⟩,⟨Z966,(R u34 Z1924 34),Z3572,Z4162⟩⟩,⟨⟨(R Z190 u66 66),Z1218,Z2537,Z3885⟩,⟨Z491,Z1402,Z2757,Z3995⟩,⟨(R u15 Z742 15),(R u98 Z1731 98),(R u63 Z3235 63),Z4094⟩,⟨Z1023,(R u40 Z2014 40),Z3637,Z1023⟩⟩,⟨⟨Z249,Z1256,(R (R Z2615 u55 55) u59 59),Z3914⟩,⟨Z554,(R u96 Z1438 96),(R (R (R Z2906 u104 104) u119 119) u128 128),Z4020⟩,⟨(R u82 (R u65 Z866 65) 82),Z1790,Z3339,Z4114⟩,⟨Z1071,Z2106,Z3724,Z1071⟩⟩,⟨⟨Z332,(R u18 Z1293 18),Z2655,Z3934⟩,⟨(R u15 Z622 15),(R u125 Z1493 125),(R Z2962 u123 123),Z4039⟩,⟨Z934,Z1854,Z3496,Z4142⟩,⟨(R u82 Z1119 82),(R u112 (R u108 Z2255 108) 112),Z3801,(R u82 Z1119 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
