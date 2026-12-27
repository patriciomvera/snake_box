import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s2577735 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 126454307012636) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 8560118009301034123400) (lf 63228026200147) (lf 134706483716307)) (node (node (lf 25839664226315) (lf 117660227125306) (lf 25839664226315) (lf 25839664226315)) (lf 102816619602099) (lf 136903762043093) (lf 3162371)) (node (node (lf 10268893331) (lf 15704342629) (lf 10268893331) (lf 10268893331)) (lf 172627285393434) (lf 123709890928797) (lf 3260741)) (node (lf 10335993998) (lf 729161) (lf 8121032807) (lf 3539321))) (node (node (node (lf 4764917767) (lf 14362001443) (lf 4764917767) (lf 4764917767)) (lf 8633913990596238000266) (lf 8929188018558074372242) (lf 68727597867093)) (node (node (lf 11745222795) (lf 15033172035) (lf 11745222795) (lf 11745222795)) (lf 12416622771) (lf 8265118743802991411352) (lf 3178765)) (node (node (lf 31338296188951) (lf 138554706460786) (lf 31338296188951) (lf 31338296188951)) (lf 1417373) (lf 6376087631) (lf 3473751)) (node (lf 1400995) (lf 120410416455883) (lf 1630362445917470794) (lf 85771570872336))) (node (node (node (lf 40134926082057) (lf 100067235512366) (lf 40134926082057) (lf 40134926082057)) (lf 1360113478899417102) (lf 14832803989) (lf 2039929)) (node (node (lf 96766755176584) (lf 13825253454) (lf 96766755176584) (lf 96766755176584)) (lf 101717107957911) (lf 120960977617098) (lf 3326247)) (node (lf 32437539397643) (lf 1646787) (lf 106994141352965631956762658) (lf 3539297)) (node (lf 1368103) (lf 7315628109) (lf 8389501005) (lf 136349106503696))) (node (node (node (lf 13624254603) (lf 12214362166) (lf 13624254603) (lf 13624254603)) (lf 97318524526737) (lf 118211594469526) (lf 2072701)) (node (node (lf 14161436819) (lf 123159932829786) (lf 14161436819) (lf 14161436819)) (lf 12416639157) (lf 53332555767837) (lf 3424567)) (node (lf 120409073868947) (lf 56630687948871) (lf 57731273482279) (lf 3457393)) (node (lf 8486285992611741450374) (lf 113813011087502) (lf 7315726385) (lf 126454038577176)))) (node (node (node (node (lf 1597575) (lf 138548935098396) (lf 1597575) (lf 1597575)) (lf 58827026571307) (lf 63228026183699) (lf 134156727894226)) (node (node (lf 43433863553039) (lf 15369453626) (lf 43433863553039) (lf 43433863553039)) (lf 133603213631667) (lf 123709622509721) (lf 3293443)) (node (node (lf 14429659287) (lf 16643981413) (lf 14429659287) (lf 14429659287)) (lf 12550824091) (lf 139103053717661) (lf 3162443)) (node (lf 10335993998) (lf 13490512009) (lf 66527500754985) (lf 3391869))) (node (node (node (lf 10134560903) (lf 15033720928) (lf 10134560903) (lf 10134560903)) (lf 7315234859) (lf 6241820755) (lf 112434676557187076642734132)) (node (node (lf 13892968591) (lf 15436636262) (lf 13892968591) (lf 13892968591)) (lf 1515701) (lf 9150593986187708924056) (lf 3490073)) (node (lf 119307280507029) (lf 1515697) (lf 53332555800609) (lf 3359067)) (node (lf 434221) (lf 129207314800843) (lf 15906726115) (lf 100065222246416))) (node (node (node (lf 110512261177481) (lf 113261375242286) (lf 110512261177481) (lf 110512261177481)) (lf 11879702695) (lf 52232641470535) (lf 13872528070710125199416)) (node (node (lf 3422740499) (lf 133054732320846) (lf 3422740499) (lf 3422740499)) (lf 101167352135830) (lf 120410617757850) (lf 3359023)) (node (lf 50031738707979) (lf 1745097) (lf 8929260084949279064226) (lf 3359079)) (node (lf 30239724199943) (lf 15906611405) (lf 1135037413930598604) (lf 10939990040))) (node (node (node (lf 11476885643) (lf 119858981978166) (lf 11476885643) (lf 11476885643)) (lf 11879653521) (lf 53332287348809) (lf 1711438235534458972)) (node (node (lf 10182981059645553156114) (lf 133055537627226) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 16711622839) (lf 68725718556701) (lf 3309881)) (node (lf 51129237069845) (lf 98530627489893313900199942) (lf 1612345298024710182) (lf 3506547)) (node (lf 3825541159) (lf 647241) (lf 860209) (lf 138548666662936)))) (node (node (node (node (lf 1335443) (lf 12215148598) (lf 1335443) (lf 1335443)) (lf 58827026554891) (lf 133605092925651) (lf 1099011914909499570)) (node (node (lf 96216999387275) (lf 136351925076026) (lf 96216999387275) (lf 96216999387275)) (lf 8929061901273753084066) (lf 136904298930389) (lf 3416479)) (node (node (lf 14429642899) (lf 128658296356966) (lf 14429642899) (lf 14429642899)) (lf 1532085) (lf 9298167940976811344028) (lf 3440975)) (node (lf 53328528744465) (lf 1663051) (lf 136904835915945) (lf 3359103))) (node (node (node (lf 11208351879) (lf 15436374118) (lf 11208351879) (lf 11208351879)) (lf 1450157) (lf 14564368595) (lf 139104664576213)) (node (node (lf 2214731791) (lf 16241942642) (lf 2214731791) (lf 2214731791)) (lf 1499191) (lf 12765570287955625001034) (lf 3293473)) (node (lf 828746454143238280) (lf 614467) (lf 15101296856) (lf 3539291)) (node (lf 1482915) (lf 8043708269824413548682) (lf 15772246187) (lf 113259361976336))) (node (node (node (lf 1812062219) (lf 11677769774) (lf 1812062219) (lf 1812062219)) (lf 792729753094504590) (lf 12617996332616565440534) (lf 136905641238713)) (node (node (lf 10134659219) (lf 123159664394326) (lf 10134659219) (lf 10134659219)) (lf 31339772813337) (lf 68725987057755) (lf 3522863)) (node (lf 14698127515) (lf 1876181) (lf 860261) (lf 3359083)) (node (lf 88858040197222780681601030) (lf 5302214727) (lf 1925327) (lf 10201096216))) (node (node (node (lf 9887797121270329483274) (lf 126456051843126) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 63225610018867) (lf 66526963769429) (lf 1056863)) (node (node (lf 1237015) (lf 15369764960) (lf 1237015) (lf 1237015)) (lf 12416524441) (lf 123709890977997) (lf 3473723)) (node (lf 10537361557) (lf 127008023109831) (lf 15638257863) (lf 3342709)) (node (lf 11342766217) (lf 794701) (lf 64329148555347) (lf 102265050841116)))) (node (node (node (node (lf 2617319431) (lf 1335363) (lf 2617319431) (lf 2617319431)) (lf 102816082649227) (lf 120410953375891) (lf 66528306159701)) (node (node (lf 113809185431687) (lf 14362001475) (lf 113809185431687) (lf 113809185431687)) (lf 3825639475) (lf 123709622395033) (lf 3547567)) (node (node (lf 14429905047) (lf 133056611369066) (lf 14429905047) (lf 14429905047)) (lf 16980074669) (lf 6510338139) (lf 3277139)) (node (lf 352291) (lf 50033081278475) (lf 1925227) (lf 3473791))) (node (node (node (lf 13356032135) (lf 16241680498) (lf 13356032135) (lf 13356032135)) (lf 1433647) (lf 14832836821) (lf 136905641074869)) (node (node (lf 79724123619464) (lf 16913031292) (lf 79724123619464) (lf 79724123619464)) (lf 1396146674501828646) (lf 121510733439179) (lf 3260709)) (node (lf 972878684850651272) (lf 1663171) (lf 15101296856) (lf 3408225)) (node (lf 1482925) (lf 630859) (lf 8389501035) (lf 15369109520))) (node (node (node (lf 5033517067) (lf 133052584837166) (lf 5033517067) (lf 5033517067)) (lf 26941189333009) (lf 118211661586583) (lf 136905574121656)) (node (node (lf 12013723795) (lf 128657222615126) (lf 12013723795) (lf 12013723795)) (lf 66524279136281) (lf 68725718605901) (lf 3326259)) (node (lf 14698111123) (lf 56630151028807) (lf 1908965) (lf 3285391)) (node (lf 127005875314855) (lf 12322848423038629232654) (lf 1695919) (lf 119856968712216))) (node (node (node (lf 112711552868493) (lf 138550679928886) (lf 112711552868493) (lf 112711552868493)) (lf 63225610002451) (lf 66526963769369) (lf 8658067553)) (node (node (lf 47830433718279) (lf 136354475212896) (lf 47830433718279) (lf 47830433718279)) (lf 9150418326558640242840) (lf 139103053766861) (lf 3547567)) (node (lf 14832345229) (lf 8486430125394151096454) (lf 127008828350631) (lf 3424633)) (node (lf 15637815465) (lf 794641) (lf 1666395641519816786) (lf 119857237147676))))) (node (node (node (node (node (lf 1138823) (lf 128653330300956) (lf 1138823) (lf 1138823)) (lf 1400875) (lf 63228026216531) (lf 134706483716275)) (node (node (lf 43431850270731) (lf 119859250413626) (lf 43431850270731) (lf 43431850270731)) (lf 100617462112403) (lf 119311441764505) (lf 3187075)) (node (node (lf 118207768879251) (lf 15705350250) (lf 118207768879251) (lf 118207768879251)) (lf 172627285327898) (lf 139103322218701) (lf 3293509)) (node (lf 1261718) (lf 860233) (lf 7047274569) (lf 3187075))) (node (node (node (lf 4765048839) (lf 14362632278) (lf 4765048839) (lf 4765048839)) (lf 8633913991695749628042) (lf 8929206032956583854226) (lf 68727597867061)) (node (node (lf 13892706443) (lf 15033983072) (lf 13892706443) (lf 13892706443)) (lf 1482931) (lf 9150593986187843240088) (lf 3178773)) (node (node (lf 48929945346057) (lf 138555109113976) (lf 48929945346057) (lf 48929945346057)) (lf 2072749) (lf 6376054863) (lf 3490135)) (node (lf 1466531) (lf 129206509478091) (lf 1630362445917470762) (lf 9663963152))) (node (node (node (lf 84122371432583) (lf 102266258800686) (lf 84122371432583) (lf 84122371432583)) (lf 1360113478899384334) (lf 16443416725) (lf 66528306077753)) (node (node (lf 1204243) (lf 15369617486) (lf 1204243) (lf 1204243)) (lf 100617327796375) (lf 990912328639266970) (lf 3522857)) (node (lf 50029725442059) (lf 1679555) (lf 106994141370980030466244642) (lf 3162467)) (node (lf 30239724216359) (lf 14832738507) (lf 8389500973) (lf 138548129792016))) (node (node (node (lf 10403045515) (lf 13087719478) (lf 10403045515) (lf 10403045515)) (lf 11879702697) (lf 1777753) (lf 14020102025498824900700)) (node (node (lf 15944596496403) (lf 15369715802) (lf 15944596496403) (lf 15944596496403)) (lf 136901614297269) (lf 68725987057741) (lf 3473719)) (node (lf 120409073868939) (lf 47834057990151) (lf 1612345848116297798) (lf 3482023)) (node (lf 8486322021408760414342) (lf 647245) (lf 1056877) (lf 128653061865496)))) (node (node (node (node (lf 1204363) (lf 11677319203) (lf 1204363) (lf 1204363)) (lf 58827831877675) (lf 102157552558725185994768402) (lf 134156727894194)) (node (node (lf 43433863536651) (lf 126456320278586) (lf 43433863536651) (lf 43433863536651)) (lf 133602945163411) (lf 136903762043081) (lf 3318163)) (node (node (lf 118207768879239) (lf 16644874360) (lf 118207768879239) (lf 118207768879239)) (lf 12550758555) (lf 139103053652125) (lf 3244363)) (node (lf 18143888220177) (lf 15638143177) (lf 8121032777) (lf 3416479))) (node (node (node (lf 11208302727) (lf 1876003) (lf 11208302727) (lf 11208302727)) (lf 11068532859376786292748) (lf 7852433491) (lf 139104933028083)) (node (node (lf 7600842263877932630150) (lf 15704342595) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 16443187381) (lf 1794139) (lf 3522841)) (node (lf 101715094462601) (lf 1507504) (lf 6510321697) (lf 3391835)) (node (lf 10773348927599370633250) (lf 120410416439435) (lf 15906726091) (lf 102264245534736))) (node (node (node (lf 900812294115631238) (lf 117659421818926) (lf 900812294115631238) (lf 900812294115631238)) (lf 11879702671) (lf 12617996333166656897094) (lf 13872528070710125068344)) (node (node (lf 3422773267) (lf 136353267253326) (lf 3422773267) (lf 3422773267)) (lf 101167352037526) (lf 1810525) (lf 3408175)) (node (lf 10537361555) (lf 1876169) (lf 8929278099347788546210) (lf 3408231)) (node (lf 56628540203047) (lf 14832738445) (lf 1067481769849749676) (lf 95667712540696))) (node (node (node (lf 13624369291) (lf 123157516910646) (lf 13624369291) (lf 13624369291)) (lf 797232803100295312) (lf 66526963769431) (lf 16980549853)) (node (node (lf 86321931657363) (lf 136354072559706) (lf 86321931657363) (lf 86321931657363)) (lf 136901614297257) (lf 68725718491165) (lf 3359035)) (node (lf 10478164982626875818004) (lf 118211393167559) (lf 15638257891) (lf 3178869)) (node (lf 89464347826477860678582280) (lf 794703) (lf 1056817) (lf 10940022812)))) (node (node (node (node (lf 1597587) (lf 12482723875) (lf 1597587) (lf 1597587)) (lf 58827831861259) (lf 118211795902611) (lf 133605831098546)) (node (node (lf 113809185431691) (lf 138550948364346) (lf 113809185431691) (lf 113809185431691)) (lf 8929043885775664726162) (lf 123709622493337) (lf 3449251)) (node (node (lf 118209782145171) (lf 133056342933606) (lf 118209782145171) (lf 118209782145171)) (lf 1532077) (lf 9298167940976811278492) (lf 3457359)) (node (lf 1297089471455625232) (lf 50033081294923) (lf 136904835670185) (lf 3383707))) (node (node (node (lf 13355835527) (lf 15704342563) (lf 13355835527) (lf 13355835527)) (lf 11879686285) (lf 14832804051) (lf 139104664576181)) (node (node (lf 3288604689) (lf 16643981379) (lf 3288604689) (lf 3288604689)) (lf 31339772796967) (lf 12765570287955625000986) (lf 3326241)) (node (lf 972861642219094152) (lf 680003) (lf 15101296856) (lf 3244381)) (node (lf 1417385) (lf 8634004080183119200394) (lf 129207851638955) (lf 117657408552976))) (node (node (node (lf 5033287691) (lf 15369355310) (lf 5033287691) (lf 5033287691)) (lf 1450033) (lf 119311441748167) (lf 136905641107641)) (node (node (lf 10403094675) (lf 14362124374) (lf 10403094675) (lf 10403094675)) (lf 66524279136309) (lf 53332555816989) (lf 3162419)) (node (lf 120407060603027) (lf 1026937276964864194) (lf 893029) (lf 3391851)) (node (lf 88859811120682653817520134) (lf 5302214671) (lf 1925295) (lf 13087473688))) (node (node (node (lf 86321394720907) (lf 128655075131446) (lf 86321394720907) (lf 86321394720907)) (lf 63225878454323) (lf 53332287332377) (lf 25636634718)) (node (node (lf 30238247673875) (lf 126458870415456) (lf 30238247673875) (lf 30238247673875)) (lf 16711622825) (lf 139103322218715) (lf 3506491)) (node (lf 121506572230805) (lf 118211393151111) (lf 15638257831) (lf 3252619)) (node (lf 15637749927) (lf 630801) (lf 64329148555315) (lf 13087506460)))) (node (node (node (node (lf 1543626759) (lf 1597603) (lf 1543626759) (lf 1543626759)) (lf 129205167022219) (lf 133605092909203) (lf 66528306159669)) (node (node (lf 11745239183) (lf 14362894422) (lf 11745239183) (lf 11745239183)) (lf 7852171315) (lf 136904298930329) (lf 3383707)) (node (node (lf 118209782145159) (lf 136355146301546) (lf 118209782145159) (lf 118209782145159)) (lf 16980074653) (lf 6510338135) (lf 3359063)) (node (lf 417827) (lf 58829979607051) (lf 59930565173291) (lf 3506559))) (node (node (node (lf 13745036271623) (lf 16643981347) (lf 13745036271623) (lf 13745036271623)) (lf 26941189349391) (lf 16443449557) (lf 9150688575524852891828)) (node (node (lf 792713258540826760) (lf 117661569302606) (lf 792713258540826760) (lf 792713258540826760)) (lf 1396146674501828630) (lf 121510733439131) (lf 3309861)) (node (lf 1269787) (lf 1728707) (lf 1859683) (lf 3440993)) (node (lf 1876141) (lf 6241755211) (lf 7315742797) (lf 126453501706256))) (node (node (node (lf 9597722763) (lf 136351119769646) (lf 9597722763) (lf 9597722763)) (lf 3288719401) (lf 118761685926086) (lf 136905573990584)) (node (node (lf 14161207443) (lf 133055269191766) (lf 14161207443) (lf 14161207443)) (lf 66524279119897) (lf 51133398229021) (lf 3391797)) (node (lf 12550627467) (lf 43435608825863) (lf 1941733) (lf 3375473)) (node (lf 100617059360903) (lf 113813078204559) (lf 128658297176238) (lf 123155503644696))) (node (node (node (lf 918828891648401546) (lf 12482797626) (lf 918828891648401546) (lf 918828891648401546)) (lf 63225878437907) (lf 66526426767385) (lf 1056889)) (node (node (lf 47832447000599) (lf 138553498501216) (lf 47832447000599) (lf 47832447000599)) (lf 1531963) (lf 121510733389981) (lf 3178821)) (node (lf 990878240020267148) (lf 8486466154191170060422) (lf 15503777959) (lf 3449251)) (node (lf 12416524425) (lf 1728595) (lf 1666395641519816754) (lf 123155772080156))))) (node (node (node (node (node (lf 1204359) (lf 133051376877596) (lf 1204359) (lf 1204359)) (lf 32438747504683) (lf 50033618214931) (lf 134706483585203)) (node (node (lf 25839664226311) (lf 123157785346106) (lf 25839664226311) (lf 25839664226311)) (lf 133602945179827) (lf 123709622509769) (lf 3260675)) (node (node (lf 10268893319) (lf 16241279077) (lf 10268893319) (lf 10268893319)) (lf 1414162721943142426) (lf 123709890863261) (lf 3342661)) (node (lf 1261710) (lf 14564270279) (lf 7047274537) (lf 3219847))) (node (node (node (lf 79187223900077411688054791) (lf 14631067738) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 1417261) (lf 8929206034056095482002) (lf 112434528969722038816768052)) (node (node (lf 11745222791) (lf 1876163) (lf 11745222791) (lf 11745222791)) (lf 12148170901) (lf 9150562459341049888920) (lf 3375385)) (node (lf 84628054252200188107210772) (lf 2072733) (lf 1843297) (lf 3539287)) (node (lf 1859747) (lf 129207314784459) (lf 1630362445917274154) (lf 10939924496))) (node (node (node (lf 92918464454791) (lf 11677491246) (lf 92918464454791) (lf 92918464454791)) (lf 1360112928808026126) (lf 1761367) (lf 66528305946681)) (node (node (lf 3422724115) (lf 126457662455886) (lf 3422724115) (lf 3422724115)) (lf 828762948696850582) (lf 120960977617050) (lf 3162411)) (node (lf 50031738724379) (lf 1745091) (lf 133606435250403) (lf 3309923)) (node (lf 56628003282983) (lf 15906480331) (lf 139104127639757) (lf 85772107743256))) (node (node (node (lf 11476787339) (lf 113261912113206) (lf 11476787339) (lf 11476787339)) (lf 11879702673) (lf 53332287348821) (lf 1711438235534524524)) (node (node (lf 29139004497941) (lf 126458467762266) (lf 29139004497941) (lf 29139004497941)) (lf 12416639145) (lf 53332555702301) (lf 3506487)) (node (lf 8043618171440365453450) (lf 56630151012359) (lf 1612345848116297766) (lf 3391859)) (node (lf 8486322024707295297670) (lf 5302231057) (lf 1056873) (lf 133051108442136)))) (node (node (node (node (lf 1335435) (lf 11678277678) (lf 1335435) (lf 1335435)) (lf 32438747488267) (lf 102158438002440724053245970) (lf 134156727763122)) (node (node (lf 43433863536647) (lf 128655343566906) (lf 43433863536647) (lf 43433863536647)) (lf 133603213598867) (lf 119311441666201) (lf 3326211)) (node (node (lf 118209782161559) (lf 16912449637) (lf 118209782161559) (lf 118209782161559)) (lf 102816351084699) (lf 9298167940976811344076) (lf 3342667)) (node (lf 53328528777241) (lf 14564270217) (lf 8121032745) (lf 3441021))) (node (node (node (lf 13355786375) (lf 1876131) (lf 13355786375) (lf 13355786375)) (lf 11879686315) (lf 5704933397) (lf 136905641320661)) (node (node (lf 1187857) (lf 15705071722) (lf 1187857) (lf 1187857)) (lf 1482901) (lf 51133398278219) (lf 3490077)) (node (lf 119309428007063) (lf 1597507) (lf 6510288929) (lf 3440987)) (node (lf 1384611) (lf 129206509461643) (lf 15772442827) (lf 9664225296))) (node (node (node (lf 900812294652502150) (lf 119858445107246) (lf 900812294652502150) (lf 900812294652502150)) (lf 11745452175) (lf 12617996333166656897046) (lf 13872528070709319761976)) (node (node (lf 5570256915) (lf 138552290541646) (lf 5570256915) (lf 5570256915)) (lf 100617260679318) (lf 53332555817045) (lf 3440943)) (node (lf 10537361547) (lf 1745101) (lf 1876069) (lf 3424615)) (node (lf 56628003266567) (lf 1062970472097464460) (lf 1135037413527748780) (lf 100065759117336))) (node (node (node (lf 15944059559947) (lf 12214640694) (lf 15944059559947) (lf 15944059559947)) (lf 1466419) (lf 53332287348761) (lf 16980484317)) (node (node (lf 954862087250813074) (lf 138553095848026) (lf 954862087250813074) (lf 954862087250813074)) (lf 12416622745) (lf 105181121517887267174711324) (lf 3391803)) (node (lf 10478164982626875817996) (lf 127008023060679) (lf 128108608643271) (lf 3277173)) (node (lf 11879653543) (lf 6510206993) (lf 1657395038865129520) (lf 95667980976156)))) (node (node (node (node (lf 873787397950750854) (lf 12483584058) (lf 873787397950750854) (lf 873787397950750854)) (lf 90068884478223274941366282) (lf 133605361361107) (lf 2007157)) (node (node (lf 9731956871) (lf 13825065027) (lf 9731956871) (lf 9731956871)) (lf 8929061900174174208146) (lf 136903762026649) (lf 3482023)) (node (node (lf 12282159239) (lf 136354877866086) (lf 12282159239) (lf 12282159239)) (lf 1532061) (lf 9298154428528259072156) (lf 3490127)) (node (lf 1335331) (lf 58829979623499) (lf 1049465172316979368) (lf 3408255))) (node (node (node (lf 11208417415) (lf 15704809578) (lf 11208417415) (lf 11208417415)) (lf 1417357) (lf 16443416787) (lf 139104933028053)) (node (node (lf 97316511015049) (lf 16644595832) (lf 97316511015049) (lf 97316511015049)) (lf 31339772796951) (lf 12765570287955624935450) (lf 3178789)) (node (lf 972878684850667668) (lf 811075) (lf 1843420) (lf 3318163)) (node (lf 1482921) (lf 8634058123378647646346) (lf 1062978719843958954) (lf 119856431841296))) (node (node (node (lf 2885902347) (lf 126455514972206) (lf 2885902347) (lf 2885902347)) (lf 26941189365777) (lf 119311441748119) (lf 136904835801273)) (node (node (lf 12013707411) (lf 15369683030) (lf 12013707411) (lf 12013707411)) (lf 31339772715033) (lf 68725718605909) (lf 3277107)) (node (lf 120409073885339) (lf 1630279) (lf 958565) (lf 3457387)) (node (lf 100617059377319) (lf 5302181903) (lf 1892559) (lf 113259898847256))) (node (node (node (lf 95118293082253) (lf 133053121708086) (lf 95118293082253) (lf 95118293082253)) (lf 32439284424723) (lf 66526426865689) (lf 8658067577)) (node (node (lf 47830433718291) (lf 128657893703776) (lf 47830433718291) (lf 47830433718291)) (lf 16711622809) (lf 123709890977949) (lf 3522875)) (node (lf 10537361549) (lf 127008023044231) (lf 15504007367) (lf 3375481)) (node (lf 12416589993) (lf 794697) (lf 64329148424243) (lf 113260167282716)))) (node (node (node (node (lf 2617368583) (lf 13825064995) (lf 2617368583) (lf 2617368583)) (lf 6862972516324592599178) (lf 133605361344659) (lf 68727329415253)) (node (node (lf 13892722831) (lf 14630469699) (lf 13892722831) (lf 13892722831)) (lf 7852204085) (lf 136903761928345) (lf 3424519)) (node (node (lf 7896026202252887867526) (lf 138554169589866) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1482909) (lf 6510338127) (lf 3408215)) (node (lf 811043) (lf 99739700883462732043010058) (lf 59930564976683) (lf 3539327))) (node (node (node (lf 40133852209159) (lf 16644333688) (lf 40133852209159) (lf 40133852209159)) (lf 25841409253391) (lf 14564368533) (lf 9298262528114529304756)) (node (node (lf 96766755192972) (lf 119860592590926) (lf 96766755192972) (lf 96766755192972)) (lf 1396146674501730326) (lf 121510733373595) (lf 3326245)) (node (lf 32437539397651) (lf 1859779) (lf 63229100089443) (lf 3490145)) (node (lf 1876149) (lf 761933) (lf 7315742765) (lf 128652524994576))) (node (node (node (lf 10403029131) (lf 138550143057966) (lf 10403029131) (lf 10403029131)) (lf 3288719377) (lf 118761685926038) (lf 136904768684216)) (node (node (lf 12013756563) (lf 136353804124246) (lf 12013756563) (lf 12013756563)) (lf 66524279021593) (lf 68725718605853) (lf 3359031)) (node (lf 14698111115) (lf 56630687899719) (lf 2007269) (lf 3408241)) (node (lf 127005875364007) (lf 13893197967) (lf 8657936489) (lf 10201374744))) (node (node (node (lf 918828892453707914) (lf 13087752250) (lf 918828892453707914) (lf 918828892453707914)) (lf 92487031301390908245950482) (lf 103972048137830297449857048) (lf 8658034785)) (node (node (lf 47832446984211) (lf 15435874405) (lf 47832446984211) (lf 47832446984211)) (lf 32439015923739) (lf 139103053766813) (lf 3195205)) (node (lf 10403111055) (lf 1646665) (lf 1044962122311188646) (lf 3473785)) (node (lf 15637881001) (lf 50033618231379) (lf 1666395641519685682) (lf 10469810204))))) (node (node (node (node (node (lf 1335431) (lf 136349911810076) (lf 1335431) (lf 1335431)) (lf 25841543503883) (lf 63227757748243) (lf 133605898215603)) (node (node (lf 43431850270727) (lf 12483076154) (lf 43431850270727) (lf 43431850270727)) (lf 133603213615283) (lf 136904298930391) (lf 3285391)) (node (node (lf 12282175639) (lf 16242221170) (lf 12282175639) (lf 12282175639)) (lf 12550824107) (lf 139103322218653) (lf 3211591)) (node (lf 1228942) (lf 15638012103) (lf 66527500755017) (lf 3375485))) (node (node (node (lf 9597689991) (lf 15033172003) (lf 9597689991) (lf 9597689991)) (lf 3288703019) (lf 5973385299) (lf 112434676543674628493180980)) (node (node (lf 13892706439) (lf 15435874371) (lf 13892706439) (lf 13892706439)) (lf 16443154611) (lf 9150593986187843141784) (lf 3408153)) (node (lf 84628054252200188107210760) (lf 1135009372759752860) (lf 6510321753) (lf 3178841)) (node (lf 335907) (lf 120410282221707) (lf 1630361895557480490) (lf 95667175669776))) (node (node (node (lf 92919001325703) (lf 13087653934) (lf 92919001325703) (lf 92919001325703)) (lf 97318524510351) (lf 48934106488855) (lf 13872528070710125199448)) (node (node (lf 1812127763) (lf 128656685744206) (lf 1812127763) (lf 1812127763)) (lf 101167352135846) (lf 120960977551514) (lf 3457325)) (node (lf 50031738707987) (lf 1679561) (lf 8634112179769926238370) (lf 3342691)) (node (lf 56628540153895) (lf 13758980237) (lf 130307900154029) (lf 10200834072))) (node (node (node (lf 13624270987) (lf 117659958689846) (lf 13624270987) (lf 13624270987)) (lf 11879686289) (lf 66526426882133) (lf 1711438235534524508)) (node (node (lf 46731190542357) (lf 128657491050586) (lf 46731190542357) (lf 46731190542357)) (lf 12416639129) (lf 68725987057693) (lf 3522871)) (node (lf 1286173) (lf 56630687883271) (lf 1612345848116068390) (lf 3424627)) (node (lf 1384489) (lf 6510207049) (lf 8657903665) (lf 136349643374616)))) (node (node (node (node (lf 1597579) (lf 12214255651) (lf 1597579) (lf 1597579)) (lf 58827831894059) (lf 102158438020455122562727954) (lf 1099011914909499570)) (node (node (lf 9731956875) (lf 133053390143546) (lf 9731956875) (lf 9731956875)) (lf 6863008549520194945170) (lf 136903762043033) (lf 3350935)) (node (node (lf 12282159251) (lf 16913309820) (lf 12282159251) (lf 12282159251)) (lf 102816283967642) (lf 8265136760400524181660) (lf 3408207)) (node (lf 53328528777233) (lf 15638012041) (lf 136904835915977) (lf 3539325))) (node (node (node (lf 10134610055) (lf 15435874339) (lf 10134610055) (lf 10134610055)) (lf 1417387) (lf 7852499029) (lf 136905641320629)) (node (node (lf 1140973581) (lf 16241279043) (lf 1140973581) (lf 1140973581)) (lf 2007221) (lf 51133398278171) (lf 3522845)) (node (lf 119309428007049) (lf 581699) (lf 106390194929471084095537184) (lf 3490139)) (node (lf 1417379) (lf 129207314768011) (lf 15772442795) (lf 13087408144))) (node (node (node (lf 1138699) (lf 123156980039726) (lf 1138699) (lf 1138699)) (lf 11745419407) (lf 12617996333166656798742) (lf 136905641238745)) (node (node (lf 5570453523) (lf 119861129461846) (lf 5570453523) (lf 5570453523)) (lf 1515577) (lf 53332555817037) (lf 3457327)) (node (lf 12550643867) (lf 1876173) (lf 827491) (lf 3457383)) (node (lf 56628540137479) (lf 1695823) (lf 1925351) (lf 102264782405656))) (node (node (node (lf 24740957921293) (lf 15369420854) (lf 24740957921293) (lf 24740957921293)) (lf 32439284441139) (lf 66526426882073) (lf 139104597410012)) (node (node (lf 954862087519248530) (lf 15033213024) (lf 954862087519248530) (lf 954862087519248530)) (lf 16711622837) (lf 123709890978005) (lf 3440955)) (node (lf 86322065875085) (lf 118210990497927) (lf 128108608643239) (lf 3309941)) (node (lf 12416524455) (lf 647185) (lf 1990771) (lf 100066027552796)))) (node (node (node (node (lf 1105927) (lf 1597475) (lf 1105927) (lf 1105927)) (lf 129205167038635) (lf 133605361377491) (lf 68727597867123)) (node (node (lf 96216999387271) (lf 13826023502) (lf 96216999387271) (lf 96216999387271)) (lf 1482805) (lf 136904298930377) (lf 3514795)) (node (node (lf 14429642887) (lf 138553901154406) (lf 14429642887) (lf 14429642887)) (lf 2072763) (lf 9298167940976408625308) (lf 3162451)) (node (lf 319523) (lf 58829979639883) (lf 1117020815994978472) (lf 3441023))) (node (node (node (lf 13355901063) (lf 16241279011) (lf 13355901063) (lf 13355901063)) (lf 1941677) (lf 14295916693) (lf 139104933028021)) (node (node (lf 792713258540826760) (lf 16912449603) (lf 792713258540826760) (lf 792713258540826760)) (lf 30239992635415) (lf 12765570287405265141786) (lf 3227941)) (node (lf 972878684850667656) (lf 1630403) (lf 1843416) (lf 3375457)) (node (lf 1876137) (lf 1679437) (lf 1941613) (lf 123154966773776))) (node (node (node (lf 5033385995) (lf 128654538260526) (lf 5033385995) (lf 5033385995)) (lf 3288719405) (lf 119311441649815) (lf 136905574121688)) (node (node (lf 10403111059) (lf 126458199326806) (lf 10403111059) (lf 10403111059)) (lf 66524279136297) (lf 51133398294557) (lf 3309875)) (node (lf 12550627475) (lf 47834058006599) (lf 1876195) (lf 3539307)) (node (lf 100616656707719) (lf 43435743043599) (lf 1892527) (lf 117657945423896))) (node (node (node (lf 112710479126669) (lf 136351656640566) (lf 112710479126669) (lf 112710479126669)) (lf 63225878470707) (lf 53332287234073) (lf 1056893)) (node (node (lf 30238247673863) (lf 133055940280416) (lf 30238247673863) (lf 30238247673863)) (lf 136901614182553) (lf 139103053766869) (lf 3350935)) (node (lf 14832345237) (lf 7896134315035445444742) (lf 15504007335) (lf 3408249)) (node (lf 11879653513) (lf 598033) (lf 63228563054643) (lf 117658213859356)))) (node (node (node (node (lf 4764852231) (lf 13825761358) (lf 4764852231) (lf 4764852231)) (lf 8633859947400709554314) (lf 8043744303020015894674) (lf 68727329415221)) (node (node (lf 113811198713999) (lf 14631329882) (lf 113811198713999) (lf 113811198713999)) (lf 11363716797751741530132) (lf 9150593986187843240136) (lf 3490055)) (node (node (lf 1253401) (lf 136355683172466) (lf 1253401) (lf 1253401)) (lf 2072757) (lf 6376087639) (lf 3424599)) (node (lf 1368227) (lf 99740291179273090748661770) (lf 58830516477995) (lf 83572547584016))) (node (node (node (lf 40133852274697) (lf 16912769148) (lf 40133852274697) (lf 40133852274697)) (lf 1360113478899417126) (lf 16443482325) (lf 9298276040562678857908)) (node (node (lf 96766755192968) (lf 123159127523406) (lf 96766755192968) (lf 96766755192968)) (lf 1396146124410372118) (lf 120410684874907) (lf 3309863)) (node (lf 50029725442067) (lf 11953940565911115726914) (lf 106993846205060452603936802) (lf 3514795)) (node (lf 1026919682631073954) (lf 893005) (lf 68726792478765) (lf 133050571571216))) (node (node (node (lf 11476770955) (lf 102266795671606) (lf 11476770955) (lf 11476770955)) (lf 11879702701) (lf 118761685827734) (lf 1121530463204868280)) (node (node (lf 14161240211) (lf 138552827412566) (lf 14161240211) (lf 14161240211)) (lf 11511025036863824265240) (lf 68725987057749) (lf 3408183)) (node (lf 14698373275) (lf 56629748359175) (lf 1892455) (lf 3441009)) (node (lf 127005875298439) (lf 13893165199) (lf 893033) (lf 15369175064))) (node (node (node (lf 1171471) (lf 113262180548666) (lf 1171471) (lf 1171471)) (lf 92487031319405306755432466) (lf 123709622509781) (lf 1056865)) (node (node (lf 47832446984199) (lf 15436914790) (lf 47832446984199) (lf 47832446984199)) (lf 172627285393450) (lf 139103322218709) (lf 3227973)) (node (lf 10335993998) (lf 598087) (lf 1908841) (lf 3506553)) (node (lf 15637749897) (lf 63227757764691) (lf 1666395090623021106) (lf 15369207836))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x213a492c41708b5 0x232a493c7b704ba 0x24ae47c892987d6 0x24b60cb819d0ac9) (w 0x1b323a4c7930e91 0x24c63a6892f8ef6 0x24ce479858111f1 0x245447984790fc1)) (q (w 0x24de3bd8778926b 0x1d7e3bc877b0ebd 0x1b223bcc48d06a5 0x1dec39d49398f26) (w 0x24f62c086469277 0x24fe34d87910ce5 0x1e424a0c7930ee9 0x19cc39b89438f26))) (q (q (w 0x1d263a48774928b 0x1eea4a3c7930dd5 0x1cd435d494987f2 0x252e19f81ab0e06) (w 0x15a44a6c6950e9d 0x25460f782c8929f 0x19cc4a1c9430ee9 0x1b724aac93d12a7)) (q (w 0xea426049419282 0x25661fc87bc92af 0x1f024adc1cb047d 0x257e47c895d87f2) (w 0x61a4b0c79b0ce5 0x146c4674963820a 0x147c47049658a32 0x9024b2c96511a2)))) (q (q (q (w 0xa3400a4967841e 0x1e0c36949698346 0x1b4e0d5827d0d6a 0x18fa4b5c1190311) (w 0x188c332496d8556 0x16342f6496f8cea 0x1d7c2f6497184b6 0x19d42dc85810c9a)) (q (w 0x25ce150828e8ebf 0x18324bac4f30a69 0x126429b49778c56 0x25ee24d853692f3) (w 0x60a4bec109030d 0x2606425897f8212 0x60c083810910cd 0x261605481849307))) (q (q (w 0x261e44d88230029 0x262624481090265 0x262e42080a910c9 0x1cf24c6c0a10029) (w 0x1d8c389473d8e7e 0xbd424d865e8e27 0x263e2ac855d1216 0x1b8238ac73f0e29)) (q (w 0x1e4c39449918d26 0x1bca4cac7371327 0x1e2c37649978d2e 0x265e4cb872e9333) (w 0x209644f88250029 0x524cdc9930f0d 0x524cec83f1172 0x524cfc8291146))))) (q (q (q (q (w 0x53440ac87d102a 0x8c419349a18296 0x1c124d2c32b1347 0x1e5c33949a78d1e) (w 0x26ae28185349353 0x14dc24c849306a6 0x140c27f8352935b 0x13e41d084c6935f)) (q (w 0x1de624187789363 0x26ce2908523119d 0x26d641280a31179 0x90c4dbc6950d9d) (w 0x267c05188be9373 0x22ec05180149377 0x26ec28d889b1046 0x147429188d0937b))) (q (q (w 0x1e1a4dec9bd137f 0x2a442749399272 0xb3c15e49c1917e 0x219c28f88689387) (w 0x235428f88e2938b 0x27264168014938f 0x57400a49cb86a6 0x208c46789cd82b2)) (q (w 0x273e29085231136 0x274619c833b0981 0x1b924e9c7930db9 0x157433749d58d2e) (w 0x1dec38f49d78ab6 0x1c6e3c9871a93b3 0x1a6439249db8eea 0x218c408801493bb)))) (q (q (q (w 0x27863b1879893bf 0x90c367c6730d9e 0xb9c083813093c7 0x1b4634c86d093cb) (w 0x27a639289e78486 0xd4a4f5c9d90e21 0x11ac43b49ed89f2 0x1e224f7c86b10ce)) (q (w 0x98c0df49f18f16 0x2354411884b0622 0x6124f9c2311102 0x27de0ad89f58146) (w 0x21744fcc25f037d 0x524fdc90f107e 0x218c408886513ee 0x9fc34386d493fb))) (q (q (w 0x98c42e46878d72 0x208c0df46b993f6 0x1bec19f49fb91aa 0x243c41f81be93ff) (w 0x6ac34786bc907f 0x1af605081848d1f 0x55c500c1010305 0x2816315865a9407)) (q (w 0x182a4fcc26313f1 0x622503c5570aba 0x146c4404a0982be 0x2844244a0b910a) (w 0x68c1664a0d8146 0x55c4124a0f833e 0x622508c15f02b6 0x1182509c15b0142)))))) (q (q (q (q (q (w 0x5250ac3370676 0x5250bc15b02ae 0x60c164806301ba 0x1b7a50cc119030e) (w 0xafc1808a1b9332 0x287e315860a943b 0x60c0c281111319 0x28860ac8182931b)) (q (w 0x1c74511c78b0e55 0x289e3a68566944b 0x289a514c9af0a69 0x19d447c4a278d26) (w 0x19fc47c4a2b8cf2 0x27742274a2d8cf6 0xc8c0df49dd8dce 0x20a641488f111f6))) (q (q (w 0x6fa497c92f0dc1 0x196c32e82af03f2 0xf0c29a4a2f8462 0x67c0d182c69463) (w 0x126c4c78a2f1467 0x28be173832b0c82 0xab4220817701dd 0x28d619b837a82ef)) (q (w 0x27e412482a3058d 0x3440bb49f99466 0x4e409b853302ef 0x28de0b880ee9467) (w 0x10f41568a3981a6 0x41c4f28a330306 0xeac2604a3385ce 0x28f620188e49477)))) (q (q (q (w 0x16042b34a3f9226 0x203442380149483 0x285450780149487 0x11040b980ee948b) (w 0x207c00a417381a6 0x14f447a4a47912e 0x292e15280ee9493 0x29362ab855d0c11)) (q (w 0x104e241841308b9 0x1e6a527c19f03c1 0x157432c479b8e7e 0x1a543b04a518ab2) (w 0x212c235885a8ec3 0x23ec26e88e094a7 0x1e4c3a84a558ff6 0x295e10783028ea3))) (q (q (w 0x29660d981b905f1 0x1bbc3b3c77b0ecd 0x17c03280b694b7 0x2976053801480bf) (w 0x72c4724a5f82b2 0x1d443c34a6190d2 0x52c0c14a638b42 0x299e154832694cb)) (q (w 0x1dd2534c7750c99 0x44400a4a6b928e 0x27c43bb4a6d822e 0x91449782b894df) (w 0x29ce497824494e3 0x29c613b820f14e1 0x11262ff84490ad1 0x29d645f852111c1))))) (q (q (q (q (w 0x1ad453bc7830d01 0x84453cc1ab0002 0x2543da4a7b8412 0x29fe23c864a94fb) (w 0x1d92540c0a71375 0x83c1224a838f16 0x1d943c5874a950b 0x2a1e05a81308e97)) (q (w 0x540d781b1064d 0x10f621e80ee9513 0x2a2e09881370622 0x2546c38d0095) (w 0x52547c6830d02 0x612548c115021e 0xc4c10f4a9382a2 0x27c43ae42238446))) (q (q (w 0x2a5e30b85fc952b 0x267a54cca1b057d 0x25043264a9b82b2 0x8b41104941857a) (w 0x1bb43c586ca845b 0x6cc0da8326953b 0x2244107885a953f 0x23dc28e88c89543)) (q (w 0x21ac28e88649547 0x146428e88bc954b 0x9dc1824a7594ea 0x2aa60e58244954f) (w 0x2a9c34cc6990de9 0x185c33346f58f1e 0x29fe16c8a7e8f1f 0x1522555c1cb0ad1)))) (q (q (q (w 0x1e1a2a4c1a50aae 0x2abe1808aad928e 0x198a558c0a7030d 0x146c45d4ab389ce) (w 0x16045344ab5917e 0x2ade2c0864c94d3 0x1eca55cca1b0571 0x9dc2ff4abb87f2)) (q (w 0x2afe0328184957b 0x13dc4f64ac180d2 0x13224f6c4c109ef 0x26fc55a4ac3939a) (w 0x2ad606d8182937f 0x1d52562c36b09ed 0x2b263788ac78ec6 0x22141078aa70b4e))) (q (q (w 0xabc3374acb91ee 0x2b3e13b8300959b 0xc0a568c20f0b49 0x1d4a564c5a51592) (w 0x147452347538f16 0x9a405b4ad3933e 0x2b2e29e8aca95ab 0x297256bc69905fd)) (q (w 0x218c4088aa50146 0x26ec28c89b49023 0x26d653a83cf014e 0x221252ec1cb0571) (w 0x5640ab88830a32 0x23cc28c88e495b3 0xce419d84c895b7 0x23cc28e88c495bb))))))) (q (q (q (q (q (q (w 0x1c5e3c1871695bf 0x1d342244ae18df6 0x1b3434886930eca 0x1c22224c2450d96) (w 0xe7437d87098f06 0x297c3ea4765867e 0x18c3e987d90f92 0x2b8e30b88cc94bf)) (q (w 0x2b9605380a91485 0x258a573c3a90991 0xe340604963814e 0x2bae3388ab695d3) (w 0x14da576c5b90cd1 0x18fc3054aef870a 0x2bce01a818695e3 0x14c257ac10f0305))) (q (q (w 0xd4c57bc4310866 0x2bee20b84c895f3 0x293a57ec77b0e99 0x13c4298495192a2) (w 0x2c06278835295ff 0xe601a803908c1 0x1172581c43906a5 0x5640c44b05870a)) (q (w 0x15942cd85ec960f 0xe341a9459b847e 0x12141a94b098876 0xdcc2304b0b88fe) (w 0xaf4497823e961b 0x2c3e24b8352925f 0x195c32e82ab0c79 0x8fc2b085a28557)))) (q (q (q (w 0x1d6c36587550bda 0x1bc434d86910d2a 0x16e418186eb0dda 0x2c02375c20f0ce2) (w 0x1e2c38e475589de 0x279e4f387809623 0x60a589c0df0305 0x2c5e1668b1581ba)) (q (w 0xf8258cc46f0c95 0x9b41874b1b88b2 0x2c7e50d82ba963b 0x166a590cb0b0a6d) (w 0x1a543ad86cd0e9e 0x1b84371869b0d26 0xb642c082bd0dba 0x16522cdc1cb0ce2))) (q (q (w 0x1a5632b865b03fa 0x166a591c1f90cb9 0x298c3344b2584ba 0x2b1c2d24a638ce2) (w 0xdc01783e0964f 0x2cae2b085ec9653 0xf82577caef07c1 0x2cb64e6817d006e)) (q (w 0x1322375c25d0dd5 0x5f41f04b2d965a 0x272c1c28b2f8992 0x4429a853709e2) (w 0x2cb65968007001a 0x2cba375c6eb1159 0x13bc29a4b2f866e 0xc9a596cb2f165a))))) (q (q (q (q (w 0x6bc0d884c109e6 0x2cbe0a8815f139a 0x17542e886eb1151 0x90449c86688dd7) (w 0x24e6338820f0b72 0x130427986eb1171 0x290c59787af10fa 0x27409d815902be)) (q (w 0x60c05380a90146 0xf82375cb2d030e 0x72c4544b2d813a 0x1f4c59288b4965f) (w 0x464084848710c6 0x116c45488ad01e2 0xcdc2ea85d1142a 0x72c4f38aea9663))) (q (q (w 0x17645988a4293cf 0x147c44d8b2d0f5e 0x3c0098337113e 0x147c4c34b318012) (w 0x25441664b33904a 0x43c0c1895181ba 0x1f4c3e48014966b 0x2cde129832a8f93)) (q (w 0x20c441a82f90b36 0x166e32081ad0362 0x2cc619c833b1661 0x20f459cc4870a6d) (w 0x277c59880150b36 0x17642e88a430f92 0x20942908a470baa 0x444084811901e2)))) (q (q (q (w 0x14dc22b83e08b37 0x2cee051818500d6 0x2cf6461852111c5 0x2c7e5538277163d) (w 0x9ac59fc2a90655 0x19a25a0c1b50372 0x2e25a1c69b0f0e 0x23c05e8269009a)) (q (w 0x453b86fa968b 0xfc01d86fb867e 0x49409380e701c6 0xfe1f787b48077) (w 0x62c01d40e78a42 0x185c30688c88077 0xaec325826d0c2a 0x1a6c34b86dd0efe))) (q (q (w 0xb6401d86a50d52 0x1ec446587f5119a 0x225446088650faa 0xf2c5a280e7103a) (w 0xedc29a89af0a0a 0x121c23f848506a6 0x464078867108c6 0x2cf4027800f0212)) (q (w 0x2c7a2cdc59b1676 0x232443f82d9041e 0x1f5446588c71092 0x166c29b46a590ca) (w 0x1b76151828e8b37 0x29de2eb85d30a8d 0x2c7e137827514f1 0x2cee33582af0c7d)))))) (q (q (q (q (q (w 0x2d1e465852111d5 0x29dc50b86dd0c15 0xc5428a498d931a 0x115429b4a17862e) (w 0x522cdc59b1693 0x6b44c64b4b835a 0xbe44b680df0846 0xde419584610552)) (q (w 0x28540c185d70496 0x20942908a46835b 0x199c55682fe931b 0x23b430b8277041e) (w 0x23a4426888311ce 0x199a5a6c67110d2 0x21fc30b820f0dea 0x232442488c7119a))) (q (q (w 0x173c5a6852110ca 0x2cec230860d06f2 0x263406f815701ba 0x2cf45a389af035a) (w 0x18c09d8a150ce2 0x122429a84390996 0x61c0c18537090a 0x9744f341ad8b36)) (q (w 0x20f43d2883105b2 0x543e489df1486 0x2741ef846101be 0x12240d685d50bb2) (w 0x1fc50a853708c6 0x166c0c3818300c6 0x15ec1278a4e835b 0x3741728461059a)))) (q (q (q (w 0x29145078a1901be 0x61c0c18063142a 0xf7c06f898c849f 0x6b4243845f08ba) (w 0x61c0c18063049e 0x12ec29a41ad8b36 0x166e118832a849f 0xaaa37ac32714b2)) (q (w 0x60a4c6c6570aba 0x283e0d6824f1692 0x29b25a6c08f0309 0x13240c1818500ce) (w 0x14dc585882d139a 0x29ac18049cd89e2 0x22c430b82770c96 0x21f436e82d90c1a))) (q (q (w 0x57c43187d31676 0x46408484630276 0x22d445c845b0992 0xcdc19c88a5142a) (w 0x13cc4e680131036 0x283c59c867109de 0x60a0d6c535035a 0x1484432424f849e)) (q (w 0x14843ec49cd90d2 0x188c53d4a0f8faa 0x90401d864b01e6 0x1a4436486a70eee) (w 0x1e1c3c4839b0d36 0x231c2dc866914c6 0x9744f388c50b9e 0x1ec442487f5119a))))) (q (q (q (q (w 0x22f440e88951182 0x14ec07382d90ce2 0xc240df860b03ce 0x2d1c59e8b410626) (w 0x132c59e8b3b141e 0x273414482cc81cf 0x26bc282816501ce 0x108c58583b70a6a)) (q (w 0x1224242824f167a 0x117c2318431090e 0xc404a803308c2 0x60c03f80a7014a) (w 0x2400b8117030e 0x6b40018005000e 0x6b6252853681cf 0x22ea127c347069a))) (q (q (w 0x1a6e4d988bd0a3e 0x1a6c05180a71665 0x2bbc1bd83e08d4f 0x2cc400a837b80d6) (w 0x175441186a7030a 0xed2364c0e70d36 0xf844d9c5d11462 0x1b244e6c003006e)) (q (w 0x1a9c0c3869b1662 0xdec41246c981ce 0x61c364851f139a 0x2cc42ea86a7030a) (w 0x11221bdc0e70d36 0x83c474853d04ee 0x61c441861300fe 0x35c06f815701ba)))) (q (q (q (w 0x271c59880110a8e 0x72c2e888e7119e 0x2cd44e2884d11ca 0x17641bd85d5000a) (w 0x1962224c0e70d36 0xaf42b282cf0afe 0x26bc370874d0c7a 0x1a9e36684970d26)) (q (w 0x2c9429e824311d6 0x2d043da88e904ba 0x1fc04e87d90c26 0x3c406d810101b2) (w 0x72c2248183030a 0x151c42688e711ca 0x271c2e88b310022 0x17540028b35138a))) (q (q (w 0x39c34d85d906f6 0x112629b85350872 0x14f412186a711b9 0x1ecc46d825d164a) (w 0x2743eb86131682 0x36c08080d900fe 0x151c0c1818501e2 0x10e44e38b310022)) (q (w 0x174446c85370a6a 0x147c42588d70396 0x1459a89c50892 0x1a6c2ec837b0baa) (w 0x2a7455346a781ce 0x83c46d82450d93 0x61c440861300fe 0x35c06f815701ba)))))))) (q (q (q (q (q (q (q (w 0x235c0e586a70276 0x112428f88d91096 0x174459880110a8e 0x1459a89c5138e) (w 0x1a6c2ec837b0baa 0x35c0c3437b81ce 0x148c4614449830a 0xb644f3469b91aa)) (q (w 0x219446288cb0d4f 0x2372370c7d51092 0x235c43387d70d4e 0x94c37085231096) (w 0x1bd40dc807d0182 0x1a6c1a98497071a 0x2ac187853708c6 0xecc2e785d30b62))) (q (q (w 0xf7427784f509e6 0x1fc26484c50786 0x36c087810101b2 0x4c0ac8183030a) (w 0xdec07380050016 0x291c29189868d4f 0x14d425e8183005e 0x39c353837b00ce)) (q (w 0x1aa41f9803a8dc3 0x19c4326877f0d2e 0x1dfe144830e8d2f 0xb1a4e2c2851345) (w 0x268c0da82e103c2 0x231a0f0c81f0abe 0x78446285cf1272 0x233443f8253138a)))) (q (q (q (w 0x16042e788c483c3 0x97449c8697118e 0x21fc0f0832b059e 0x4743ea88cb0efe) (w 0x3c42318499092e 0x1fd44608895103a 0x14dc523804f119a 0x23c0328a0d0f62)) (q (w 0x1fc2918a470142 0x13d42658183005e 0x1324210853509e6 0x1a9c1a4837b0dc2) (w 0x1eca0f0c0e70682 0x261c047869787de 0x60c01781e11176 0x14da0f0c0e70d4e))) (q (q (w 0x25434b46e1892e 0x1a9c07388bb130e 0x24e61bd81e102ba 0x6ac2a185850ac9) (w 0x1a0c34586b50e8a 0x9d400086810d12 0x23140e5826f04ee 0x231c16685cf10ca)) (q (w 0x83c106820504da 0x1bb43a683030602 0x1b2c36686910d26 0x1a064608895103a) (w 0xc042378a6b15d5 0xba41368a5f1196 0xb2c1668a33059e 0x173c46281cb10ca))))) (q (q (q (q (w 0x904121820f118e 0x1fc255825d0d02 0x57c43f817d0276 0x21240138031002e) (w 0x291c04a87b1014a 0x148c1bd815d0d4e 0x19ba0f0c1e11272 0x7e413546818876)) (q (w 0x148c44b46838b36 0x13bc27883531136 0x39c34d81e10a6a 0x125c57841e186f6) (w 0x272c0d181a5105a 0x108427984f1002a 0x14d429b833b0862 0x28c0538b410dd6))) (q (q (w 0x7842ec809d07ba 0x786353837b01ce 0x14d425e84bb0dd5 0x1a2e1bd81e1030a) (w 0x1a46463852311b1 0x1a4e42485231095 0x219c13b81cb1439 0x220446b88db022a)) (q (w 0x3c409d8523139e 0x125c2c7898c8dd7 0x72c46285cf0d4a 0xd4c4328277143a) (w 0x21fc4648115020a 0x4ec3538a47112e 0x3c40c2815f02ba 0x1a2c34d81e1030e)))) (q (q (q (w 0x13c427984ef01ce 0x1a9611c837b0a6a 0x152c2be838b0a6d 0xd401b85cf06a6) (w 0x273c37588231136 0x57c0c386a50a46 0x1a2c34d81e1030a 0x14d427884ef01ce)) (q (w 0x1b8459d46a586f6 0x4541a986dd0c1a 0x273c411889b0dd7 0x57c0c386a70a46) (w 0x13bc073868b0d36 0xdec29a84bb09e2 0x1bb635281e1030a 0x291c40f88970dd5))) (q (q (w 0x57435386a50dda 0x1a2c34d818702be 0x12ec27884ef01ce 0x7840c2837b0a6a) (w 0x29dc36e86128d4b 0x207c44b86eb822a 0x226c37546ed948e 0x1bb429189cf1046)) (q (w 0x9dc55746eb8d36 0x16e443386ed8cd2 0x237c44088db022a 0x4ec3388523139e) (w 0x16e43768864903f 0x21fc46688c9022a 0x1a44375881f148e 0x12ec35286930ba6)))))) (q (q (q (q (q (w 0x1a2c29a84cb09e6 0x61c09d815d02be 0xdec35381e1030a 0x1fda073c67101ce) (w 0x21320f0c8cf028a 0x151a1bdc84b0a3e 0x1241a945478aae 0x147447a4049836e)) (q (w 0x14744274671918e 0xe141bb468b9092 0x14441a685128d23 0x144e05181868a23) (w 0x131a352c41708b9 0x10fc30446a7874a 0x1bb620a84c50dd7 0x37403180311485))) (q (q (w 0x196a40fc183030e 0x1182411c65703fa 0x1a1c0d5482d960a 0x13241e184c48d0f) (w 0x263614486129273 0x192a4e2c2830591 0x185c4a1c6731286 0x27364a2852e938f)) (q (w 0x12c44e7ca230f29 0x19e426889e78ce6 0xe6437d4a0f8a32 0x121c22e4a5f8726) (w 0x29ae11b866e94c7 0x1314260806b0765 0x169c17e85fe955f 0x1ca65a1872895df)))) (q (q (q (w 0x57c26485b3061d 0x2c162dc85a095e3 0x2c9601683890099 0x2cc620283fd0df5) (w 0x2cce24c849306a5 0x132248c491161d 0x2c3e06080bd004e 0x2cd61ff82711295)) (q (w 0x14ba59ec37108c1 0x1c324cac4b3132a 0x41cf868d0dee 0x2d0e04e81868e1b) (w 0x5fa5a3c3f90f4d 0x2754391417f811e 0x14ba5a7c2bb13ab 0x1fb249dc71f1276))) (q (q (w 0x1dfa5a8c18d029a 0x9a4195477f8436 0x2d560f68a4e96a7 0x1e6e339879b0e45) (w 0x27325abc7950ce5 0xc6c3f64b5989ce 0x2d6e26884d310ba 0x2d763c4878b16ad)) (q (w 0x13444e64b5f8cc6 0x1e243c5879496c3 0x1c16382833e96c7 0xb3c09081350f95) (w 0x1c74325852f089e 0x1e243c587770e72 0x110c42e84d10cc6 0x110e30a843b0c62))))) (q (q (q (q (w 0x3c43c48b11089d 0x217426884430cc6 0x213a221c6150c62 0x27843a747898a62) (w 0x2c462b189e18ce6 0x1d243264b658b02 0x1d2642a85810ac6 0x18225b3c0a30311)) (q (w 0x2da621d85a98b52 0x18b42d44b6b88b6 0x1c8e39f872296db 0x2dbe3398b630cd1) (w 0x14841b084430b51 0x212c52984438b6e 0x10fc2984b7190b6 0x16a45bac43b16e7))) (q (q (w 0x2dac5b68b71109e 0x1744424884706f2 0x16a25b5c855109a 0x1e725b6c46316e6) (w 0x19cc1828b718d32 0x20345618b6a96e7 0x2122561c5ab108e 0x1be43734b6b87d6)) (q (w 0x19cc15d879d0dcf 0x2de607d82d916ef 0x2dee22d803708b9 0x17444244b6996d2) (w 0x18b442d844316fb 0x110c5ba884e8887 0x2da442585a910aa 0x1a52221c84d1586)))) (q (q (q (w 0x2da4529862d10a6 0x213a561c4631586 0x110e2218ac316da 0x2b0e3398b630cc9) (w 0x110c260843f0b51 0xb3c19544438b56 0x2d8e23185308b53 0xafa221c5cf0885)) (q (w 0x12444274b698dce 0x211c42986950cfe 0x216c31686090a8a 0x110e1a684430cf6) (w 0x116a5b5c5d116d5 0x116a5b6cb7b06f2 0x121c34a4b7588c6 0x2e06243853096ff))) (q (q (w 0x2dac5c1c535109d 0x211c1a98b858792 0x293a221c44310a6 0x2e1e16382c9006a) (w 0x2be25c4cb6b109d 0x2e245c28853108e 0x16042b144438886 0x2e1617282c695f3)) (q (w 0x182a5c5c0db0591 0xcfa5c6c62f050a 0xec3d346ff8dfe 0x2e3e315866e8077) (w 0x29b6423880d14d9 0x213c24385d116d9 0x2e3a5c8c84716d6 0x19fc42e884f135e))))))) (q (q (q (q (q (q (w 0x2e4e42388530cee 0x297c0c1813b0969 0x10141fe80f101fe 0x202c422844b089e) (w 0x1e543c5872b10a2 0x1c7e3cb877b0e3e 0x1c7c5cac4630a6d 0x1c7e1f4885506c2)) (q (w 0x1c7c5cbc4cb0a69 0x2124420884b0ce6 0x2dac42785d10d26 0x1c7e2218b931722) (w 0x2e461d284f10981 0x213c38f8b99909a 0x214c423835316d6 0x2e3c2818b888e3f))) (q (q (w 0x7cc2ca4b9b90ba 0x56c54882c883e7 0x16bc306830f0ca6 0x1832548c98d0512) (w 0x26925cec62f050a 0x203429b8a9105d2 0x19842828b9d108e 0x213c38f83530a6a)) (q (w 0x2e6c429884716d6 0x110c429884706a6 0x2a4626585388e3f 0x18225cdc703067d) (w 0x2e7e30a8b9d8a76 0x1dd43a6893d0ac6 0x1e443cb87930ef6 0x18fa5d0c5810cf6)))) (q (q (q (w 0x2e8e3048613054e 0x286408c80390595 0x1d2416782d91082 0x216c33d8847101a) (w 0x214c3308ba30a76 0xcfc4d386c08073 0x28664a9864c934f 0x4644208ba585b2)) (q (w 0x148401c835508c2 0x215442d85810cf6 0x118c24487cb1732 0x2e242e8884916da) (w 0x1c7c429884706a6 0x1e663cc86728073 0x174442483611621 0x216c2c0867b0a3e))) (q (q (w 0x19845d1853b10aa 0xe442588530e3e 0x13042788b888073 0xd4c01c884d074a) (w 0x191a01cc853108e 0x2db4290846312a6 0x19bc30a85d11092 0x211c2218b89135e)) (q (w 0x216c2c0867b10a6 0xe442e88550e3e 0x27b61d289ec9623 0x216c33d8ba10ce5) (w 0x26bc424836116c6 0xdec5b5884f0ba2 0x27b44268b111096 0xd4c42a803910ba))))) (q (q (q (q (w 0xe638f8853108e 0x1cba38fcae1067d 0x124434a472f8e7e 0xd3442388531712) (w 0x13224f6c0390c5a 0x2dc43394ae182c6 0x2d965b288549623 0x1e225b8c95510a9)) (q (w 0xe421f843b16d6 0xe423f8b888f13 0x3c440f82ca96d7 0xb643908841089e) (w 0x124c3a787cb0ec6 0x1d244278563059e 0x21241b083eb0b02 0x14ec30688550ba2))) (q (q (w 0x2dac42584630c12 0x1e244f6885b0072 0xfac29b884e8e93 0x1d242e888490f13) (w 0x207e23f8b6c8e93 0x1744423868b0d26 0xc02345c0390e92 0x2be442a47499622)) (q (w 0x2dae27f866e9623 0x19f442e884f0c62 0x27b442d868b0cea 0x12ca01cc4430072) (w 0x514345c673139e 0x14d421c8536939f 0x2e264d7866e93db 0xe25ccc37108b5)))) (q (q (q (w 0x2e8657b80398b9e 0x107c589c0db1625 0x60a5d4c847174f 0x1cac2598bab8276) (w 0x1cae33987950f16 0x132c1fd853708aa 0x2ea42e888490a42 0x2e841a984f1109a)) (q (w 0x18045c4885d0cee 0xe442988470886 0x60c03181868f2b 0x117a5d7c455175b) (w 0x1afc0e84bb1822e 0x159439a82dd05b2 0x1dd43a687030c9a 0x18843c9877b067e))) (q (q (w 0x2dc41ac87910f2e 0x12243e58b650ce6 0x5400b853308c6 0x2144406880b108a) (w 0xd4c1db88550b02 0x174442485210f2a 0x2e844268ba90836 0x18045c4885d0cee)) (q (w 0x14ec42988470886 0x2ebc29846bf8072 0x2e8401c8ba90d7e 0x2d8c22546bf8f2a) (w 0x2c443a787630e42 0x105c425869306c2 0x21541fd87950d7e 0xe429d85d11092)))))) (q (q (q (q (q (w 0x1c0e3cd844a8d7f 0x118c425869306c2 0x1afc42d869516fe 0x18045c4885d0cee) (w 0xfec221884710a6 0x174442488550072 0x211c5d08ba68c03 0x276c22546bf8072)) (q (w 0x110c51885b48e43 0x1afc20883530c02 0x1d3642988470072 0x2eb40c1830d02c9) (w 0x141420d853708aa 0x214c423841106a6 0x14dc2438b3a861b 0x1044300830d0c16))) (q (q (w 0x1d3442980390d7e 0x118c381430d8a6a 0x1a4c1a9836115fe 0xc3420b84151096) (w 0xe41fd884710a6 0xe62e8884910aa 0x2e4c186c67b10b5 0xe622180390c03)) (q (w 0x1522221c2e90cb5 0x3545254549867a 0x151e0d2854681ab 0x79214ac1a30529) (w 0xcec20f41e5833e 0x18ee2ae863a883f 0x152a31ec55d0c79 0xcdc1bb454b834a)))) (q (q (q (w 0xa4e0d1829286ef 0x872211c33b0845 0x684110421d8342 0x87e0d0821e8443) (w 0x10821d8c3390761 0xcec21244218676 0x78e0cf81e2884b 0xa421bcc33706f1)) (q (w 0x68c14742918346 0x1afe2ae896c851f 0xed231fc55d0c7d 0x156c2e543b58672) (w 0xece19c83b28b97 0x165a2cac5590b29 0x156c2e645978ab2 0x17262ad85c88b9b))) (q (q (w 0x2b923a6c1a312e5 0x1574584474f8146 0x8b60d0822c8f23 0x1a423c9c1a514ed) (w 0x10fc59d4691866e 0x8560cc82148f2b 0x189a3cbc67b1279 0xcc41cf46278aaa)) (q (w 0xe76198839c873f 0x1892314c5550c51 0x66c13f46258aaa 0x9f60cd827c84ff) (w 0x103a0e8c19703a1 0xccc205440f8666 0x1036199840c8817 0xda20e9c19703a5))))) (q (q (q (q (w 0x6742a04369865e 0x14fe0ce853e8a83 0x104a2a1c19d0a85 0x19f453f44138206) (w 0x24f633d8970901b 0x1b72111c1a10445 0x66c36946dd8346 0x1c36198870c8da7)) (q (w 0x297a4b6c19914f5 0x14645b049718662 0x276e1998b3092e7 0x2cd24cac5191329) (w 0x1a240004a318666 0x1a3634680008d13 0x92000c6850001 0x1a7401246858d3e))) (q (q (w 0x1a7635a81aa804b 0x6aa34fc6b70355 0x1b0c0f541ab8d76 0x8ae363822a83d7) (w 0xcfa14fc6db053d 0x1c0419f46b58dfa 0x19ce3ce8672867f 0x9214fc78b053d)) (q (w 0x1d8c11540258ef6 0x1aa639f86a88457 0x1a12356c73f0d59 0x1be435546858e7e) (w 0x1abe37c86ae8d57 0x1d0a0f5c6f903d5 0x1e0c36246b78f06 0x1ad63c286b48d77)))) (q (q (q (w 0x1bfa34fc7730d3d 0x1d6400046c38ee6 0xcfe3ac833e8003 0x1a22358c7350d61) (w 0x1cd45cd46898e6a 0x1ace37b86b28d8b 0x1b62360c6f70d81 0x1bdc34646c78dee)) (q (w 0x67e0cf80148d1b 0x520d8c1b10029 0x65400a41a5834a 0x6860d08014832b) (w 0x520d1c1a30029 0x206400a41af835e 0x1b6e41880148db3 0x5237bc8390029))) (q (q (w 0x20f400a46f98fd6 0x1bfe41a80148dfb 0x6fa00ac7a50029 0x340df4007800e) (w 0x4600881be801b 0x15020dfc81b037d 0xcd429f4541866a 0x150e19a85428a7f)) (q (w 0x14fa2a0c54f0a81 0x153c2a1453f8a9e 0x1c0645289c88a87 0x152a39ac33d0a8d) (w 0x155c3c9454b8aae 0x1d0e2ae87948e7f 0x6520d2c33d0349 0xcb436c4195902e))))))))) (q (q (q (q (q (q (q (q (w 0x6fe45281be865b 0x1bda36cc8a90db5 0x1fcc37c46db9162 0x1be645a86fc8def) (w 0x5237ec8ad0dfd 0xca44fc40158f5e 0x1d6619c89b28dff 0x28c23b1c67912e5)) (q (w 0xf0c29847738336 0x1c8639087968ef7 0xd4a01cc5cf0071 0x1e0e423885313da) (w 0x1d323c2c1450601 0x2ab4332478b8582 0x211c2a386088f27 0xc240b247958072))) (q (q (w 0x2eb40c185350a0a 0x107c29b84550c16 0xd3442385471626 0x1e5601c87830f2a) (w 0x1e7600680070345 0x1e963048b13083d 0xf823f5c5050a69 0x2124289874f0eb2)) (q (w 0x21723acc84d0a42 0x288c5ab48179356 0x206e1cb89e69033 0x151c42989ab1745) (w 0xe43c1834d108e 0x161c2c4894a9063 0x20d6157863e8b0f 0x6140c1802f0239)))) (q (q (q (w 0xa2414683091073 0x194c282859b064e 0x14dc29a84870936 0x151c309862b0c5e) (w 0x20c401c8783108e 0x4545aa48318f2a 0x199a41ec2c9058e 0x1d0c29a49738996)) (q (w 0x2726111830e9367 0xf824f3c00b01be 0x11543ac49f986aa 0x24fc1bd841b08a6) (w 0x26bc42e89730f0e 0x185429a8853108e 0xdee29b87951062 0x1e0c42d8675102d))) (q (q (w 0x18ac33b885c88a7 0x1a2436b445388a6 0x1e54229837a8eb3 0x114e278853486f7) (w 0xf621bdc37b0f06 0x10cc375479593d6 0x182c21a86128dd7 0x217433a885a902f)) (q (w 0x12da418c6310c5a 0x4ec0c249eb944a 0x2122518c07f144b 0x2b1c3cc4a4b8baa) (w 0x172a52fc857160a 0x29ee5b58a77846e 0x5340c2805b02f5 0x2b961fd8b9c94ff))))) (q (q (q (q (w 0x198a57fc0db083d 0x1d4c4f88b05173e 0xd8c4ed4b098b72 0x1c3c1ec8b1187d2) (w 0x50c0c2807f1612 0x12c425a83fb0276 0x1ca41cb880b10a2 0x132c2dc83b71096)) (q (w 0xea584c5050fda 0x1d5c16c8b4d0d56 0x44458288411486 0x14ec01780f10232) (w 0x50c5d181850306 0x12c425a83fb0276 0x202c422885110a6 0x216c33083b7069a))) (q (q (w 0x121c24487cb0e52 0x132c28287ed1612 0x16e429b84630f06 0xdec2ea8849072e) (w 0x184a01dc03910ae 0xec29a47298a76 0x34415680ec8077 0x87a068c18302f6)) (q (w 0xc3c18980ed80ca 0x2a543324757830a 0x440038a42952b 0xfec3064b09801a) (w 0x1e0a598c26d1627 0xec4d5c85d1356 0x2cd600281648077 0x1ca613683fb0e51)))) (q (q (q (w 0x215c59dc5b916dd 0x2dae40c84b496c3 0xa2c5b7c10f0591 0xec229884c96ff) (w 0x1641ce403b8f06 0x2e4e0a887ec9713 0x292a5cdc4f11701 0x1a4a5cec84d0a42)) (q (w 0xdd423046938baa 0x5645218117173f 0x105c49c84c1074e 0xec5ce84f10d26) (w 0x180201dc37b0f06 0x20c401c8a7b0b92 0xec423885306a6 0xe41e486008073))) (q (q (w 0x199a01cc5350076 0x266c259403b93e2 0x180612985a88b93 0x1a4e0a285c90ccd) (w 0x12ca01dc03b16ad 0x20c633387850bea 0x61a5cec0fb0899 0x1ac5214ba1812a)) (q (w 0x2dec26084c501ae 0x16e45614ba788ba 0x2ea608a81869587 0x61a349c4dd0d25) (w 0x17044a54baf81e2 0x8c41354bb38b86 0x3c40c14bb58656 0x29dc3374bb78276)))))) (q (q (q (q (q (w 0x2eee30a865a9773 0x20c626e81451061 0x199a31dc2af0c75 0xc441494bbd8f0e) (w 0x8c40fb826a977f 0x2f0651982e70656 0xea5e1c03308c1 0x14d42658bc58c2e)) (q (w 0x2f1e42d803910b2 0x26aa31dc63b0cdd 0x214c58449ab978e 0x1c7e38f840c9613) (w 0x11725e3c4ad0bf1 0x142c1a94bc98212 0x1fc0c045098a12 0x10e43404bcb8276))) (q (q (w 0x2bbc25b46818c76 0x12dc5db844c95df 0x2f3e2dc8662979b 0x117c22d80db0845) (w 0x2f4e1fd84b297a3 0x26045e48bd58276 0x2f66084845e97af 0xf625edc5451745)) (q (w 0x6e1b1844f0036 0x2f76326829d0c4d 0x2f7e31884110c11 0x182a5eecbdd0c8d) (w 0x10d431d46338c66 0x36c5214be18cde 0x131c0c18067012a 0x2c225f1c185098a)))) (q (q (q (w 0xc8c195831f04d2 0x1ccc2764be58f4e 0xfec30444ed8d86 0x33c20546c3889a) (w 0x2e7a205c5fb0bf2 0xd5422f411b8236 0xf041dd85a08e67 0xf0620b8ba68777)) (q (w 0x2f3a5cfc22f0439 0x18543054ba78c2e 0x2fa61ba845e97cf 0xc3a5f5c2a30525) (w 0x37c2104bed977e 0xe945c88bef898e 0x2e0a5f8c34d09e2 0x27c44b98b8387d6))) (q (q (w 0x217442c861716ae 0xd845b2497390b6 0x150c2e78bf390aa 0x170431086c50e8a) (w 0x2d5c4f886690cce 0x2e0c2658b610b32 0x217442d884510a2 0xe41be85ef1096)) (q (w 0x25ce1f5884f12e6 0x279a5c1c3610895 0x173c42a49e781c2 0x4dc0bb813897eb) (w 0x5de24285368273 0xfac42789731356 0x119c1b1897092e7 0x60c078844d08a2))))) (q (q (q (q (w 0x12cc258813b027e 0x26a45ab89d91446 0x216c40588510806 0x5dc425446786fa) (w 0x13cc3f6884d08ce 0x14d426589af0a0e 0x213c4b98853108e 0x131a233c85907d6)) (q (w 0x1b040e849ab8766 0x1d1c16e82d901f2 0x150c3268567089e 0x21545f9858106c2) (w 0x17bc42d85990b9e 0x24dc57e89d908ce 0x50c4ed41d19352 0x206c00d84b507c6))) (q (q (w 0x1f2c0e88857072e 0x118c24284991096 0x276451187130f12 0x21444d48b570f32) (w 0x1fb4265837d1016 0x14d4279884d0a0e 0xfac42784670072 0xa2416341d192e6)) (q (w 0x1b0629d8be688cf 0x1e9a4b9c11717d1 0x29b43e5808f0322 0x212c0c18981030a) (w 0x2f8e0a88be29303 0x6125f3c3eb109d 0xa8414a4bf380fe 0x77c5fbc2cd0596)))) (q (q (q (w 0xbd43e54bf9822a 0x122c240835297f7 0x2ff617a832a8903 0x13025ffc63d0cb5) (w 0x54c2624bef97de 0x18dc171865882a7 0x300e2e785489803 0x30164d487670bf1)) (q (w 0x214c603c4530921 0x7443c4884d108e 0x15fc2b34c0997ce 0x3036157863c9817) (w 0x1e0a607c2eb0cb9 0x18f2608c349069a 0x1a32609c595036a 0x210c57782130812))) (q (q (w 0x133c2668b5b0e0a 0x169c405884510a2 0x2d6e2018b8295df 0x212c5fa879b8f36) (w 0x1e242318be7090e 0x2e0e0e888591812 0x2584391872f1799 0x100c5c18857072e)) (q (w 0x118c5f384871096 0x74442c8c090f12 0x2e0e174865c8f13 0x2f3615483231611) (w 0xf161e483c50981 0x12025fac4f9171d 0x12045fa8417078a 0x2fd61e88562878b))))))) (q (q (q (q (q (q (w 0xe2604c46d17f5 0x1e245f386e18dc2 0xa245c341d183a2 0x2f9e08c845e8f13) (w 0x61260ac6b70d39 0x306609d8c17813a 0x16525bec1d116f9 0x17541958c1b83f2)) (q (w 0xe2c32a81d11092 0x11345db84b2983b 0x307e4b087230e5e 0x308e4258c218806) (w 0x27340c68b931301 0x118c222848f0f96 0x27453681869727 0x6444c087a716a2))) (q (q (w 0x123c3e587631303 0x21246118463088a 0x305a5a8c46303a2 0x6443f687a702a2) (w 0x303432c4c25831a 0x30943e5849505ea 0x21344e681d11092 0x118c42c885d16a2)) (q (w 0x187402c876496a3 0x2d423b2c6630b46 0x255a5a8c84f183a 0x11144c04c1d8862) (w 0x74442489cd1303 0x118c427848f0f96 0x308e23188591846 0xd4c613c3a117dd)))) (q (q (q (w 0x30a624e849509ee 0x7444248c251399 0x2e4c61487cb08c6 0x214c4238c23109a) (w 0x2d4442781d11092 0x29960888a6496a3 0x74442485d116c1 0x18e631c865a9727)) (q (w 0x1a525c9cb9310b9 0x210231ac3490c6a 0xe6c174868d039e 0x102438285df0b42) (w 0x185432e85f90802 0x1a542bf8583076e 0xdac2b1856906a6 0x14f431a8bd106aa))) (q (q (w 0x17442ea885710aa 0x2d5c57e87670ea6 0x214442988471352 0x744424880b108a) (w 0x10065c988590956 0x24e04c80931485 0xe7a04ccb510801 0x158a200c9ff0e12)) (q (w 0x195c547857f06ce 0x17e42ff86150196 0xa6c31444098a7a 0x27fa314c5f90bfe) (w 0x215c42a83950812 0x12cc02b85d10baa 0x1cbc57e87670962 0x25844d4846908ca))))) (q (q (q (q (w 0x202c42288511842 0x216420181d11092 0x2d4442780991096 0x10260e88a4a8133) (w 0x309a525c46d1739 0x16e43b24b9d869a 0x744422885114be 0x2d5c3a9893f0f0e)) (q (w 0xeac536476590ae 0x117c20c809307c2 0x21242b1835508b6 0x26a457e884b03a2) (w 0x116c56284c094db 0x18541c885f907f6 0x15fc2ef86570b42 0x1e9c3b2885d14da))) (q (q (w 0x1d4c1f883f507f2 0x14f44d48b570ece 0x211c42585d110ae 0x21340e8884910a6) (w 0xee43b24a6d90b2 0x14f452f83f50ecb 0x2d1a610c85710aa 0x74442483e1013a)) (q (w 0x2f3432d4b4786aa 0x21040e387729847 0x17e42fd826d058e 0x164c61186150ca2) (w 0x16841a985bb0b7a 0x7045a383910742 0x15fc2b1856506ba 0x21244288853108e)))) (q (q (q (w 0x1d9c57e853d03a2 0x21645ab87531352 0x16ee60489cc8b27 0x21242dd8c2517f5) (w 0x18d42c9865d03a2 0x215c4298c2110ba 0x213442a8a6d0ba2 0x102442c81d11092)) (q (w 0x2665a8884f0132 0x164e1a985c50c75 0x16ee1a4836b17a1 0xda2328c4391839) (w 0x159435a80230e0e 0x16041fa83f10c32 0x21144288b6516e2 0x26a457e885503a2))) (q (q (w 0x111442d88550a7a 0x2d941aa8bd88ee7 0x118c42c88550a7a 0x216c3b984790f96) (w 0x89c2d1477390b2 0x7a40d585bd0bda 0x186c32685650d8a 0x16041fa83f10c32)) (q (w 0x202c422885116e2 0x24fc3ba875b0a7a 0x2d5c3a989a915fa 0x1dcc529822790aa) (w 0x1dce42c885710b6 0x1dca35ac6b50e0d 0x2644278b7d0812 0xfe41678be48133)))))) (q (q (q (q (q (w 0xd2428747078c9a 0x16240e385648ee7 0x1b143b786248b13 0x105c5eb884c94db) (w 0x1cbc33186150c12 0x151c49f89610f0e 0x26043e5848f0baa 0x7444248847088a)) (q (w 0x2eba5a3c8570b72 0xfec070844d0126 0x198c30a86090c16 0x24fc4b087870e46) (w 0x2d1c42585d50a8e 0x251429783f90f4e 0x21745be88570b72 0x213c0e88849108e))) (q (q (w 0x2f325a3c85b0132 0x1f2c247865b1046 0x21244a2852f1302 0x216c5a3862b03a2) (w 0x2c0a4c0c84f0132 0x29dc5c74b518786 0x1c0a53bc3a10972 0x213453b83e106aa)) (q (w 0xfec0708093183e 0x10242a386090c16 0x260442583f90f4e 0x216c5a3862b16fa) (w 0x213c0e88849108e 0x18543d247038132 0x24fc3ba87069303 0x1b0a383c8550b02)))) (q (q (q (w 0x2dc44b086150e46 0x2e4c20487068d87 0x1172381c84f0e06 0x1822383c41b0226) (w 0x5842644b478c5a 0x12c44264b65883a 0x24c1f0839114ee 0x258439783f90f4e)) (q (w 0x3841fd81d11092 0x151c1c386090c16 0x195c5be84090d2a 0x211c42d8b930c56) (w 0x118c04c884f10a6 0x11640c44a778e06 0x24c09d839107c2 0xfec20d84b30962))) (q (q (w 0x1cbc1fc87a71792 0x294c23c87cb12c2 0x74442484630c82 0x249456283c08127) (w 0x2132562c853108e 0x294c5c98ac50126 0x1c0c2318a770c82 0x26442781d11092)) (q (w 0x26620d845c8127 0x1c0e1a3834d093d 0x1e9a53bc06b0309 0x1b143b747a797c6) (w 0x2e4e05a804a958b 0x1e9a0a9c41d02a5 0x132c27387ed07f2 0x217404984d1109a))))) (q (q (q (q (w 0x10c421147a7909e 0x37c06b8b3c979b 0x15940118562967b 0x12b42d08aef0bbe) (w 0x198429e82270c52 0x1d4c4b0872f10aa 0x26a457e8b571506 0x21441fa86c50ede)) (q (w 0x213c26784cd108a 0x2df442b4aef8126 0x216420487a715de 0x149c4274aef909a) (w 0x2bbe577809317af 0x210a3b4c7230ed1 0x101c18b868d0426 0x159430a80230816))) (q (q (w 0x16dc2ef866f0ac6 0xe4438b85a70b42 0x10a4260870513fe 0x202c422885107f6) (w 0x14f41dd84ab0996 0x10bc5628628880f 0x89c1fa84070bf2 0x1d4c5418afd0776)) (q (w 0x215c29e8b571352 0x213c42288510ba2 0x2bbc3d386610126 0x102442a81d11092) (w 0x89e0498bd710b2 0x18543158b7110b5 0x1fb419287a6880f 0x2134427809309a6)))) (q (q (q (w 0x290c08b84608fdb 0x184c25480dd06d6 0x1de42ea854717be 0x28ec26289570742) (w 0xf0420b83c50982 0x24c2658853108e 0x21243f687a7044e 0x2fec32d43c183a2)) (q (w 0x118c529846d0c56 0x1d2442143c59096 0x172c4d8813b0612 0x19bc305823704da) (w 0x151c20381d11092 0xf0420483c516fa 0x211c3d382270fda 0x24e04984cb109e))) (q (q (w 0x602113c4030899 0x100c22543c18296 0x102630b8b70878b 0xc0a3d3c93f14d1) (w 0x3ec15e47ed932e 0x187407a86fa9087 0x17e4226802106ba 0x212c3e58403078a)) (q (w 0x214423184870936 0x2d822fcc80b108a 0xe542fc85310996 0x297c39187670736) (w 0x216429e89611352 0x215c2ea88550126 0x21740e888490ba2 0xe5642680930dc2)))))))) (q (q (q (q (q (q (q (w 0x185c5d38bc714bd 0x26a43b3884d0a7a 0xe5442d8b5713e2 0x174442b85d510aa) (w 0x17e642e81d11092 0x118c242898116e1 0x211c2ea85471822 0x216c0e888490ba2)) (q (w 0x17e442c8039072a 0xe5604985370126 0x124424384f117dd 0x17e4204885a8bf3) (w 0x3044429884708c6 0x297c1c883950126 0x175442a88590a7a 0x212442e85d110ae))) (q (q (w 0xdf43b2440983a2 0x14c426584f10f06 0x216429e8a5f0812 0x215c2ea88550126) (w 0x21740e888490ba2 0x61a204c3950956 0x107436180f10e9e 0x121442d8ba31096)) (q (w 0x30444298463092e 0x174442385d50a8e 0xe41ca81d11092 0x116a1cac0930812) (w 0x14da1b5c41706d6 0x28a21cac093072a 0x211c4298409892e 0x164a2fcc093072a)))) (q (q (q (w 0x28a41ca4593935e 0x1876049884710a6 0x2104361c26d058d 0x1f2c20182d90bfe) (w 0x187424284991096 0x159432681c1059e 0x1d9c49b853d0b02 0x26a442b885515fa)) (q (w 0x17e442d85d10baa 0x216404981d11092 0x24c29b8463109a 0x151c20387a48bf3) (w 0x118c24285d10baa 0x30440e88849108e 0x24c2fc8039072a 0xe544ba80930a6e))) (q (q (w 0x19fc42740938126 0xe56204853683a3 0xcaa203c853108e 0x19dc049440983f2) (w 0x17e4203885c8bf3 0x24e04981d1061a 0x19720e8c6990605 0x10ec31e430d85e6)) (q (w 0x19622fcc659080f 0x43c14a461d855e 0x2eca370c2c70596 0x2ed23b2c6230c42) (w 0x4dc0c381f7016a 0x202e0a284b28f07 0x67a423c2350179 0x2192428c03501b6))))) (q (q (q (q (w 0xfe43d4485387da 0x26061f5886492af 0x117a4cbc14b13bd 0xfbc3d44a538912) (w 0x21aa534c86514bf 0xfb43d44aef87d6 0x2dc604e895696c3 0x21044c5809b16c1)) (q (w 0x11841ed84c896c3 0x2dc44c04b7d8832 0x11e408487cc96e3 0x2f1e292887713de) (w 0x2f5e2c5858d1765 0x21aa4cbc14d132d 0x86c1874bd992ae 0x2f8e06586d28437))) (q (q (w 0x1406282850106a5 0x277a5f2c15f0991 0x2fee4378011001a 0x2fea604c265017d) (w 0x4ec1814bfb800e 0x10ec21886089823 0x307e218841e983b 0x2c02610c53510d5)) (q (w 0x53c0c24b018872 0xe1401b8a349847 0x2bfe2188afe984b 0x1e561b0879516b5) (w 0x27ae20189eb16b5 0x2d6e0ad815713bd 0x128e2518349094d 0x2fea253cac517b9)))) (q (q (q (w 0xbc41954ac590de 0x2c925fdc26917bb 0x2c9605c80bd03ee 0x309e190831d1589) (w 0x182a614c9370f2d 0x117a143c2870c5e 0x2c12615c1870066 0xc445624ae595ca)) (q (w 0x8d403d4c2d8626 0x51452b407b82f6 0xbb41788ac482f7 0x295c5568aec985f) (w 0xaac60986949863 0x1a7e34f870a8557 0x902385c74b0bf5 0xfbc4e0474b8da2))) (q (q (w 0x270611c809b0f6e 0x2b4c510c1111441 0x30ce08881829827 0x2c1a609c0a51825) (w 0x2f3422f4b078222 0x30de1b98b0d186b 0x259461cc117133d 0x6140af8ad902b6)) (q (w 0x68a56cc885030e 0xa9c1474c3b81b2 0x199261ec6130c12 0x5745694c3f8b7e) (w 0x2c1c0c38185022e 0x304a620c9bf14ea 0x26fc53a8c410142 0x310e1c283789827)))))) (q (q (q (q (q (w 0x1eda622c46108ba 0x105c3094c4787de 0x182415386129893 0xa3c3094c4b882e) (w 0x304a626c4171896 0x8645f64c138bb2 0x5740ac8ad2989f 0x4444124c5194ea)) (q (w 0x175453a4c53822e 0x26d4053895098ab 0x304c08c81870306 0x254662a896514ea) (w 0x315e06f83df08c1 0x28c4da8c530306 0x239a62cc96514ea 0x220c554820f0ba2))) (q (q (w 0xb3c15e86e3136e 0x316e0e5818701e2 0x8fa11dc23b0605 0x174411d88e7041e) (w 0x1b7c4db899918b6 0x72c16782bd0dc6 0x4ec0c380f1109a 0xc0a62dc883030a)) (q (w 0x317e11f8c5d953a 0x17444738c61841e 0x220c62d832b04a6 0x61408b813b1422) (w 0x21a40e58c59030e 0x213462a8adb12a2 0x21364b28a751826 0x94c2e88c6111e9)))) (q (q (q (w 0x304c4278a750656 0x4ec426851915b2 0x8ec5544c59830a 0x23d4107823f0477) (w 0x1b7c4db89990ba2 0x316416782bd0dc6 0x26ec0c28ad90276 0xf3c4b281170222)) (q (w 0x146442781cb14ea 0x23d256ccc13109a 0x315c4da4c59841e 0x2b644dac1870306) (w 0x23d256cc96514ea 0x3c44da4c578ba2 0x25964b28a7515b2 0x21aa4dac117030d))) (q (q (w 0x315456d895112ca 0x2a6a426c84d0a32 0x2a040c2495182ba 0x2ea24b2c3cf15ea) (w 0x21344b28951014e 0x29d662c888492cb 0x2a92540cab90601 0xf242e64a9b859a)) (q (w 0x2b661f788be9573 0x249a54eca9d05fd 0x2b643db4adb9826 0x444569808f15b3) (w 0x31044df8183022e 0x314404a8ada9753 0x2a6a56dcc411752 0x26641828aa704da))))) (q (q (q (q (w 0x83c56d82410d96 0x4ec03f8c13109e 0x2a8c018815f110a 0x31440198461082e) (w 0x21346208ba902fa 0x1b241204a9b937e 0x2b6e0e582428d93 0x213c2e78adf124e)) (q (w 0xc0437889b71826 0x23d45fb8aa504ee 0x118420b8aa31536 0x221404a80310066) (w 0x57c0ac8c5102fa 0x310403f8ba90276 0x174454dc84d137e 0x9dc54c8aa6954b))) (q (q (w 0xdc1f08a9a9533 0x61c426818512a2 0x184c56588f6954f 0x175436e88f30a8e) (w 0x21ac609884f1146 0x2a9447a8a9b12ca 0xe440ac815f0276 0x21340c28aa7097e)) (q (w 0x36c1ee84c88a8f 0x29c4cf89510306 0x213454d85470146 0xb3c53888148a8f) (w 0x1b645da87570396 0x2d2c0d186db0dfa 0x1d3c04e85d10baa 0x60c017807f0146)))) (q (q (q (w 0x1ec41fc85468eaf 0x20443ab8a47011e 0x36c4de8afb0232 0x151c28e8c130992) (w 0x60c017884d15ba 0x22ec0888ad28eaf 0xbc3ab83dd00ce 0x151c28e851b0306)) (q (w 0x72c4dc86f08eaf 0x173c56f830104ba 0x14743d88c131092 0x974364484f8a8e) (w 0x9dc4278671041e 0x105c5fb8aa31022 0xc401987b108c2 0x2124628887f012a))) (q (q (w 0x147428d8c131176 0x57c09d807f0a8e 0x1d5c0be884d02b2 0x97436486da8a3b) (w 0x1bf46268811041e 0x20544de81a5148a 0x27405385d1002a 0x5640be851d0e9e)) (q (w 0x1d5c09d815f02ba 0x1f2228ec07f109a 0x61a338c7d70222 0x266411d46c98a3a) (w 0x1b8c36f892f136e 0x72c50582bd041e 0x236446b813b02be 0x21342e885d5030a))))))) (q (q (q (q (q (q (w 0x304c42589bf0a3a 0x317a11dc5470a36 0x236446b820f0396 0x94c2e885d51416) (w 0x614195813b02be 0x26fc28e884d059e 0x151c28d8c131096 0x61211dc0f10476)) (q (w 0x8ec433475782ba 0x21343ab8987022a 0x1b2428e85470a36 0x83c54c86da8477) (w 0x57c0e58815189a 0x61437e86d90276 0x277c0d285d10baa 0x46407887571486))) (q (q (w 0xdb41a94547822e 0x8ec2a38c409023 0x14744268c130d92 0x8ec0ac81848477) (w 0xb2211dc84d0a3a 0x293c0da81ef052a 0x71453c451d97ee 0x139c6184547839a)) (q (w 0x212612e87aa8d93 0x2c72426c2770bf9 0xe441f0484f8406 0x2596528890a925f) (w 0xda619786b506d1 0x8fa2feca830bf9 0x9dc15c46b58da2 0x26f62ea88fe9373)))) (q (q (q (w 0x26fe19a854f14f1 0x3032505c0890485 0xcc6214a438cd6 0x2fda538c46108ba) (w 0x91228ec51d0062 0x118c3994a99953a 0x2a6e21084c88e67 0x2a760ac80db0311)) (q (w 0x13f60a884fd098d 0x2a8e08a810f130d 0x131a427c84f0575 0x2a9657084210866) (w 0x2a9e001800b0239 0x8fc17f81c10d85 0x30ea565c6d10d32 0x2b4e16582c7022a))) (q (q (w 0x293a56fc1cb11e5 0xb241638115153e 0x2ea613782fe953f 0x8ea606c07f030d) (w 0x2c5416440e781ce 0x2c941f04c13821e 0x310624883c30796 0x29da621c3851469)) (q (w 0x5340c24a778146 0x1b40378a7898a3 0x16d4183828e80db 0x171433783c30546) (w 0x12e418385b480df 0xc242634c558cde 0x1d3462a85ab0cda 0x12041c587a50cb2))))) (q (q (q (q (w 0x384037833b06a6 0x3074315860b0c12 0x6f418b828e80df 0x182c30480e100de) (w 0xc643ce406f8c56 0x195c3a682a10ab2 0x384037865b1046 0x18ac30586090676)) (q (w 0x21fc1f787aa80df 0x16ae1f587b08633 0x1b3c1224c5587f2 0x278e0e589e298b3) (w 0x311a56fcadf10d5 0x19541954c5b98aa 0x317e1c5859503f2 0x57c58086a70921))) (q (q (w 0x125c24387a50d36 0x182419d823b0ba2 0x13c4263469b983a 0x277415f46a7874a) (w 0x23540e5836101f6 0x21bc47f88c30fbe 0x12440af86a693bb 0x126c2e9837b13ba)) (q (w 0xcec13684970ba2 0x19643a6869b08c6 0x105c30580e118be 0x85c2da437b8c12) (w 0x128417b879d0b8e 0xa841a3834f074a 0xbde1f588c2842f 0xd4c47885c78ba2)))) (q (q (q (w 0xcec070874d042e 0x1a9e1f588d0842f 0x277607d8b4f1495 0x235c47988710fc2) (w 0x22fc4ee87d498c3 0x277643288bb0ba2 0x2bbc52eca5d0125 0xd8422587250dce)) (q (w 0x31844ee86a708c6 0x85c24e85d30ba2 0xfec136841706f6 0x1d3434d82cf183a) (w 0x18240708c5f0cb2 0x19dc4d442178c16 0x19fc4d4437b91f6 0xdee52e899106f6))) (q (q (w 0x23ca24ecaef10c9 0x277646286a787d6 0x17442e9849d06f6 0x1a6c10b87a5090e) (w 0x317c32c82cf0e9a 0x1824070826d00de 0x14ba10bcc1d0c16 0x173c10b437b89ce)) (q (w 0x1e74189874c842f 0x384411865b0542 0x156430586090676 0x22ea10bc2170cae) (w 0x2b5c33942a187d6 0x3400386da8d37 0x97c0034a5d920e 0x97c3ce4ad784c6)))))) (q (q (w 0x8bc1104c5f84c6 0x34003881498c3 0x57c1874c639112 0x319e052818698cb) (w 0x5645004c69820a 0x9442eb81e298d7 0x31b61f58a4683c7 0x318a4cac4031329)) (q (w 0x10cc2114c638022 0x205c35f44bb8976 0x2940d84c6f8c16 0x41c0c14c718142) (w 0x31d6219841e98e7 0x94263bc0a50311 0x1e820f7c1f503de 0xc7987f2)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(13,846851935645522180025751257095),(18,127242025229758921382625287),(28,1094498417932353582),(29,576529479565557852),(31,119856431841359),(36,7822338328240803946633),(47,792727552393306248),(54,16616688715103144019930474951534026758),(55,9335174031210683580598),(61,66498447057536491931697290),(73,11677712430),(76,1094493471136465043),(104,8117522241875204046988),(106,116560246309013),(115,95),(118,1053937981860438159),(141,1040449725516931207),(156,995414277253963912),(169,1094495670428213395),(185,121508115734677),(187,15101255881),(189,11585037213481465929757),(191,84672462856331),(202,80273610948643),(207,873790146729820294),(208,873792345753075846),(209,873796743799586950),(210,124804368777350),(213,14905419600110310195234),(214,9150598488138068852888),(215,873793445264703622),(216,873797843311214726),(223,107214464712872),(232,238048227180570),(233,10847144912192706764806),(240,8043744272225300602907),(241,55012618834602977764950150),(242,1035927981531652230),(245,130870057148278909912268808),(247,833262149740863630),(249,1049465172316979367),(266,10994736874783114616842),(267,9187577560622870315190),(269,1058448728715903115),(270,837765199746654346),(271,1053937981860438154),(272,1053944578930204810),(273,128654538793098),(275,103367400751576146292432918),(277,15680218877804174196748),(278,1053944579265749130),(285,1835103),(295,1117016417008984216),(318,11289920813158069854226),(319,11289920815357093109778),(323,1121529913046163637),(327,837769598330101906),(328,1089973376620331187),(329,1089971177462849682),(330,1089973376486105234),(335,15385107005820423782420),(336,117661569392726),(341,623997044361362754163825082568),(379,15369617505),(390,136904768684201),(396,113262181089338),(406,80273610948675),(415,14794739153262386675778),(436,247614002861602096447494873094),(437,8966104026902922125513),(443,963883583378350214),(444,1035941177416278150),(445,871548477895258300936769241117),(458,1139547610225057986),(462,12175256455500821782538),(463,12175328513094859710474),(472,981897982156300426),(473,1053955576194228362),(474,1053962173263995018),(477,1630361895557636173),(480,86321730314382),(482,103367400751576146292432966),(512,2150183031385254387290908018622474),(515,1135041812513890484),(516,15637872809),(517,916177787583101432530488442964),(518,12470512451469814947858),(519,12470512453668838203410),(521,118211795427475),(527,981902380739747986),(528,1089988771796639890),(529,1089990970819895442),(530,1089990970954113170),(542,977380085656101010),(545,136905573990583),(548,1204366),(553,15101288653),(563,1094477526137757862),(576,9187505488733838868674),(584,9187505493132019597506),(590,123159128227894),(593,1117015867454570648),(595,4192714342501109059612010883309064809450373186),(605,1089992620019769490),(630,2515266406971510306941989988876316),(635,9335079443522806939842),(638,139102919409821),(640,8412728729037172129949),(644,9335079443521531822237),(648,1135030266232520860),(649,13892763787),(654,599232499111764944048062873743),(671,194620672491619),(672,194621209362531),(673,194621209395299),(675,17115838850114959986196219847254360074),(676,16242229475),(677,133056612294850),(707,20106703344301110340738612848971055138),(708,13208413748962376736809),(713,5132063721132041249219137427275970),(714,128108541313192),(715,136355079848104),(717,1507501),(724,1441849),(725,113259362131984),(733,8929206035155875651785),(739,15772459105),(740,14056842373115293614106),(741,130307833036972),(742,138554371571884),(764,76171514204269013099806900),(766,1878064824006098994),(768,466993),(782,136904768422069),(786,13724918087124272185396),(787,13724936101522781667380),(788,921139219441970303187357958226),(793,1139544311555596466),(794,9335174024063388156117),(796,1121515068766748853),(797,9335169527061367455956),(798,1135041812513849524),(799,1135043461982617780),(808,1058466323519676623),(824,5608490317826732245016),(825,28992077918),(832,9335169527061367455961),(833,1049439880126775440),(834,129659876868988179732037639),(835,2312442300355490579888528234397714),(836,14942159955973048975366),(837,4722789871818260496410),(838,15089733908562725388294),(839,15089887040847405711394),(840,977398780709625990),(841,316950433268988321034756644893),(842,9187577553475574890696),(843,117657408553039),(844,3547451),(845,576512433309761578),(846,14315123789751604543522),(847,12212194965348715659298),(850,1094495120471548054),(851,126458870415439),(852,3514649),(853,3547417),(854,3514653),(855,3547421),(856,3318049),(857,3350817),(858,1950085030084952102),(859,3187043),(860,1135006074023149614),(861,3186987),(862,11745312907),(863,1135043461982617785),(864,133602609111139),(865,101167352037427),(866,14942313105852063088706),(867,3350835),(868,316950432936960420912331726874),(871,20335034462),(872,3547439),(873,282280554095039643588122443794),(876,1035908187906162790),(877,1089951383434608754),(878,102266796662930),(880,8929061902373466046630),(883,3547447),(885,133605831188693),(886,1094498968963555482),(890,76171477058551796274004120),(891,702641815480746012),(892,1116972981198831736),(893,2028448957264014187361744988487686),(894,1053922586415644778),(895,125356607938735),(896,125903880405126),(897,1117015867454570701),(898,15052993570294320398402),(899,1094493471136735379),(900,3187019),(901,1616856045618741298),(902,262466865186225991416331452422),(905,3481935),(906,3514703),(907,3187027),(909,3383639),(911,2312442308819152052944432278290450),(912,299616552156283516705145765958),(913,3514711),(916,133597307232307),(917,5534599734548390174802),(919,3514715),(921,118207567044679),(922,15705358563),(926,3514721),(927,15235301551),(929,16645005533),(932,576512433309761562),(933,1950085030084952078),(934,837771247731761298),(935,113809252540462),(936,3383659),(937,3416427),(938,8412728729038447247554),(939,14698004619),(940,11326598117525976858630),(943,37783396456964790304571440),(944,3481969),(945,563003285842886688),(946,2535600817311067929355453626384418),(947,3449203),(948,3039575),(953,8265136760399987286172),(956,8412692696941886718105),(957,123709555318987),(959,8966176068551893532811),(961,7969822199492419723414),(962,1414180314733232157),(964,73450729886136926427529384),(965,837771247530205330),(967,14020102025499160502364),(968,1103501219409182857),(969,1418704259755442284),(970,2332732148481149351820365128089614),(971,1693419988130259032),(972,28455207006),(973,316947410474823938545774420047),(974,68915929865480813025755282),(978,9003105606939157643476),(979,4722911475055714828344),(996,684627416971264024),(1013,15101173917),(1014,190769227186202),(1029,104575551798932480008347677),(1030,13872496542762679066649),(1032,69823878766432928203858114),(1034,837749804301860922),(1035,133605831123122),(1036,23287824478),(1037,38689574254288856049926223),(1039,569520428081687583222958457026),(1041,136905573990569),(1042,981864992377716826),(1044,1008905283852796000),(1046,118211594494102),(1048,63145348290971402350547985950191345693),(1050,138555110105300),(1052,963870386151424146),(1054,8486331036855090684078),(1055,1135006073687965820),(1057,11437373169657520111641),(1059,96768634265742),(1060,837748699420827695),(1062,13651113095329265180727),(1063,93698650796002461044006934),(1064,950366185211486346),(1065,927841585306451985),(1170,1094495120471548102),(1171,1008901983707070513),(1172,136353267253345),(1173,136354475917432),(1174,196819561537571),(1175,113812742193227),(1176,2941231),(1177,1117019166458323040),(1178,9150621011629736509529),(1179,3449209),(1180,120410617782426),(1181,103670111835338168452448288),(1182,1657391190573965353),(1183,27717009502),(1184,316949223900419807795522879510),(1185,4722911482202540408888),(1186,23690477662),(1187,3383611),(1188,126453501706337),(1189,2028448957264014187371642338213922),(1190,3481959),(1191,1914086473058533414),(1192,1008926723457204320),(1193,25301090398),(1194,4722911482203144437848),(1195,100065222598710),(1196,128652524994657),(1197,11142297321521979711530),(1198,136349106503777),(1199,136354475409528),(1200,28723642462),(1201,13892788359),(1202,15369437304),(1203,11142315338119512449038),(1204,8965991420966902775942),(1205,118209782169742),(1206,2170465435547780508135207559380998),(1207,1711436585998581813),(1208,2028466290842674116885172300431366),(1209,127008090284167),(1210,16980386011),(1211,1139547611231568050),(1212,15101141145),(1213,16711950489),(1214,14429659278),(1215,14429667481),(1216,113261912268854),(1217,84672663699510),(1218,13892968602),(1219,963850593868234838),(1220,1013428123927216264),(1221,819733752497750062),(1222,1094498968359362743),(1223,125909182128248),(1224,3449143),(1225,3383643),(1226,2596433184796295188168745448374298),(1227,819741454247182390),(1228,3416379),(1229,3121499),(1230,1134987379708313724),(1231,1008886590141939808),(1232,837755852756664378),(1233,1135009372759793820),(1234,1135009373028253852),(1235,10884029409635961733186),(1236,28186771550),(1237,70730278001249820706291850),(1238,1139536065151385753),(1239,9335079445721964413122),(1240,1139531116141191322),(1241,16645005537),(1242,14429569159),(1243,3481903),(1244,11437499272096421175334),(1245,8264798949191549976654),(1246,15369625702),(1247,245127845437653925773738852358),(1248,123157047533664),(1249,1396217593001721878),(1250,828762948898046099),(1251,38690238458685344117882936),(1252,8633918497494601515146),(1253,64080595611984007657504902),(1254,4722803383716721393696),(1255,38689094629935189986861085),(1256,14765744323),(1257,3383607),(1258,2810167),(1259,16980418780),(1260,3449175),(1261,2028466291749516060052333485178886),(1262,126458871267430),(1263,819735405792378934),(1264,24093130846),(1265,38689426680315922522431502),(1266,100615582810248),(1267,1053958323832209555),(1268,1544761063621574670),(1269,2332732148481149351820365128089626),(1270,1843413),(1271,9150593984536427307062),(1272,3416445),(1273,963867632808181806),(1274,13892796555),(1275,13893066891),(1276,113813010628679),(1277,963869287847886934),(1278,6899902018972895789110),(1279,14315123807345938333762),(1280,10336018579),(1281,12550611091),(1282,1139547611231617208),(1283,16309330098),(1284,120409073827982),(1285,11142189231282564939793),(1286,78624410157102),(1287,563003285842837578),(1288,102814740168794),(1289,102816082477195),(1290,14430003350),(1291,995415378645057723),(1292,4722911475605470642232),(1293,2580791),(1294,2176963526167573512214),(1295,1139547611231699122),(1296,14698602643),(1297,3416411),(1298,1163291),(1299,1896072624640409638),(1300,1139536065151434946),(1301,136354475286653),(1302,16644833409),(1303,136904298651801),(1304,221199),(1305,123707340300424),(1306,1035945575462789254),(1307,954862087452139666),(1308,116560313409685),(1309,990912328639307915),(1310,8486484121853924925523),(1311,8929260079443331440723),(1312,1612355193964904486),(1313,134706416558292),(1314,7932924192900087103622),(1315,927821796849270862),(1316,8634085096041432768608),(1317,103366736668787293322403865),(1318,16309330130),(1319,1035923583082487942),(1320,16711983288),(1321,1013428126947156118),(1322,9298167939323382202461),(1323,1414189110826229786),(1324,1116994424628682904),(1325,3039547),(1326,8929034874177625145458),(1327,100065222451254),(1328,8486484158686758821927),(1329,1121520016703504534),(1330,14429692051),(1331,1135009373095297180),(1332,113261912653878),(1333,139104597278893),(1334,2434178864865468816033824912195636),(1335,3121529),(1336,8486470663288824971407),(1337,1400645325454360590),(1338,8634085135073625366571),(1339,13893197963),(1340,2028404384168011861222355525255174),(1341,9335151508264073208012),(1342,981863342908588048),(1343,120956816359563),(1344,2176968032516785356826),(1345,3416435),(1346,11142315338119445266446),(1347,55617118538808251510825103),(1348,76169484810177539709419654),(1349,56524071171448703609356424),(1350,977373487780929670),(1351,14351864145614343323654),(1352,15101263965),(1353,14698127502),(1354,1661898639633449068),(1355,13651153631026661179442),(1356,2176941006520437751822),(1357,73148092724476231900414098),(1358,120410684416142),(1359,623991299897477058095354331292),(1360,9150422825756194070571),(1361,963870935705796694),(1362,599229175598864247485581377675),(1363,963870386017198219),(1364,11142297321521912561678),(1365,13208332681418425950255),(1366,3121467),(1367,70730278001252019864174786),(1368,13892763783),(1369,114852675792886373586575389),(1370,14161232019),(1371,13872528070709252653112),(1372,138554371711148),(1373,117657408643158),(1374,13651108582383788974135),(1375,11476877451),(1376,1400971),(1377,576529479565664350),(1378,819754099772031030),(1379,3481963),(1380,3984978645767281786906),(1381,130873009199293903900368938),(1382,139104060407989),(1383,1414193508872806426),(1384,13355929156954310008879),(1385,873799495061913738),(1386,761188061149233288),(1387,1026919682966675591),(1388,123159127916640),(1389,11142297321521979711502),(1390,14698438810),(1391,8486511180284925698087),(1392,986403780672577675),(1393,9298086821201158496334),(1394,109416789780675346681192522),(1395,1058466323049865370),(1396,977391631870337164),(1397,13872496535615719538744),(1398,1711438235534450780),(1399,123157516771382),(1400,8670992152169519997106),(1401,11208343687),(1402,12282183827),(1403,15101239507),(1404,1612355193965133894),(1405,1094495120404332698),(1406,3449191),(1407,981904030141407383),(1408,68917073748282960992862402),(1409,8412710712439907877058),(1410,1630371791766306890),(1411,120410952851598),(1412,810743601982406702),(1413,8412728726839155589314),(1414,968389382498336903),(1415,7379490355387416322188),(1416,2028466291749516073565333873770506),(1417,134156727500883),(1418,12013715603),(1419,100616455241875),(1420,113643749955257344492765209),(1421,7933050325029493072014),(1422,102815746965555),(1423,16616688732438838669006218255830958086),(1424,1026944424528675010),(1425,1121515066820534441),(1426,896299898462388364),(1427,1914089222441615402),(1428,113813010702471),(1429,111225898257474144967196711),(1430,113813011087505),(1431,1035935120370294823),(1432,134156726722611),(1433,8412728726838417309849),(1434,8043618171440365387911),(1435,1507377),(1436,16711950551),(1437,576529478961578076),(1438,1040449725315375251),(1439,1482928),(1440,12148129936),(1441,13892763793),(1442,7379382256351170355334),(1443,1121529913046376658),(1444,123709488259223),(1445,873791246241448070),(1446,10335953035),(1447,1544765462205054998),(1448,8412710712439840768194),(1449,12349415569),(1450,1035925232752582790),(1451,27918336094),(1452,38690238350587407785787421),(1453,842273196279382070),(1454,25569525854),(1455,4722929496601989464156),(1456,819733753772818478),(1457,15101296729),(1458,1094495119531794579),(1459,113809789468811),(1460,1950088878576943126),(1461,4722789871818260430874),(1462,69521204589670402503540930),(1463,101167352135827),(1464,100065155489846),(1465,4722789853673566847002),(1466,118211594469465),(1467,4722789852024635015190),(1468,38690090763120168722120729),(1469,118761685926023),(1470,66196621656182437750923407),(1471,133603012305043),(1472,136904298954967),(1473,136904768684215),(1474,100617260703910),(1475,8486331036855090659496),(1476,12175256455500821782571),(1477,950360688727310483),(1478,1121529913046130869),(1479,1139547611231781084),(1480,1058469622188753101),(1481,7379494858986439647366),(1482,1843289),(1483,1843293),(1484,1040450275608510671),(1485,1121520016971981005),(1486,8929215044004330725581),(1487,102266259726474),(1488,10067517575),(1489,76171477315282266889027794),(1490,38690090808160015501156377),(1491,114852675792889122835488860),(1492,1414162722278776874),(1493,1228827),(1494,1228939),(1495,1163287),(1496,118761685827719),(1497,2535571101611267883558907536539682),(1498,101166748074128),(1499,221207),(1500,1139544861848600780),(1501,136903694680181),(1502,1855553423610380380),(1503,1089973926376136850),(1504,1013410533150498960),(1505,968389378673074311),(1506,4722929499351238295644),(1507,9150404798711757217846),(1508,118761685926041),(1509,10066550799),(1510,1089990971155439762),(1511,14020102025498824892508),(1512,8929206035155875692742),(1513,12766097210211606159386),(1514,12766097243746845032539),(1515,2535600814893068716180202670424098),(1516,123157517303862),(1517,623996742166823858302160109778),(1518,11812544665),(1519,1139544311555875029),(1520,9335169527061367455955),(1521,282280554095039643588122443803),(1522,120410617757883),(1523,118761685827767),(1524,1040450275608019079),(1525,133053122240658),(1526,8929066404872709161106),(1527,8929215044004330766538),(1528,8929282601297611768013),(1529,1261583),(1530,13208337187768711635019),(1531,8929061901822569136274),(1532,8929264565456209068167),(1533,11342651537),(1534,16711549081),(1535,76171514204260216671240372),(1536,1139547610493149365),(1537,16242270435),(1538,4722888963654916227154),(1539,9187505493132153921730),(1540,96216999379080),(1541,1612416766616059942),(1542,1228815),(1543,1121523865061089449),(1544,172633727918122),(1545,12349530259),(1546,13097638680886774136866),(1547,13892796561),(1548,13892722715),(1549,128108541313201),(1550,133605831155925),(1551,981904030141407378),(1552,120958493655094),(1553,12550643854),(1554,1035947225669755031),(1555,100066833702966),(1556,1896081971361931352),(1557,118761685434503),(1558,102816552386614),(1559,833265998165647414),(1560,38690238395622302601830426),(1561,14429667475),(1562,73148055835491134084399250),(1563,73148055835488931839885447),(1564,8265109701964690702432),(1565,873796744135131270),(1566,8966135548799832473746),(1567,14020102025498824892461),(1568,41376846315334957961761766466668077198),(1569,1035947225669755014),(1570,8486470663288824971398),(1571,123154966773839),(1572,1094498968963571890),(1573,1094498968963571893),(1574,73450582456316567458594962),(1575,73146911988719982226849931),(1576,10537255051),(1577,981902926401323098),(1578,13825605729),(1579,123159194714208),(1580,4722789847075960176654),(1581,123159127916623),(1582,166579971375130),(1583,68915929865480813361356946),(1584,128655344099466),(1585,8412553066109837049914),(1586,120409074057386),(1587,11745280135),(1588,11745304711),(1589,14698094739),(1590,927821796849270881),(1591,9298276039463032791218),(1592,873797845257437327),(1593,12282183833),(1594,995415378779332754),(1595,96217603424391),(1596,85771571437596)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577735,get4 s2577735 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577735 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31ee26884d31011 0x22140ad8157133d 0x31fe1fc87aa98fb 0x4208dc11b14e1) (w 0x592640c1571112 0x4640c34c83882e 0x1f3c0c687f0990b 0x322639f860a990f)) (q (w 0x1f12645c3eb1179 0x1f62646c80708f2 0x21fa647c8eb08f2 0x17646224c9187de) (w 0x134c3f84c938bae 0x2bcc0f14c95910a 0x1a3c3a3854095e7 0x14dc2428a28992f))) (q (q (w 0x326e3f58b209933 0x6140f780690441 0x327620d8c448443 0x30ca64fc1ef03c5) (w 0x28400a4c3382ae 0xeca650c0a50136 0x29121d9c4c91272 0xbcc0034ca38232)) (q (w 0xc2c0c24ca585de 0x23c04a8a448617 0x2bdc2114ca78232 0xcc61a811a9953) (w 0x56c0af8a45014e 0x1fe427388ec9957 0x2b8c4644c7b98f6 0x32b630b891895c7)))) (q (q (q (w 0x32be3e186170f7d 0x21c249dc93b044d 0x25405f4cb18a7a 0x32d60328bec9967) (w 0x11c09b843d0261 0xfe43cf443d820a 0xe4c4ed4cb78fb6 0xfbc3ea4cb98732)) (q (w 0x32f61f687d49977 0x61265fc1f70261 0x98c0df4cc182b6 0x331608e81829987) (w 0x1ef2589c6151625 0xfbc3d04cc787de 0x22ec1f687b29993 0x333662a8ad89997))) (q (q (w 0x2ad60058ab50765 0x333e1a383490a29 0x2952668c0d90305 0x333c29a4a5598f6) (w 0x334e1f787b898f7 0xbcc1954cd59186 0x2d8e2658b6299af 0x7ca04bc09704a1)) (q (w 0x336632c865b0716 0x10ec1a481f30cb9 0x17b266dccd90c7a 0x1d9c2ff4cdd8b02) (w 0x33861cb84b499bf 0x165a671c1550989 0x19540fe85978716 0x195610785a283fb))))) (q (q (q (q (w 0x28ac47d867d1245 0x339617482c69457 0x253e29e894f0f31 0x1f3a5b5c14516d5) (w 0x1f32673c89108de 0x1be2674c87708de 0x2b4a675c7c908de 0x11bc3ed4ced833e)) (q (w 0x11b447c4cef88d6 0x1f5a678ccef0fce 0xcaa679c8d108f2 0x33de1318cf585ca) (w 0x184a58bc10f162d 0x33cc46e4cf987f6 0xe5c48e4cf199e2 0x1f5423688ba99f7))) (q (q (w 0x33fe15382c699fb 0x2db2680ca45130d 0x1f8a681c45b070e 0x23da682c8f508da) (w 0xe7a683c7e508da 0x2ccc29b439f8d3e 0x89c3b485fe8d3f 0xfac44b47698806)) (q (w 0x132c2628a549a13 0x186030807c9a17 0x343613382691589 0x1a7a687c4f50a69) (w 0x12145804d118a0a 0x40408289de9603 0x152e19e854a9a27 0x214239fc33d0e7d)))) (q (q (q (w 0x115457f48518676 0x290e21f8a4295ff 0x7ca25dc0df0975 0x46455141f38ab2) (w 0x30be1738c2e9547 0x2d42677ccef19e5 0x41c6894b518672 0x1e76008879c99e7)) (q (w 0x2bb23c7c6750f1d 0x147c1134d138cee 0x34560828ba0844f 0x26fa68bc23b0125) (w 0x274455749bf833a 0x2e8e5268ba2955f 0x18d238fc3330e3d 0x145fc463586a2))) (q (q (w 0x29b62aa8a6c97f3 0x1e6a200c3310801 0x19dc618479b8a42 0x1b2633f86c89863) (w 0x46a66cca5119b1 0x6d421e411b805e 0x2ad60ac8ab4887b 0x2d124aac67b12a9)) (q (w 0x19d44e34b458006 0x6e291801a938f 0x27aa5d9c5531765 0x15445eb49eb8a42) (w 0x1d962a9876497af 0x161a2a3c1970a8d 0x6fc3ce45878aa2 0x146e28d8a4a8f3b)))))) (q (q (q (q (q (w 0x16ea1e2c51f0789 0x19ec5d345bb8916 0x2e9e0058c4e9497 0x206a21ec0050879) (w 0x148c3ca481b8a42 0x1ac25e83b48f2b 0x318e4448c62989f 0x346640b863f0c15)) (q (w 0x9425e1c02f1785 0x2bcc1284d1b98c2 0x2bce26584c484a3 0x265626981451329) (w 0x2cd268ec53d0ac9 0xfb43e14b358006 0xfb43fa4d1f919a 0x12442214d218f42))) (q (q (w 0x349624885369a47 0x2712693c3610acd 0x1d1c2a149c5821e 0xb941708b089a53) (w 0xa540028a4e9613 0x23341b089169a57 0x34be15182c89a5b 0xcaa698c02f0595)) (q (w 0x52c57a4d3385d2 0x34de0ee8cd89a6b 0x34e600681bf033d 0x68269dcd370595) (w 0xfbc4624d3d821e 0x1f026a0c7bb1a7f 0x35164658d4387de 0x526a3c3ed1195)))) (q (q (q (w 0x14d26a4ca4707de 0x27140084b5196a2 0x245c2c08922938b 0xd041a281ac9a97) (w 0x353604d8186835b 0x182a6a7c4dd1a25 0x1745a24d518aee 0x35561ae89da9aa7)) (q (w 0x355e56981db033d 0x1edc1f785d9117d 0x244c2c0891e9ab3 0x24442c0891a9ab7) (w 0x3400886d89abb 0x357e131825f15ae 0x1c00680110df1 0x2a8c50a4d619216))) (q (q (w 0x23426b1c009130e 0x359647b88e1044e 0x199c6b3c7650cd1 0x236c30b88de9ad3) (w 0x35b60ae87a49ad7 0x1326b7c3970b4d 0x27c05d438f871e 0x35c608682c8813f)) (q (w 0x35ce68c81d90e69 0x199a6bac5051615 0xfdc5d94d77972e 0x1e240f684669af3) (w 0x241c30b890e9af7 0x185c52e4d7d9216 0x3400886f9133a 0x23226becd7d000e))))) (q (q (q (q (w 0x23326bfc7bf07de 0x440d24d8187de 0x360e2ab8007001a 0x67a6c2c2810f39) (w 0x6fc0068d878022 0x10d621a863c9b13 0x23aa31ecd810f85 0x23a26c0c80709ba)) (q (w 0x21da6c5c80509ba 0x175c39a4d8d8c2e 0x33a667488669b1f 0x1b26c8c53d15f1) (w 0x5b40b580e301ca 0x38e20b860880db 0x131a0b5c41716f5 0x75c162415582aa))) (q (q (w 0x2b861d78ae083af 0xb22601cc030b69 0x364e1448467006a 0x118450a83851605) (w 0x188c4a54b0388ba 0x365e1f187049b2b 0x34c26ccc46f044d 0x1c2c2b24d318062)) (q (w 0x2bce1fd8af28e17 0xb2416581d91b09 0x367623789549b37 0x199a5e2c6751789) (w 0x1e1c589c4b31626 0x367e4b0893f0e5e 0x35a26d0c5f91705 0x101c32e4da38f0e)))) (q (q (q (w 0x369617985910cb2 0xcac29981f70271 0x11bc07d89408273 0xbcc32c494185b2) (w 0x36a613b82ba9b4f 0x19646d382ef1b05 0x36ae0bb89ae9b4f 0x19c622281170ce1)) (q (w 0x36b608781150f91 0x1f7c00680110f91 0x1bf26d7c7df000e 0x240c008800d000e) (w 0x4400381a09b63 0xb946c18d189b67 0x1c5234db585d2 0x36de4618011001a))) (q (q (w 0x36e646281cb10c9 0x19626ddc6d112cd 0x83c5644dbd8c56 0x22fc1cb88e09593) (w 0x370618b88889b7f 0x21ca6e1c0891191 0x20926e2c85f041e 0x371e37b899f09a6)) (q (w 0x37260068011000e 0x340088007133d 0x1bdc0c780149b97 0x3400880071b9b) (w 0x63c0c6879e9b9f 0x374e00680149ba3 0x1b626e5c8f11b95 0x37560068011000e))))))) (q (q (q (q (q (q (w 0x4452e4dd791fe 0x1ad635a867294bb 0x376643b81cb1229 0x105c49c8b030989) (w 0xe1c1c589249bb7 0x37762838530870f 0x1afa6efc6770f31 0xbc0c14de18876)) (q (w 0x379613a82be9bc7 0xa740d540c7818e 0xc320f4c55503d2 0x100c426429d8b22) (w 0x18943638770861b 0x195a13ec29b04fa 0x2442363c55d0ab2 0x259c43987718396))) (q (q (w 0x16e432a484d8486 0x141444d8b329bcf 0x37a624488d50fee 0xcf419d83451745) (w 0x1fb63f684b49bd7 0x19226f6c3a91175 0x137c362495392a6 0x6140a689869bdf)) (q (w 0x138e2718dee9be3 0x37be30b8623192d 0x74a6f9c58b0e09 0x7611f8241003a) (w 0x1a3a0e9c3eb1bd9 0x305a6f6c2d705a6 0x190c3324df5829e 0x52c50046438bda)))) (q (q (q (w 0x16040e585649bef 0x27864f085649bf3 0x184a6fdc09b0309 0x168a5c5c28b1716) (w 0x139c3fb4dfd958e 0x2d326ffc3151a26 0x2aec4684e01829a 0x18442d984c89577)) (q (w 0x126c32d45b3883a 0x16e46fe8dde9c07 0x7460e886729c0b 0x622703c7eb0d3d) (w 0xf02704c0f10276 0x205c20f43c18202 0x167425a48178c26 0x288c589459d8cd2))) (q (q (w 0xc844fd4b1393e2 0x383617889fa9c17 0x383e18e832b0642 0xc74131825f13f5) (w 0xc747054e0f9c1e 0x38465cb8d129c17 0x1ecc1f785d91175 0xfbc45d4e1384ca)) (q (w 0x18bc177865a9c2b 0x386607387489c2f 0x236430a86771585 0x226c07385d31912) (w 0x1d245db8b769c37 0xcac16780e70cee 0x219c70d88db04ee 0x2c52709ce131102))))) (q (q (q (q (w 0x386e151828f01b2 0x26b44684e139c26 0x1ecc44d88d507f2 0x4c40158a8c9c3b) (w 0xae15482ad026a 0x250a70fc5d90541 0x288c5e94e2199e2 0x388e283853497a7)) (q (w 0x3882712c4d31015 0x9dc3a44e218476 0x38a655381649c4f 0x98c12f831f13f5) (w 0x38b670988df1c57 0x387e29a8e1f11a1 0x19342c085d711ad 0x634297873b126e))) (q (q (w 0x2f743eb8cf105b2 0xc8c19289fb0fee 0x19f411d84cb063e 0x237c43388dd11a2) (w 0x1cee70f8e2d1c26 0x1d243d2827711b5 0x19ec07388670e7e 0x78427f88dd0cd6)) (q (w 0x1cec283888109e6 0x1cee70f8e1311be 0xc7c1918cd713f5 0x384c46f873b1c56) (w 0x384e19189fa8e77 0x1b9c13a80c70e91 0x150432a40c78ce6 0xb5c0e182b89c3f)))) (q (q (q (w 0x195436086649c57 0x38b62a185648d83 0x70c58f4e2f8e8a 0x38c6102820d0392) (w 0x235c07881cb057d 0x235a719c5cf0306 0x2aa446b4e358b9e 0x219c0c285cf00fe)) (q (w 0x4ec33c86730da2 0x23642dc86c09553 0x266417f826d1552 0x19e45ab89f10ea6) (w 0xbf471988d88d83 0x219c09d86c1041e 0x19e411d86730dce 0xa6c33346c191a2))) (q (q (w 0x23642e882a09553 0x220436081d1041e 0x237c46886790476 0x199a150c73b1096) (w 0x83c34d46c189a2 0x72c5b486728d37 0x60c2e780f111ae 0x9dc34d88d90276)) (q (w 0x8ec468867911b6 0x234433c823b0e92 0x220415088db04ee 0x237c39d884b10ce) (w 0x90c30082bc8543 0x6140c1807f01e2 0x1a3469485889c67 0x270a2c4c275163e)))))) (q (q (q (q (q (w 0x94c0c3832b01e2 0x270e122823f00fe 0x38ba694c0e70ce5 0x38be58f86890b0a) (w 0xd9412185e90acd 0x4ec3a48e2f011a 0x270c719820d040a 0x31c4db894d0dce)) (q (w 0x22ec33b8ddf0ce6 0x22642cc85d101ce 0x72c2f7882111a6 0x14d42788d2486cb) (w 0x38be4db8dde8acf 0x614608c9991821 0x9144e1807f0dbe 0x39c71749c3841e))) (q (q (w 0x72c1b288d91386 0x169402b8b1e86cb 0x16e412b869b158e 0x1fc12086771bbe) (w 0x234c44c813b030a 0x270c0e181c91042 0x173c46c820f1c5e 0x742717c36511ae)) (q (w 0x23641078e2f0cee 0xd961b288d70b9e 0xd92717c5051a49 0x38421b2c8df01ce) (w 0x219a71bc9470f0e 0x1cec425888106ca 0x38e6717853486cb 0x1d24373813b1c65)))) (q (q (q (w 0x38ce07381cb0ce6 0x26445678bb7057d 0x38ee36586cd1332 0x38f63c38b970f1d) (w 0x38ca71dc2771c75 0x237c0e58e3b0cee 0xd9443388db04ee 0x38ce39d88811096)) (q (w 0x59271dc5cf11b1 0x235a71fc1850892 0xbfa719ce331c76 0x237c719820f1c6e) (w 0xd9443388db04ee 0x220439d884b0542 0x2364136869a8543 0x159429d806f143e))) (q (q (w 0x72c31586590afe 0xd9643389a915fa 0x27ea704c07f1c11 0x38ce18f832317ba) (w 0x382415e82d90fae 0xc0c11f824504a6 0x2902720c1cb1c6f 0x16042b240218042)) (q (w 0xaf46f687470a86 0x83410285890042 0x208446988991c82 0x83c71b45898396) (w 0xb4c0108a789c6f 0xae415f820d040a 0x234c44c82ff1c56 0x1622010c1cb1042))))) (q (q (q (q (w 0x2bf471b802104ee 0x31c4cc86d10dce 0x72c5ab86731352 0x31e18f8e128043) (w 0x26643688e371c75 0x235c33986e716ae 0x38ca169c67d0042 0x38243eb824304a6)) (q (w 0x19522c4c2bf05b2 0x2c7c3a285410b7a 0x22643fb81410d12 0x9d42f7882111a6) (w 0x173c18188d9064a 0x208446988991c62 0x38260e181c911ae 0x3824709c69b1c75))) (q (q (w 0x266401088d705a6 0xb4e33e8b570ea6 0x162613b85891371 0x6ac29f861b0bf5) (w 0xc943fb4e338e8a 0x7247198689027a 0x38ac10682050b12 0x9dc567869b05fe)) (q (w 0x1b4437382d311b6 0x2d5c33989991506 0x208446988990042 0x1cec42588671102) (w 0x237433e823b0542 0x94c12142d391a2 0xd9417980c68b13 0x19f619281e086cb)))) (q (q (q (w 0x74c601866d098d 0x4ec46c82030cfa 0x9dc567869b05fe 0x2d5c4cc836511b6) (w 0x369a0e9c67f10ce 0xc8c06383658b22 0xc7c147467d8c56 0x19f430480e11c6f)) (q (w 0x287a71dc2a10c56 0x74c46b8e3b0cfa 0x212c150823b11a2 0x19f616988810e76) (w 0x19f446d82771c25 0x219c44081d311ae 0x19fc39d884b0476 0x74e46882a105a6))) (q (q (w 0xaf211dc0e1051d 0x26644c88303176e 0x24fa169c6cb0d9a 0x8471a467d81ce) (w 0x2e545754bb790ce 0x23640738bb695d7 0x83c16989c2976f 0x26643a98e0885a7)) (q (w 0x72c13b88db16ae 0x219c5db82d301ce 0x3872169c8dd0cf6 0xb3c19580c704d2) (w 0xb4c4e1c2d90fae 0x1cec42588671102 0x2d5a169c8dd0542 0x26640738bb78cf6)))))))) (q (q (q (q (q (q (q (w 0x1dd45754e0985fe 0x72c01082b913a6 0x236433d85cf11ae 0x864338e09041e) (w 0x824e9c69b11b1 0x212c44088671386 0x23740e982a10e76 0x23541ca402185a6)) (q (w 0x840e982a11136 0x173c2a5857c8043 0xa8610782fe83a7 0x3812169c285170d) (w 0xa9c66d454b8a7a 0x14f42ff473b99b2 0x36f41c58c1a9387 0xe2c32d4aeb940a))) (q (q (w 0x18de60086370b2a 0x259a319c2850c65 0xb1a600c6d1181a 0x2552606c2a30552) (w 0x158a60dcbc516c6 0x2a446894e0986b2 0x2b461cb8ad09523 0x259a709c1d50dc1)) (q (w 0xb1262ec20f18ba 0xae15181b50056 0x387601082e51c15 0x387419582691c15) (w 0x8417280c69c3b 0xcac13480c69c6b 0x11ac6a34e359c6a 0x38ee3b188689a8f)))) (q (q (q (w 0x20923acc75904fd 0x351c2974e418ec6 0xcbc19984509a8f 0x66c06587589c87) (w 0x39161f588c68eb3 0x85a723c3611555 0x1f02724c6050c0e 0x351e6a3852f08d6)) (q (w 0x392e69084e71a3d 0xfb43df4d479a8e 0x290c32d4e4d9192 0xee268803a9487) (w 0x21e2727c3eb1199 0x346d94e3b9c76 0x29344834db3837e 0x72c1b0894e9ca3))) (q (q (w 0x29764838a5c9ca7 0x39563e184d10f69 0x395e27284e10e09 0x1fd272cc26d0e91) (w 0x1b8272dc8bd028a 0x15443234e5d83b2 0xee425a4e5f8aaa 0x39862678b571446)) (q (w 0x3152731c4d31009 0x446e94e65879e 0x7c41654dd3800e 0x2a86550891a83e3) (w 0x29f2539ca73057d 0x72c6934a7d87da 0x399e1b085689a4f 0x1bda734c5b9118d))))) (q (q (q (q (w 0x39ae00680070022 0x5fa736c3eb10fd 0x100c2ff417f829a 0x5243444e6f84ee) (w 0x7c60f881369ce3 0xf82738c1471ce1 0x18bc32c4e7380fe 0x39de30186589ceb)) (q (w 0x35562268d55089d 0xcaa73cc1cb1a39 0x11ac4a145898b12 0x39f62c08d269cf7) (w 0x39fe191831f1b05 0x3a06191831f1ac1 0x23aa741c79d102d 0x224448d880702f6))) (q (q (w 0x347c5ac8d209d0b 0x3a1e12e87c29a43 0x9aa744c1070595 0x2a62745c1b50372) (w 0x9743d84a99841e 0x3a3e1f787c29d1b 0x3a0e0088d831d05 0x4400680071049)) (q (w 0x1f5423c88ca9d23 0x3a4274ac3eb1d27 0x11e43cf4e9191c6 0x14bc74983ed0f82) (w 0x1f5c0c887b29d2f 0x1ee63dc8dd29d33 0x37443e281910f41 0x36bc0c68e6a9ba3)))) (q (q (q (w 0x1fa423c89229ba7 0x3a7627388069d37 0x3a7e3fa84e71199 0x248a72ac3f91ca9) (w 0x9a466b4e9d9d3a 0x7e42338da09d43 0x3a8e17281b503da 0x251474ace950a5d)) (q (w 0x3a961f58db6928b 0x1ed2753c46d0fc1 0x90a754c8bd0112 0x3aae3da8ea904ba) (w 0x3ab63ea818d0fe9 0x3ab2757c9c714b9 0x6343ff4eb187d6 0x1b826e9cdd31b5e))) (q (q (w 0x39a43344eb3981a 0x35ac3334eb5919a 0x1e726b5c8df11ba 0xc846d84eb792ca) (w 0x177c3234eb99006 0x3aee4d4893716be 0x3af673f879d143d 0x29ae3158a6b063e)) (q (w 0xe2c2508e7f1839 0x129a75fcdbd140a 0xfd41de8937085e 0x27344d4858112aa) (w 0x3b0e2bb86129d83 0x15ac73b4ec599ca 0x2e0c2b889249cef 0x15ee2bd84608ae3)))))) (q (q (q (q (q (w 0x193c16184570af9 0x3b1473b80e30ae2 0x3b0c1634571882e 0x2e0e60e8ba28c9f) (w 0x36d273bc3b10b69 0x183a761c2e10f3a 0x39542974ec58876 0x166c18e8d389cab)) (q (w 0x3b1e1a684a89a73 0x35ce0da8d731709 0x35826dac2e11b69 0x2332757c83f1d5e) (w 0x2472764c8c9138e 0x152a765c893041e 0x247c48a891b1542 0x77c680454b9246))) (q (q (w 0x6d472e4aa197ee 0xfac76488ca97ef 0xd241c58bfe9cbb 0x2e1c1408da10b2a) (w 0x32bc3cb4bff85d2 0x117a764c7c11292 0x274c4404ecd86e2 0x6fc0038d8693a7)) (q (w 0x15c457f4d87801a 0x15ac75f82cb0c12 0x36f450285910ae6 0x2f7c25445718c56) (w 0x117423083850aea 0x281457f860897bf 0xe142544ebf8c56 0xa52767c45d08c2)))) (q (q (q (w 0x17405d4ed1863e 0x3b5664a88829da7 0x339276bc3f90f85 0x1c0cfc011033e) (w 0xc8400681bf0f3a 0x115c3484ed9863a 0x2f144024691806e 0x3a744e64edb900e)) (q (w 0x3b665288ed89dbb 0x25bc13985b91c65 0x138c37482df0352 0x2a0c323858b0b1a) (w 0x2d5c75d87750f0e 0x1f9c30b89c7127e 0x1f443e787e90fca 0x3520d4c7dd0f8e))) (q (q (w 0x35c422e8135086e 0x175462a40d5821a 0x3b640fc8bfc85bf 0x38ce2e88c548dd3) (w 0x1ba618e86e91b41 0x3aee5288cdb0dc1 0x166c13482d3064d 0x34ac37042d38656)) (q (w 0x1a6c3de4d2b970e 0x1a6c6314edf8f56 0x2e1c13682851b62 0x1a6c4884ee18472) (w 0x1a6c48d4ee39116 0x16e46564ee59122 0xb9c5758bfc995b 0xcec27b8a6a9dcf))))) (q (q (q (q (w 0x125424786090f4a 0x3b9c2c8858f0ad6 0xb9c6de8a050c56 0x193c0068850892b) (w 0xb244b283130622 0x193e23381d90512 0x3462428c5b916bd 0xa2423383110aee)) (q (w 0x34641898d8288cf 0xa242e78d730622 0x1bf42738a4a8aef 0x29ae4ce86db0dee) (w 0x332a773c2670179 0x332e49f87371a8e 0x3b226a3c7ff1cd5 0x39ae49f877507f2))) (q (q (w 0x1494735846b1575 0x139c6464abb8c82 0x37446908e971d36 0x2362690c93f0e6e) (w 0x5344fa4d059a0a 0x3a5e1fc8ede9cd7 0x7b45c2826d1c66 0x3b2611c832b176a)) (q (w 0x3ba63e7846d1101 0x3b5c63ccb5918f1 0x1494776ccf11dd7 0x872778cdd11ddf) (w 0x7b4370421d9582 0x3bce5fb8bb49583 0x33b277ac61d1b41 0x60c0c3814d1a62)))) (q (q (q (w 0x34d408c8a151def 0x3bdc08a8cec9df3 0x9a40df4ef796fe 0x3bdc195831d1df7) (w 0x2a7a77bc59b1c02 0xa1460682af1aa2 0x8e41958267064e 0x1d5a77ecec91dee)) (q (w 0x77c5694eff811e 0x4545d04f0199da 0x3c1675889cc9e07 0x166c750831d037d) (w 0x2fdc69c857c9e0f 0x255432386d90afe 0x24dc78386f90c2e 0x387419b846d1352))) (q (q (w 0x69436d8ef919da 0x34d47818e010e02 0x3c2630b89549e0f 0x38044ce8f070f91) (w 0x3bf47648f031a6a 0x2a7c2b986589e0f 0xc9c1518c0d055e 0x2f12785c32b04ce)) (q (w 0x267437b86f909ce 0x3b6c4044f0d8db6 0x33c40d489cd031a 0x3c3477f852514aa) (w 0x34bc54f81190abe 0xcac13383270546 0x3c2c6098f030562 0x8e47648efd1e0e))))))) (q (q (q (q (q (q (w 0x2a7e6538c848353 0x321676c81ed17f9 0x7c609b81f10095 0x127c5fe8c851345) (w 0x29141a0834503e2 0xb2c6988ced050a 0x61c0318b7f0592 0x4d20f8c1070306)) (q (w 0xa941a08345093e 0x34c46768ef9052a 0x60c0c380630592 0x127e3748d35020e) (w 0xd045fb804b13c9 0x33b428e8295054a 0x18c60982c91a62 0xa960838183030e))) (q (q (w 0x127c195802b1345 0x20520f8c10703e2 0x4ec60982c91cb2 0x34540c1818700c6) (w 0x14940d4810703e2 0x6941608c6e8353 0x60c0a88e40893f 0x267423c8191093e)) (q (w 0xb9c3e486f9002a 0x127e69a81a905d2 0x60c16083211b69 0x2ac462a46e9829a) (w 0x1ba424f8c6f822a 0x15e4762449f8352 0x376a374c4611d9e 0x321620b815d149a)))) (q (q (q (w 0x2912303c6070af9 0x329e03180ab167a 0x34be0028a4f162d 0x61c720c06302c9) (w 0x105c5e14ec58306 0x18c0b28a451d93 0x3bc408c8183030e 0x8e424f82df1a5e)) (q (w 0x6a417282e905ce 0x37ac0d78ec285bf 0x127e38082e505d2 0x3b667818d351c02) (w 0x127c76dc15915e9 0x3c12778cf031dfe 0x2742928cf114aa 0x3c0c24f810f030e))) (q (q (w 0xb9c16f8ed91de2 0x36d224fc1a905d2 0x614160805d1dce 0x6a424f808f030e) (w 0x1ba458b449f85be 0x2a7c145841b0e0e 0xb9c292849f0232 0x127e16f81a905d2)) (q (w 0x1ba636c87a70df1 0x20fc6e987631d21 0x61402e80bd04ce 0x33c4374808f1c02) (w 0x3bc424f8d2f153e 0x149411c82df1e06 0xba417382e1059e 0x267216fc1a905ca))))) (q (q (q (q (w 0x127e36d86f9138e 0x4640c18ca7030d 0x3b9e1908eae9db3 0x33c47738dd11dd5) (w 0x8e45fc8ed91dd7 0xb9c17082cf0a4a 0xb7c0d482e505d2 0x34bc28e81869dfb)) (q (w 0x3bf47758f078232 0xb8416785250472 0x6a417282e905ce 0x2a7c6784eeb85be) (w 0x3c1277ecd351dce 0x5640c38a55013a 0x3bac77e810f15ea 0x33c416782e105ca))) (q (q (w 0x6a417482e70a4a 0x99c7574f0b85be 0x23c0c2805d017a 0x3c0c6788f0b1e1a) (w 0xb841728eeb1dfa 0xb9c17482df0a4a 0x397277ec1a9059e 0x37c59e845d08c6)) (q (w 0x46454f81831e0e 0xb9416f8eeb1dfa 0x8e40d482cf05d2 0x2a8c49d88248353) (w 0x43e08780f10db6 0xb7e3e080891195 0x313a49dcdc30f7d 0x7fc1c74c4f8786)))) (q (q (q (w 0xe3e084867083ff 0x7a2338c1071b59 0x3c6b141e9832e 0x357e47f8d5e9ac7) (w 0x36926d6c5191c49 0xbc409c4da5836a 0x2ace33c8ab28273 0x37ba66ec67b19b9)) (q (w 0xaa40154dc3833a 0x37be0cd8e308057 0xea58fc19b163d 0x148c729403b8cf2) (w 0x36861748da08a47 0x336a110c1b30441 0x294439d4cdb94a2 0x355628f8d548e77))) (q (q (w 0x1b2253ce5f094d 0x4c6b1406d8316 0x1b0633c86c09ac7 0x29ea290c52119c1) (w 0x15546e146318c62 0x147e28f876894f7 0x2a9201dc5190075 0x374c1bd451980ce)) (q (w 0x32ac0c347699a8e 0x2aca552cc330306 0x20fc6be8d470b72 0xfe400a4ab39b62) (w 0x338608a8d3c9957 0x2b8e4628ae30f2d 0x25743338cad0cd1 0x10cc1a689aa92bb)))))) (q (q (q (q (q (w 0x29c4d5c3b30842 0x1464111830f0346 0xc241644cad95ba 0x17b42dc87bc9a7b) (w 0xf1444c4dc387f2 0x3bb2712c32f115e 0x38c62928183020e 0x1ce44f8895d1dad)) (q (w 0x25762928a551caa 0x9c37c846b130d 0x61c4ae8463026e 0x56c0ab8eef020e) (w 0x32b24aec1a91c62 0x32b60af818515ea 0x56c6e680271515 0x41c5018183030e))) (q (q (w 0xc54656895d1ba2 0xcaa4aec1a90472 0x2574341cef50d06 0x33c4087495d8472) (w 0x6140c1808f020e 0x2d7a718cf030a4a 0x267436d85b90c2e 0x56c0ab86f90dfa)) (q (w 0x1bda729cf031c62 0x2bd40478671031a 0x395678181850306 0x1b6c53584030b91) (w 0x55c50886f9130e 0x394c72a813b02b6 0x149418a8cad14aa 0x3478045c99e06)))) (q (q (q (w 0x3a8c5ff81bf14d7 0x2944609832b0622 0x8e44ae83130b92 0x28c66545c98352) (w 0xbc0838cf1021e 0x149452a81850306 0x56c63c899c821f 0x45469e495d82ae)) (q (w 0x43c2928cf112ba 0x11ac4ae4cad8352 0x55c0ad86f9130e 0x332e21e8bb492bb) (w 0x8e40878cad12ba 0x68c1874cad8352 0x2bd4017851919c2 0x57c56e81850306))) (q (q (w 0x56c6658dcc99c3 0x37440838a030306 0x332c3418cac9997 0x6a467083150472) (w 0x261c23589cc8d07 0x38c40ad81570df2 0x1e5c36c4cad9e06 0x19c43968d9b126e)) (q (w 0x185c201818d0966 0x1b6c37b870108d6 0x284437c8987133a 0x395409d815b02ae) (w 0x3c0c2928a55195a 0xcac7518bfe8ce3 0x1a0c18986710b9e 0x8e42e4831519c2))))) (q (q (q (q (w 0x1dfc6b945c98352 0x15dc676878902b6 0x2dfc6c982891bd6 0x193c6bd832a8ce3) (w 0x8e42e486710c82 0x31bc4ae45c98352 0x1bdc0c687c88c9f 0x3744327810e8d07)) (q (w 0x172417482e7062a 0x374a087c1a919c2 0x149452a8cad0626 0xb9c17482e105ca) (w 0x43c0d48ce10b92 0x36d2087c1a9062a 0x1c06144864f8626 0x43e0d485c9021e))) (q (q (w 0x17265e180331869 0x43c08c8aa50351 0xa2432782c88e5b 0x6a408781190e5a) (w 0x1ed426987a0821f 0x193e4e683f90353 0x318a396c317021d 0x27ec52e8d47132a)) (q (w 0x172c5f0477f9d22 0x132c2628c551362 0x2d2a3c4c64f139a 0x132c4e8829503ae) (w 0x193c4e6815d02b2 0x9a43bf41d7836a 0xcac192872d0c9e 0xa560878323063e)))) (q (q (q (w 0x4d403180d302c9 0x33c40838183030e 0x1cb4292829508c6 0x2d2a14ac10f064a) (w 0x75c265811513a2 0x1e244e6815d02b2 0xcac192872d04d2 0x75e08782950646)) (q (w 0x61414ac13b03a1 0x318c6d8809d041e 0x1cb40eb8bb51d4a 0x43c191831f0472) (w 0x33c4083878283af 0x3b42327c32b08c6 0x41c0c182c501a6 0x7b40fb8dd113ca))) (q (q (w 0xb16195832504d2 0x36c40838c010ce5 0x75c1628dd318c6 0xc7c19182530c9e) (w 0x43c29283250656 0x32aa0ebc2390e5a 0x275c008800d000e 0x273426582c58646)) (q (w 0x4ec2f983048eff 0x61434c87530caa 0x2743398b570bbe 0x3a9473d8a19041e) (w 0x318c6b08a5d1b62 0x33c43bf8e350646 0x6443e7477f8a4a 0xc946e847838f56))))))))) (q (q (q (q (q (q (q (q (w 0xc8c1928dd28f13 0xb9417082e70efe 0x1cb408781d7059e 0x1dfe2e88ea483af) (w 0x1cb40eb83231582 0x2576087831f0656 0x257417282e10efd 0x75e08781d70646)) (q (w 0x1dfe09d8bf312cd 0x34ac0df89c514d5 0xc7c19186e103da 0x75c1748a510656) (w 0x75e08782390e5a 0xcac0f686c31d2d 0x273426582c505ca 0xb160878317063e))) (q (q (w 0x193e67882e70c9d 0x1132361c26919e9 0x2dcc391826d19f2 0x318c6d8820f12c2) (w 0x61c0c280f10276 0x1cd42ed8633013a 0x3a22396ce350472 0xcac5da8dd103da)) (q (w 0xb9c3c4495d864a 0x149432782c512ba 0x3a92162c239021e 0x3584235872d0baa) (w 0xb1419186c31c6a 0x43c18f81d7062e 0x3a92396ce33058b 0x174439683230d86)))) (q (q (q (w 0xb16087831f058a 0xcac24a857115d5 0x75c16282e914a2 0x200a0ebc10f0a4a) (w 0xb1634d8749028a 0x3c1c28e82e51825 0x4224ac119030e 0x1b0c1738ecf06a2)) (q (w 0x329c60980df0646 0xc5c24a8bf91542 0x61c031831f088a 0x291228ec1190306) (w 0x61c0318c131a62 0x5922b8c1190306 0x2f0c20b872d864a 0x60c0c38063148a))) (q (q (w 0x2f7c69747898232 0x147418b87890836 0x15c417382e50232 0x43c0eb857105d2) (w 0x23d2087c2390a4a 0x33742e881d78b72 0x1df41f78761117e 0x147649988f30c8e)) (q (w 0x13a43238bd70cc9 0x2f1416d893713e2 0x185c4e389a916ae 0x147628e88f885b7) (w 0x1edc28e85d515b1 0x23ec30b8239124e 0xb746bc451d91f2 0x19342f686230c42))))) (q (q (q (q (w 0x2c28c42dd8c8e 0x1df623787e88a33 0x2b624aec4f30f49 0x9743de49958ba2) (w 0x38543d949b1841e 0x337449f875a938b 0x2ac463e4a458b72 0x22fc6b280f10306)) (q (w 0x1c843ba83610e36 0x234447084030f2e 0xbec670864f11ee 0xb9c0f8464f91f2) (w 0x185c327895519e2 0x7c647c88f711f6 0x3c0228ec10f0a39 0x33c428e464f9826))) (q (q (w 0x60c0ad864e8a3b 0x228c28e810705ce 0x8e40f888f311ee 0xb3c779451d821e) (w 0x23dc47d86171c42 0x8e40f888f311f2 0xa920f8c10f0a3a 0x8e428e81f105ce)) (q (w 0x2bd4047899e83e3 0x267a152cf03030a 0x1fec69a851d9c02 0x254447084030d26) (w 0x7c478182a518fa 0x234447b88fb0c2e 0x12920f8c10f11f2 0x31ec152c53713da)))) (q (q (q (w 0x1c6e67083150d27 0x1c860f882391782 0x237c46b8a4511b1 0x2ed47458ac0948b) (w 0x29ae11c87210656 0x2a865e28b63138d 0x1fa46a5846f1431 0x2bd65e08692954b)) (q (w 0x358423789c7107d 0x2bd41908e0b1b5e 0xb3c11c81f11782 0x2bd653582e105ca) (w 0x2a9430b8b951285 0x2a847434a45948a 0x291611c854b148a 0x2202550c02f035d))) (q (q (w 0x2a840c14aa599ce 0x12f41d78d2f030a 0x299c11782370b6a 0xa941a0853509ea) (w 0x7c45e08af5148a 0xb3c2a487210472 0x286225eca6b05ca 0x236c48f846f1ab6)) (q (w 0x29ac16784bd0fca 0x12f611c81f11782 0x2ac1a480671535 0x2f040c285d5054a) (w 0x127e675849e948b 0x2fe45e08a4502ba 0x29ae11c8ef3059e 0x2914535815d130d)))))) (q (q (q (q (q (w 0x291611c8bf91db6 0xa9463d8b951dcd 0xb941678bc1148a 0x12f411c8ef305c2) (w 0x7c225ec1f10e42 0x2d4195471b8e36 0x41c1738a33030e 0x291618e86928e43)) (q (w 0x34aa535c1451011 0x3c0c11c8a4f181a 0x12f4390871b0d86 0x38043274a9b83e2) (w 0x1fc2550c327037e 0x273a57ac88309ba 0x23ac6c088910806 0x2a6c5228aa097c3))) (q (q (w 0x12f4390871b0d86 0x29160f8832b0462 0x1bdc36c831d1541 0xcb430b82db12aa) (w 0x1be44ce8ceb032a 0x3b6c36d89870f92 0xcac1188a451dfe 0x1c8438d86c31e06)) (q (w 0x250a0cac1f1097a 0x35f46b089fb08de 0x33ac374432d9b5e 0x8d463d8b0e8e37) (w 0xb84194832d0642 0x1c843618195059e 0x261a522c1f1097a 0x3c0c77f8edb093e)))) (q (q (q (w 0x1c840ca82cf148a 0x2aa0cac1f1097a 0x2f8449141f180c6 0x34c40c3449f900e) (w 0x19c26144bd822a 0x28644e38d4a8987 0xb3c172832c8e43 0xc4c1888d60948b)) (q (w 0x2a8618e8d609537 0x13c434f4be18642 0x340cf4bf38a6a 0x3a8c0df8eb7000e) (w 0xba452886410622 0x7e46d0419f8462 0x4469c4bff836a 0x300619386e1000e))) (q (q (w 0xabc32c85731819 0x67c60082a3170e 0xcac5ff8a510462 0x6560ca823905d2) (w 0xcac0878ac11b95 0x19b633685349803 0xc5c18f8ac10655 0x89c1b088e49583)) (q (w 0x7c40c14c35889e 0x2b040ca41f1830e 0x31be34085329583 0x132c6374cab89e6) (w 0x32ac74884031016 0x351c5ab8a230cda 0x2b040638c6314ba 0xc5c19183251802))))) (q (q (q (q (w 0x1bea336c195063e 0x74426d80590332 0x202c25b80f501f2 0x100c6cc81451c4a) (w 0x288c4d489d908de 0x173c374405996ae 0x172c003800d0022 0x3a442798cab13ae)) (q (w 0x15442c5861900b2 0x93c2378a191286 0x29746d78c631a8e 0xc9474080c71b96) (w 0xb9417383170646 0xc7c087866d059e 0x7b46c34059832a 0xcac18b83230dc2))) (q (q (w 0xc7c02c82e914a2 0xcd44d34059832a 0x379c2d2801d0772 0x3b0a00ec5b9041e) (w 0x746d885cf11fe 0x16342c0858b0c42 0x250c4db8ac70aa2 0x318c2378ddf1432)) (q (w 0x20fc6b089fb1b5e 0xb8416780590562 0xfcc4a540f585ce 0x188c310858d0b16) (w 0x1eac58c82dd032b 0x221c43d881319ce 0x22043e788911126 0xfce49f87750eb6)))) (q (q (q (w 0x16042c586210039 0x250c72f8d4b0b1a 0x1d4c49f87751432 0x763cc89b716ae) (w 0x2cac6f3466d972a 0x19b449189150b72 0x24fc3ad820f0d6a 0x1e9a336cb570ea6)) (q (w 0x1f8c48886e988de 0x3372336c66d1236 0x235c46c89a78b72 0x1d6c33688df11ba) (w 0x153c64b466d927e 0x16e46f3893d12de 0x2242ea88cc9583 0x1e1c3ad8ac10f86))) (q (q (w 0x157c5ab8753127e 0x65c3cc89b712ce 0xb7a595c20f0d6a 0x26dc4b38b2b0baa) (w 0x65450c42df8f32 0x1f8c480846f1632 0x23643de88331156 0x19b416f891b123a)) (q (w 0xfcc49f87750562 0x28642c08d40832b 0xfce65d879e85bf 0xfcc16f846f1389) (w 0x2b0447a42df9a8a 0x119e2338d7a938b 0x300647a869b1109 0x1d74637c9f11c21))))))) (q (q (q (q (q (q (w 0x224c44685b919ba 0x1dd423782dc8ebb 0x20cc45587e30eb6 0x1d7434d893f123a) (w 0x94c4e98ee30b02 0x30043618edf1dca 0x119c0f68b8504da 0x43c11c80590652)) (q (w 0x20cc4558da285bb 0x324434d893f123a 0xa941be85350996 0x3b940f382dd0baa) (w 0x9b460086c31dbe 0xca423381ed170a 0x2f04087823900b2 0x7b45c2826d1802))) (q (q (w 0xca4233810f0d86 0x2e1a16ec23900b2 0xa141578c0d1aa2 0xca4233823118c6) (w 0x30323aec23900b2 0x36c414282af1aa2 0x19cc7708acb041e 0x119c16e82530eba)) (q (w 0x16411882390652 0x1d76721889885bb 0xdf429a84cb1ad1 0x2f041528d4513a7) (w 0x276456581990eba 0x24fc4d486730f0e 0x1b0c0f385d10472 0x3c408789950c7a)))) (q (q (q (w 0x1b0c18c81ed0596 0xca423382dd0ba2 0x1d76129823900b2 0xb4a4cacb95089d) (w 0x173c3ae8bb51dee 0x8e4194846705ba 0x3bc418c42dd80b2 0x1a4c3af888b0baa)) (q (w 0x22440878885059e 0x2204673888d1126 0xb94631832105ce 0xb741958701167e) (w 0x2bd4689446780b2 0x19343bb8ef113e2 0x1b123aec893059e 0x29ec68981ab0776))) (q (q (w 0x1e1c3a986230c42 0x162c49f8b571286 0x212412d875d0b02 0x339c112832108ce) (w 0x21ec4098c63111a 0x22044488893110e 0xb9c17282cf167e 0x16416e832b0e02)) (q (w 0x33bc595801c88cf 0xac40ca88f911ea 0x23d4677875e803b 0x65633688f311f2) (w 0x19b647c88271389 0x1d7634d819b1581 0x28642c689d3161d 0x20cc45587e308de))))) (q (q (q (q (w 0x1e1c3ad875d11b2 0x1d765ab8753127e 0x19b23afcef11d09 0x1d6c0ca855f0eba) (w 0x2d5c3a9893f0f0e 0x3b2c3bf8302832b 0x6543af466d923a 0x17bc08782b1003a)) (q (w 0x19b411a8225059e 0x26dc17280f50642 0x119c5ab89990f32 0xcac17380590e02) (w 0x153c369401d85ba 0xc0c6f3896f0196 0x32e2dc869b041e 0x2f5c36284eb0cd1))) (q (q (w 0x188450c81ab0b16 0x1f8c58c846f0c46 0x20cc45589011d72 0x1e1c3ba80cb11b2) (w 0x2d5c3a98999127e 0x1f04190875e8197 0x65638082e51ac2 0x1a6c181829b17c5)) (q (w 0x247476587e91632 0x654065890d11be 0xac412e825b04ae 0xb941678b3f0bde) (w 0x266449f877505ce 0x164195870116ae 0x7616e8467003a 0x32e67789331431)))) (q (q (q (w 0x65629b8ae9161d 0x65447c44678196 0x3d411a82df08ce 0xb9c17282cf021e) (w 0x174416e832b0e02 0x3d602c801d0b9e 0xa9216fc2350329 0x1eb43d1846793a6)) (q (w 0x11bc3d388fe8cdb 0xb941678daf1d86 0x13ac36246d385ce 0x1d7e334875d8356) (w 0xb9459f82df0da5 0x119a369c32b05ce 0x19b436988211132 0xb3c49f80cb0f0e))) (q (q (w 0x1f0a233c32b05ce 0x119c47d883f05be 0xcac17382e5167e 0x358416f87c088cf) (w 0x97412d846711f2 0xb9459f810f01ea 0x173c16e832b05ce 0x1f8a00ec059003a)) (q (w 0x1e9207ac8d908de 0x307429a84f30e86 0xc6212dc7350a6e 0x300412d85d50d86) (w 0x2e14136810f062e 0x74172832b03da 0xb14473425b80b2 0xc9412d89750d36)))))) (q (q (q (q (q (w 0x7b45c2826d1802 0x7417283170656 0x4438d425b821e 0xb164fd8007001a) (w 0x9b416ec9b30c15 0x318c6e58db10d36 0x96c18b83231cfe 0x16400e831f021e)) (q (w 0x20040a288e484b7 0x119c1b0899488cf 0x1d244ec81e11cb6 0xc6429a84f31352) (w 0xb2c13680f115b2 0xcac19281ed170a 0xc5c08782e50d86 0x7412d85cf0ba2))) (q (q (w 0xd444ae89d683c3 0x1e7416e425b8aba 0xc8c73f8dcb04b6 0xc7c02c810f03c2) (w 0x3c24479401d803a 0x221202cc8fb11ee 0x357a0f0c88108d6 0x1c846ad425b934e)) (q (w 0x11bc3f042dd9432 0x1df446f466d91ae 0x1f943c787e88da7 0x1c6c2378d6a8e37) (w 0x24fc3c385310996 0xb6c3fd471b88c6 0x209c47d88f70fb6 0x1c866788abb1142)))) (q (q (q (w 0x1e3449b87971bad 0x36bc2dc846f0cca 0x36c44fd8d7d107e 0x2a6c3a4c3110626) (w 0x3aba3bec2630ba6 0xcac18982cf05ca 0x1df6678877d167e 0x357c3c6846b1851)) (q (w 0x372c5598d611afa 0x98c18885d313e6 0x1df4173832b0626 0x175c18a82fb1a2e) (w 0xcb23bec01d1a2e 0x97c13182cf05c2 0x994390895e865b 0xae083802a8e43))) (q (q (w 0x175c390877f864e 0x2bb2390c26504be 0x23e4491891b1d3a 0x174c49f878705ba) (w 0xb3c17385d719e2 0x357a390c7210656 0xc746b08d7d12aa 0x97c131872119e2)) (q (w 0x11ac4aa478d8bae 0x372c6b08d7d1abe 0x175c3c68e0f063a 0x1e36390826304be) (w 0xcac19082e71489 0x1df4390878d167e 0x24a390c01d1a2e 0x2a5466e477d803a))))) (q (q (q (q (w 0x357c2e98db10b72 0x8c4188826304a6 0x98c54d8d7d0bae 0x8c418886b90efa) (w 0x174c3a4477d803a 0xb945848d610bae 0x2cfc195831305ce 0x2b8a3a4c01d0efa)) (q (w 0x32bc3ba83ef0bb2 0x175c132893f12aa 0x20023bec01d0126 0x245c48987e105b6) (w 0x175c3be882f114e 0x1c8438d801d0126 0x1be4638875685b7 0x22d424f8edb097a))) (q (q (w 0xc9c16d891f11ba 0x1d24049832d04be 0x35f46ce42db803a 0x382c6af8daf1ac2) (w 0x97c13182db063a 0xb6e00e80930bae 0xcb612f82650efd 0x357c6be8c1b14b9)) (q (w 0x1c84196831d0d72 0x24c2eb825f04c6 0xcb616d801d0e92 0xb6c196802b1ac1) (w 0x24c131826504be 0x1c6c16e402b803a 0x174c708891a85b7 0xb6c491893f0f0e)))) (q (q (q (w 0xb3c00e80930e42 0x175c015832b05ce 0x19c2015c01d0126 0xc4468c42db8e02) (w 0xa2416d873f065b 0x1ae463c8dca893f 0x24c12f826504c6 0xa1412482c68ce3)) (q (w 0xac67880930ce2 0x118c5484249803a 0x19c63d380f50da6 0x16043268c6f0eed) (w 0x926124832a8da7 0x1e9c0658b591001 0x9266788249059e 0x33c41248edd11f1))) (q (q (w 0x357c2c08dc28493 0x99412f831d1b96 0x1c06195825304c6 0x138c16282250355) (w 0x20bc45388ff139a 0x32c311858d0b16 0xb94710864d0f4e 0x397c38082cf05c2)) (q (w 0x33c449f87750eb6 0x1c862ec88ca8e37 0x92438d88f907d6 0x92600e80930ba6) (w 0x248c47d8ec1122d 0x17bc12488b7121a 0x1da2124ccf10056 0x1b0c04d8b3f108e)))))))) (q (q (q (q (q (q (q (w 0x32a38dcdd104ca 0x94c19588f9059e 0x23d449985b90bda 0xb12065c93f0eb6) (w 0x1d5e47f87498642 0xb3c17082e50f4e 0x33c449f875b0e02 0x1f043618be08e03)) (q (w 0x32c38d870107f2 0x24fc39b801d0126 0x3bdc40440cb99e2 0xfe40c682cf0f86) (w 0x23ec48b87e90f4e 0x24c2e980cb1246 0x924678802b003a 0x57457b841e8197))) (q (q (w 0x31c40d8860f030a 0x304c25e82af050a 0xcac12f81ad064e 0x127c04985d30e6a) (w 0x6b6065802b003a 0xb1433482250eb9 0x229c47f88010eca 0x162c3118621105e)) (q (w 0x193432587a70b1a 0x6b416782e105ca 0x24fc3c387751cbe 0xb165cb86688493) (w 0x19b225ec91b0b72 0x6b412482cf0ce2 0x24fc3c385d3097a 0x926065801d0126)))) (q (q (q (w 0x245c0d682cf0ce1 0x1e1c2e982491246 0x32c00e8093127e 0xc7412d8db0835b) (w 0xcac129826304be 0xb8416787568493 0x2e543d3425b85ca 0x924167825b097b)) (q (w 0x24fc3ad801d0126 0x98c12f8aa084b7 0xb943a446718656 0x242c33882cf05c2) (w 0xcac18e86b88e03 0x352c2378a19059e 0x1c0412d88df0fd2 0x7404985d3035a))) (q (q (w 0x6f437f40cb8196 0x9220d6c2e70656 0x35841938ddf0ec2 0x98c12f81ad0d72) (w 0x175c06582e70656 0x7424f80930ba6 0x32e2b8802b8056 0x2a542f641ad8652)) (q (w 0x215c2c085b90c2e 0x216c42e885510b2 0x159401183688493 0x36c46be8ac28047) (w 0xcac18982e5107e 0x254a0d6c1ad167e 0x23e447d86171266 0x57c654425b91ee))))) (q (q (q (q (w 0x61c0c18c3314e2 0xb3c015811904b6 0x174408780cb06d3 0x1eea0d6c093035a) (w 0xb6c0d6449f84ba 0x53c6908368835b 0x61c0c18a9f0152 0xac08c85711866)) (q (w 0xfbc3dd42db835a 0x1ae666388c686d3 0x1cd416d82890659 0x1620d6c1ad0ba6) (w 0xa241298249021e 0x35423184891536 0xb2c18a832b03da 0x6b41738d71021a))) (q (q (w 0x14f438540598056 0x35f46c288ff0b02 0x7546b08db114ba 0xa0413680590626) (w 0xa2408682cb0382 0xac0d682e71ae2 0x293c018897c80b3 0xb9c08682cb03da)) (q (w 0xb9c02c85d30656 0x96a02cc02b035a 0x1f9423c80d58a6e 0x192416e84630c2e) (w 0x2f9a086c93f0eea 0x247429e8af906aa 0xac2c0810d1242 0x118c4d48afd05ce)))) (q (q (q (w 0x43606582cf05ba 0x43423185371269 0x32c17382cf05ba 0x10bc30f894a821b) (w 0x160c33486650776 0x2424459883b0b0a 0x1e1c112853d0b72 0x6b66ef8ac7127e)) (q (w 0x6b42b183d10e41 0x14f44a68ac70b42 0x152c6b08ddf0b72 0x247c49189151236) (w 0x32c17082e5021a 0x1854071410d80b2 0x137433288e5035b 0x83c56542498cd2))) (q (q (w 0x13a4331425b8126 0xc846e542818c42 0x14dc6898a550a4e 0x118c324861501c6) (w 0x24fc3d387750f0e 0xb3c08687350056 0x160406582e505c2 0x11e429b88f48513)) (q (w 0xa243f187a708c6 0xa2606582e7059e 0x118c74d853711f5 0xb9c16782890f4e) (w 0xc846ea42898196 0x24fc3c382491002 0x245c47f89110b72 0x43439a802b0512)))))) (q (q (q (q (q (w 0x92606582e505c2 0x19a433281ad1b01 0x19c4129825a835b 0x96e44886730656) (w 0xb8417283211ac1 0x24fc3c381ad04b6 0x248c48d85b90056 0x16439a810d0492)) (q (w 0x166c5a08326821b 0x9262e982d3035b 0xb74231810f01a9 0x24a06ac0cb059e) (w 0x35608680d50ba6 0x1a3c3a281c51c59 0x192431187050d8a 0x11d44a6877507c6))) (q (q (w 0x8946ef893f08f6 0x22fc45088270f4e 0x23bc6e587db1266 0x1d943af425b91e6) (w 0x16342c586210c46 0x24fc3c38a191286 0x20046eb8225172a 0x12f441788a711fa)) (q (w 0xc04598880a8513 0x2db2169c9471326 0xb6e20b8b911616 0xb3c2cc828904b5) (w 0x17bc17282e705c2 0x24c08780cb0ba2 0xa2608680d50ba6 0xa2448b84bd11f5)))) (q (q (q (w 0xb3c2e98093021e 0x384a065c10d0196 0x23fc64d4289836a 0xac1678deb097a) (w 0xb8417382e504b6 0x32c2cc8571059e 0x43c01585d10bde 0x43406a85d30126)) (q (w 0x20fc1348e8e84b7 0xcb6195859b063a 0xeee17283211d85 0x96c48788cd065a) (w 0x43406580d50ba2 0xac2e984948197 0x3b1206ac059021a 0xb9416d81191a5e))) (q (q (w 0x22d4485824902ee 0x43c47c802b0ba2 0x43406a85d30126 0x350a02cc0cb00b2) (w 0x166c18e8d6104d2 0x232c02c83bb0656 0x32c48580d50ba2 0xb945fb4059821a)) (q (w 0x35620b84c08197 0x2fa2086c57508c1 0x57c653811b179a 0x30cc0c18187153e) (w 0xac02c85d50232 0x2c5c06f857a8237 0x4640c18ed9153e 0x46c015805917f2))))) (q (q (q (q (w 0x146418bc28237 0x3784307424980c6 0x1c1c14584610af2 0x924680841b162e) (w 0x4640c1818700c6 0x46c2bb8571088a 0x1642eb80590056 0x96e1f78a468493)) (q (w 0xdd40fe86070599 0x34045e18be903be 0x34d40c1814d030e 0x46c22281190ae2) (w 0x175c12480590056 0x2fe476c402b80b2 0x46e26e878e80b3 0x2e8a124c2e70655))) (q (q (w 0xa540c1428b8dd6 0xa566d8820f0232 0x267a144c2e50511 0xc5c01542cd98da) (w 0x24c24a801c865b 0x15c400e43bb865a 0x34bc3c444758126 0x24c00e847505ca)) (q (w 0xeee01583bb065a 0x70429e858113c1 0x1b8452e8db11ac2 0xa2418f832b1abe) (w 0xcb41dd802b0646 0x355a23ac3bb0ba6 0x6142ae83511ada 0x98c12586ff037e)))) (q (q (q (w 0x2dfc39a86330656 0xac19184750ba6 0x1ba46eb424b8776 0xc8c6d789fb1ac2) (w 0xb3c17082e705ca 0x372a125c02b0496 0xb864fd8d6108d6 0xcaa0f0c1e11121)) (q (w 0x17646db42e784c6 0xc8c67b882907d6 0xac1dd8661063e 0x317c100879c88eb) (w 0xcdc19183870712 0x117416082c306f2 0x31240b58925149a 0xb063838633082e))) (q (q (w 0x36c452e81c11a39 0x13fc21142c38dc2 0x116c299811309e6 0x28641aa846308be) (w 0xb0c29e82cf15f2 0x2bf42c08db114ba 0xb3c2b841139352 0x51429042c38f4e)) (q (w 0x141c7488d47070f 0x118c29982c10996 0x44c2ec8db70586 0x318c6b089610e5e) (w 0xc8c67b8dd71b62 0x174c39a832d063e 0x11d401583bb0496 0x92e04489668227))))))) (q (q (q (q (q (w 0x2a7c19182951901 0xc7c08c80590306 0xac2e78093003a 0xac18b81130196) (w 0x106c2bd8b1680b3 0x7402c81190f12 0xac08983170126 0x28a200ec1130bae)) (q (w 0x2846604059837e 0x20cc4558bb28227 0x55c0a786f6852b 0x2a3409842c182b6) (w 0x56c37c42c3826a 0x380437c432d82ae 0xeee1b088c88713 0x108e0cd819d0bfd))) (q (q (w 0x244a23ac4031385 0xeee113844f0776 0x11ee06e80df0c25 0x172224ac005186d) (w 0x5744fa44bd800a 0x15c60ae86bc8a97 0x121c23f8aff1745 0x15ee2e887348af3)) (q (w 0x160e1aa83fb16e9 0x13022e4c4870d8d 0xcdc22d43a7874e 0x19c0c246078676) (w 0xe9e1d38aae8c1f 0x17fa30fca5b159d 0x22d41a9463394b6 0x198e24384851216)))) (q (q (q (w 0x2e82338c4870c0d 0x45c0c146e9822e 0x1c060848d4c8dff 0x1f52383c7550a69) (w 0x44404c470b88de 0x1c6e0af84c48133 0x1f2390ce5b0605 0x2e405f82338466)) (q (w 0x249430388108e93 0x1d761b98bb08eaf 0x1d7e4398a5710bd 0x61a3b4c5b90b49) (w 0x30aa3bbc449023a 0x2964533477d822e 0x4c61e477f8656 0xa7a3c4c33d0676))) (q (q (w 0x2d32072c0e504de 0x45c558429f82b6 0x36a450d8ace8f1b 0x21e461888728f1f) (w 0x233429088ec8f3b 0x29ac47647a3923a 0x204640c85208f5b 0x1f8a41dcd1311cd)) (q (w 0xbc22f484785b2 0x117c1bc88558066 0x23ea42bc11912d6 0x7fc05c485b9a3e) (w 0x21761f5899e83ff 0x3152440ce4f11f5 0x252e45f8a471c02 0x254e29080e71031))))) (q (q (q (w 0x257607381450fd9 0x201c3e28ba50fdd 0xe5c4ae495f81ce 0x39c33b8b3a92d7) (w 0x26563c38d1292df 0x269e073867f1399 0x22124e1c1171875 0x39646cf49c587d6)) (q (w 0x83c4b549d381ce 0xd1c1a4850c92d7 0x169c39484b093c3 0x251c1cb820f0542) (w 0x1ca607387511326 0x31623a8c3fb1035 0x23d24a3c0e70396 0x204607388bf1022))) (q (q (w 0x23824c9c96f1005 0x5144e949f39916 0x2643be894a9437 0x252e1f588f48efb) (w 0x14dc288877d12de 0xfac4704a458996 0xe7a52dc8bd0a6e 0xf9c3b2439f903a)) (q (w 0x2902535c8f3105e 0xd64738886b039e 0x24b43b281ab07ce 0xcc41cf8a6b0b02) (w 0x215c5b683fb0962 0x188c2a981490276 0xd6607385c10b86 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(13,103375480398456633684475911),(14,136351723815006),(16,117660227911766),(17,487301631484064890391735115939970007236679),(18,127242025229758921382625287),(21,1135043457821179998),(28,1094498417932353582),(29,68727262158939),(31,119856431841359),(36,7822338328240803946633),(44,76472970819342786257846440),(47,792727552393306248),(48,918845935957803149),(54,386577386038278509654456906192164514570246),(55,9335174031210683580598),(61,66498447057536491931697290),(73,11677712430),(75,6494042137350181625991),(76,133605160050835),(79,7637744776267170939016),(99,139102583586902),(101,1089998115900416169),(104,8117522241875204046988),(106,1094495670428688586),(113,1099011914909573335),(114,1032477053789744006028922691609),(115,95),(118,1053937981860438159),(122,8634040080387332194393),(134,1040456322922463382),(135,824229107063308335),(137,12550791307),(141,14020088512500852285469),(156,123709555024025),(169,1094495670428213395),(170,990912328102273181),(181,1094495120471548039),(185,121508115734677),(187,15101255881),(189,11585037213481465929757),(191,86321730297995),(202,8301827559072893902988),(207,1135044007845879985),(208,873792345753075846),(209,873796743799586950),(210,124804368777350),(212,8043483056850581823504),(213,14905419600110310195234),(214,9297996783847052902544),(215,873793445264703622),(216,873797843311214726),(223,107214464712872),(232,576512433309696026),(233,1089998668676251814),(235,1053965466496508000),(240,9150593984536695742522),(241,55012618834602977764950150),(242,1035927981531652230),(244,1819518574713471015),(245,130870057148278909912268808),(247,833262149740863630),(248,927837190817448070),(249,128108541313191),(254,15638143161),(255,8596867365216134987910),(266,10994736874783114616842),(267,9187577560622870315190),(269,1058448728715903115),(270,102266259734699),(271,1053937981860438154),(272,8633913997743332073614),(273,128654538793098),(275,12618090910408166268950),(277,15680218877804174196748),(278,1053944579265749130),(281,918831641232777354),(285,950361788171845811),(292,12282364057),(293,91277847339953085911261201),(295,1117016417008984216),(296,6715407572583371309198),(301,927821796849270801),(318,36272091640008663909163026),(319,11289920815357093109778),(320,114852675792889122365546525),(323,1121529913046163637),(324,1089973376687399081),(325,9298276039463033086162),(327,837769598330101906),(328,1089973376620331187),(329,1089971177462849682),(330,579393721339288561628003860520),(334,136904701575337),(335,12550545547),(336,1414189110826254383),(338,1117016417008943256),(341,623997044361362754163825082568),(352,102814740168732),(353,55616786497414924738887814),(354,1711491562049871980),(358,1008919576027676806),(361,8377239354493023094520142769659930),(365,40380067307745012927016967075641491650),(366,5111781311528204660937307819016248),(367,8301827561822746771601),(368,74961665921321318558793817),(371,12349464745),(379,15369617505),(389,12550758542),(390,111829918476942290041921591),(396,113262181089338),(406,1116995522328051832),(415,14794739153262386675778),(428,9884466880925203545293898326452014428594864843877488529869162735414345755),(434,9187577554025263235241),(436,126453501706319),(437,8966104026902922125513),(443,963883583378350214),(444,1035941177416278150),(445,871548477895258300936769241117),(451,104576031414278396255363101),(452,9150292205975515480184),(455,118207634554904),(458,1139547610225057986),(462,12175256455500821782538),(467,8634067138824709456011),(472,981897982156300426),(473,8634062630277010899082),(474,1053962173263995018),(477,6937183316948720518830955654995990),(480,86321931640974),(482,12618090910408166268998),(505,113259899387928),(512,262473514573395310948597170186),(515,1135041812513890484),(516,15637872809),(517,916177787583101432530488442964),(518,12470512451469814947858),(519,12470512453668838203410),(521,118211795427475),(527,981902380739747986),(528,1089988771796639890),(529,203417369329699),(530,1089990970954113170),(538,1135041812513841332),(542,828755250638954631),(545,136905573990583),(548,1204366),(553,15101288653),(563,8486484144393913065499),(570,111829881547431942942285874),(573,133605830647955),(576,9187505488733838868674),(584,9187505493132019597506),(586,8929206034605582499975),(590,123159128227894),(591,1035907085977919535),(593,1117015867454570648),(595,511805950012342414503419243233543486767170),(605,133055739748507),(606,8929206034601757237383),(609,8117553796209653702795),(625,122408351372412926619615298),(630,2515266406971510306941989988876316),(635,9335079443522806939842),(638,139102919409821),(640,8412728729037172129949),(644,9335079443521531822237),(648,1135030266232520860),(649,13892763787),(652,73148092724462484783751307),(653,12618009843415447429145),(654,8264848490437457002592),(655,34760233285634986286137366),(656,12765628834750780792858),(657,316947410622438421332469669935),(671,194620672491619),(672,194621209362531),(673,194621209395299),(675,2089335797133173826439968242941962),(676,16242229475),(677,14698537099),(691,1121521666642108610),(696,14698274955),(699,9298276039463368351927),(700,623995230382314998365729513623),(701,15436898511),(705,118203473354823),(707,2454431560583041301546289728946210),(708,1360188245690073102),(713,5132063721132041249219137427275970),(714,128108541313192),(715,136355079987368),(717,1507501),(718,63145347830456800377844449370605707290),(724,1441849),(725,113259362131984),(729,604188190085763263703031169171),(733,9187568539678377894089),(739,15772459105),(740,136904567431383),(741,130307833036972),(742,138554371571884),(764,76171514204269013099806900),(766,1878064824006098994),(768,466993),(771,14497276099),(775,13624361099),(782,136904768422069),(783,1670898687632924698),(786,13724918087124272185396),(787,13724936101522781667380),(788,921139219441970303187357958226),(792,9335147004664445837516),(793,1418697111117643826),(794,1139547610359202005),(795,76473745605103084304244904),(796,1121515068766748853),(797,9335169527061367455956),(798,138552290705532),(799,1135043461982617780),(801,940945655755223054158175608880),(807,1040438178900009098),(808,1058466323519676623),(810,13355929156955920621615),(817,8302012232500166361208),(822,8486466127797655748697),(824,136904298913987),(825,28992077918),(830,3383424),(832,9335169527061367455961),(833,47153715432770366409023521),(834,129659876868988179732037639),(835,2312442300355490579888528234397714),(836,14942159955973048975366),(837,4722789871818260496410),(838,15089733908562725388294),(839,15089887040847405711394),(840,119310837670039),(841,76171477234211975232454808),(842,9187577553475574890696),(843,117657408553039),(844,3547451),(845,4722848419710780194863),(846,14315123789751604543522),(847,1026944423790395545),(850,1094495120471548054),(851,126458870415439),(852,3514649),(853,3547417),(854,3514653),(855,3547421),(856,3318049),(857,3350817),(858,4722789847626051567654),(859,3187043),(860,128656686055530),(861,3186987),(862,11745312907),(863,1135043461982617785),(864,1711436585662947419),(865,12282306705),(866,14942313105852063088706),(867,16711983320),(868,37782879903070538155925530),(871,20335034462),(872,3547439),(873,557111707916879804651281252408),(876,1035908187906162790),(877,1089951383434608754),(878,102266796662930),(880,8929061902373466046630),(883,3547447),(884,14429593735),(885,133605831188693),(886,1094498968963555482),(890,76171477058551796274004120),(891,702641815480746012),(892,1116972981198831736),(893,2028448957264014187361744988487686),(894,1053922586415644778),(895,14429667463),(896,118209245290641),(897,1117015867454570701),(898,15052993570294320398402),(899,1026944424797077698),(900,3187019),(901,7600743172038122463310),(902,262466865186225991416331452422),(905,3481935),(906,3514703),(907,3187027),(909,120960977617083),(911,282280555275775397087943393298),(912,94908720547991817959202858),(913,3514711),(916,1022611918641283308761683288111),(917,5534599734548390174802),(918,9335034388280784339082),(919,3514715),(921,118207567044679),(922,15705358563),(925,76171514204267911373545639),(926,3514721),(927,1859759),(929,16645005533),(932,7526974223339490459784),(933,1950085030084952078),(934,837771247731761298),(935,113809252540462),(936,7785102518687781052495),(937,3416427),(938,8412728729038447247554),(939,601708682971479263127449272524),(940,282270278373146871828672757766),(942,118761685901447),(943,94909310753744476157894682),(944,3481969),(945,563003285842886688),(946,309521584144417456451582492706),(947,3449203),(948,1630371791766110250),(952,8634112112688173015079),(953,8265136760399987286172),(955,963870386017124486),(956,8412692696941886718105),(957,123709555318987),(958,73450508655829475080249422),(959,76171477058551796005568664),(961,6862873421734660751393),(962,1414180314733232157),(964,133603750527158),(965,837771247530205330),(966,14430101639),(967,4243016880121228509206),(968,1103501219409182857),(969,1418704259755442284),(970,284757342233196325944452268046),(971,1693419988130259032),(972,28455207006),(973,38689869442725882091987023),(974,623992508675308320791091077146),(977,856730678146176996341057290266),(978,9003105606939157643476),(979,4722911475055714828344),(982,9298140883638609731611),(988,810742502202146832),(996,684627416971264024),(1013,15101173917),(1014,28413151371721600143802394),(1029,104575551798932480008347677),(1030,13872496542762679066649),(1032,579423645832091459789945266202),(1034,837749804301860922),(1035,8966135553199758000274),(1036,23287824478),(1037,4722848418613416312911),(1039,569520428081687583222958457026),(1041,136905573990569),(1042,981864992377716826),(1044,1008905283852796000),(1046,118211594494102),(1048,63145348290971402350547985950191345693),(1050,138555110105300),(1052,963870386151424146),(1053,14020579458187220713562),(1054,8486331036855090684078),(1055,1135006073687965820),(1057,11437373169657520111641),(1059,8633760840166997958711),(1060,837748699420827695),(1062,747786514375139103323181146126),(1063,93698650796002461044006934),(1064,4722929496601922355292),(1065,927841585306451985),(1066,118761685377159),(1069,1135030265225281660),(1070,1008886590141939791),(1088,138553499172988),(1170,1094495120471548102),(1171,1008901983707070513),(1172,136353267253345),(1173,136354475917432),(1174,196819561537571),(1175,113812742193227),(1176,2941231),(1177,1117019166458323040),(1178,9150621011629736509529),(1179,3449209),(1180,120410617782426),(1181,8929151952371149299727),(1182,1657391190573965353),(1183,27717009502),(1184,38690090808156164995727385),(1185,4722911482202540408888),(1186,614080524773645482245093031968),(1187,4722830383870988599310),(1188,126453501706337),(1189,128657893703759),(1190,3481959),(1191,38689869460746878073749542),(1192,1008926723457204320),(1193,4722848418613416288282),(1194,544999333499224152),(1195,100065222598710),(1196,128652524994657),(1197,11142297321521979711530),(1198,3394610777814538207261),(1199,614073271366409850493879386140),(1200,28723642462),(1201,13892788359),(1202,15369437304),(1203,11142315338119512449038),(1204,8965991420966902775942),(1205,32342160285471893740707869),(1206,2170465435547780508135207559380998),(1207,8389484636),(1208,2028466290842674116885172300431366),(1209,127008090284167),(1210,16980386011),(1211,1139547611231568050),(1212,15101141145),(1213,16711950489),(1214,14429659278),(1215,14429667481),(1216,113261912268854),(1217,84672663699510),(1218,13892968602),(1219,963850593868234838),(1220,1013428123927216264),(1221,819733752497750062),(1222,1094498968359362743),(1223,125909182128248),(1224,3449143),(1225,1053928083101024284),(1226,226507784806492),(1227,819741454247182390),(1228,3416379),(1229,3121499),(1230,1134987379708313724),(1231,1008886590141939808),(1232,837755852756664378),(1233,1135009372759793820),(1234,1135009373028253852),(1235,53332488683552),(1236,28186771550),(1237,599233709255209296722970951818),(1238,1139536065151385753),(1239,9335079445721964413122),(1240,8633724777281293246507),(1241,16645005537),(1242,14429569159),(1243,3481903),(1244,11437499272096421175334),(1245,8264798949191549976654),(1246,15369625702),(1247,29922832695026112912244742),(1248,123157047533664),(1249,968380584526274698),(1250,123157785206842),(1251,4612231017210527285304),(1252,8633918497494601515146),(1253,64080595611984007657504902),(1254,4722803383716721393696),(1255,38689094629935189986861085),(1256,14765744323),(1257,73446966471072129072193562),(1258,2810167),(1259,16980418780),(1260,3449175),(1261,2028466291749516060052333485178886),(1262,126458871267430),(1263,819735405792378934),(1264,1135030266232520905),(1265,38689426680315922522431502),(1266,100615582810248),(1267,1053958323832209555),(1268,1544761063621574670),(1269,284757342233196325944452268058),(1270,1843413),(1271,9150593984536427307062),(1272,3416445),(1273,123159933730906),(1274,13892796555),(1275,13893066891),(1276,113813010628679),(1277,963869287847886934),(1278,6899902018972895789110),(1279,14315123807345938333762),(1280,10336018579),(1281,12550611091),(1282,1139547611231617208),(1283,16309330098),(1284,120409073827982),(1285,11142189231282564939793),(1286,78624410157102),(1287,563003285842837578),(1288,102814740168794),(1289,102816082477195),(1290,14430003350),(1291,995415378645057723),(1292,4722911475605470642232),(1293,73446966471072129072193565),(1294,2176963526167573512214),(1295,1139547611231699122),(1296,14698602643),(1297,3416411),(1298,1163291),(1299,1896072624640409638),(1300,1139536065151434946),(1301,138555109933185),(1302,16644833409),(1303,136904298651801),(1304,221199),(1305,123707340300424),(1306,1035945575462789254),(1307,954862087452139666),(1308,116560313409685),(1309,990912328639307915),(1310,8486484121853924925523),(1311,8929260079443331440723),(1312,1612355193964904486),(1313,1121529362955043000),(1314,5111768929709628531888175093235837),(1315,927821796849270862),(1316,8634085096041432768608),(1317,14020088512500852416604),(1318,16309330130),(1319,1035923583082487942),(1320,16711983288),(1321,1013428126947156118),(1322,1135030266030686301),(1323,1414189110826229786),(1324,1116994424628682904),(1325,119861264629850),(1326,1089970077414260850),(1327,100065222451254),(1328,8486484158686758821927),(1329,1121520016703504534),(1330,14429692051),(1331,1135009373095297180),(1332,113261912653878),(1334,297140974714950986839901093940),(1335,3121529),(1336,8486470663288824971407),(1337,16624574905800796888285198),(1338,8634085135073625366571),(1339,13893197963),(1340,2028404384168011861222355525255174),(1341,37783396502000237560561704),(1342,8043424505107623657551),(1343,120956816359563),(1344,2176968032516785356826),(1345,3416435),(1346,11142315338119445266446),(1347,55617118538808251510825103),(1348,76169484810177539709419654),(1349,56524071171448703609356424),(1351,14351864145614343323654),(1353,14698127502),(1355,13651153631026661179442),(1356,3947868971642804027406),(1358,120410684416142),(1361,100615448510550),(1362,9150548933144977547322),(1363,963870386017198219),(1364,14020102025497213837363),(1365,13208332681418425950255),(1366,3121467),(1367,8634067138824709456076),(1368,13892763783),(1370,128657558978707),(1371,13872528070709252653112),(1372,138554371711148),(1374,13651108582383788974135),(1375,11476877451),(1376,4237642543515028428393852107909265964690407458),(1378,819754099772031030),(1379,3481963),(1380,3984978645767281827866),(1382,139104060407989),(1383,1414193508872806426),(1384,109411771653779054783848495),(1385,873799495061913738),(1386,761188061149233288),(1387,1026919682966675591),(1388,123159127916640),(1389,11142297321521979711502),(1390,14698438810),(1391,8486511180284925698087),(1392,1058466323049701515),(1394,109416789780675346681192522),(1395,1058466323049865370),(1397,9335174031210347692209),(1399,123157516771382),(1400,8670992152169519997106),(1401,120406858768467),(1404,1612355193965133894),(1405,1094495120404332698),(1406,3449191),(1407,119861331779735),(1408,68917073748282960992985282),(1409,8412710711340798935190),(1410,1630371791766306890),(1411,120410952851598),(1413,8412728726839155589314),(1414,968389382498336903),(1416,2028466291749516073565333873770506),(1417,8458366497383761163935109322858522),(1418,12013715603),(1420,113643749955257344492765209),(1421,7933050325029493072014),(1422,102815746965555),(1423,2028404386284037923462673126735878),(1424,1026944424528675010),(1425,1121515066820534441),(1426,896299898462388364),(1427,1914089222441615402),(1428,113813010702471),(1430,113813011087505),(1431,1035935120370294823),(1433,8412728726838417309849),(1434,981886983818403975),(1435,1507377),(1436,16711950551),(1438,1040449725315375251),(1439,1482928),(1440,12148129936),(1441,13892763793),(1442,900803498089742475),(1443,1121529913046376658),(1444,123709488259223),(1445,873791246241448070),(1446,10335953035),(1447,1544765462205054998),(1448,1026944424662884552),(1449,12349415569),(1450,1035925232752582790),(1451,27918336094),(1452,38690238350587407785787421),(1453,842273196279382070),(1454,25569525854),(1455,4722929496601989464156),(1456,819733753772818478),(1457,15100256345),(1458,1094495119531794579),(1459,113809789468811),(1460,1950088878576943126),(1461,38689094629935189449990173),(1462,69521204589670402503540930),(1463,101167352135827),(1464,100065155489846),(1465,4722789853673566847002),(1467,4722789852024635015190),(1468,38690090763120168722120729),(1469,118761685926023),(1470,66196621656182437750923407),(1472,136904298954967),(1473,9298276039463033053394),(1475,8486331036855090659496),(1476,12175256455500821782571),(1477,1094498966614499475),(1478,1121529913046130869),(1479,1139547611231781084),(1480,1058469622188753101),(1481,7379494858986439647366),(1482,1843289),(1483,1843293),(1484,1040450275608510671),(1485,1121520016971981005),(1486,8929215044004330725581),(1487,102266259726474),(1488,10067517575),(1489,9298276039463033012434),(1491,8929066404873044705419),(1492,1414162722278776874),(1493,1228827),(1494,1228939),(1495,1163287),(1497,309517956149306867213540851746),(1498,101166748074128),(1499,27918278750),(1500,1139544861848600780),(1501,136903694680181),(1502,1855553423610380380),(1503,1089973926376136850),(1505,118211594018951),(1506,563016481593081948),(1507,9150404798711757217846),(1508,118761685926041),(1509,10066550799),(1510,1089990971155439762),(1511,14020102025498824892508),(1512,8929206035155875692742),(1513,15385534868678362488858),(1514,12766097243746845032539),(1515,309521583849251543470790049826),(1516,123157517303862),(1517,623996742166823858302160109778),(1518,11812544665),(1519,5132063721434125112150308842307734),(1522,120410617757883),(1525,133053122240658),(1526,8929066404872709161106),(1527,8929215044004330766538),(1528,8929282601297611768013),(1529,1026944424797028505),(1530,13208337187768711635019),(1533,11342651537),(1534,16711549081),(1535,9298280542510018601129),(1537,1090000867967975594),(1538,4722888963654916227154),(1539,9187505493132153921730),(1540,96216999379080),(1541,1612416766616059942),(1542,12282405030),(1543,1121523865061089449),(1544,229258576748586),(1545,12349530259),(1546,13097638680886774136866),(1547,13892796561),(1548,13892722715),(1551,981904030141407378),(1552,120958493655094),(1553,12550643854),(1554,1035947225669755031),(1555,100066833702966),(1558,102816552386614),(1559,101716369547318),(1561,14429937811),(1562,6937153602757642903437406078885910),(1564,8265109701964690702432),(1565,873796744135131270),(1566,8966135548799832473746),(1567,14020102025498824892461),(1568,41376846315334957961761766466668077198),(1569,1035947225669755014),(1570,8486470663288824971398),(1571,123154966773839),(1572,1094498968963571890),(1573,1094498968963571893),(1574,73450582456316567458594962),(1575,128657693171867),(1576,10537255051),(1577,981902926401323098),(1578,13825605729),(1579,123159194714208),(1581,123159127916623),(1582,3947868970543292301326),(1583,68915929865480813361356946),(1584,128655344099466),(1585,837768498281513018),(1586,120409074057386),(1587,11745280135),(1588,11745304711),(1589,14698094739),(1590,927821796849270881),(1592,873797845257437327),(1593,12282183833),(1594,995415378779332754),(1595,96217603424391),(1597,1135030815786868892),(1598,1008891537675518010),(1599,102264245854266),(1600,6641602578040726118458),(1602,1094495120403906699),(1603,6862891440531216744481),(1604,1099011912761753775),(1605,119860592648282),(1606,9150287705671201398812),(1607,9150566928848098377817),(1609,968389380350853254),(1610,8264979100320718872634),(1611,282281160255261575416230772770),(1612,1139536065151557826),(1613,1026944424528593053),(1614,73450730012249808406995078),(1615,55919534564749182701256838),(1616,96217066496016),(1617,968374534997622918),(1618,1121521663957368967),(1623,9298248963432396005392),(1624,8486321992267675230262),(1625,96766755143815),(1626,73146911988708436817862795),(1627,123155504037912),(1628,2028466291749516073564784185065478),(1630,927825092631789585),(1631,6789199049178161004692),(1633,878300895263449260),(1634,7896026203352466604166),(1635,128652524994639),(1636,85771571290140),(1638,15034073232),(1639,1135028616763613340),(1640,12013748371),(1641,15369109583),(1642,15369617552),(1643,16711549097),(1644,1121530463070388391),(1645,76171514204267911373553831),(1646,1657391190574424112),(1647,1896078671618916402),(1649,990912328639144093),(1650,136901480038566),(1651,9150422813659485626426),(1652,9150548930945954291766),(1655,1008923974476701785),(1656,1117015867252736089),(1657,84122774093878),(1661,9298212923638247186507),(1662,7896134288640320413774),(1663,1103483076057931942),(1665,70428415467721786926940354),(1666,8634085150470546735193),(1667,8929233021562488823895),(1668,13826023521),(1669,9298167934925336166493),(1670,819754100107386934),(1671,15101288605),(1672,8412728729036769173657),(1673,208915598762076),(1674,10268844167),(1675,15033810990),(1676,9298276039463032750258),(1677,70729023428980979499384970),(1678,13208386729564038815782),(1681,75264635309063060177043639),(1682,1121521666641985730),(1683,108202698242195238399959087),(1684,3539072),(1686,9298194954321929101383),(1688,101167351849095),(1689,16711606448),(1691,9187577528183787217063),(1692,68915560876549545229697158),(1693,9187577528183787217046),(1695,126457662455825),(1697,136349106503759),(1698,136353267449976),(1699,810742502202245148),(1700,927821797251956870),(1702,11745280145),(1703,1711436585058918429),(1705,900805147826987147),(1706,465523393786755840861655188370248951742470),(1708,123157047541856),(1710,1117021365884239977),(1712,1116991675178483832),(1713,13087727702),(1715,63140926257734355521085995869398171682),(1719,13355924648408021327914),(1722,68917073748281861346967709),(1723,1711491562049871988),(1726,76171477310752275358351477),(1727,133054732566642),(1729,124806650757288),(1731,1026919682631073959),(1732,8412526040113757872262),(1733,8929206002164486258781),(1734,9150404784419448447030),(1735,15705333935),(1736,13208413755560050876486),(1738,170161290407195015609613930756355599433762),(1739,15052993570294521724994),(1740,103367622207080622914215958),(1743,601692661014597149105536589850),(1746,1135044011537260713),(1747,1121530463204958380),(1748,11437499272096421175318),(1749,9335079445721964536002),(1750,12765583798204147130397),(1751,810742502202212376),(1752,1053941280395296874),(1753,1026919682631098536),(1755,927840490828922958),(1756,8486430115490425069607),(1757,15975362285431414972430),(1758,1139547611231748280),(1759,8265123242997524987979),(1760,16980418618),(1762,8633913996085943459883),(1763,67707889381477186628796509),(1764,564568365803622983227350941789),(1765,1008905284121591904),(1766,47153494062834282639663137),(1767,564555065922452715531917860897),(1768,702645114417979425),(1769,54408008319310178454085665),(1771,1035926881885814886),(1772,9150620988537844391975),(1773,8966144560948835467414),(1774,139103322177693),(1775,28455182430),(1777,10335936647),(1778,11437247068317056942099),(1779,13356005718149585920047),(1780,8302030247994227081244),(1781,138555110088899),(1782,123617129618052973334986786),(1783,247607957310063223079140941863),(1784,7895913608963064643670),(1785,123314898185690955624579138),(1786,113812004118673),(1787,10537345171),(1788,13208413748962376736815),(1789,11745312913),(1790,1914089222441812010),(1791,114855848912095176261640278),(1792,10537279627),(1793,1121530462734844057),(1794,563008783870836778),(1795,1026944423119003801),(1796,13208337187768711635017),(1797,117659019747414),(1798,7896039728446342111318),(1800,208922309795947),(1802,117661569302545),(1803,136905506881717),(1804,70372704010266),(1805,12483739827),(1806,963872585375948886),(1807,896375582583995310105178890287),(1809,16980385949),(1811,4722884448507799199770),(1812,4422095188154644224748008728879250),(1813,11437526291494759424041),(1815,9187505493132287951005),(1818,1139528365952344150),(1819,1139512972521398418),(1820,1121521666641903773),(1821,76170370235846239772393504),(1822,1855606749924368499),(1823,981886983818297482),(1824,8043618171440365453455),(1826,128656685744225),(1827,108202661326189092844003375),(1828,9187573052623585460403),(1829,9298086840444423774301),(1830,1089984369185931361),(1832,15369650290),(1835,123314123386407213708361757),(1837,8043708243427744768027),(1839,1693423836756484184),(1840,4722803383716654194714),(1841,8928926755895965884507),(1842,9664471119),(1843,13208332681419566997542),(1844,1053955570891857998),(1845,13892821131),(1846,113262180704314),(1847,111829881506892948957519927),(1848,122407096840672632358789126),(1849,113813011087375),(1850,1121529913448792245),(1851,584378731273512068515273982090),(1852,108203104088588605979025455),(1854,108203325431493744524714031),(1855,16980402344),(1856,139104865288312),(1857,73450656238788712510881960),(1861,99517682008208),(1862,927820693310414895),(1863,138548129792079),(1864,981883686357368922),(1865,9150512885652569923662),(1866,7140022261010161634711677545709600),(1868,7895891089862395871265),(1871,9298086840441269624910),(1872,16711491729),(1874,927840490828922977),(1875,8486186877131357364311),(1876,8043708236831480209423),(1877,91281943089141334170525734),(1878,7600761203479598972961),(1880,927827295346630689),(1881,1089973376754573478),(1882,114857251076358492304146510),(1883,6789212565475876470904),(1885,623997044361362731071933178036),(1886,76473745663674068514472104),(1887,76473745663672971553079447),(1888,174245177351909002993616636807084042108960),(1890,981886983818363026),(1891,9150593986187239162008),(1892,1094495120403849351),(1893,9298212957725321977899),(1894,1040450275608486038),(1897,6493952051612128206984),(1898,8265123232005697019962),(1899,138548129792097),(1908,7896044216647773003834),(1916,118209849516189),(1917,878300895263424657),(1919,14698029195),(1921,12282110087),(1922,510078449900928356288882770008)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577735 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe7e0de85571a31 0x1a1242bc41b051d 0x1f54020835f039e 0x2314200870d10ca) (w 0x71c15e4041834e 0x1043538aef05ae 0x199c2a983590c42 0x288c33986e70cd2)) (q (w 0x2bf44b08b5713e2 0x3c40a381491352 0x60c03f80e70212 0x4ec00e8599030a) (w 0x2db41fd84b10966 0x39c33b8b571446 0x2db4219850d076e 0x14dc2e789e10996))) (q (q (w 0x296c29b892b148a 0x69e04786fc8083 0x71e68987290f0d 0x1e2a1acce010df9) (w 0x8bc10e435f81b2 0x12c63638694843b 0x154e689899b0a41 0x195c36e856b0c15)) (q (w 0x1ca44a546858886 0x1a1430a86670f0e 0x175c2e780930efa 0x144404c82fb0996) (w 0x19f45de468581ce 0x278434284b10c2a 0x10602084cb0a6e 0x15b632b856d0c11)))) (q (q (q (w 0x182430582ef10ad 0x335a342c4430cb6 0x10234ac2f31646 0x23ea020ca5b0cee) (w 0x104466853707d6 0x1c3633d89228083 0x1df633b8a1b1325 0x173c3be896f11cd)) (q (w 0x74147477d8996 0xe7c20d86750f17 0x39c0de8a4d1216 0x20042c0895e873f) (w 0x39c00e8a1b100e 0xb643d3494b8cee 0x19d400e886912bf 0x252c47587d911ca))) (q (q (w 0x12241cf8d750efa 0x118c17d84cb090e 0x23d21cfc0e70082 0x288c29041c7838e) (w 0x4240c18b570276 0x22fa3bec0e70952 0x98c66b41c7838e 0x24c1908dcb1297)) (q (w 0x22fc3be831d038e 0x10e426580e711ea 0x278428888e10cee 0x2d5c5e98bc2838f) (w 0x2f0a3bec0e7148e 0x148425986fd07f6 0x1df440c899381ce 0x29f4412481981ce))))) (q (q (q (q (w 0x5340a58819117a 0x25f408481830276 0x278428884cb0952 0xe7c0e386790872) (w 0xc846db48198082 0x6443d88ea11337 0x291618e87d5134e 0x3be252dc5b915a1)) (q (w 0xfac5224a6b85d2 0x71c28884630996 0x1041cf8819091e 0x20665ea8182838f) (w 0x39c4be810914e2 0x29f65ab8a23148b 0x2a360738a2b11c2 0x2d5c5118a451915))) (q (q (w 0x12a45158a8d01ce 0x44436e860c9457 0x185409d818315fe 0x27c417d866713a6) (w 0x23844e9c0e716ae 0x173c515867714d6 0xe7c28889e1038e 0xe7e26580410872)) (q (w 0x375a4e9c67913a5 0x278618e8ea10642 0x39c33c810f13a5 0x39c2e980931916) (w 0x71c2658041073e 0xb9e17882e6838f 0x2eda1cfc3971609 0x1eb449187a31446)))) (q (q (q (w 0xb6443c49d381ce 0x245c33d801d0f4e 0x248c3f489d30b9e 0x132c24384891aea) (w 0x71c487804108c6 0x71c440404181ce 0x46461e40418082 0x27320e3c09908ba)) (q (w 0x274e07388e1191e 0x1fea1c3c3870ff5 0x288c290814507d6 0x1fd2515c0e716ae) (w 0x291645f88bd1b5a 0x1fea3b9c3470ee5 0x1dca4e7c0e7139e 0xfac5224a6b8a6e))) (q (q (w 0x39c29289610e5e 0x182c20d878a948b 0x155c526890b0cf6 0x1e2e07389af037a) (w 0x28b447a8a2b117d 0x116c2ba81c69457 0x28ae62a8a2a838f 0x28ac4708dd113a5)) (q (w 0x69422f8109168a 0xc7c147860b0aea 0x71c219850f0796 0x7417d84cb12e6) (w 0x71e0738099145a 0x71c39a8e370c15 0x28b400e82fb0132 0x10417d878b01ce)))))) (q (q (q (q (q (w 0x274e33d88ca838f 0x23aa515c67b1235 0x215c3044a8d8cf6 0x215e2eb87351912) (w 0x1020e3ca6b038d 0x71e3a181c7064a 0x140c3c5855d06a5 0x19ec48a44ff89fe)) (q (w 0x28b452289ce8f17 0x173c5b683fb13e6 0x71c26585370ee6 0x350a0e3c041064a) (w 0x39fc3424a458cf6 0xbec0e3862b1046 0x12144d741c78082 0x29343a889028d0b))) (q (q (w 0xe1c45f47519186 0x2d5c3428a2311ea 0xe1e07384cb0ea2 0x4641368b7710d5) (w 0x1854581860d01e2 0x132c40d894307f6 0x39c47a88bf11e2 0x46416c886a8233)) (q (w 0x46607388f9003a 0xe1a27fc48509fd 0x1040e384ff145a 0x4643ed438785f6) (w 0xe1c284850b091a 0xbec27f8a2d11e2 0x46602081c708c6 0x1824253853b1c11)))) (q (q (q (w 0x1854215877515fa 0xfec4aa893f1352 0x273c4798933076e 0x17bc26585cf0a1e) (w 0x23e421c84630cc2 0x13fc45f8a2d1142 0xbec02081c70232 0x466020832501ce)) (q (w 0x60c20d810d08f5 0x29f417d81091d8a 0x12a40738525145a 0x71c21c84cb0ee6) (w 0x10419281190a4a 0x238c34289f2821b 0x43602081c7021a 0xc041368d8f143d))) (q (q (w 0x1cc410786990126 0x36fc0a285210fda 0x121c45f88f50ff6 0x1ca4390411981ce) (w 0x83c3a087370d32 0x39c4638ead0a5e 0x34ea1c3c67f07d6 0x175c17487351d7e)) (q (w 0x129e315831f10ae 0x24a254c3650e69 0x132c08c8387094e 0x104247846305f6) (w 0x27cc07381c7021a 0xc9408681c7090e 0xb4c3fa41198082 0xcaa169c0e71cb6))))) (q (q (q (q (w 0xc8c6e582f315d6 0x39c33f852e870f 0xb4e1f582d2894f 0x129c6e88ea11ba5) (w 0xc7c1c382d30e6e 0x18ac24384630646 0x132c2e789f3091e 0x71c0868041090e)) (q (w 0x10602083250232 0xd146f586710a19 0x358c3c4410d8686 0x10622282fb0082) (w 0x288c09d89930ef9 0x2d5c5098183030e 0x2e8c20d85370af2 0x2d7475a411981ce))) (q (q (w 0x185457241c781ce 0x2d5c428881b0ea6 0x122429b42d3872e 0x13fe219881e870f) (w 0x19d4169c0e705a5 0x21fc44688931122 0x143602084cb1106 0xa2a287c0e70e55)) (q (w 0xa52145c45b0aea 0x188c31085b907d2 0x24fc3c386690cce 0xb4c48d429581ce) (w 0x360c0e381e7052a 0x6945a28b410626 0x2e8c2ba8461022e 0x30cc2eb8ccf0996)))) (q (q (q (w 0x14dc24485150796 0x2bfc28741c78a22 0x3c4427429587f6 0xe5c2d382d90276) (w 0x1fa443c87a308c2 0x15d44668923123a 0xa545d181c70a76 0x288c26585370912)) (q (w 0x19cc3738b570ea6 0x71e07385110aee 0x71c219847f0515 0x19dc38641c78a22) (w 0x176a0e3c1c70517 0x71c39a84ff0232 0x143466784cb0516 0x1e1c41d41198a22))) (q (q (w 0x23ac33a84cb127e 0x46608c80e711da 0x12243d382d90f9d 0x217c073853708c6) (w 0xa2c01588911116 0x257c43241c781ce 0x39c46587d5118a 0x162c2c68d66852b)) (q (w 0x250c453882f05a7 0x24fc3c387a71432 0x37e43f0450d81ce 0x9a452f450f85b2) (w 0x2bf429d8d830a1e 0x182a2bac0e71352 0xc442ba85b5060e 0xb3c195859b0e86))))))) (q (q (q (q (q (q (w 0x2c72286c4cb0a1a 0x3c408b82bf065a 0x15d440c84608aeb 0x14ec2d7856906aa) (w 0x15e440c457581ce 0x24522bbc0e71746 0x15d643b8dd90aea 0xa56231850d0529)) (q (w 0x245c43c850f0f4d 0x15dc29d8575052a 0x26a451186e715fa 0xe42658b570ce6) (w 0x14541e183c90ba6 0x118c145802b199e 0x14dc07385110912 0x173c27f8041038e))) (q (q (w 0x71e66785110232 0x2d140788ba11049 0x1b443738eab057a 0x1f6416c864d0f02) (w 0x30cc29b84630912 0xe447281cb0b02 0x220c47588690ba6 0x145401583cb038e)) (q (w 0x4642e784ff0516 0x39c2888ccf0082 0x1ea201cc5111672 0x1b3a08cc7bb0396) (w 0x25a44e441c781ce 0x13fe6ba8536852b 0x21fa286c38705f1 0x39a42d1450f938a)))) (q (q (q (w 0x23ea2bac8cd118e 0x13fc442457783ae 0xc54444887f07d6 0x68201cc0390082) (w 0x19dc47d44ff8432 0x10fc25845798cfe 0xe44448daa887f 0x10473645af8082)) (q (w 0x10602085af110a 0x25122d7c0e71351 0xc5c020467181ce 0x39c34540398072) (w 0x7d60fa8aea8083 0x1be03785570729 0x1822036c6af00d9 0xcf419d810d0cd6))) (q (q (w 0x2ab43c240398072 0x39c225410d8236 0x112e073852e8237 0x12ca25ac0e70969) (w 0x39c22744b381ce 0x11460738450889f 0x12da226c0e70899 0x39c1ec44b781ce)) (q (w 0x14be07389cc87b3 0x2dda339c0e7138d 0x39c5bc468b81ce 0x1b3e07389428d5f) (w 0x2582386c0e716ad 0x39c3cc472181ce 0x1cae0738b728e53 0x24a3a0c0e71061))))) (q (q (q (q (w 0x39c5b5409381ce 0x1df6073880a8ea3 0x30123c0c0e7129d 0x39c4aa479981ce) (w 0x202e0738b5e8fdb 0x367a40cc0e71789 0x39c6ef481f81ce 0x213e0738e049063)) (q (w 0x1a6a2cec0e70b39 0x39c589469b81ce 0x1ad607386b490af 0x398249fc0e713c5) (w 0x39c0e8494381ce 0x25160738e9483a3 0x3b024a7c0e71c4d 0x39c087495581ce))) (q (q (w 0xb7607382dc821f 0x21423d3c0e70f4d 0x39c61a485181ce 0xdee073837a92bf) (w 0x2d624b0c0e71431 0x39c782499381ce 0x76073801c9353 0xeea015c0e70055)) (q (w 0x21c4ed40e781ce 0xe5c1ec83e50106 0x50c3ac408386c2 0xeee18e8a5c810f) (w 0xbbc31c43e58642 0x1d661ca89208c73 0x11324e2c723089d 0xa1475b49c7969e)))) (q (q (q (w 0x273e26e895c939b 0x3ec0e589e9089d 0x27a6521853093c7 0xbbc4f9c677107d) (w 0xbc25e4a1385e6 0x2ed405a8bfc897b 0x123c084897d026e 0x33fc32d40b585ea)) (q (w 0x8c452e413785c6 0x286617486c30656 0x344a521cc7b1689 0x33437d4a4d8996) (w 0xfe447b40cd8852 0x60c0a586da8df7 0x1b6a535c17f1a2a 0x393253ec095011e))) (q (q (w 0x2a467008c510146 0x2a5608281010db5 0xb643d385d51225 0x5d456a8a5c9537) (w 0x6140148321063a 0x6443df8a7d0db6 0x2a7e5488a950fca 0x305c550c3eb1191)) (q (w 0x6443df8a9f01ae 0x2a465488a950fca 0x1b2454fc5d11231 0xc7c49083eb1192) (w 0x99c134885914ba 0x17444780bd04ca 0x23c0c2813b02b6 0x63c3f287bf152a)))))) (q (q (q (q (q (w 0x1b265488805031a 0x2a4617882ed14b9 0x3932556c6c90305 0x52c53586db014e) (w 0x2a82535c18700c6 0x20140c787bf013a 0x1b24556818714d6 0x52c53e818694d7)) (q (w 0x1efc4028aad8306 0x29ac3f28191031a 0x5e406046c98d92 0x29ae0fd853502f3) (w 0x359a559c53511ed 0x79c33e86cf0f0e 0x22bc18e832114ba 0x7443a82d9106e))) (q (q (w 0x248433d850106fa 0x22c471c891f0a0e 0x1f9429a84cb120e 0x14dc23186c911ee) (w 0x9255dc6c911ee 0x724046803d06b6 0x2a3c10a840d01fe 0xe643b586bb0e2e)) (q (w 0x17042e1862514da 0x12d40e880cf0536 0x1df43c286690cce 0x1e1c1694025828a) (w 0xb6433e89610d9e 0x22bc48f801d10ea 0x9413e403d906e 0x1e1c1fe80cf0cce)))) (q (q (q (w 0x3864020872f0d32 0x1c84694867d0b5e 0xc44447896f028a 0x963208837115e) (w 0x32e44ed81430969 0x113c226835706c6 0x3ec39087230e5e 0x23a40128a1910ea)) (q (w 0x124446d83b709e2 0x118c265803d090e 0x22c448385370a6a 0x1b2447b8837120a) (w 0x1f94402818b0f7e 0x21a012c8c91576 0xd8c65c84b5028a 0x1cbc14d844f089a))) (q (q (w 0x1abc39086cf0e46 0x23a443a82d901f6 0x247c00e837d11b6 0x132c4d7868509e6) (w 0x14dc29a839508c6 0x22bc48288b1120e 0x1f9436488f7106e 0x944908abb100a)) (q (w 0x1d6448f40259192 0x22c4483867b0cee 0x21d201ec6c911ee 0x1f9448f801d1536) (w 0x14dc29a8c4108c6 0x241c01e8025013a 0x1efc36488f71162 0x1f9455d88050316))))) (q (q (q (q (w 0x14cc0b98132804b 0x16342c58d94807b 0x24844b086cf0856 0x26bc1db88e90082) (w 0x118c59987550996 0x4ec29b89790a6a 0x241445889070306 0x1b2447b8837115e)) (q (w 0x247c33d82cf044a 0x14da043c02505ea 0x1b2447b8087025a 0x86a043c59b004a) (w 0x141453f40cf82b6 0x4e41938b330252 0x2d3435e826b1d16 0xb5c35881aa8253))) (q (q (w 0x37bc05682bd0326 0x241442c826b040a 0x4b61378837115e 0x4b2099c67d0f0d) (w 0x1a6418183010ba6 0x3c408f86c90dce 0x34a4012810710ea 0x4ec0a689a5036a)) (q (w 0x241c067888f0252 0x4045f5832b1162 0x1b2447b80871522 0x9454a867b020e) (w 0x19f43c382c4820f 0x41c48c81298b72 0x19ec36488f71242 0x22c4483891f135a)))) (q (q (q (w 0x25ec01286c911ee 0x41e36488f7004a 0xab409880271725 0x28e4098412d94ba) (w 0x124c09681b503ee 0x61c0c185370932 0x21c548832b020e 0x9601286c911ee)) (q (w 0x2c7a043c979135d 0x83c39541078392 0xae517802a825b 0x30209cc07f175d) (w 0x17446274143846a 0x100c020417387c2 0x86e20184b6842b 0xc320a1c2310285))) (q (q (w 0x84c4ed42258c3e 0xb4e1e183b0858b 0xc0a1adc72f0a41 0x9dc4e342298452) (w 0x1e545e589ea86c7 0xec62b587348733 0x1e92282c6071135 0x14454745c18e6a)) (q (w 0x3c009801480a3 0x222c49f885e8b87 0x100c259461f909a 0x1aee20184508d63) (w 0x286a1aec35d0ac5 0x19dc46646c989ba 0x215e26e88568f2b 0x19924e3c72308a1)))))))) (q (q (q (q (q (q (q (w 0x17f438649db8266 0x99412480208bfb 0x43c0c680930fae 0x19dc70e87f70042) (w 0x290a124ce3511be 0x261c5a6805d1dfe 0xac78182e91826 0x19dc12488d1003a)) (q (w 0x8470e8e3511be 0x3024f5c3110493 0x7ec5a68a1980fa 0x6344688cd7049e) (w 0xbc43eb83150fee 0x27ac4fd82690656 0x2da50dc2490626 0x55c03e8987012a))) (q (q (w 0x23441278a1b02b6 0x7ec3fb87d7031a 0x335c195831505e2 0xc4c4f589fb04d2) (w 0x2c9c39440b78492 0x1fdc1e08df08493 0x234474c87b3031e 0xc5401043c1816e)) (q (w 0xf044c3806318e6 0x1ecc0c787f71bee 0xf0605b88d11d32 0x9c010817113c9) (w 0x4140c18187029e 0x63c74c87f70782 0xf0605b87b311a2 0x59c1e08de90a69)))) (q (q (q (w 0x10f24f2c3c10a6e 0xc4418989fb05e2 0x61c0138a330042 0x27961e089e5020a) (w 0x27ae0a78de31845 0x61c70582e51a61 0x1fdc4f580211546 0xc4f287d70316)) (q (w 0x724f2c0b70f66 0xc9446f86771c72 0x28cc3eb818b0fee 0x2dc3d988d51136) (w 0xb9419581f70782 0x28bc145802a93d7 0x31c3fb818b0fae 0x2dc3d989eb1c16))) (q (q (w 0x28c70a402b8782 0x280c4c3815b030a 0xc543fb818b0fae 0x2dc3d9802b0042) (w 0x1344225402b93ca 0x31e22080ee816f 0x39d21e0c2a90c39 0xd542be444185de)) (q (w 0xc4418989fa93cb 0x286e563872893d7 0x276a519c3110041 0x18544edc5b90cee) (w 0xc5c32c88df1473 0xc4c4fd859105e6 0x28cc01085cf11b2 0xfac2ea88ba9467))))) (q (q (q (q (w 0x234670888d09537 0x19ec33e87871536 0x237c51988dd11b2 0x2a6e18b80209467) (w 0x1ca2519c5cf1466 0x792551c565129a 0x9a44f540318062 0x1b469441e58656)) (q (w 0x237a036c67709ba 0x1f5c0368abb862e 0x261c0f388cf12c6 0x4ec0ad815f0fee) (w 0x308c22488bb176a 0x1ecc0448085030a 0x226441088d303ca 0x1b6010807f1096))) (q (q (w 0x2aea0f2c1e50041 0x1ecc12e893f0cee 0x219c010806d03ca 0x28cc46b406d9096) (w 0xa4a036c06d03cb 0xbb470647b381c2 0x118c29b8cee8faf 0xb3c0f286770f4e)) (q (w 0x335c46e8a9b11be 0xc4c3eb832913d6 0x12d2036c06d0042 0x3c46a641e589a6) (w 0x1b62e9806c8faf 0x19f43c38dff11a1 0x236418b88df0cee 0x1b3a010c02100da)))) (q (q (q (w 0xe5c124406d85b2 0x9144d888488493 0xee41ce48218486 0x19ec55b88708773) (w 0xfa46cb484b90ee 0x23460a284b490cf 0x1c820f2c14503c9 0x237e1b088d3938a)) (q (w 0x26d24c3c9970305 0x185c40549b1814a 0x14d40b98184938b 0x61c29b8c2513d7) (w 0x115c4f54a338baa 0x27ae29b81871466 0x169a1ccc3970731 0x71c1214a1b9436))) (q (q (w 0x28ce5df80ce838f 0x72c54dcb691a51 0x2aee13b872a956f 0x2b0e3cf82d90f81) (w 0x67e174819f0655 0x36a2565c6770e41 0x22aa56ac44f13aa 0x2b8e19883350b42)) (q (w 0x6d4572c38b0b29 0x2ea574cebb0cb2 0x16c03e40bb8092 0xeca03ec0bf0182) (w 0x2bb6005816113ce 0x20240c68c6b0fd1 0xc240c24af591f6 0x231423a88ba95ef)))))) (q (q (q (q (q (w 0x2bfe45e88c9118e 0x1132524ca4911e5 0x16bc4ec852f15e6 0x1aee1b086ba95e7) (w 0x1132030c3c700c1 0x67a1e3c8df147e 0x257c45e419f862e 0x28fe213840092bf)) (q (w 0x1b82581c3eb19f9 0x1fea584c1ed03ea 0x238447a88bf12d6 0xcaa4b5ca55110a) (w 0x3ec2274b0f84ca 0x115e22b8c429627 0x176446689db118d 0xa9c75b83230ba6))) (q (q (w 0xb2469d81d50c2a 0x7417486410596 0xba412f832a962f 0xabc6db4b1d803a) (w 0x7417481d51a6e 0x303462f4b1d963a 0x36444b82e914a2 0x2c74195801d19ca)) (q (w 0x176458b801d05d2 0x17545aa832a962f 0x2c7601a801d05d2 0x1b0c19582311b11) (w 0x99c4e68eb29647 0xba4320832b04d2 0xa8462b4b2799ca 0x2c9c00e4b2b910a)))) (q (q (q (w 0x2cee52a8d129663 0x2cac47d85770f25 0x1744672826d021e 0x4cc6bb4793803a) (w 0x224c34d891c8267 0x36f430a87930266 0x3acc0fc85d10cb2 0x9b4598832b176a)) (q (w 0x741748b1d19ca 0x8c475b41338126 0x190419581ed0f27 0xba416482cb0546) (w 0x3ada099c133003a 0x2c763618323063e 0x2cae19581ed1769 0xcac36182a30f25))) (q (q (w 0xc9a3c9c2e90c82 0x8c40fc8dbd1c72 0x29445da8b2b1d66 0x4cc45f889705d2) (w 0x7458b8093021e 0x2c5c00e8d331d16 0x22f472d82149663 0x232445d84cb09e2)) (q (w 0x15bc5c684870a6a 0xabc1e084431a46 0x8c441e8db7063a 0xcac59386c30f26) (w 0x225c43f88bf1662 0x2c5c049810f0266 0x4ce00e82e914a2 0x19dc466831f1645))))) (q (q (q (q (w 0x20f22b7c2e914a2 0xba4587832b0baa 0x339416480350ade 0x35822b7c13305d2) (w 0xc7c191883d8cf6 0x2c8e14586c3162f 0x4cc59187930add 0x15bc0ea8b2a8adf)) (q (w 0x10246de41d585ca 0xb940da81d50dc2 0x19dc45c8e3883ab 0x4cc0ea8579134a) (w 0x75617281b7036a 0x17542e885c10dc1 0x14d44ba86850cd6 0xcac0f689ed0a6e))) (q (q (w 0x28b445a82e5036a 0x274c33d81b70516 0x2a320eac13303aa 0x17942b242e592ea) (w 0x4cc58b828a8b83 0x29441ca45e583aa 0x1e4e174859a8dc3 0xba40ea856f1769)) (q (w 0xc7c6db4b2b8bca 0x75459585d90646 0xba42cd883e9657 0x33941c581f29663) (w 0x7ce1428e170882 0xa1617482af19b1 0x339409b82a715d1 0xba459881f3050a)))) (q (q (q (w 0x19dc5958bb50bae 0x15bc0ea85e505d2 0x19dc49041338266 0x7418b828a83ab) (w 0x4ce099819f0266 0x622142c46b0895 0x4145a5456f814e 0x29408a81888bcb)) (q (w 0x345477f86fc822b 0x11fc3314ae998d6 0x2cae31586088cc7 0xdea318c34d0c61) (w 0x19e405b437b8cf2 0xa0633a8280816f 0x2c9a1d3ca3b074d 0x181c5b64a3b833e))) (q (q (w 0x2d163038d029663 0x21425a7c7951d69 0x19e44c948518cee 0x33619980cc8cf3) (w 0xaaa4c9c00b1465 0x19ec16e42ab8d8e 0xdc22b853685bb 0x2741f081870baa)) (q (w 0x15f43488c0e9467 0x7642ea82eb0596 0xdc22b42eb8b22 0x1a46509828a88af) (w 0x3923d3c67b0f4d 0x19d44e240e585a2 0xb8e1718636938b 0xb7228cc1630a31))))))) (q (q (q (q (q (q (w 0xbb400342dd8c82 0x41463b463785e2 0x5641ba81a49427 0x105c6428ddb08c2) (w 0x2d5e0a287fa96ab 0x1b125acc67b0f81 0x148226bc4db09ae 0x19ec40344db972e)) (q (w 0x2c8e5918a4496bb 0x725afc67b1121 0x1e4c00ec1331646 0x741748b088f27) (w 0x311c0994b09836a 0x16446de80ca9647 0xb1a065c01d05d2 0x19044b28eb71b0e))) (q (q (w 0x2c22163c01d05d2 0xc7c1638b098196 0x2dae00e82e90656 0xabc1e0857319b1) (w 0x166c5b589a5181a 0x741748167033e 0x2db633b88088ae7 0x7b45b582c7063a)) (q (w 0xba40cf832b0b36 0x2daa5b9c573003a 0x2c746644b6b8646 0x15cc3208133064a) (w 0x741748b7319ca 0x2c7633b8e8e8ae7 0x2dcc2b98a3b0266 0xf544694573803a)))) (q (q (q (w 0x6146a9864e96e7 0x15cc03f8b731136 0x3c41c58133145e 0x121c23182a30592) (w 0x303466c8d37176a 0xb1c15784430782 0x74174832b0462 0xabc69b8093038e)) (q (w 0x8c41638c0d0382 0x74174832b04a6 0x237c1b441c78ae6 0x1b0c34b813308c6) (w 0x7e432c860305d6 0xb2c0788bff19ca 0x121c174832b03da 0x15cc00e81c70d2a))) (q (q (w 0x34cc00e41c78266 0xb8c19182c68593 0xb240cf801d1612 0x72164c01d038e) (w 0x32c16342e3833e 0xb2418f83170646 0x249c50540cb838e 0x67c5b541c78f6e)) (q (w 0x273439d42c7803a 0x741748641170e 0x7b419542c9858e 0x7417487930592) (w 0x228c00e82e915a6 0x32c2b98d17021e 0x741748ad283db 0x15cc68b810f1146))))) (q (q (q (q (w 0x166c00842c98196 0xba432089650506 0x77c4cf8b6f003a 0x43c0f682c903b2) (w 0x15cc00e82e91a2e 0x7b62e981df8196 0xa9c09b8ae50cb1 0xb1c1748ebb0512)) (q (w 0x67c67281df0bae 0x2b5c68d4137803a 0x19044b28d3103da 0x4dc0f9819f05d2) (w 0x4de00e81df0bae 0x21720cfc25f1985 0x339416580d9026e 0x32c00e82e90266))) (q (q (w 0x741748b8a826f 0x4dc0ed813310ba 0x77c06585d70e6a 0x76c1578cda83b7) (w 0x175c1748cd9058e 0x174c0ef8137003a 0x3994099413783be 0x238436487fa83b7)) (q (w 0x2b620efc8fb110a 0x4cc1e780cb03b6 0x741748b0e83b7 0x2c9c00e41ed83b6) (w 0x7cc7508a4e83e7 0x740ed82e303da 0x720edc1370006 0x345c0878b231476)))) (q (q (q (w 0x76c2eb80cb0ae6 0x7ce2e781da83db 0x4f427485f304f9 0xa846f38d130cca) (w 0x26643a989f114ae 0x1b2c59b823e827b 0x75c47a820f027a 0x221469c87fb03e6)) (q (w 0xba432089650562 0x4dc0058003003a 0x43c47d81d90382 0x76c0f681dd1a2e) (w 0xb8c16380cb0ae6 0x23dc5248aa2803b 0x392c29740cb91e6 0x4de316856c821f))) (q (q (w 0x4f620d828d0c25 0x9220ebccfb11d9 0x238445f88f50aee 0x10ec31f41d98af2) (w 0x77611b8b8e83b7 0x7b645e84d11199 0x58414685b3061d 0x7ce1b0811a82c3)) (q (w 0x31ec5198b510a6d 0xafc4ea8450847f 0xa0e6c5892084fb 0x2fbc60185c50901) (w 0x1304263843100d2 0x2e7c6014069875e 0x13e403483a50b8a 0xa2600e802080d3)))))) (q (q (q (q (q (w 0x113443880fb0fc1 0xfec22641f383e6 0xb1e21c843e854f 0xb260828027030d) (w 0xb2e3178b8d042d 0xb8e06f80dd12ed 0x212a086c2770219 0xb3c00e8c2f19d2)) (q (w 0xbae1b08d9085d3 0x141c3ff87f3135d 0x110e5fd81be887f 0x126134804900f9) (w 0x92203ec62b1045 0x83c0e844e9841e 0x15b64cc8ace89f3 0x1ca22b9cd0d0f51))) (q (q (w 0xbac47245b38e26 0x17ce47588e7119e 0x158a2cbc5970a6d 0x2bec01c40238046) (w 0x18b60028c9c8c07 0x251a327c0fb11bd 0x379234bc20d0116 0xaa475e46c381fa)) (q (w 0x1f6502807d0d8e 0x1046208848308b9 0x120e446853d1115 0x256a39dccb110e5) (w 0xdfc57c4793841e 0x167c57e8e4686ff 0x16cc1ec89470b5e 0x77403e459f86c2)))) (q (q (q (w 0x258422382bc80fb 0x15942a187471bda 0x34a43738729129a 0x38646f781d083bb) (w 0x16ce30b830c888f 0x208e0a88de31525 0x1132425ce2f0a65 0x35c57349cd8e46)) (q (w 0x7143b249d581b6 0x282e1b08a40940b 0x2dea517ceff0ded 0x177c3324a3b9706) (w 0x1e1c3ba86170c8e 0x201c293867b0cfa 0x206440345278ff6 0x293c5cb8527149f))) (q (q (w 0xd8e20183628a4f 0x2d540ac815f1899 0x1d0c0714a4f9bb6 0x183252bc417098a) (w 0x52551c6dd0e86 0x44408b838f0322 0x231c04487bc95a7 0x4440ae81a495af)) (q (w 0x105c5278939022e 0x4dc22d4a4f8aae 0x23ca09bc48106a6 0x250447c4ad99d4e) (w 0x2a424a0c86b0fb6 0x56c36d4ae58626 0x2b9e0c38185022e 0x56c584c4bd0db5))))) (q (q (q (q (w 0x30cc573818302be 0xbc65a86da9647 0x30cc5738b2302fa 0x2c5f64b23803a) (w 0xa0c4a94b27803a 0x4a25a8c8e903aa 0x1b6a5b5c92103aa 0x2dbe3748e0114ca)) (q (w 0x214409f842b0e3d 0x20141418b511036 0x754482844516de 0x206a09fc9210956) (w 0x14825a8c4d507fa 0x4ec1e38b6f96c6 0x1fc0c3818501e2 0x15042af836107b2))) (q (q (w 0x236c5a886c50e8a 0xf8c1f48d7f027e 0x22bc1e78397073e 0x1c8c38a84ab120a) (w 0x1ca456387210e5e 0x21d209fc92103aa 0x7e42fc43c7803a 0x2a540328b2687c7)) (q (w 0x2a2a1f4c183030a 0x61c013814f15ca 0xfa40ad86db152a 0x81c00043e99406) (w 0x9fc12b86d50482 0xaf406280190d0e 0xa6c2c68125024e 0x258436886ab0dce)))) (q (q (q (w 0x11bc69486af00da 0x22bc41b8b2311b6 0xb6442c82fb120a 0x1f9400e8875123e) (w 0x30cc573400187d2 0x23243df88db013a 0x14bc1f583f91a0e 0x29f457340c58a4a)) (q (w 0xc5473142079866 0x146c1fd871b11d2 0x7443a820711b6 0x132c2d789d90fca) (w 0x3161fc87bf018a 0x23242e7813f1231 0x140c474823f01ce 0x14dc231849109e2))) (q (q (w 0x2c8c46d85af13b2 0x241c45885351c72 0x36940fe8bb481cf 0x90c0e0831703a6) (w 0x234c368891306aa 0x7443a8d29127e 0x118c42c87bf04ba 0x2c8c46d80e70a6e)) (q (w 0xfa400080c511ee 0x3ec59188da8003 0x1f9400e88750002 0xc5c490400187d2) (w 0x601280010cee 0x9fa062c3170505 0x189433340e79552 0x39c34586af05a2))))))))) (q (q (q (q (q (q (q (q (w 0x2a3c344876b0dae 0x12d41fe840500a6 0x1c3439789f10966 0x75445788370e42) (w 0x5c06283171242 0x1b6c07888db11d2 0x2c8c09d815f02b6 0x61422481871846)) (q (w 0x1f9417d801d10ea 0x6000807f07d2 0x19dc48f875911ed 0x22c4483867b0cfe) (w 0x8a43a28e1e802f 0x1cac13a8b1f0d12 0x1fc04081850276 0x1e4c12081c90386))) (q (q (w 0x241445788370d6a 0x1b44107801d10ea 0x1ca45638d290d32 0x20141928b6a80a7) (w 0x223c47484f9028a 0x3ec70387e4818b 0x7443a88b1120e 0x1b44223824281cf)) (q (w 0x111c15e413f9a52 0x94c0fec32b059e 0x4fe69486e7027e 0x236c0a5814d1611) (w 0x3c40738183030e 0x21d448288af027e 0x174449d40e7803a 0x223c062891901ce)))) (q (q (q (w 0x39c416881aa81cf 0xbf40e481c30d16 0x1b441208243040a 0x1f9412e82079a52) (w 0x22bc41b8e6b152a 0x1fc00e8875120a 0x289409d818301e2 0x11147038aa684ff)) (q (w 0xaf2168c8b1120e 0xcac167868b020e 0x81c129825904aa 0xb4446d81090fca) (w 0x3c4017827f0156 0x524512818300fe 0x34a437380e70276 0x21d448288af106e))) (q (q (w 0x5c3df88e9003a 0x39e42c8001111e 0x400b80c5153d 0x2cd40f8410790b2) (w 0x24ec09f80f10306 0x39c4028145020e 0x7443a8905115e 0x400b88e9111e)) (q (w 0xa5c53c40e790b2 0x83410281c90386 0x99c120824314ba 0x22bc41b825304d2) (w 0x41e00e8875120a 0x79c3f280f7163d 0x24144578a5d1522 0x1032103c01d10ea))))) (q (q (q (q (w 0x1a8438b8a8f01fe 0x199c215839300e2 0xa0c020875102da 0x81410383231242) (w 0xcac0e88e19041a 0x1fc0618107167e 0x60c0c3806302ca 0x21d4457883701e2)) (q (w 0x1c8435680ad003a 0x1c344f88d290da2 0x23a44478805028a 0x1b9c0fe4071804a) (w 0x25ec48f416d9a52 0xaf416a82d70fca 0x38642238205163e 0x21d469486e703a2))) (q (q (w 0x22c4578905003a 0x22bc038813f011a 0x51400e8875120a 0x1c6474888f100a) (w 0xeea0fec0f11559 0x2414457816d04d2 0x7f4190801d10ea 0xcac53582f883fb)) (q (w 0x41c6fb8e39167e 0x51c512807f14fa 0x34a4368807103fa 0x223c00e88b1120e) (w 0x1744464407191d2 0x24640738071020f 0x5c0008859018a 0x9a418f8a5c80e3)))) (q (q (q (w 0x614078813b02da 0x1efc04e8323030e 0x216448288af0df6 0x4447801d10ea) (w 0x3164648071002e 0x29b40fc829714b9 0x19a430a83bf0cbe 0x2ff417a82310d82)) (q (w 0x341c2358465123e 0x1d8c4f8846308d2 0x23dc26888af0e1a 0x5c47480c51242) (w 0x28fa062c02500e2 0x1d44106820f0702 0x251c29789430082 0x2cf4402891309a6))) (q (q (w 0x60c36d813b1bee 0x258c084807f0146 0x7443a890512fa 0x2322073c8c9004a) (w 0x9d438f41fd953e 0x5146d68943025a 0x81e390872f120a 0x1a5410383e51009)) (q (w 0x11e423b8473123e 0x1f9400e887508c6 0xc94402420791d2 0x1d8c297892109a6) (w 0x39c01281fd040e 0x216406288e911b6 0x23dc00b8001111e 0x1c447b83eb00e2)))))) (q (q (q (q (q (w 0x241c4588bf2804b 0x3161f58ab280e3 0x25840f581230579 0x18843b28bd70386) (w 0x19a412986670c46 0x1d5427a837d0efe 0x22bc41b80c50996 0x27c469486e71242)) (q (w 0x22c44ba81d50e1a 0x21d448f82d9120e 0x23dc03887e5003a 0x2164000802507d6) (w 0x23dc45889070ace 0x41c012c02507d6 0x97400b805280e3 0x40388919111e))) (q (q (w 0x3044386405390b2 0x83c04e8017030a 0x223c42c80711232 0x1efc01288c90002) (w 0x284628400180a6 0x42ec8aa0804b 0x1c616c82bc80a7 0x2062c46f1625)) (q (w 0x193c46440e78bae 0x75433e8994820f 0x241c26589af1242 0x246402988f71162) (w 0x48e02988f70a6a 0x118c46d85d9020d 0x244c00085371642 0xd1c34f87e501ce)))) (q (q (q (w 0x241c458805311ee 0x42e980170246 0x29342634001878e 0x1ad200bcb050722) (w 0x1ca44a68d1d0bc2 0x39e2e887d480a7 0x24c15083170f9d 0x1a64305826d0bb2)) (q (w 0x118c3f68d290c2a 0x1f5433d87e30e6a 0x41e3f084870fce 0x16e43d386010bd9) (w 0x19d433e875b0b02 0x118c08387e90247 0x121c3f387e10fc6 0x25341bf8022820f))) (q (q (w 0x16043f687290c32 0x118c22287dd0cf6 0x1f7c3e98b0b076e 0x14f400084870fce) (w 0x1f8c3f081070002 0x39e07387d50baa 0x14d2083c62110cd 0x39c1e781d58072)) (q (w 0x1f7c3e9848505b6 0x1fb20f5c0e7079e 0x42c987e90c2e 0x7ac3f387d30fbe) (w 0x1f8423f848508c6 0x37ca0f5c5cf090e 0x1b3c32384d51bda 0x9241048a7b10a2))))) (q (q (q (q (w 0x16e449e8775073e 0x1ca4563867d0eb6 0x1c1c3ec41fd8cf6 0x1f743e887c703fa) (w 0x1f341db87d30fbe 0x28a43f441fd803a 0x1f4c3ef81fd040f 0x175c3f387cb0fc6)) (q (w 0x2c2c243848508c6 0x7ac07387df0fa6 0x185c4ed41fd8abe 0x185407181d484ab) (w 0x39c1e784630fda 0x121c3f381eb0e6a 0x81a073c1fd0fc2 0x121423187ed0c2e))) (q (q (w 0x121c3f387df0fa6 0x7f43f080e70002 0x1dbc31440e78a6e 0x7ae29e839e83ab) (w 0x20644a784af0bf9 0x1f220fec61704ee 0x81e3748e0114ca 0x20bfcaa702fd)) (q (w 0x28c65e42599892 0x208c5108a930f92 0x9fe3ed82070f3e 0x3bfc3748a210f91) (w 0x9fe3ed827f1ba2 0x1f8a0e9cb2503a5 0x1b9439785210b9e 0x1f540e981c1057e)))) (q (q (q (w 0x9dc3ed84d30baa 0x74e00e87cd0002 0x174c3e5867f156d 0x1e12141c01d0f9a) (w 0x1f8c29087310d32 0x1f3413b84d30506 0x4b43f142d1803a 0x17643e5867f0506)) (q (w 0x74c3f082d10faa 0x9dc0c380f10276 0x40ff815b0f9e 0x61402e801d0f9a) (w 0x74e3ed86e9011e 0x25dc3e58df90fcd 0x30f436e853b0e7e 0x10457e87e907f6))) (q (q (w 0x1f3c3e685af0d92 0x56c09d801d0fc2 0x1f8a0ffc7c9030a 0x17542e787d512a6) (w 0x134c33f81d303fe 0x61409d87db0fb2 0x74e37487c9011e 0x2740ffc3eb0fa9)) (q (w 0x1f140e98111030e 0x21aa0e9c27f0fb6 0x16044a0427f8cfe 0x28b447c8adf11e6) (w 0xfe40d4844a8507 0xb4633f8a748353 0x19dc51583951239 0x22b4481867f11ea))))))) (q (q (q (q (q (q (w 0x2a9c01780aa86ff 0xe4e00e8183030a 0xe541bf820f16bd 0xdfc107887d1112) (w 0x121c14543bb862e 0x27646aa43bf8776 0x278c12183670d9a 0x27aa1e3c1cb01f6)) (q (w 0x2c743ca83c700fe 0x21e4010890d122e 0xfbc3ca43c7803a 0x23b41e383e58baa) (w 0x1fa42488755076e 0x9a433b88b90f86 0x166c12989f3036e 0xdfc10881990656))) (q (q (w 0xa2c24b849b08c6 0x1a42108c3bb077e 0xc441dd82110626 0x19dc3e142118a6a) (w 0x7433b887886ff 0x8461088536877f 0xeec10886771d95 0xb4418b85788423)) (q (w 0x19dc45c42118422 0x7433d887685a3 0xf1e33f88f48777 0xfa64ad89311cf1) (w 0x1d32206c6770fd1 0x112e00e835f162a 0x119629b849b0329 0x11a629a85030091)))) (q (q (q (w 0x74239c3171c35 0x12be33b891688ef 0xcac4f983130895 0x112e14582a319ae) (w 0x2692239c01d08e6 0x472263c2a31c72 0x60c57b8393014e 0xa3434a84870936)) (q (w 0x13561458239003a 0xc2426a8cd10525 0x27cc0db8269098e 0x8c423b828b05a2) (w 0xa8c00e84730652 0x1cd41b28d8288e7 0xa44070862b1656 0x15e418b83230dba))) (q (q (w 0x11cc151801d145a 0x256c30089b88523 0x1bc437789b71322 0xd960e5827705fe) (w 0x264412281390579 0x4e637886ef136e 0x2742239c6130001 0x19fc442447789e6)) (q (w 0x135652289d2898f 0x1692297c6771239 0xf9425745938bc6 0xf961bf83bf0396) (w 0xc443488b5313e5 0x20ec0eb45e18626 0x163c2c98755072e 0xf043a989f10996))))) (q (q (q (q (w 0x29444f986cb0a6a 0xca411882690482 0xb44145821104a6 0x15e42ea87950a5e) (w 0x75e33b81d68783 0xcac66b82df0d21 0x72c25783e50782 0xb7e2bc83bf0516)) (q (w 0xfec29d85f708e5 0x2d0430983e28783 0x175411f8735176a 0xf042d381d70f2a) (w 0x8e4539844d07f6 0x1d4c29783bf0522 0x8423189d90d96 0x914366801d090e))) (q (q (w 0x1d5471c832b0422 0x125c168853514a2 0xa2c2bc82df0a6e 0xefc07d840c83af) (w 0xaf416781d687c7 0x14dc243802107c6 0x15e41df828b003a 0x84412286cd1322)) (q (w 0xa2c2bc897b05be 0x287c1d88dbc83af 0x372a1d8c00105bf 0x2cdc12043e58cfe) (w 0x9dc17f86f1136e 0xf9417982df0002 0x84400e827f098e 0xc7c19183170522)))) (q (q (q (w 0x19ac29a42df83ae 0xb7c0eb82f30cb2 0x26dc2f58240881b 0x413b82ff0de2) (w 0x318c73f8ac5143e 0xa44108801d081a 0x75c18f8323062e 0x9dc0e58a98881b)) (q (w 0x318c5628db11bae 0x131c1798408898f 0x7439a8a1f0002 0xc7c19183170522) (w 0x162204c40d03ae 0x156420485910b1e 0xc7c19182df081a 0x514172405983ae))) (q (q (w 0x9745ac42df945a 0x2d7416f8a2b18ba 0x75c18b8b5f064a 0x10c423442e580b2) (w 0x13cc23b84c10a66 0x164c1c88397151a 0xb943c585d513a6 0x26dc56382450396)) (q (w 0x2d7416f83030de2 0xeec5158b5f107a 0xc8c18f8059145a 0x8440eb8317064a) (w 0x75e29a8a2c80b3 0x1e2c1fd836508e5 0x1cbc2ea84b30e6a 0xc0c1cb86f313a6)))))) (q (q (q (q (q (w 0x13cc546814512ba 0x8445af81d70996 0x2d7451583bb0522 0xc5c1458a2d1c46) (w 0x25d40b241d78516 0x1e52122ce23062e 0x9141bf808913d6 0x11240c28187154e)) (q (w 0x9a434a849b090e 0x75c02c807f003a 0x9160eb82f30656 0x125c3bb87551669) (w 0x14d4701865b090e 0x294418e82af0622 0x74168869113e6 0xb3c37042e5830a))) (q (q (w 0xc1437789911b52 0x360c50f800104ee 0xc5c6318ac5037e 0x4ec07882e5063e) (w 0x741228185030e 0x16403f82910422 0x8d4232424583ae 0x2241bf826705cb)) (q (w 0x1fc19189eb0f2a 0x9140d981d700b2 0x99c13483e4848b 0xc1466b83e4860b) (w 0xf921bfc5790646 0x10262bc8cd70646 0xfa43a985dd0b45 0x256c00086cb1492)))) (q (q (q (w 0x175439a88f3143e 0x249c3db8089117e 0xa4410882390cfe 0x7413f83c700b2) (w 0x9142bc831f06fe 0x121c282405983ae 0x12a475e41d78042 0x45038a1f0c56)) (q (w 0x6dc0dd883c8423 0xc744f94245837a 0x9fe1458ea104ce 0x27ca148c5370af1) (w 0xf1e0de81b70376 0x9f21f4c6771125 0x75c07d83610806 0x11dc13b81cb113e))) (q (q (w 0xb4400088a9112e 0x1b7430985cf0ba2 0xcec19e805910fa 0x75e00e88630026) (w 0xb4213ec4871661 0x75e3e981d7062e 0x7a2206c67711d9 0x5240a382050d12)) (q (w 0xc0417f830d0392 0x1b9c34c8a83057e 0x1c9438e819d066a 0x9dc1b182270a3e) (w 0x9fc34a826a828f 0xcac2cd814516da 0x7a45dd822483d3 0xefc0a384630472))))) (q (q (q (q (w 0x5144258b6c83d3 0xaec36f8999159e 0x51c23181e9059e 0xf1c1df81d704ee) (w 0xc845b6414787c6 0xf0422841e9828a 0x9b44a687231c8e 0xaf450e86e30dca)) (q (w 0x173c25781cb06c2 0xefc167869103d2 0x10342e8879507c6 0x15142ca41e980b2) (w 0x110470b82cb092e 0x9a458e4225836a 0x166c195822513e6 0x42e8879503d2))) (q (q (w 0x51e2068059028e 0x17443ca85e11639 0x2ce4010814707d2 0x1ba0a3c059003a) (w 0x75c1ca406f803a 0xb3c52841e9828e 0x72c13b81451502 0x23fc21f831718c6)) (q (w 0x6ec43789d711c6 0x7a40de834b036e 0x51c2e7806f0002 0x1be0eb8059003a) (w 0x156c1e384f30cdd 0x75c03785670aba 0x27320a3c28b00df 0x19ec45a41d787f6)))) (q (q (q (w 0xa2c0378b1683d3 0x19ec3f3422580de 0xaee2e7805884ff 0xcac16f82cf0f1d) (w 0x150c2e042cb8776 0xb64484869d0d6e 0x16644c88afd057a 0x66c0e581e700b2)) (q (w 0x8141dd827704de 0x90c0428b58861b 0x24241298269163e 0xb3c16c832b1166) (w 0x81410683bb03ce 0x179c00f824286c7 0x1adc2a185650ad2 0x22cc4848b1f0d3a))) (q (q (w 0x66c0e580590b32 0x8341dd827704de 0x1b8c4a6867b040a 0xc343668363057a) (w 0x7e1dd81cb03ce 0x26dc1678b3712b5 0x7c18186f10272 0xaec3c581cb143a)) (q (w 0xc5c5af82df0776 0x1bc112832516ba 0x105c762401f828e 0x4e62e88a710c5a) (w 0x1bc416789b70b11 0x413b8acf1502 0x840c3807f0272 0xb7c00f80f101f6)))))))) (q (q (q (q (q (q (w 0x16400e831716be 0xeec15d878b0396 0x1bc0a3832516ba 0xa2a00fc06f04fe) (w 0x7a400f8245135a 0xf9200fc01f12f6 0x25dc000406f85de 0x51e4a68d268273)) (q (w 0x3332037c2f300dd 0x1640dc85d106fe 0x1744666419b803e 0xcac18f830503d3) (w 0x66c037857900b2 0x7e00f8a2d003e 0x7c02cc5d30125 0x2c5c37083e480df))) (q (q (w 0x24c1318329033e 0x66e18f8323003e 0xc04000826d1911 0x14843988699159e) (w 0x19ac2798e91028a 0x6fc1928d470996 0x17646db806f1b62 0xc8c18f801f0126)) (q (w 0x66c66b419f8a6a 0x176426a419f833e 0x18c4234801f0126 0x1bc19283230676) (w 0x1822112c19f162e 0x24c2eb87351366 0x67c112806f003e 0x845388220844b)))) (q (q (q (w 0x176416580f101f6 0xcac5ae827f0bae 0x1bc18b8325003a 0x24c0cf8b1717ba) (w 0x894000819b003e 0x2b3c29e8632848b 0x28ac2eb82df0f16 0xc9400f809316ba)) (q (w 0x413b819f00de 0x1be12283fb044a 0xc7c0378409145a 0x335c1dd406f8336) (w 0x740378ac504c6 0xc7c191801f0126 0x66e4a5809280df 0xc7c1918c63003e))) (q (q (w 0x1bc5af831700de 0x67e145806f862e 0x67c037897b0af1 0x24c1328b1c844b) (w 0x2a43ca806f003e 0x916037801f0126 0x6143bb87071669 0x14dc2438497048a)) (q (w 0xf1c4f9831d0622 0x98c12f857905a2 0x1bc00f8093003a 0x942112c225033e) (w 0x7c0498cd7003a 0x118c56a4245833e 0x12bc00083610a6e 0x842eb873f0c26))))) (q (q (q (q (w 0xefc07880db0222 0xb3c2ec87950896 0x6bc18983e9003a 0x1a4412280a50142) (w 0x7c04985790656 0xe62128c06f05a2 0x14bc000853708c6 0x174c39f8613095e)) (q (w 0x103453180210bae 0x9440c1815901be 0x91405280a1035e 0x176419587950d22) (w 0x742bc82d10896 0x67c037801f0126 0x1bc1484225844a 0xcac1178690848b))) (q (q (w 0x38fa128c22500de 0xc741888187154e 0x9142bc849b003a 0x165213fc06f033e) (w 0x36cc24b84410bae 0x98c12f8579078e 0x67c037801f0126 0xa2e1288245044a)) (q (w 0x9fc5f885710459 0x98c6d982470516 0xb44248825f044a 0x9142bc8487078e) (w 0x7c0498251033e 0xf1c6d9831100de 0x894128826304be 0x7e00f809300de)))) (q (q (q (w 0x20fc2e981291b61 0x7c12f82630622 0x21941f7857280df 0x173c49f88fe8253) (w 0x1fc08e8aed0022 0x6146868269012a 0x94c0af83930306 0x67e00f801d0126)) (q (w 0x47450b834f0021 0x9a404a853513da 0x741c98183030a 0x196425242258626) (w 0x15741a885590a6e 0x18f2116cc7b023e 0x4741885704d2 0x7c00e8021044e))) (q (q (w 0x22f4134803e848b 0x1c3439182451d22 0x8407d801f0e42 0x14dc2318129003a) (w 0x8b411283090276 0x1bc1888313033e 0x740b38329023e 0xd3c1a88514807f)) (q (w 0x612037c23f0a6a 0xc3c35e8969014a 0x4545f54129916a 0x237208ac0050252) (w 0x22d461d84751926 0x245408a86f901c2 0x16bc3b381290002 0x23aa0cfc01f04da)))))) (q (q (q (q (q (w 0x38448d819f0766 0x174c2ec81150df2 0x45400e8ba6822b 0x208ac30f0252) (w 0x6443e441298c5a 0x8961328bfc833f 0x8b641788fd12e1 0x8fe00e8a5905d1)) (q (w 0x91674882671d51 0x351c26e8a250aa5 0x36c46db807f062a 0x9a41228267107e) (w 0x91c2748c62848f 0x36c42dc8db7048a 0x7c1338269107e 0x318c1e98ac8848b))) (q (q (w 0x9140c2813b02be 0x36dc03f8db10b72 0x9161338269107e 0x2aec13b823d1535) (w 0x2246dc423d803e 0x3c411e42478232 0x1fc0c281870276 0x94618e8eac847b)) (q (w 0x213fcc0b0cb9 0x18bc000428b882e 0xaee30580008523 0x2165c6090001) (w 0x184400042d18c1a 0xba62a2800085bf 0xa4a179c9690001 0x18ac00042938bde)))) (q (q (q (w 0xc1600f864a8603 0x191a186c01f0c99 0x7c3244363803e 0xe6620a800086ff) (w 0x10921ddc5ef0841 0x107400043bf8bde 0xf4e20d8000878f 0x19a21f1c6050001)) (q (w 0x7c2f643e5803e 0x102600f866487d3 0x2206c01f0ccd 0x2bec000428d851a) (w 0x105e2f78548882b 0x220dc98d0001 0x2e8c000441d8dda 0x109600f868a8843))) (q (q (w 0x2225c01f0d5d 0x2f6c00044698c62 0x12962f7863a892f 0x19f2254c5ef17a1) (w 0x7c36744af803e 0x131e00f8d288967 0x1c3226ac01f0b5d 0x7c39044e9803e)) (q (w 0x14be00f87288a3f 0x22a2c01f1035 0x7c3a045498dd6 0x156e49280008aa7) (w 0x22aec5ef17dd 0x2d9400045698f4a 0x15e62f78bf08ae7 0x1a022c4c01f0f35))))) (q (q (w 0xdac000458f8bde 0x16462f785ba86d7 0x20a9c1530001 0x312c0004593989a) (w 0x85e10b80008b37 0x2155c5ef0555 0x17bc5f64287850e 0x16ee2f78ba68b5f)) (w 0x1d4225dc5ef0975 0x7c3c045c1803e 0x178600f87988bbb 0x2f1ca1f0001))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1982578),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(11,114861309292472126491418722),(13,103375480398456633684475911),(14,183),(15,129),(16,14362787926),(17,59485062437019639940397353020015870024),(18,11745337483),(21,14362001441),(24,1035927981531652239),(28,1094496220117393614),(29,68727262158939),(30,68010047157495888950247560),(31,623989789773319289327377948697),(32,576511335945879578),(36,64080595584950316809027729),(40,117570471080877648846643206),(41,316947410696243420819762790438),(44,1925166),(47,792727552393306248),(48,111611974221965),(52,344407132454283555350499974372117899067566),(54,4722911482202137485337),(55,9298172442926432616593),(56,11437526291493953937430),(61,66498447057536491931697290),(62,1139547611231650008),(65,454635022720153215127120197213664087130129),(67,9335079445721964363929),(73,1425454),(75,6494042137350181625991),(76,133605160050835),(79,7637744776267170939016),(90,1121514516393558169),(91,12987070831177367224352),(93,524948239031931009697326416012),(98,12618117929805699014681),(99,995394484165582994),(101,599233709661082659456545456166),(102,2028471242300489109506482273075206),(103,129205167079563),(104,8117522241875204046988),(106,1094495670428688586),(113,1099011914909573335),(114,126034796605192810220724249),(115,123709487775768),(118,1053937981860438159),(122,8634040080387332194393),(131,123315045831710486261522498),(134,37783396492986988307603485),(135,623984045235574551670631890976),(137,12550791307),(138,74961887160650264221007992),(140,8486322008206566809616),(141,1540279456911474758),(145,563016481056284760),(148,8486470661086043594866),(150,4722848400468722704410),(153,1499214),(155,5050921699992237396808295236829378),(156,1139547609016713330),(158,1094498968694907027),(159,2596396037224723877486126872838158),(161,11611021448),(163,128452205720740277076287535),(169,990912325082046578),(170,990912328102273181),(176,9003105611887026856083),(181,1094495120471548039),(182,3570021033118331778291167169560598),(185,995409330391179406),(187,15101255881),(188,995392285209403528),(189,11585037213481465929757),(191,7896026205001734037643),(202,8301827559072893902988),(205,16711491630),(207,45944568216195854193926161),(208,873792345753075846),(209,873796743799586950),(210,124804368777350),(211,8633733831765856927850),(212,871575679870109450537980854304),(213,14905419600110310195234),(214,9297996783847052902544),(215,873793445264703622),(216,873797843311214726),(223,107214464712872),(227,747783489994383614051980009510),(232,70372703944730),(233,67707778701016043375304728),(234,1000367381956234640780901908562),(235,1932160244524965910),(236,76170960720874311200276522),(237,1135043461982658740),(238,11693362448918108144847275701522611863064840290338),(239,623995230308496479277219315808),(240,9150593984536695742522),(241,55012618834602977764950150),(242,12765583798203610259485),(244,15772418192),(245,109412398879115155631464527),(246,9298140911124588765262),(247,833262149740863630),(248,927837190817448070),(249,846820506821127387566534443087),(250,9335174031210347634857),(254,38690238458685343916318775),(255,113259899002904),(259,968360241749172248),(264,76473745623115283454853234),(266,4722884447410435317786),(267,9187577556224219463794),(269,12765664862997775466522),(270,12483674283),(271,1053937981860438154),(272,8633913997743332073614),(273,128654538793098),(274,136900942962833),(275,12618090910408166268950),(276,1414190210337841178),(277,15680218877804174196748),(278,4665206776114060220146751226658822),(281,918831641232777354),(285,950361788171845811),(286,517946396431998991),(287,113648177664781276815753270),(290,623992509561148417973651103759),(291,69520835506133846053937167),(292,4722852930459380867114),(293,91277847339953085911261201),(295,1117016417008984216),(296,7600873793470283235361),(298,68727597850731),(300,1017933926738837618),(301,927821796849270801),(318,75264118786712700272099528),(319,108208048306936699987476518),(320,14020088512500382474269),(321,614087780985137541250898649135),(322,106390195037559124419862560),(323,1121520564580032626),(324,1753174),(325,120410953375858),(326,102816350888050),(327,837769598330101906),(328,136905640812658),(329,819754100241612915),(330,601709588411321238805166506118),(334,136904701575337),(335,12550545547),(336,1414189110826254383),(338,1117016417008943256),(339,1540347076943732758),(341,76171514150217021142925427),(349,134155586650226),(352,102814740168732),(353,55616786497414924738887814),(354,145657470238023674397888280710453490106374),(355,1121522765885251784),(356,10268778631),(357,134155586912370),(358,1008919576027676806),(360,134154512908402),(361,995415378242396298),(365,40380067307745012927016967075641491650),(366,9298249010711395762232),(367,1099002567986659442),(368,74961665921321318558793817),(369,1139547611231117459),(370,9187491955392149520529),(371,11745435801),(372,129208120270962),(373,108203325485547936780312655),(377,7158178972145177116786),(379,15369617505),(384,139104933027954),(386,1693419988130136120),(389,12550758542),(390,1693419987324829752),(396,113262181089338),(406,1116995522328051832),(415,14794739153262386675778),(428,8633783371911648034922),(429,15827788350986566361114),(430,13208337187768711700553),(431,102266997989527),(433,1693419988130267224),(434,4243215040154100424746),(436,126453501706319),(437,8080646800015688802418),(443,963883583378350214),(444,1035941177416278150),(445,12987070831177165439005),(447,1693419988130267192),(451,15101255833),(452,9150292205975515480184),(455,118207634554904),(457,7896134300738774040720),(458,1139547610225057986),(460,120410819158130),(462,12175256455500821782538),(463,13356005718149586182223),(467,1053963273782313099),(472,9335174026259458310258),(473,8634062630277010899082),(474,1053962173263995018),(476,1486237360290619402),(477,963886882650996851),(479,981902380672106611),(480,97863179329587),(482,12618090910408166268998),(483,120410684416114),(489,118211661160562),(492,1504245711217672206),(497,134704335839346),(498,208915598770268),(500,202317388120112),(505,113259899387928),(512,262473514573395310948597170186),(515,1135041812513890484),(516,208915598835820),(517,916177787583101432530488442964),(518,208915598835804),(519,12470512453668838203410),(520,1094492921246458006),(521,118211795427475),(522,986406529451376754),(523,15436898419),(525,1017928977057505394),(526,1017933926604423282),(527,981902380739747986),(528,9298276030116244635762),(529,203417369329699),(530,30790016974870),(538,1135041812513841332),(542,828755250638954631),(543,1139534415615557660),(544,136905507012789),(545,878300894927724689),(547,316942875637783676450943328282),(548,1204366),(549,544983387359035417),(550,1540279456911474710),(551,1540279456911376406),(552,1540278906820018198),(553,15101288653),(555,126458401448087),(562,9187491955391813787788),(563,8486484144393913065499),(564,1139539363686424690),(569,124258908258418),(570,111829881547431942942285874),(571,139103322202307),(573,133605830647955),(576,9187505488733838868674),(577,8634112156672665083962),(584,9187505493132019597506),(586,8929206034605582499975),(587,623996741871657937073956601970),(590,123159128227894),(591,1035907085977919535),(593,1117015867454570648),(594,9335169523761758765171),(595,1585320401323098144),(596,8043753311868605218931),(599,413),(600,1121530463070650568),(601,66528238829624),(602,1558296054712582170),(603,1558295504352788506),(605,121510196109427),(606,1089990971020664967),(609,8117553796209653702795),(611,432),(618,420),(619,122407429003680743806222365),(621,12766160267753147719706),(625,122408351372412926619615298),(628,416),(630,2515266406971510306941989988876316),(635,9335079443522806939842),(636,576519580135317530),(638,139102919409821),(639,7158178969948368552070),(640,8412728729037172129949),(642,14497112150),(644,9335079443521531822237),(646,74961702819315815055524008),(647,123159128260666),(648,1135030266232520860),(649,13892763787),(652,8929210537654111821963),(653,12618009843415447429145),(654,8264848490437457002592),(655,428),(656,12765628834750780792858),(657,316947410622438421332469669935),(659,1116978477884399644),(663,424),(671,194620672491619),(672,194621209362531),(673,194621209395299),(674,481935743771099215),(675,2089335797133173826439968242941962),(676,124259646742642),(677,14698537099),(681,940939013525403965817992208413),(685,986407080079966322),(686,8117553798412569755763),(691,1121521666642108610),(692,9003029041347177382002),(694,1878064270491967514),(695,113809789468807),(696,14698274955),(697,986399381619105906),(698,109417084888092659004588074),(699,1135035763991093344),(700,8670983144970533838963),(701,15436898511),(705,118203473354823),(707,2454431560583041301546289728946210),(708,4243215057748501389391),(711,9335169523761758806131),(712,9187460451637516640371),(713,68312389450507019835555954),(714,128108541313192),(715,136355080052904),(717,1017933926738862194),(718,7708172342585058639872490431930394),(719,316944992623153177490748727310),(724,1441849),(725,113259362131984),(727,6899902032168378056819),(729,916113412467674390415538610231),(733,6899902034917157068915),(736,414381198463688733),(737,107212048482320),(739,15772459105),(740,136904567431383),(741,130307833036972),(742,138554371571884),(750,517972787932479526),(752,63779392733266),(753,1139547610090455154),(754,7158097893059105800330),(761,7261716727097430492021553269260367),(766,576524531696025650),(769,8966113033551817031834),(771,14497276099),(775,13624361099),(782,136904768422069),(783,6125867125761287662362824324538382),(787,13724936101522781667380),(788,921139219441970303187357958226),(794,1139547610359202005),(795,1026922431410020487),(796,136903694917813),(798,138552290705532),(799,1135043461982617780),(801,940945655755223054158175608880),(808,1058466323519676623),(810,13355929156955920621615),(817,1013429227600052344),(822,8486466127797655748697),(824,74961001559282895781855264),(825,563016481593032760),(828,563003285641101341),(833,47153715432770366409023521),(834,76472970819354333613318338),(835,2312442300355490579888528234397714),(836,14942159955973048975366),(838,15089733908562725388294),(839,15089887040847405711394),(841,76171477234211975232454808),(842,16711876777),(843,38689426612764127604891659),(844,3547451),(845,576519580135342127),(846,14315123789751604543522),(847,1026944423790395545),(850,1094495120471548054),(851,126458870415439),(852,3514649),(856,12765664863547799822362),(857,3350817),(858,576487143736950822),(859,3187043),(860,128656686055530),(861,103367400792108542871592982),(862,11745312907),(863,1135043461982617785),(864,1711436585662947419),(865,11437373171306787553299),(866,14942313105852063088706),(867,16711983320),(868,8965694149300729634845),(872,3547439),(873,557111707916879804651281252408),(876,1035908187906162790),(878,102266796662930),(883,3547447),(884,14429593735),(890,76171477058551796274004120),(891,702641815480746012),(892,1116972981198831736),(894,1053922586415644778),(895,14429667463),(896,118209245290641),(897,1117015867454570701),(898,15052993570294320398402),(900,3187019),(901,7600743172038122463310),(905,3481935),(906,3514703),(909,120960977617083),(913,3514711),(918,9335034388280784339082),(919,3514715),(921,118207567044679),(922,15705358563),(925,8634112154473641828406),(926,3514721),(929,16645005533),(932,7526974223339490459784),(933,1950085030084952078),(935,113809252540462),(937,3416427),(938,8412728729038447247554),(939,601708682971479263127449272524),(942,118761685901447),(943,94909310753744476157894682),(944,3481969),(945,563003285842886688),(946,309521584144417456451582492706),(947,3449203),(948,1630371791766110250),(952,8634112112688173015079),(953,1008927827197239452),(955,963870386017124486),(956,8412692696941886718105),(957,123709555318987),(958,12765561280206010277917),(959,76171477058551796005568664),(961,6862873421734660751393),(962,1414180314733232157),(964,133603750527158),(966,14430101639),(968,1103501219409182857),(969,91277847448039477437923375),(971,1693419988130259032),(974,623992508675308320791091077146),(977,856730678146176996341057290266),(979,66527366414392),(982,9298140883638609731611),(985,1089987120515678387),(988,810742502202146832),(1003,11745239063),(1013,15101173917),(1014,66528238952536),(1029,576529479565672540),(1030,13872496542762679066649),(1032,579423645832091459789945266202),(1034,837749804301860922),(1035,8966135553199758000274),(1036,68727597850716),(1039,73448811159008440918695962),(1040,91282533294879697443012622),(1041,14698127495),(1042,981864992377716826),(1044,1008905283852796000),(1046,118211594494102),(1048,3473533),(1050,138555110105300),(1052,963870386151424146),(1053,14020579458187220713562),(1055,1135006073687965820),(1057,11437373169657520111641),(1059,8633760840166997958711),(1060,837748699420827695),(1062,747786514375139103323181146126),(1063,68726658187306),(1064,68727262240860),(1065,927841585306451985),(1066,118761685377159),(1069,1135030265225281660),(1070,1008886590141939791),(1088,138553499172988),(1128,12765561280205473407005),(1135,4722830402015615115286),(1171,1008901983707070513),(1172,136353267253345),(1173,136354475917432),(1174,196819561537571),(1175,113812742193227),(1177,1117019166458323040),(1178,9150621011629736509529),(1179,3449209),(1180,120410617782426),(1182,1657391190573965353),(1183,4722830383871055749134),(1185,576514084724908058),(1186,871584748658466996424765308960),(1187,4722830383870988599310),(1188,126453501706337),(1189,16711540905),(1190,3481959),(1191,576523978181894170),(1192,1008926723457204320),(1194,21270163250965454466994218359836917792),(1195,100065222598710),(1196,128652524994657),(1199,6937153602761000305435512970862614),(1200,576527279736946744),(1201,13892788359),(1202,15369437304),(1203,11142315338119512449038),(1205,5111746643766496111482519551737903),(1206,2170465435547780508135207559380998),(1207,8389484636),(1208,2028466290842674116885172300431366),(1209,127008090284167),(1210,16980386011),(1212,15101141145),(1213,16711950489),(1214,14429659278),(1215,14429667481),(1216,113261912268854),(1217,84672663699510),(1218,13892968602),(1219,819741453911638070),(1220,1013428123927216264),(1221,819733752497750062),(1223,125909182128248),(1224,3449143),(1225,1090000314990772363),(1227,819741454247182390),(1228,3416379),(1229,927840490560397390),(1230,1134987379708313724),(1231,1008886590141939808),(1232,837755852756664378),(1233,1135009372759793820),(1234,1135009373028253852),(1235,53332488683552),(1236,62265435778921918492278872),(1237,599233709255209296722970951818),(1238,1139536065151385753),(1239,9335079445721964413122),(1240,14429839495),(1242,14429569159),(1243,3481903),(1244,11437499272096421175334),(1245,8264798949191549976654),(1246,15369625702),(1247,29922832695026112912244742),(1248,123157047533664),(1249,968380584526274698),(1250,563016481593196636),(1251,1932092074401251350),(1252,8633918497494601515146),(1253,64080595611984007657504902),(1254,1932092624492707862),(1255,4612095886679368613917),(1258,1058466322848080019),(1260,3449175),(1261,8389558379),(1262,126458871267430),(1263,819735405792378934),(1264,1121522761589727334),(1266,1044962122310926407),(1267,1053958323832209555),(1268,1121529363223478456),(1270,1843413),(1271,9150593984536427307062),(1272,3416445),(1274,13892796555),(1275,13893066891),(1276,113813010628679),(1277,963869287847886934),(1278,6899902018972895789110),(1279,14315123807345938333762),(1280,10336018579),(1281,12550611091),(1282,20771641895412268587960340550068264994),(1283,16309330098),(1284,120409073827982),(1285,13208413748961638735910),(1286,78624410157102),(1287,563003285842837578),(1288,102814740168794),(1289,96217603448967),(1290,14430003350),(1292,61661710828964941218791560),(1293,576519582752784426),(1296,14698602643),(1297,3416411),(1299,1896072624640409638),(1303,8080376546100734115868),(1304,221199),(1305,123708951314577),(1306,1035945575462789254),(1307,954862087452139666),(1308,16442695787),(1309,76171477315281166639186055),(1310,8486484121853924925523),(1312,1612355193964904486),(1313,623989789920668042692085776523),(1315,927821796849270862),(1316,8634112177563386011744),(1317,14020088512500852416604),(1319,73450766959788302542676150),(1321,1013428126947156118),(1322,1135030266030686301),(1323,9150679559528901173402),(1324,1116994424628682904),(1325,109412398843077560908603439),(1327,100065222451254),(1328,8486484158686758821927),(1329,1121520016703504534),(1330,14429692051),(1331,1135009373095297180),(1332,113261912653878),(1335,3121529),(1336,8486470663288824971407),(1339,13893197963),(1341,37783396502000237560561704),(1343,120956816359563),(1346,11142315338119445266446),(1347,55617118538808251510825103),(1348,76169484810177539709419654),(1351,14351864145614343323654),(1353,14698127502),(1355,13651153631026661179442),(1358,120410684416142),(1361,74962366929137810527404178),(1362,9150548933144977547322),(1363,963870386017198219),(1365,13208332681418425950255),(1367,8634067138824709456076),(1368,13892763783),(1370,128657558978707),(1372,138554371711148),(1374,13651108582383788974135),(1375,11476877451),(1376,4237642543515028428393852107909265964690407458),(1377,9150269686871960772624),(1378,819754099772031030),(1379,3481963),(1381,3506301),(1382,139104060407989),(1383,1414193508872806426),(1384,109411771653779054783848495),(1385,7932780074412939157537),(1387,8634004047191259602959),(1388,8486511163792654278743),(1389,11142297321521979711502),(1390,14698438810),(1391,8486511180284925698087),(1392,1058466323049701515),(1393,199027308986435),(1396,1053962719596781674),(1397,9335174031210347692209),(1398,8634062628076712738963),(1399,123157516771382),(1400,8670992152169519997106),(1401,542264285573855104046893105174),(1402,76170591763440750052737057),(1404,1612355193965133894),(1406,3449191),(1407,7505090787060779112545627602010162),(1408,68917073748282960992985282),(1409,963883580156289113),(1410,1630371791766306890),(1411,120410952851598),(1414,968389382498336903),(1415,12349464721),(1416,2028466291749516073565333873770506),(1420,113643749955257344492765209),(1421,7933050325029493072014),(1423,2028404386284037923462673126735878),(1424,1026944424528675010),(1428,113813010702471),(1429,1139547611231699154),(1430,113813011087505),(1431,1035935120370294823),(1433,8412728726838417309849),(1434,981886983818403975),(1435,1507377),(1436,16711950551),(1437,114857251031329094979526763),(1439,1482928),(1440,12148129936),(1441,13892763793),(1442,8597218685024632193230),(1443,1121529913046376658),(1444,123709488259223),(1445,873791246241448070),(1446,10335953035),(1447,14020660531782042222670),(1449,12349415569),(1450,73450766964296300485075094),(1451,8264843959346414444571),(1453,842273196279382070),(1456,819733753772818478),(1457,15100256345),(1459,113809789468811),(1460,1950088878576943126),(1463,104580384913433786791354394),(1464,100065155489846),(1470,66196621656182437750923407),(1472,136904298954967),(1476,12175256455500821782571),(1480,1058469622188753101),(1481,7379494858986439647366),(1482,1843289),(1483,1843293),(1484,1040450275608510671),(1485,1121520016971981005),(1486,8929215044004330725581),(1492,1414162722278776874),(1493,1228827),(1494,1228939),(1497,309517956149306867213540851746),(1498,101166748074128),(1500,1139544861848600780),(1507,9150404798711757217846),(1508,118761685926041),(1509,10066550799),(1510,1089990971155439762),(1511,14020102025498824892508),(1515,309521583849251543470790049826),(1516,123157517303862),(1518,11812544665),(1519,5132063721434125112150308842307734),(1522,120410617757883),(1529,1026944424797028505),(1530,13208337187768711635019),(1533,11342651537),(1534,16711549081),(1539,9187505493132153921730),(1540,96216999379080),(1546,13097638680886774136866),(1547,13892796561),(1548,13892722715),(1551,981904030141407378),(1552,120958493655094),(1555,100066833702966),(1558,102816552386614),(1559,101716369547318),(1561,14429937811),(1564,8265109701964690702432),(1565,873796744135131270),(1566,8966135548799832473746),(1567,14020102025498824892461),(1570,8486470663288824971398),(1571,123154966773839),(1576,10537255051),(1577,981902926401323098),(1578,13825605729),(1581,123159127916623),(1584,128655344099466),(1585,837768498281513018),(1586,120409074057386),(1587,11745280135),(1588,11745304711),(1589,14698094739),(1590,927821796849270881),(1592,873797845257437327),(1594,995415378779332754),(1597,1135030815786868892),(1598,1008891537675518010),(1599,102264245854266),(1600,6641602578040726118458),(1603,6862891440531216744481),(1604,1099011912761753775),(1605,119860592648282),(1606,9150287705671201398812),(1610,8264979100320718872634),(1611,282281160255261575416230772770),(1612,1139536065151557826),(1613,1026944424528593053),(1615,55919534564749182701256838),(1616,96217066496016),(1617,968374534997622918),(1618,1121521663957368967),(1623,9298248963432396005392),(1625,96766755143815),(1627,123155504037912),(1628,2028466291749516073564784185065478),(1630,927825092631789585),(1631,6789199049178161004692),(1634,7896026203352466604166),(1635,128652524994639),(1638,15034073232),(1639,1135028616763613340),(1641,15369109583),(1642,15369617552),(1643,16711549097),(1646,1657391190574424112),(1647,1896078671618916402),(1649,990912328639144093),(1651,9150422813659485626426),(1652,9150548930945954291766),(1656,1117015867252736089),(1657,84122774093878),(1662,7896134288640320413774),(1666,8634085150470546735193),(1668,13826023521),(1669,9298167934925336166493),(1670,819754100107386934),(1671,15101288605),(1672,8412728729036769173657),(1673,208915598762076),(1674,10268844167),(1676,9298276039463032750258),(1678,13208386729564038815782),(1682,1121521666641985730),(1683,108202698242195238399959087),(1686,9298194954321929101383),(1695,126457662455825),(1697,136349106503759),(1698,136353267449976),(1699,810742502202245148),(1700,927821797251956870),(1702,11745280145),(1703,1711436585058918429),(1706,465523393786755840861655188370248951742470),(1708,123157047541856),(1710,1117021365884239977),(1712,1116991675178483832),(1719,13355924648408021327914),(1722,68917073748281861346967709),(1726,76171477310752275358351477),(1729,124806650757288),(1734,9150404784419448447030),(1740,103367622207080622914215958),(1746,1135044011537260713),(1747,1121530463204958380),(1748,11437499272096421175318),(1750,12765583798204147130397),(1751,810742502202212376),(1752,1053941280395296874),(1753,1026919682631098536),(1755,927840490828922958),(1756,8486430115490425069607),(1757,15975362285431414972430),(1760,16980418618),(1762,8633913996085943459883),(1763,67707889381477186628796509),(1764,564568365803622983227350941789),(1765,1008905284121591904),(1766,47153494062834282639663137),(1767,564555065922452715531917860897),(1768,702645114417979425),(1769,54408008319310178454085665),(1771,1035926881885814886),(1772,9150620988537844391975),(1773,8966144560948835467414),(1774,139103322177693),(1779,13356005718149585920047),(1781,138555110088899),(1783,247607957310063223079140941863),(1786,113812004118673),(1787,10537345171),(1789,11745312913),(1790,1914089222441812010),(1792,10537279627),(1795,1026944423119003801),(1800,208922309795947),(1803,136905506881717),(1804,70372704010266),(1809,16980385949),(1812,4422095188154644224748008728879250),(1813,11437526291494759424041),(1820,1121521666641903773),(1821,76170370235846239772393504),(1822,1855606749924368499),(1823,981886983818297482),(1824,8043618171440365453455),(1826,128656685744225),(1827,108202661326189092844003375),(1828,9187573052623585460403),(1832,15369650290),(1835,123314123386407213708361757),(1837,8043708243427744768027),(1839,1693423836756484184),(1843,13208332681419566997542),(1844,1053955570891857998),(1845,13892821131),(1846,113262180704314),(1847,111829881506892948957519927),(1848,122407096840672632358789126),(1849,113813011087375),(1851,584378731273512068515273982090),(1852,108203104088588605979025455),(1854,108203325431493744524714031),(1855,16980402344),(1856,139104865288312),(1857,73450656238788712510881960),(1861,99517682008208),(1862,927820693310414895),(1864,981883686357368922),(1865,9150512885652569923662),(1871,9298086840441269624910),(1872,16711491729),(1874,927840490828922977),(1877,91281943089141334170525734),(1878,7600761203479598972961),(1880,927827295346630689),(1890,981886983818363026),(1891,9150593986187239162008),(1892,1094495120403849351),(1894,1040450275608486038),(1897,6493952051612128206984),(1898,8265123232005697019962),(1899,138548129792097),(1908,7896044216647773003834),(1917,878300895263424657),(1919,14698029195)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577735 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32ba2f3cc890001 0x346400045eb8bde 0x5ae0b580008bdb 0x35f2071c0e30001) (w 0x37ac00045f78bde 0x180600f8b188bf3 0x202a302c5ef1b49 0x30f40004609803e)) (q (w 0x183600f8e188c17 0x184600f881f0001 0x101a309cddb0001 0x7c2ce44078bde) (w 0x186600f869a8b3b 0x2310caeb0001 0x7c35a4625902e 0x18b600f8e5e8c57))) (q (q (w 0x250a317c01f127d 0x7c0e84631803e 0x148e00f852283a3 0x253a319c01f1289) (w 0x7c4aa463b803e 0xb762f782dc8c8f 0x1b4a16dc2db0001 0x7c4b04649803e)) (q (w 0x19365ef80008c97 0x1462327c01f1351 0x17bc25e45198bde 0x12562f78494897b) (w 0x223dc47b0001 0x7c4a340398072 0x35606a80008cb7 0x10232ec7570001)))) (q (q (q (w 0x1e240004041803e 0x26604c80008ccb 0x199e000801f0d91 0x2334ce490001) (w 0x7d40004295852a 0x85600f821483eb 0x2337c5ef1355 0x7c30f46759d06)) (q (w 0x19de2f789e88c3f 0x233dcb2b0001 0x17bc21a467d9c2e 0x19fe00f88de886b) (w 0x286a220c4410001 0x7c1244681803e 0x1a2e2f789928493 0xa12348c5ef1739))) (q (q (w 0x7c5794285803e 0x1a862f78afe8d37 0x32a355c5ef1799 0x2065c01f0bde) (w 0x77c00046ad96aa 0x7c08741df803e 0x17f600f85fc821f 0x30fa357ca070001)) (q (w 0x2d1c00046b5803e 0xb8e17180008d93 0x2338c01f0ce1 0x7c09646038c06) (w 0x1b3600f8bce825b 0x2036c01f00d9 0x584000413d827a 0x1a62f7806882c3))))) (q (q (q (q (w 0x5b234bc01f0d2d 0x7c27c416d803e 0x111e00f844689f3 0x2042367caa30001) (w 0x4dc00046d3803e 0x167e00f859e826f 0x203ec07d0001 0x104400046a58d4a)) (q (w 0x4fe00f813e8823 0x22f7c5ef0f65 0x293c00046d59476 0x1b6e52b80008daf) (w 0x772000cec90001 0x7c02941dd803e 0x190e00f864280a7 0x6a20fec01f03f9))) (q (q (w 0x264426a401f803e 0x2a46198d488353 0x26c40c28dfb0142 0x13741ad851e8153) (w 0xd6c18b899c86b7 0x1bf450882c10276 0x56c2ec8a470ba6 0x2a605481571362)) (q (w 0x277a370c28b0765 0x167418146e39946 0x33322cec14509ba 0x9dc21246eb8e02) (w 0x14bc29e8dfc8ddb 0x238423588ea8ddf 0x21fc12488828de3 0x1bce4f883e48493)))) (q (q (q (w 0x1bee44685dd1115 0xa82383cac70a5d 0x9ce263869904e6 0xa22386c5811a39) (w 0x39e442f471788c2 0x147238ec88d1116 0x9dc096451d8dd2 0x380437489de8e3f)) (q (w 0x33cc4c3472194ca 0x12ca392ce011a2a 0x1cae16887298c2a 0xfb44cb86e90f51) (w 0x269a398c86b0ee6 0x5443f7873f831a 0x123443587cd0e62 0x121623184cb090a))) (q (q (w 0x21dc398c81910f1 0x132c24385030e83 0x21bc4318353093a 0x121425d845d0872) (w 0x121625d886508ba 0x206443c897515dd 0x1214010821510d2 0x21dc26588650276)) (q (w 0x1a145998e28890b 0xfac43584f30a06 0x218c432848501ae 0x175422b448590de) (w 0x1fb222bc17d02e6 0x21a40208af90be2 0x21bc1aa838509ee 0x21dc23184cb10c6)))))) (q (q (q (q (q (w 0x13de43884d515fa 0x56443482150e2d 0x144c0b980a713be 0x115c25d813b0996) (w 0x26bc1b8870282e7 0x5cc1c284f706a6 0x21bc431813b090a 0x21dc40c88790872)) (q (w 0x51410a41738996 0x6344c187cc86e3 0x21e4342886b134e 0x21bc43b81731032) (w 0x111423184cb10c6 0x1cfc43541738fde 0xe1624784870f9a 0x1fbc23184cb02e6))) (q (q (w 0x10e633c887882e7 0x1fbc23184cb0709 0x12160c68678870b 0xe1443b83170e61) (w 0xc5c21c43858996 0x121c3e6886b031a 0x10e63f78463091e 0xfac27bc5d510c9)) (q (w 0xe161c285348a07 0x144e3f784e71031 0xc5c43c45f190ee 0x10e41c2886b0be2) (w 0x5ce29a8173070b 0x2fd221cc3471d8d 0x82c30d83b90b0e 0x1bbc20585a10426)))) (q (q (q (w 0x2bf440788710e76 0x14bc56384d50ece 0x27fc384833f0e32 0x140c2cc886110da) (w 0x26021dcc37d088a 0xee4439840b8ba2 0x2ee432889808773 0x10e41dc83530876)) (q (w 0x1384434858f0b6e 0x21e426584d309ca 0x21bc43b8485134e 0xe1442f846310c6) (w 0x5cc435818d023e 0xfec31443b98fde 0x175426080690e76 0xcfc1d085d90eda))) (q (q (w 0x21a41f583f510ca 0x21e426584d309c2 0x135424289a70ece 0xe14231886110da) (w 0x1fbc0b9886b031a 0xee424083b70c82 0x25f2034c86f10c6 0x21ac03487cd16e2)) (q (w 0xc405d406982e6 0x2b146868201013e 0x129456685d50ca6 0xe2c3c885cb00c2) (w 0x21bc5dc843b06a6 0x10ec2ae832310c6 0x1ea434885d11772 0x132c1f583f910ca))))) (q (q (q (q (w 0x1a43f784d310d2 0x1862eb80928063 0x27e6358eff13bd 0x63c3e687a91a2a) (w 0x269c0b9c18d0177 0x80601887ef08c6 0x21a41b8831710bd 0x843f780310402)) (q (w 0x2e5c1b8403180d2 0x1fbc434831710be 0xc443580690042 0xc6018886b12ea) (w 0x21a44378863180d 0x118c28f8723044e 0x19e2100c0690042 0x80443584850176))) (q (q (w 0x1fbc231822710d2 0xc443c851f0e46 0x127205dc0690042 0x63c3d482019686) (w 0x1fbc231886b0cf2 0x2eac10a438590f2 0x114c43484dd0717 0x2ec07883850922)) (q (w 0x21e43f7886310de 0x1a603480210062 0x1a443b84af1c79 0x21e205dc03110f2) (w 0x1a443b80310a26 0xc405d886a8063 0x1a64ec84d48063 0x38e43a040bb844e)))) (q (q (q (w 0x21bc29a84cb0a0e 0x309a113c03110c6 0x63443543859d42 0x21bc28489af0fde) (w 0xc943f743b990c6 0x2b1221dc18d0873 0x1ea41918049063e 0x21ac28387ef0316)) (q (w 0xee41a383490876 0x34321dcc8630f9a 0xc8c617832b063e 0x63c043886a8877) (w 0x218c437843b0f52 0x33ca043c4390772 0x6060c080b900e6 0x30821dcc53b05bd))) (q (q (w 0x21c3f78439831a 0x10ee192843b0f9a 0xc943f7818f1841 0x21e043843b0f52) (w 0x30b442f85530ccd 0x63c3d48c2f16a6 0x1e1c435818d0f9a 0x1a6428f872f095e)) (q (w 0x10ee0438879098e 0x217c1e6839103c9 0x10ec03c8313046e 0x63c3d4851f0e5e) (w 0x345404f886910d6 0x6343e6818f0f52 0x1e63f7853510d6 0x30bc0a1812b0401))))))) (q (q (q (q (q (q (w 0x99c21d42018656 0x27c43487ef0402 0x1f3204fc5351a2a 0x27e3f7809f0872) (w 0x1f344358b330a65 0x27c3d4818b031e 0x1e43f7886310de 0x21ac0b9851080f3)) (q (w 0x27e3f78079010e 0x4be195812f0181 0x21dc3c381070819 0x219429b849b095e) (w 0x2fcc0c9806f0d66 0x21bc430886d023e 0x132c043887910c6 0x2b404f852500f2))) (q (q (w 0x5142e7879c815b 0x1104420885f0b2a 0x9a46868265007e 0x21a41a387cd0996) (w 0x14dc1138039049e 0x21c03c84f100de 0xfe3f7809f015a 0x93c01f8cd708c9)) (q (w 0x14dc03782270072 0x1e404384f10796 0x349201fc0ad013e 0xfc04f886310de) (w 0x21c4f68514820f 0x47e01f809f00f2 0xbe408f84ef0091 0xcac59f810714b2)))) (q (q (q (w 0x2b404f807910c6 0x281443840ad807e 0x125c12183e5081a 0x12bc55a89b70f0e) (w 0x21bc430880f1062 0x21dc40c83c704a6 0x277c04e808710f2 0xe3405c807f012a)) (q (w 0x3bfc1be85370466 0x21bc08f875509de 0x27c03c84cb10c6 0x2b41328841007e) (w 0x218c437803f1a4a 0x173c439403f813e 0x219433f835b10e2 0x21a429b845708c6))) (q (q (w 0x3c4679813b02ba 0x25f40c381850042 0x62c3e6808710f2 0x1e404f803f0f52) (w 0x2c4422740ad8fde 0x7c443280f1089a 0xc02780a30142 0x1d7a083c80f10da)) (q (w 0x262c4b18b5b0ba2 0x60c09d83ef10ca 0x1c8c34c810719e6 0x21a4010851f098e) (w 0xedc27884630912 0x218c437869f0a6e 0xfc3d4818b0f9a 0x2b43f78079013e))))) (q (q (q (q (w 0x1e668680c0807f 0x60204fccf30261 0x2e4039809f02de 0x2544ef4073807e) (w 0x23c04f40ad811e 0x3ac05640c180e6 0x1ce01f80730182 0x30bc03a82ed00f1)) (q (w 0x2802039c073007e 0x10c01f80ad132e 0x265c0c2407580e6 0x1d40398043007e) (w 0x29fc0fb809e8087 0x1ce01f8c2717ba 0xfc0398321185d 0x265c4fa89de80e7))) (q (q (w 0xfc6fb807592c6 0x1cc688886b10a6 0x1ea44378863007e 0x10c52f40738086) (w 0xfbc432404390ca 0x3ac03a804280f3 0xb42021c03f00e6 0x34340bc407384da)) (q (w 0x21bc29a8501071a 0xf9203ac03f10c6 0x12bc25987650f0e 0x203c265850106fa) (w 0x21e4431886f10c2 0x79c231803f010e 0xb3c66b853510ee 0x27e01f832b184e)))) (q (q (q (w 0x259c26586f30d95 0x21e42dc80b10a6a 0x1d941f440ad810e 0x160425783f70eb6) (w 0x21cc2e788710fda 0x98c42f8841015a 0x21dc613831503ce 0xfc2318861101e)) (q (w 0x27c129808710f2 0x21bc71c80750f52 0x1d629b803f10c6 0x1d9404fc52b07c9) (w 0x192c25987870b16 0x21e4430880f095e 0xb3c43b872119e2 0xe1461381e70656))) (q (q (w 0x21ac0c887a91a1a 0xfc02187cd00ea 0xfec1654043810e 0x21e113853680eb) (w 0xfe021831d007d 0x25c41ec8bcb0969 0xff420280f101f2 0x21b40f983610cfe)) (q (w 0x1c8c38a87cd101e 0x10e438851f0e5e 0x10c056c5d110c9 0x10e0108ce90b9e) (w 0x21e4021896f10e5 0xdf427a88690a0e 0x38e429a84cb054a 0x21bc4318e071936)))))) (q (q (q (q (q (w 0x30627a80388087 0x18ba075c94d0a5d 0x1e4c47940f98112 0x3ae0758564820f) (w 0x23aa08fcb5711c1 0x1a1a0b7c807028a 0xae415e80c90536 0xbb4178800c8193)) (q (w 0x5e62e8803882e7 0x30e20c0c7831109 0x62c3ec41938222 0x18320f3c7b50ff2) (w 0x60c0f8c2770276 0x80613485a883ef 0x267a119c31f1b95 0xae63748eff1442))) (q (q (w 0x1fea1c2c5cf1889 0x37443db87db0316 0x1ee40c78d46881b 0x1fc40c787aa8873) (w 0x114e19184388877 0x96423d80d90c25 0x12043a144658b26 0x1cd443780e310c6)) (q (w 0x124614584c51272 0x21ac2798d250841 0x12441b5886507d6 0x1074262893906a6) (w 0x21bc39a828b10c6 0x1194145871a86d7 0x2b841b5449190de 0x12040b5865d13be)))) (q (q (q (w 0xa3414588631272 0xdae437846504b2 0x125e437815f08c9 0x125c2a4836b0db5) (w 0xb6c577436b8922 0xdbc1ba88650e6a 0x21bc4318461161a 0xdbe08b836b0516)) (q (w 0x1ac1b7815913bd 0x1ae14580d5098a 0x2bba039c61500e5 0x218c437806b1602) (w 0x4440d2436f90ca 0xdbc2ea857a8923 0x2e642bd436f86d6 0x125e1b7836b0516))) (q (q (w 0x5ac06b815d13bd 0x1242252c36f0d4a 0xdac2528415075e 0x5ae1b786a502d6) (w 0x1d5443584971301 0x156c1b5873506da 0x218c035886f06de 0x1bbc438406b82d6)) (q (w 0x21cc6e285d50b72 0x55443c88410ba2 0x5561d0803109f6 0x1bbc2d082130739) (w 0x217c2ea88710e76 0xc41a9843119c6 0x174443985b90956 0x1d4c265886f10c6))))) (q (q (q (q (w 0xfd44ff870909d2 0xfc4d383bd09be 0x89c43583cf08c6 0x16820b5c86110da) (w 0x21c439d86ef1712 0x27fc38485b910e6 0x2184436837d0baa 0x17440b5887310ca)) (q (w 0x13a43a983bd10ca 0x1d8c43489a709be 0xfc231822710d6 0x5ae113886b07d6) (w 0x13dc109c22715dd 0x2b610980ac86d7 0xdb61ff842f0bc1 0x13b4362840303a9))) (q (q (w 0xfd4056873b06da 0xc40b3886110da 0x118c01f89a7077a 0x13543b3822710d6) (w 0x218c24080210c82 0x2b61b5816b10de 0x161a0b5c38306b9 0x17ec1b182990d6a)) (q (w 0x5ac2768d8d0ce6 0x21b4438873b06da 0xc40b38861101e 0x118c01f89a7077a) (w 0x2bf449b822710d6 0x13a44f884d50ece 0x21aa0b5c87310ee 0xc9401841d58a06)))) (q (q (q (w 0x89c435876310f2 0xa6601f846310d2 0xf3c27b85d102d5 0x5ae05682990956) (w 0x21941f687250f51 0x218c3bc802102d6 0xc4113886b10de 0x115426186e282d7)) (q (w 0x299454981831046 0x132c0a8816b0946 0xfc23189a7015a 0xa64113886b0062) (w 0xdac39d8680815b 0xe441d188731b8a 0x1bba0b5c841015a 0x16dc2e288731b8a))) (q (q (w 0x5ac2ea83cd10e2 0x1ea403b821310ca 0x21e4018850b07f2 0x89c43580ad1082) (w 0x1de01888790636 0x198405681551301 0xfc03b876310d2 0x1de113886b08c6)) (q (w 0x299437141559362 0x1dc0188155004a 0x33cc4cb818882ab 0x12840128c6916c2) (w 0x89c435803102aa 0x8e4056834d068e 0xb64339402580ee 0x2ec47688eb0063)))))))) (q (q (q (q (q (q (q (w 0xad42fe407781f6 0x100c05d86170ce6 0x1f343ec87e90fce 0x5563b384d4815b) (w 0x4c20b5c15b0b75 0x100c28d4047808e 0x89e4e3851e8427 0x1eba14cc3ef0f71)) (q (w 0x57440a42b587de 0xabc4d2431b82b2 0xd7626e86b0855f 0x2f221b5c5b90ddd) (w 0x8ec728436f8912 0x24a11dc1bd0d5e 0x17442ec89030c32 0x74437823b04ee))) (q (q (w 0xe7618b82f71112 0x3454501829f1395 0x22941a8834f0696 0x337412b80c88747) (w 0x292c49e81cb0c8a 0x240c04988510b72 0x242c4de85d10bb2 0xfac23188c30d8e)) (q (w 0x21bc415854d134e 0x6dc1ce883f003a 0x1d6c17d81bd0376 0x131c37384af0f0e) (w 0x17444b789028193 0xe7441f83eb1186 0x14ac0de81bb036e 0x139c18a87fe875f)))) (q (q (q (w 0xe7441f83af0192 0x3260de81bb036e 0x379c1d7c5d90125 0x2b1c11d89bd0a7a) (w 0xe74444883f1062 0x6f400e81bb0192 0x240a064c2f7036e 0x8ea064c0c90b8e)) (q (w 0x261217bc317003a 0x222417b886f03e2 0x375a1cec01d062e 0x1754107823d0cb6) (w 0x2224481839d0126 0x6f418b85d105ee 0x7443781bb036e 0xb3c42187de847b))) (q (q (w 0x33742868b3685ef 0x20fc2dc85c91216 0x240c257875b047a 0x7406488f10ba2) (w 0x6dc0dd85d51bae 0x118c324439d837a 0x337459b82cf0a6e 0x1d6c11e883f0b72)) (q (w 0x23c42e88903095e 0x6ec2ea8dd70192 0xbda11ec1bd036e 0x27ec11e8965131e) (w 0x17546eb81cb073a 0x131c37385d90126 0x21bc0dd81b7037a 0x8f600e80c911e2))))) (q (q (q (q (w 0xaf42e480fb13f5 0x6dc0de82cf05f2 0x324478886f0376 0x18ba17bc7df003a) (w 0x2cdc520839d87aa 0x135457e81cb12ca 0x8f4461809310de 0x294c46a43bd803a)) (q (w 0x16045208d2706aa 0xbdc15e898f01e2 0x1b9c57e83bd059e 0x8f446184c709aa) (w 0x23c4049886f0396 0x113a1dec01d0192 0x118c07d81c113ca 0x1b1c3ef82f713f6))) (q (q (w 0x242c4b2898f0b92 0x6ec0db8557037a 0x23c400e886f0ab2 0x36a46e042f78192) (w 0x9b435785f707ff 0x6ec0db81bd084a 0x7426386e710de 0x186464089ca8863)) (q (w 0x3c415b8183175a 0x6ec0db834b037a 0x21bc4528351069e 0xffc4874491803a) (w 0x10c413689db0d5e 0x23541ba8491084a 0x21bc3ef82d9018a 0x13544ec82f70c82)))) (q (q (q (w 0xd5400e84c70dce 0x155c2ac81c10afa 0x230c1d18cd286eb 0x9dc30c43a3847a) (w 0x21bc444823b07ff 0x914121423b803a 0xdd459b8bb50656 0x8ec18b83a305f2)) (q (w 0x1b9c4ec82f70c82 0x6f426384d50da2 0x173c481823d0126 0x6dc00e83bd11fe) (w 0x8ea122c5d70477 0xcc0168cd31812 0x230c122834b06f2 0x8f466a402d847a))) (q (q (w 0x24402f81e28067 0x40c085812b1396 0x2c3c13282f914a6 0xd3c1a5802d0066) (w 0x8ec00e88a506a2 0x6dc06488f10b92 0x1f5c227402d837a 0xfbc3dc853708c6)) (q (w 0xd8426a89d90476 0x6ec4fd82451bae 0x23c446181b7037a 0xb611e802d0192) (w 0x1fc32d801d13bd 0xce3a780a3005e 0x83c01985d51bad 0xc3c63185d10dfa)))))) (q (q (q (q (q (w 0x6840d781b11696 0xbc051874f1876 0x1132019c0db0676 0x10cc03d405f80d2) (w 0x118c02f407b869a 0x135413b8cde80bf 0x1bf436c88150a7a 0xf843bd83b48123)) (q (w 0x14d43aa8c1e8193 0xcec08e89790a6e 0x322081c02d01b6 0x17c1f085310972) (w 0x40c00180a7006e 0xfec0788b490042 0x107a02fc01d0ba2 0x612064c34d0742))) (q (q (w 0x17441da8103897e 0x47455380c9014e 0x2420dbc01d01b6 0x270c2ec89df1392) (w 0xa2c1d584bf0baa 0x7406d83fb0676 0x20347404091822e 0x13544ce893700fa)) (q (w 0xaec1e18615141e 0x2d2c0d283b518a6 0x64c4e1838f13be 0x17c06d83fb0676) (w 0x115408b8391003a 0x11642548a770122 0x6ee0db809108aa 0xd340deca770769)))) (q (q (q (w 0x17440db80910376 0x2d2c0d886748123 0xea41d683bf035e 0x42408280db0676) (w 0x6f20dbc02d0122 0x36c04881090192 0x94c5fe40c9836e 0x319403f881512ce)) (q (w 0x6842ec8093030a 0x12fc078869b05c2 0x6c40d7805f133e 0x1bf426386d11696) (w 0xeac0db833b1876 0x8406d81050192 0x24600e80910212 0x27e411341b79636))) (q (q (w 0xfec07881b70042 0x6de0198091003a 0xf820ddc277152d 0x2460db817d0122) (w 0xd5422c82270041 0xfec0788091036f 0x10dc03d4091803a 0x5f45698dcf0776)) (q (w 0x17c4cf8091013a 0xcec0d88b4b035e 0x107a03dc02d01b6 0x116401b8a350692) (w 0x2b4c312403781b6 0x24419d807b1876 0x2742e885d50e6a 0xf3c06d802f1376))))) (q (q (q (q (w 0xdc1f080a300be 0xca01bc5d50192 0x6dc1f0403382fa 0x741fd80f10066) (w 0xcc1ee81028067 0xfe456f4033806e 0x72c2ee40378232 0x17e4ef86d90dfa)) (q (w 0x1d2a03dc02d1935 0x24631584c7048e 0x1dc01f8e3b10d5 0xb41a940ad815a) (w 0x40e01689ac8193 0x420dbc02d1665 0xb40064011805a 0x1e0168006801b))) (q (q (w 0xe520dec02d0901 0xb465241e3805a 0x8f60168dc88477 0x1a7a122c02d0c25) (w 0xb471c4247805a 0xd2e0168e0685ef 0xb6a1a6c02d1b65 0xb432e42db805a)) (q (w 0xd460168754869f 0x19d21a9c02d1ae9 0xb45904375805a 0xe3e01686ac86f3) (w 0x4da1cac02d0c6d 0xb45f94137805a 0xe8e01685668743 0x34921d4c02d1931)))) (q (q (q (w 0xb40b943ab805a 0xeb6016846482e7 0x1c2016c02d1601 0x4ec27c407181f6) (w 0x1fc1dec1850777 0x28e441443bf950a 0xd7c1108da90bce 0x61c59f832b01e2)) (q (w 0x264400e886b1146 0xd7e47a888509aa 0xd7e1af82651ab1 0x238452a85d90da5) (w 0x4ec18b814f02be 0xf744e0835e87bb 0x22fc04d8c5a86bf 0xd7c0c2835f130a))) (q (q (w 0xcac131823286bf 0x8ce1af82cf0646 0xb3c19582530c85 0x12bc3ad878707bb) (w 0x23e411988fb0aee 0x15fc30e43e186be 0x98c12f83e91b96 0x1d6c1f0832b04a6)) (q (w 0xb3c1198577095e 0x3fc227423386be 0x10425a8cb907a2 0x1cbc391852b07ce) (w 0x1c1c58242638a3e 0x24c107868086bf 0xf4643d83350662 0xf865cc80331d99))))))) (q (q (q (q (q (q (w 0x55419983351579 0xcd41978aaa82ab 0x107e4ba88a087cf 0x22ac2e783e7114d) (w 0x1c443a98afd160a 0x10c619a83310e1e 0xcc42e8835f1155 0x10444e435f866a)) (q (w 0x14d409d815f0996 0xfac03f88a1030a 0x10c41af889507b2 0xd7e1998331065e) (w 0x21141af8317116d 0xf6451884b686bf 0x14bc28f87130e5e 0xccc198832f113a))) (q (q (w 0xfac20f88b68663 0x229c1f3894d1062 0xac419883ad05d2 0xd7c1e888ab108a) (w 0x5561af887b02aa 0xfac23185371141 0xcbc26a89d90236 0x46e0aa88990666)) (q (w 0x22ac08d85d11129 0x2b8a08dc35f07a2 0x2b1c2b185df0ba6 0xcbc26a852f15fa) (w 0x175c453811b066a 0xe45c0411b8236 0x46c00e886082ab 0x25e13080968237)))) (q (q (q (w 0x15ba130c38d0e91 0x1ba41c442e9822e 0x11e44d3432f94ca 0xcce117834c8663) (w 0xcd64d384d31915 0x46c046808b151d 0x18541fd82de8117 0xc362c0830c86bf)) (q (w 0xf6425b80510e4d 0x14608d897108fa 0x65c0ce8e67105d 0xe3656c88d68713) (w 0xf462ee82b708a1 0x1c21ecc0130205 0x46c4b643e78396 0x10c608d8688883f))) (q (q (w 0xcfa219c11b0d19 0x46c362433f8236 0x115608d89fe886f 0x2a3a22cc11b0e09) (w 0x46c5d944658236 0x120608d8bd688fb 0x151a248c11b0ec9 0x46c27144978236)) (q (w 0x128e08d8b1e8943 0x395a252c11b1bdd 0x46c73844a98236 0x12e608d8646896f) (w 0x5b225fc11b09ad 0x46c223416d8236 0x46e08d813e888f 0x1ce25980730849))))) (q (q (q (q (w 0x1b7209fc01d1a19 0x742d744c1803a 0x135e00e87768987 0x12226fc01d0de9) (w 0x743bf40498366 0x4b613d812c89c7 0x9ee2bb83e511f5 0xeb2262c28b0989)) (q (w 0x1ccc52044ed827a 0x17d44e644f38f4e 0x3ec03684250a3e 0x15841f444f585b2) (w 0xfa6257862b0eb6 0xf9203ac61500e9 0x6443f042298452 0x67c00a44f78f76))) (q (q (w 0x232c16c87d4833f 0x140629a88a289f7 0x88a281c01d10c5 0x11ca111c5cf0bae) (w 0x6840d2833b060e 0x141e02986ee860f 0x80c32d807f0615 0x140c04982230db2)) (q (w 0x11dc42e430b8342 0x1a0445c8397113e 0x1bf4523853d06d6 0xc1c18585d30bb2) (w 0x88c36c81a10406 0xc1c2e98c60860f 0xdae00e86648617 0xdac00e836513bd)))) (q (q (q (w 0xc1c40a830b0126 0x88c36c81a10406 0x74609d81d08447 0xbfe101827705fd) (w 0x193a183c471134d 0xc2e2928c8d14aa 0x315470086e918d9 0xc2e0c6830b14ca)) (q (w 0x13241d680670349 0x5445498823062a 0xd96510828b003a 0xd946e886e9145d) (w 0xc2e0c6830b1442 0xd963748a21145d 0x614049813b02d9 0x3b1404785e701e2))) (q (q (w 0x1ff43f986f70982 0x1934538436b8fe2 0xdac08883d3017e 0x9a418b832b03f6) (w 0xc7c0368dd30c2a 0x201c374832306ca 0x6342928dd1191a 0xc94185801d007e)) (q (w 0x11e4036430b8616 0xc21b2c7c10bd6 0x3804197899d08f2 0x299419283650dd2) (w 0xc2c0c8801d007e 0x7de07881f686cb 0x1b9c18b87f11b52 0xb6433984c71012)))))) (q (q (q (q (q (w 0xc2c1b28c8d100e 0xc2e00e803f031a 0x200437381cb0579 0x176404985d5098e) (w 0x201c5a182d901e2 0x7401f818d1ba2 0x1bb403943658616 0x3c4019847905b2)) (q (w 0x1ba45a1832f102a 0xcbe7358a651bea 0xdae00a8ad31561 0x6445328e6b065e) (w 0xc2c1b2801d007e 0x26e409082be8617 0x2c3c049412184ee 0x1b641f4884e865f))) (q (q (w 0x20fc2ea820f0b72 0x99c129800d1b62 0xb421b2c2650126 0x174409c83650522) (w 0x8d40ba8a668523 0x4e4148832b017a 0x4ec2608ea10c76 0x2d0c0c280330222)) (q (w 0x4e617d809d0dd2 0x37445328e6b06d5 0xb044d087f08523 0x2743748139030a) (w 0x64400e803f0522 0x3a9209cc30b031a 0x3a8409c831d0642 0x4e475842918616)))) (q (q (q (w 0x314456942918522 0x4e42d5430b830e 0x48209cc1910522 0x102090c6e70396) (w 0x74c6e8419187f6 0x29c0cf41d38a4a 0x1e7c1858cbd1cd6 0x4e40e98a65040e)) (q (w 0x39e07387da814f 0x267a09cca650a39 0x299473581931562 0x74e09c8c46833f) (w 0x67e053819f117e 0x30cc63e8b4d133d 0x1842103c6e905f6 0x23843fd84dd0c76))) (q (q (w 0x8ca148c885023e 0xc7c47d430b8ba6 0x9a41338dcb0522 0x61402e86dd017a) (w 0x7401f800b011e 0x62c3db82070572 0x29c073819f0ff6 0x25ac171864c8017)) (q (w 0x2f606f81290b9e 0x2f438f838511e9 0x2d0c04d80df0126 0x64c4cf81870306) (w 0x81c442811f0016 0x62c3db86e90572 0x7401f819f0ff6 0x1a72005c0a701ce))))) (q (q (q (q (w 0x8342fd84650aaa 0x2f60cc8277040a 0xc644880311125 0x81410689bf0179) (w 0x90c0e481c30062 0x118c36887670482 0x131c26a82970072 0x99c00885350a6e)) (q (w 0xea4271825304d2 0x4c06180df14c6 0x59403f809d02fa 0x48426340319c7e) (w 0x1c7c37e85cf0db2 0x288418d81a5075a 0x198a05ec13b007e 0x14e430a846300da))) (q (q (w 0x28cc31d80c105be 0x694260833b0672 0x299403d87eb1342 0xfc09d80bd0062) (w 0x2c05380e7003a 0xe429a40318dd2 0x3bea060c09d017b 0xc74195807b0642)) (q (w 0x10940a282cf0dee 0x314c06082770c76 0x444374881501e2 0x1be424386768183) (w 0x9dc21282cf05b2 0x69440a80c1075a 0x60c0c280f10222 0x39c00e803f0062)))) (q (q (q (w 0xc6374800b014e 0x60c060cadd1385 0x17e2090c15f18ca 0x742d78537090e) (w 0x60c61989c3062e 0x1ba46198223061e 0xfec2e7827c8253 0xd6c02086f90dfa)) (q (w 0x2f452384dd1032 0xc5c4ce806f18f6 0x30cc1118121104a 0x4a4160814f0276) (w 0xc600580310dd2 0x2d341d4805d1485 0xc40078e011dfe 0x62c3f840318016))) (q (q (w 0x115c29b405d8f56 0x17431d85350072 0x534031815d030e 0x39c00e803f0276) (w 0x4a60058031014e 0x28c00586030a69 0x28e094818500ce 0x51456183a30f69)) (q (w 0x28c13b863b084a 0xfc0b3818b00ba 0xc405380e7003a 0x4a40c180f1001e) (w 0x1a545da41678016 0xb3c16c8807090e 0x8e402e8277084a 0x3420bec01d007e))))))))) (q (q (q (q (q (q (q (q (w 0x127a068c47f06a6 0x14da0c9c8210396 0x59c051817d01a2 0x3c01880a701ce) (w 0x16c005818301e2 0x1eea02dc129030a 0x17543e08ac30f4e 0x28e29b8463090e)) (q (w 0x2004068c2d90f4d 0x118c24385d5100e 0xfc051818b0a6e 0x2c05380e7003a) (w 0x3a2c4d140a38062 0x12f4055412989c6 0x14dc0168e3f0072 0x8e400580a30a6a))) (q (q (w 0x1fca02dc05b0062 0x16c051c7af0316 0x16e01880a701ce 0x182c19286731171) (w 0x181c231866305b2 0xfc19e833b0686 0x299405380e7003a 0x16c03d81678016)) (q (w 0x62c404405b8016 0x1374293417d8f86 0x192a0ccc6411032 0x17544b785d11aba) (w 0x14dc265803908c6 0xb640f381990a6a 0xc5c0be801d007e 0x16c320800b062a)))) (q (q (q (w 0x67e05380e70062 0x57c37f82230241 0x19c26186028243 0x14d4090854b00ca) (w 0x486619815f030a 0x67a13ec4630ce5 0x16e005805b0242 0x486403818b0f81)) (q (w 0xc405380e71672 0x2c03d805b0016 0x62e33185048063 0x111402d80310686) (w 0x11140c540318016 0x59c051405b8686 0x99404d8c9e8147 0x24111801d161e))) (q (q (w 0x28c0b3c00f0026 0x24c05480a701ce 0x14dc00540a38062 0x79c08685268317) (w 0x14d40be802d0072 0x484054805d0752 0x7401f807b090e 0x62c2ec80a701ce)) (q (w 0x2c01880930146 0x299c1178c9e80bb 0x99404d807b0752 0x28c02e86e9161e) (w 0x2c01880930152 0x6cc172400b803a 0xaa4132832709c6 0x131a018c07b161e))))) (q (q (q (q (w 0x202202ecadf16d2 0x3c415e40a38a4e 0x1a053c1cb09e6 0x11e0858395008e) (w 0x23d44428dbb098d 0x541e984608217 0x4244be896307be 0xc2c1928438821b)) (q (w 0xc94077412185ce 0x18ba0bec005008e 0x1cd423d86d904ba 0x2ac2e885d5021a) (w 0xc7c090809302fa 0xfc20883870646 0x18c03f8109003a 0x436005897f12fa))) (q (q (w 0x48618b863b1029 0x445ee82f1197d 0x258c09040d381a6 0x25fc09d897d00c6) (w 0x1c192843c8243 0x34c09080ab072a 0x25fc4be80630212 0xc7c00e803f0646)) (q (w 0x2542086c10d0016 0xc940b28dcd12ea 0x2a41918c6901a6 0x25f40318109021a) (w 0x436005831f12fe 0xa3c31d82590e59 0xc8c06981a5102a 0xc7c08686e9062e)))) (q (q (q (w 0x18c084801d007e 0x2c4bf813b12fa 0x1041fd8472821b 0x96474884d1034a) (w 0x26740d18b4b133e 0x4ec03180d3034a 0x28541c386e912fe 0x262090c10912fa)) (q (w 0x99c11a81af025e 0x28544bf80630242 0x486084897d0dd2 0x5f60d281a30bd9) (w 0x5920c5ca611d55 0x400283210626 0x64be897f00c6 0x140008a37008d))) (q (q (w 0x6084841112fe 0xb7a023c1710585 0x11c17a86bf0322 0x964748843909a2) (w 0x26740d18b4b133e 0x25f403180d3034a 0xe1c208897f0276 0x40848a150242)) (q (w 0xb42090c00b021a 0x37404c848f03b6 0x409081af07a6 0x4344bf897d00c6) (w 0x60058109142a 0x4c424682c91725 0x25f459f82ad026a 0x2c17681b50212)))))) (q (q (q (q (q (w 0xc9a000c0010133 0x6cc5a58c331bee 0x3764bf897d00c6 0x137440c80b50659) (w 0x1bdc19380a91422 0x2a1a05ac99d12fe 0x37405a804702e2 0x34c4be8063142a)) (q (w 0x25fc084832b0462 0x2d61ed83cc808f 0x29c42eb812f0155 0xca411b8235016a) (w 0xbc4008897d00c6 0x11740008099008e 0x285420980c908c2 0xdbc2888109105a))) (q (q (w 0x2c6fb897f01be 0xc1205aca21021a 0x267c23186c114de 0x34e084836f08ba) (w 0x12ec299803b133d 0x18c41280d30d56 0x54453340d38c2e 0x1be40d780d302be)) (q (w 0xbd450a80b5133a 0x18c0848047059e 0x434005897f12fa 0x2152023c0990002) (w 0x2242031c2cf04fa 0x269409d80630c76 0x2d6244803c80c7 0x2ac4374810d10b5)))) (q (q (q (w 0x25f40238027016a 0x2c4bf81090132 0x34e25e897c816b 0x5444d282f500c5) (w 0x34c4be897f02be 0x404c8047016a 0x7401f800b021a 0x224c27c891c8003)) (q (w 0x11e34784588017 0x5f2031c0c118c9 0x289c26a40998362 0x124404f40b583ba) (w 0x1dd416b836307ea 0x13a4257864b13e2 0x4041ac409f88d6 0x52c37e40c18306))) (q (q (w 0x30668a80c1029a 0x3912069c02f034d 0x61206ec14b182e 0x61a069c18301a6) (w 0x1bf404a80b90052 0x2e606e80d3029a 0x37405c817501a5 0x2d4c6d840b992b2)) (q (w 0x34e18f832302e6 0x10ac1f883f50801 0xfac02085c10076 0x2ba447384d31202) (w 0x1f8c069891d009e 0x200c0c787bd031a 0x4ec0ad888d0172 0x63c3de808f030a))))) (q (q (q (q (w 0x98a069c0b91006 0x2d0c0c188c70276 0x345406986fd0202 0x21cc01589011066) (w 0x2ba44738001003a 0x63c3de818d0fc6 0x2e629680b91006 0x3454501829f0df9)) (q (w 0x13c1f5840081a7 0x3fc46c404f9202 0x24c4b8811b1792 0x61c6a688c700fe) (w 0x1bf406181011686 0x18c41fd8427009e 0x147c39781e51b5a 0x21cc48088330702))) (q (q (w 0x5142318d15003a 0x2ba447380d3111a 0x134c4d380c11006 0x2ba447380c11006) (w 0x24a027c9590172 0x176472240d3844a 0xb3c1aa827e81bb 0x3c401982bd08b6)) (q (w 0x10641b986fc821b 0x4862a5845d08be 0x34143de810d1685 0x14943b183f908c6) (w 0x24440e5804f0172 0x1b9c43980dd0126 0x175426a8afd098e 0x3a846d8412f803a)))) (q (q (q (w 0x4d618f89590646 0x482097c12f123a 0x4862318d05021a 0x3a84190831d1b61) (w 0x4d448e84851006 0x239c09083f90f7a 0x13543738afd025e 0x13c3f18525098e)) (q (w 0x24c2ea89110396 0x391400e887301ba 0x4dc1a4834e8243 0x1d8c48e412f837a) (w 0x246c23c80b9064a 0x200c02787e30242 0x13140a9811c826b 0x129c40684cb0c2e))) (q (q (w 0x247425787370eea 0x5444118183064a 0x21cc05c813511ce 0x48448d8479003a) (w 0x4d6401804f0fc6 0x22340a0820d0605 0x24744cc8433062e 0x19e427483830952)) (q (w 0x2404419864b134e 0xb6406e80930172 0x4d4090891b08f2 0x7443980f301ee) (w 0x109206ec04f0fc6 0x10dc3b786270536 0xb64079c64b0706 0x48448d80dd08f2))))))) (q (q (q (q (q (q (w 0x74439804f0fc6 0x139c27284e11202 0x246c23c806d026a 0x21cc02787e30242) (w 0x246c23c89a7003a 0x2e402787e30242 0x484198891a81ef 0x50605c804f0fc6)) (q (w 0x26640928169159d 0x36a437286df0d52 0x53418b888c829b 0x3dc0a084e7123a) (w 0xb6423c813501ba 0x13c3f181211236 0x13e05c801d10e6 0x15602a80570d01))) (q (q (w 0xf0206ec3610719 0x72c72382bf04da 0x21a42c4887081ef 0x75c039412190ca) (w 0xe6436441358a3e 0x53607d867e8283 0x257a0a9ca55134d 0x3ec4ec81698176)) (q (w 0x2002090c12109aa 0x58c08a41718cfe 0x1a8208ac6f90432 0x21da0b1c3eb04ee) (w 0x5ce438886d0972 0x232a04fc581013d 0xa1446541758a8a 0x10cc3a3419187d6)))) (q (q (q (w 0x18b4484419f8a86 0x168c29d82ba834f 0x82c35a85bf0c2a 0x6d617e82be8367) (w 0x13bc278802d069d 0x223412a889283af 0x1b4c47041dd9122 0xd24245834e83cf)) (q (w 0x2d1432b420b868e 0x231c2ce87f48433 0xa2c5cd812e844b 0x2de05b8c8a825f) (w 0xd4211ac2330125 0x211c48d42598932 0x9f638588ca84c7 0x17ec476861711d5))) (q (q (w 0xcc61d847284ff 0x288c4cc8224850b 0x2e4085422593e2 0x13d43e7429192ce) (w 0x2e605c88f4852f 0x224a14dc3fb00e5 0x13c47a429f9a26 0xab61738dd6809f)) (q (w 0x36da161c31d0642 0xfc422a42c985ce 0xb8e4f7817285af 0x12c20cec19d033d) (w 0x18e422e8635086a 0xfac6dc419f8692 0x72c0da865a85cb 0x404f802a836b))))) (q (q (q (q (w 0x141c1b3841e813f 0x1bec2c2827904e2 0x221c0e5871d057e 0x2644446885f1116) (w 0x224a138c4d515fa 0x4340cf4279813e 0x13ec13e830c821b 0x21fa0cfc8c51196)) (q (w 0x9f644588830d76 0x994271406980d2 0xd42176c3a10746 0x2242130c4f104c2) (w 0x34644587cf01a2 0x89645e82251199 0x1da2154c2a905f1 0x2ea40d5843100ae))) (q (q (w 0x1d2434883b080af 0xb3c26588931122 0xaf44d3867907ce 0x72c77487cf0512) (w 0x1fc408286e90052 0x1b9c442831b1116 0x3c404e854b098e 0xbc438f860a85e3)) (q (w 0x24c027801d0e6a 0x2a4c5a180330bb2 0x305c0ac84c1013a 0xbc62e88c190baa) (w 0xc7418f8c95053d 0xcac134826718c6 0x72c2ea888a853f 0x220c14f82cf057a)))) (q (q (q (w 0x12bc3c384c70dce 0x2d0c07883af009e 0x306417883af09f2 0x60a178c5d1009e) (w 0x41a17ec15913aa 0xa82083c885124e 0x31fc44242a184ee 0x13c26386990542)) (q (w 0xc0e2e885d90126 0x7de13b81f7057d 0x182a181c2f10605 0x6140c3847b0066) (w 0x1fc0c9861e860b 0x2522185c3050327 0xc2c049430d8396 0x1b4400e87350bb2))) (q (q (w 0xc0c2e882f1098e 0x19ec07084c085e3 0x175417840e18bc6 0x24c083804e85e3) (w 0x208403f8304820f 0xc0e0498735003a 0xc2e26386d1077d 0x2f62057c0af0455)) (q (w 0x8ae00e8159182e 0x8ac4ef8b291561 0xb8a115c54b003a 0x1a0439d806b01c2) (w 0x21ac39a822b0722 0x17640498dc5009e 0x1754330801d0ba2 0x16941c8822a85c7)))))) (q (q (q (q (q (w 0x24c6e284e90ea6 0xb8c43c85b90bb2 0x8ae00e85d1009e 0xb8e0c180f10d35) (w 0x4b2115c2f10455 0x9cc0d58497096e 0x1bbc2d385bd0736 0x1d4c407886d0e76)) (q (w 0x21c40e681c509d2 0xfe45a187a8825b 0x19840708173178e 0x13444b74173803a) (w 0xc2c096817310f2 0x1cd42ec80931b8a 0x21ac42f85d1009e 0x8ac2ea801d10d2))) (q (q (w 0x1bac338412d85e2 0x174c172809282e7 0x131c373850f03ee 0x7da0d5c12d003a) (w 0x1b6440a81c58396 0x43c2318854839b 0x208c08b86e9030e 0x8ae77f8ccc821f)) (q (w 0x740fb8adf00b1 0x6ac44284c70dce 0x9ce25e89b48357 0x4440c180df1889) (w 0x131c3738273039a 0x29840fb40df8126 0x131c373801d1106 0x6441f581ec85cb)))) (q (q (q (w 0x9dc737827e85e3 0x6ae2e781aa84ff 0x24c2b889b118d9 0x131c34c850f0542) (w 0xc9e09681ab009e 0x15c40f8c1f10cdd 0x2ad4193850f0bb6 0x8a193c12d0356)) (q (w 0x160426784cd07ea 0x230445e88cb0a7a 0xfac26a8afd118a 0x39b4150809302e6) (w 0x13c2638699088a 0x8c0b1850e8047 0x4b426a8767064e 0x15406640238356))) (q (q (w 0x269c1db863b07ea 0xfec10c8463037a 0x73c2fd85ff0c2a 0x207413b81f70a7a) (w 0x1b9c43f88c51182 0xfac26a8767098e 0x4b40d5804f0046 0x15c455a81f08047)) (q (w 0xa8435080558126 0x131c34c887f04ee 0xfac066c4d50ece 0x6ac096804f0046) (w 0x83c02986548047 0x23cc524809315be 0x13c00e88850466 0x6ac01184e90ea6))))) (q (q (q (q (w 0x14e15080608047 0x143c2638699009e 0x8e01181ab025a 0xfd425c847105ad) (w 0x1284183843682c7 0x1d1435b816307e2 0x24c0e585650a86 0x232c1fa85810ba6)) (q (w 0x8c09688c51182 0xfac26a8afd0b32 0x5ce15c8ccc82c7 0x6ae1448d2700b1) (w 0x5ce45f88f302e6 0x2b7c0538201038d 0xc7c19180931b96 0x22fc479801d0ba6))) (q (q (w 0xc7c1738828837b 0x349c06280930fb6 0x19840de828906c2 0x77a0dec8bf11e6) (w 0x6f40b981ab03a6 0x23cc45f88f91266 0x1b443738afd02c6 0x147c26384d50e46)) (q (w 0x3520b1c023025a 0xa2c51085ad0d9e 0xb2206ac01d075a 0xc7c1564173863e) (w 0xc8c5fd8dca8357 0x335a0dec31f199a 0x73e0708e7f03ea 0xeb4510810f0349)))) (q (q (q (w 0x208c68a81ac821f 0x6b617a8c6b148e 0x3ec74f81510d35 0x6b467e87d5134e) (w 0x74115810f0512 0x1a544cd410f8ba6 0x199c23187f50cfa 0x233408788bd016e)) (q (w 0xfac28f873d10fe 0x4b40118163039e 0x3fc07b8226821f 0x391c34b86c3033a) (w 0x1b9c2cc81cb06c2 0x74e26a8afd098e 0xa2409c82b903bd 0x22fc56f81d3038e))) (q (q (w 0x73c087888511e6 0x131c2e986d10126 0x8c096801d02c6 0x132c319410f8b9e) (w 0xe3c36b8109155e 0x4e61d6828b0e6a 0x3ca0b1c2530121 0x13ec270806d01f6)) (q (w 0xc945fd87f50faa 0x36dc2358ccd07e2 0xc7c33088c11196 0x147c39e81910646) (w 0x1cf409c828907d6 0x842079c01d0a3e 0x2ad426080f30646 0x8c087831f025a)))))))) (q (q (q (q (q (q (w 0x33345fd8e9281e7 0x36dc19287f5066a 0x4e618f83eb0646 0x73c2b583231b4d) (w 0x4e2070c0e10602 0x8c070812d01e6 0x1edc044810a8047 0x32ca079c093124e)) (q (w 0x3bfc4cf8045808a 0x47c27c410b956a 0x372c134810b064a 0x22fc04980f30646) (w 0xc7c01188850466 0x8e087812d009e 0x42e4668e9f07c9 0x42c411822b148d))) (q (q (w 0x4b455a88cd1cd2 0x8c257878707d6 0x3a344b3411f821e 0x1fc5238eff141a) (w 0x39a40858a931046 0x131c368887f119a 0x42e1f584af0f0e 0x12bc3c381ed169d)) (q (w 0x43c096811f07d6 0x2541de411f8046 0x221455a8eff133e 0x83c3db81d90273) (w 0x8cc45f809307de 0x4b4011811f110a 0xc2a011c10f009e 0x47e049810f8396)))) (q (q (q (w 0x7443f8db90615 0x71e112887e8323 0x77e4bf8e4112f9 0x5ee0bd89e11001) (w 0x74011812d0939 0x228c2e88d088047 0x2cbc185412d8046 0x7b62ec80930baa)) (q (w 0x34220f8c1d10991 0x13c43e88a303da 0x24d2096c023025a 0x2b6a0fac46307c2) (w 0x1e84400808904ba 0x3ec22642018fea 0x84c476421187f6 0x16743da42138fd2))) (q (q (w 0x33c210cc7c30f42 0xd84062422583ea 0x8ce43e81028457 0x7dc0e584670c75) (w 0x1b9c2e980930466 0xab64ba8e23098e 0xb6415ccb950f4d 0x149415680e70593)) (q (w 0xc0602d83a885af 0xc0416b88a90751 0x7dc67381f285af 0x72c2578775033e) (w 0x1c8c1728403003a 0xc0626386e70a3e 0x2454183c46f09e9 0x24c4ba83010fc2))))) (q (q (q (q (w 0xb5c14485d30ba2 0x5e429a42ad855a 0x35615680d502f3 0x40a0d5c3230355) (w 0x4b4156801d0cca 0x674046811a85af 0x5bc34b86c301f6 0x154452088910fce)) (q (w 0x24c0e58d271c8e 0x2bf40cf83610ba6 0x12bc26a86e70eea 0xc061448599098e) (w 0x189c25a84bf0edd 0x1c400c842d1972 0x162c093812503e6 0x1aa4391872f0dce))) (q (q (w 0x147c263826f0c96 0x3ec22582d900da 0x239423388c50cda 0x20bc47e87e1122a) (w 0xb5c180888b1002 0xa242e889751c46 0xab4330801d01aa 0x4c0e64019825a)) (q (w 0x3560818963001e 0x1b9c150877103ed 0x342093c4c70d32 0x1b9c06a8127172a) (w 0x3562ec8093098e 0x7b643e81ed1159 0x14d41d4866b0ad1 0x25d406a846903da)))) (q (q (q (w 0xf640ef40d58e6a 0x36c41758d6083bf 0x6ac19182e702e6 0x24c09382328357) (w 0x388c0ef82890356 0x35426a8afd063e 0x148448841ab92ea 0x22442c0871c83bf)) (q (w 0x2bf400e81271116 0x234421f42d789aa 0x22b429a83970996 0xd0443e889f112e) (w 0xdc42a28802864f 0x2a942998ddd0996 0x17cc20181f308c6 0xc9c1d48289033e))) (q (q (w 0x1cbc39189750356 0x2bf425787750a3e 0x6ae06a801d09aa 0x3540d589750179) (w 0xb9c14c81728653 0x2b5c41041738646 0xa6626386d10616 0x464488849f0495)) (q (w 0x8cc14c81cb1b72 0x131c36881730126 0x110c0814173803a 0x3420b9c1730646) (w 0x3143f140d1954a 0x20c3be42339236 0x1f743e287d90f3e 0x23ac04187c08497)))))) (q (q (q (q (w 0x3ec06284511212 0x20e1b082330496 0x77e472846703bd 0x124231814d1b5d) (w 0x132c0ef80830a6e 0x20e064837d0a6a 0x1f4c45a822b1151 0xc8c1c480d10106)) (q (w 0x20e0b9824f033e 0x388c4ba83290512 0x3540d58469063e 0x1c8c397877515fa) (w 0x147c25784d50e2a 0x16200cc12d0032 0x4c33280c9839a 0x1b9c0f18009001e))) (q (q (w 0x9f20a6c01d098e 0xa220b9c7cf01f6 0x16c456827708ea 0x78c43e88a9113e) (w 0x13543b380e112ea 0x4b400c8641029a 0x5de0bb82da8033 0x224430b8b950f2d)) (q (w 0xde20e6c8931116 0x245c54b83fb1722 0x174c04981cb1bb2 0x740e6827703ee) (w 0x12bc3ba84c70dce 0x21fa0e6c4d50ece 0x77e44588911cfa 0x376422582470fc1)))) (q (q (q (w 0x77c13b81f70396 0xa242bc85d30126 0x131c373801d039a 0x7362e884d515fa) (w 0x2400780130191 0x32626386e7039a 0xa240e6c1df00b1 0x1e7a115c4d515fa)) (q (w 0x350c1b083ef018a 0x6741068090848f 0x349c07583671d1a 0x135457e85811482) (w 0x131c37381cb0d86 0x3fc0ce40eb9a8a 0x92e34b8e470cfe 0xe8429b819f08c6))) (q (q (w 0x174c04981cb0d86 0x131c37382890b32 0x135457e84af0eea 0x174406481770456) (w 0x343c176836884fb 0x4b413e85d1118a 0xf5412042db8032 0x112c0628071094a)) (q (w 0xe8427187e104a6 0x245446282db0126 0x1b9c115827d11fa 0x147c26387230da2) (w 0x3240bb82891a1e 0xb6e09680190ba2 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1761313),(3,98967590600839),(5,9298212957725321977882),(6,98967590600843),(8,98967590600851),(10,657604719695413264),(11,114861309292472126491418722),(12,1139537162044629024),(13,103375480398456633684475911),(14,183),(15,106393515609144217955926048),(16,14362787926),(17,123158322954272),(18,119309226369078),(21,14362001441),(22,8302030249098034733250),(24,623989789810158733729379582097),(25,14161666199),(27,8486511180288146923559),(28,995415378846400626),(29,68727262158939),(30,68010047157495888950247560),(31,12214255649),(32,50583642456090),(33,123707273224246),(34,96768365830279),(35,247613398103517349159771635746),(36,7822338328240804036753),(39,15705309290),(40,17377065107396725235215872413134773559489896203139951542550534),(41,11585595673032620728375),(42,579422134970316137896910184494),(43,270909242833033721819066362622921448388730471202308102),(44,1925166),(45,123709488128120),(46,569520124632220564321810636822),(47,4746653354684074017435684610555951),(48,1892398),(49,66196621566119241565003914),(52,569518312129340214870402351126),(53,986406528108871734),(54,544999332492271641),(55,9298172442926432616593),(56,11437526309087280939033),(57,63473070155292609173970966),(58,124252666609747),(59,623996741243946144036853047321),(60,113261911916561),(61,123709488119965),(62,1139547609688113266),(65,10381433105539683333668407099570168941585730608689829161229449842114879543),(67,123707272880182),(69,14351922699557398528015),(72,69520835506133846121111594),(73,1425454),(75,6457139642003507781767),(76,76171477094560799264915570),(79,37783396438947091045433377),(81,1135043456009134108),(83,886458767811997354467439075375),(84,14429937839),(86,5111781306087595994025131221123159),(87,128452353046971795019800591),(90,164715609238867092016240209018022726516770),(91,106393515834313753963986976),(92,128657893703713),(93,517963990832963606),(94,1013429777355882610),(96,1053928634736320618),(98,12618117929805699014681),(99,995394484165582994),(100,5111781309412584913514752862216247),(101,70730646958599258543751206),(102,4746653364357694399803899370913847),(103,129205167079563),(104,74961887282253500265218103),(105,136899466502190),(106,626472621913330704227105194039),(110,569520125813064405312535650375),(111,4665494015684376323917607754162231),(112,139104932544626),(113,1099002568590942322),(114,126034796605192810220724249),(115,118207701319704),(117,2765605498626677179507453312959622578635726895),(118,1053937981860438159),(121,70730425426566026466426959),(122,8634040080387332194393),(123,7261870192064704909931283600498710),(124,3800385093794521276433),(129,139103321997465),(131,6125867125762689632952119970234423),(133,623992510040880862428281004129),(134,3992255382048850363899019176979623547702272038),(135,481941788937347119),(137,12550791307),(138,614087780800692631159679533176),(140,8486322008206566809616),(141,30225322453890246868385806),(143,783685165947248695),(144,569518312129322200471960215577),(145,563016481056284760),(147,8634112117636243841071),(148,76171477058547396616847504),(150,123157785010208),(151,75264155680203047049904242),(153,1499214),(154,36574212297355938035589142),(155,616563962963247941515067539570),(156,4746638510588380249775379724369967),(158,1017931725836279922),(159,98967925956662),(160,1121520566727778418),(161,11611021448),(163,128452205720740277076287535),(166,76473745627646374027149367),(169,76170591758937147069628448),(170,9187491978484712587378),(176,9003069574291767058546),(177,69520835506151994505420842),(179,13087662225),(180,846820508149536170096974290966),(181,842273197621600371),(182,53196425677601043336347670),(183,9150566931048664883227),(184,69518990408356776191950870),(185,56829162313818117121844618744367104055),(186,74961001415156162498355282),(187,581901340000777810079152357490),(188,1058469622121685106),(189,6369293179204773298060131312295983),(190,623996740358795194363834056818),(191,7896026205001734037643),(192,8264979098125117898785),(197,747785305006705784942442004527),(200,8486430117691394736175),(201,6125867125761287662371626792968239),(202,8301827559072893902988),(204,702630269467648091),(205,16711491630),(206,4206335084793312657414),(207,931005871429852172731328086071),(208,873792345753075846),(209,873796743799586950),(210,124804368777350),(211,206724829847640),(212,311),(213,626472621913330704225695326263),(214,5111783780456074586436121209684046),(215,873793445264703622),(216,873797843311214726),(217,940943844211168035737010921517),(218,767553956373754371656273543182),(219,1013429226861772953),(221,111830250545370408382062647),(222,1139533864852725856),(223,107214464712872),(226,11437499296285878313007),(227,1032518163724700995380894203982),(230,7261716727399661892866619992391735),(231,1139547610358956146),(232,10402357290),(233,581866276650408881920485548079),(234,127008626884662),(235,69823768112993932739625074),(236,76170960720874311200276522),(237,1135043461982658740),(238,9298276034512545538106),(239,7261716725887619084506375146364975),(240,9150593984536695742522),(241,139104932864194),(242,12765583798203610259485),(243,70730425570698803507068954),(244,15772418192),(245,109412398879115155631464527),(246,1053956125345923127),(247,833262149740863630),(248,986403780671529002),(249,846820506821127387566534443087),(250,74961665925839760250421337),(251,1396179110363324454),(254,4612231017210325721143),(255,113259899002904),(256,747785304563758726295350272028),(259,1008924526581522528),(261,9187519000632232583282),(264,12618523254323059023897),(265,6937208072120736654353789046415415),(266,517964540790104090),(267,9187577556224219463794),(268,63145348291008882482235112238170464272),(269,12765664862997775466522),(270,12483674283),(271,1053937981860438154),(272,8633913997743332073614),(273,94018043199622),(274,9150593980686123450457),(275,47834259308566),(276,114859537981668596111482906),(277,614089292363917133302811017271),(278,4665206776114060220146751226658822),(281,846825948905777046959218540599),(282,128657893621806),(285,136901614207111),(286,67707889489577873350295645),(287,113648177664781276815753270),(290,986406526230118514),(291,846825945880474988424565743671),(292,65894058065284569856688170),(293,487303293079914274965489291175416081801234),(295,1117016417008984216),(296,7600873793470283235361),(298,68727597850731),(300,8302030249098034561177),(301,927821796849270801),(304,4564089396515685368082673561616522),(305,9150638986442740015159),(312,4746653355894327899014987094810646),(313,119861196939379),(316,5111627770388641617799739884191777),(317,14020660531783250215004),(318,41875712486707895611512859850087129143),(319,7505115550092362003010017387044919),(320,14020088512500382474269),(321,614087780985137541250898649135),(322,68311946634054414225162354),(323,1121520564580032626),(324,1753174),(325,120410953375858),(326,102816350888050),(327,837769598330101906),(328,6125867123947898378954145863573518),(329,819754100241612915),(330,579414578187675272741955616882),(331,460559638259936846350322712631),(332,70729761343762874543497254),(333,36574212297353739012333590),(334,136904701575337),(335,940902136565804965630281736250),(336,11585073251074577981487),(338,1117016417008943256),(339,1540347076943732758),(340,1116994424628641944),(341,76171514150217021142925427),(342,626472621950224192373114429495),(343,1135041808755523740),(346,13087408207),(348,123703179141176),(349,134155586650226),(352,102814740168732),(353,1035924132099989606),(354,145657470238023674397888280710453490106374),(355,1121522765885251784),(356,1013376443524505625),(357,134155586912370),(358,1008919576027676806),(360,134154512908402),(361,995415378242396298),(363,74962034928263681496506415),(365,614089292363939644703878078496),(366,9298194907592080949304),(367,1099002567986659442),(368,74961665921321318558793817),(369,8080367511959618904096),(370,69521278245990073559867439),(372,118211392782471),(373,108203325485547936780312655),(376,871585959134110393701902245920),(377,7158178972145177116786),(379,136904298741917),(382,129207314800787),(383,1414224298956513335),(384,2765612308262429925716615404820607764381098039),(385,6125867125762062443653613845626918),(386,8338860668706379382898),(387,544998782669348889),(389,58827831894054),(390,8486150845582740414503),(396,113262181089338),(397,986390583378493498),(403,856730980377663431798316097722),(406,1116995522328051832),(407,12349218862),(408,544988887400054809),(409,12080996520),(415,1805998431794724936),(421,123708078530713),(422,98967590625448),(424,1013431426891710658),(429,4612167953620597448730),(430,104576695600647841765367834),(431,1017911380173275219),(436,126453501706319),(438,517967839459205205),(442,8043744285425212391538),(443,963883583378350214),(445,12987070831177165439005),(447,1693419988130267192),(451,15101255833),(452,1612415116274950179),(453,675603172198932567),(457,7896134300738774040720),(458,101716369547399),(462,3800385102591084068911),(463,13356005718149586182223),(464,123709756555417),(465,136904298946754),(467,1053963273782313099),(468,139103322169538),(469,136904298823874),(470,8338914727845095194738),(471,1695790),(473,8634062630277010899082),(474,1053962173263995018),(476,1098993769745629283),(477,85219332284463),(478,78072506703919),(482,12618090910408166268998),(483,120410684416114),(488,6936868843000473018281953585455155),(494,14021182889409729364025),(497,134704335839346),(498,208915598770268),(499,93696215596118192817561625),(505,113259899387928),(511,517972784979566639),(515,1135041810835865715),(516,208915598835820),(517,129204830871606),(518,1008892088639684641),(519,12470512453668838203410),(522,986406529451376754),(523,15436898419),(525,1017928977057505394),(526,1017933926604423282),(528,9298276030116244635762),(529,203417369329699),(539,1824012830304206920),(540,54408008319310177917214753),(541,6862891436133170233377),(544,136904768397426),(547,3689614557359649382426),(548,1204366),(549,544983387359035417),(550,1540279456911474710),(551,1540279456911376406),(552,1540278906820018198),(553,76471199675182339708428321),(562,1751918947952836614),(563,8486484144393913065499),(564,1139539363686424690),(569,124258908258418),(570,111829881547431942942285874),(571,139103322202307),(574,37782953631507184999530530),(576,37783396465973088802471970),(577,8634112156672665083962),(578,563003285641076761),(584,37783396502004084039286818),(586,8043748803866770071667),(591,1035907085977919535),(593,247605841542286926641138581510),(594,30225322453892447301099559),(595,1585320401323098144),(599,413),(601,66528238829624),(603,14942272559708702466054),(608,12483715218),(609,842266599142604915),(610,990912328974418034),(611,432),(618,420),(619,117657945882758),(621,12766160267753147719706),(623,9298276008123864154264),(625,9298276008123595718808),(628,416),(630,8338914727844826472562),(634,4464630028179209642009),(635,8486186900221437157409),(636,58827831894042),(638,139102919409821),(639,7158178969948368552070),(640,14765547616),(647,123159128260666),(652,8080637777418975797363),(655,428),(656,12765628834750780792858),(657,34760565381070958293868591),(663,424),(671,194620672491619),(672,194621209362531),(674,481935743771099215),(676,124259646742642),(677,14698537099),(681,940939013525403965817992208413),(694,1878064270491967514),(695,113809789468807),(696,14698274955),(697,986399381619105906),(698,109417084888092659004588074),(699,1135035763991093344),(705,118203473354823),(708,4243215057748501389391),(712,9187460451637516640371),(714,128108541313192),(715,136355080052904),(717,1017933926738862194),(718,940939013525403961419945697309),(719,32342566095827116572925966),(727,6899902032168378056819),(729,916113412467674390415538610231),(733,6899902034917157068915),(737,107212048482320),(742,138554371571884),(754,7158097893059105800330),(759,950359589014364275),(761,7261716727097430492021553269260367),(768,13872496542762007986201),(770,1135044010798555251),(772,68727262249052),(773,8338874179505261527154),(775,13624361099),(776,6567603902872359231514),(780,58827831918639),(783,747786514375157185341655736334),(784,9335174024060435046514),(786,8338910223695174844530),(791,463901001410535438),(793,106394622638973019944091680),(797,63225878470682),(798,138552290705532),(799,1135043461982617780),(805,66527433523256),(807,7600761203479599087704),(818,107214867447922),(819,563012631691485213),(820,9187537010630480781426),(822,8486466127797655748697),(823,579422134970316159343226077299),(824,9150512885652569948192),(825,563016481593032760),(828,563003285641101341),(829,1139547610090717298),(831,463919145969901590),(833,47153715432770366409023521),(837,1058448728984215667),(841,76171477234211975232454808),(842,16711876777),(843,3800385095994014294027),(844,3547451),(845,66194370657973198062354454),(851,126458870415439),(852,3514649),(856,12765664863547799822362),(860,128656686055530),(861,103367400792108542871592982),(862,11745312907),(865,11437373171306787553299),(870,1711436585663029340),(872,3547439),(874,76171477238713925323776114),(876,1035908187906162790),(880,70730241089747271422132338),(881,968354193495605302),(883,3547447),(884,14429593735),(888,9150593986729276547159),(893,70730646787462470421659686),(894,1053922586415644778),(896,118209245290641),(902,13208413755560050876454),(906,3514703),(909,120960977617083),(913,3514711),(916,134698295296056),(917,7748434218219788238904),(919,3514715),(922,15705358563),(926,3514721),(929,16645005533),(937,3416427),(942,118761685901447),(944,3481969),(945,563003285842886688),(947,3449203),(962,1414180314733232157),(966,14430101639),(977,856730678146176996341057290266),(982,9298140883638609731611),(1034,837749804301860922),(1036,68727597850716),(1040,91282533294879697443012622),(1041,14698127495),(1042,981864992377716826),(1048,3473533),(1050,138555110105300),(1052,963870386151424146),(1053,14020579458187220713562),(1055,1135006073687965820),(1060,837748699420827695),(1062,747786514375139103323181146126),(1064,68727262240860),(1088,138553499172988),(1172,136353267253345),(1173,136354475917432),(1174,196819561537571),(1175,113812742193227),(1177,1117019166458323040),(1179,3449209),(1180,120410617782426),(1182,1657391190573965353),(1188,126453501706337),(1189,16711540905),(1190,3481959),(1195,100065222598710),(1201,13892788359),(1203,11142315338119512449038),(1205,5111746643766496111482519551737903),(1207,8389484636),(1209,127008090284167),(1210,16980386011),(1213,16711950489),(1214,14429659278),(1215,14429667481),(1216,113261912268854),(1218,13892968602),(1220,1013428123927216264),(1224,3449143),(1229,927840490560397390),(1230,1134987379708313724),(1231,1008886590141939808),(1232,837755852756664378),(1235,53332488683552),(1240,14429839495),(1243,3481903),(1245,8264798949191549976654),(1250,563016481593196636),(1252,8633918497494601515146),(1255,4612095886679368613917),(1260,3449175),(1262,126458871267430),(1264,1121522761589727334),(1267,1053958323832209555),(1272,3416445),(1275,13893066891),(1278,6899902018972895789110),(1281,12550611091),(1284,120409073827982),(1285,13208413748961638735910),(1288,102814740168794),(1289,96217603448967),(1292,61661710828964941218791560),(1296,14698602643),(1297,3416411),(1304,221199),(1305,123708951314577),(1310,8486484121853924925523),(1312,1612355193964904486),(1315,927821796849270862),(1316,8634112177563386011744),(1322,1135030266030686301),(1325,109412398843077560908603439),(1327,100065222451254),(1328,8486484158686758821927),(1331,1135009373095297180),(1332,113261912653878),(1341,37783396502000237560561704),(1348,76169484810177539709419654),(1353,14698127502),(1355,13651153631026661179442),(1358,120410684416142),(1362,9150548933144977547322),(1363,963870386017198219),(1368,13892763783),(1370,128657558978707),(1372,138554371711148),(1375,11476877451),(1376,4237642543515028428393852107909265964690407458),(1378,819754099772031030),(1379,3481963),(1381,3506301),(1384,109411771653779054783848495),(1391,8486511180284925698087),(1392,1058466323049701515),(1398,8634062628076712738963),(1400,8670992152169519997106),(1402,76170591763440750052737057),(1404,1612355193965133894),(1406,3449191),(1409,963883580156289113),(1410,1630371791766306890),(1411,120410952851598),(1415,12349464721),(1430,113813011087505),(1434,981886983818403975),(1436,16711950551),(1437,114857251031329094979526763),(1439,1482928),(1440,12148129936),(1441,13892763793),(1445,873791246241448070),(1446,10335953035),(1457,15100256345),(1459,113809789468811),(1463,104580384913433786791354394),(1470,66196621656182437750923407),(1482,1843289),(1483,1843293),(1492,1414162722278776874),(1494,1228939),(1516,123157517303862),(1518,11812544665),(1522,120410617757883),(1533,11342651537),(1534,16711549081),(1546,13097638680886774136866),(1547,13892796561),(1551,981904030141407378),(1561,14429937811),(1565,873796744135131270),(1578,13825605729),(1586,120409074057386),(1587,11745280135),(1588,11745304711),(1589,14698094739),(1590,927821796849270881),(1592,873797845257437327),(1594,995415378779332754),(1597,1135030815786868892),(1598,1008891537675518010),(1603,6862891440531216744481),(1611,282281160255261575416230772770),(1615,55919534564749182701256838),(1616,96217066496016),(1627,123155504037912),(1634,7896026203352466604166),(1635,128652524994639),(1638,15034073232),(1639,1135028616763613340),(1643,16711549097),(1652,9150548930945954291766),(1656,1117015867252736089),(1662,7896134288640320413774),(1669,9298167934925336166493),(1671,15101288605),(1673,208915598762076),(1674,10268844167),(1683,108202698242195238399959087),(1686,9298194954321929101383),(1695,126457662455825),(1698,136353267449976),(1699,810742502202245148),(1700,927821797251956870),(1702,11745280145),(1703,1711436585058918429),(1706,465523393786755840861655188370248951742470),(1710,1117021365884239977),(1712,1116991675178483832),(1719,13355924648408021327914),(1729,124806650757288),(1740,103367622207080622914215958),(1752,1053941280395296874),(1755,927840490828922958),(1763,67707889381477186628796509),(1766,47153494062834282639663137),(1768,702645114417979425),(1771,1035926881885814886),(1772,9150620988537844391975),(1779,13356005718149585920047),(1787,10537345171),(1789,11745312913),(1792,10537279627),(1800,208922309795947),(1809,16980385949),(1813,11437526291494759424041),(1823,981886983818297482),(1827,108202661326189092844003375),(1837,8043708243427744768027),(1844,1053955570891857998),(1845,13892821131),(1846,113262180704314),(1847,111829881506892948957519927),(1849,113813011087375),(1851,584378731273512068515273982090),(1852,108203104088588605979025455),(1854,108203325431493744524714031),(1862,927820693310414895),(1864,981883686357368922),(1872,16711491729),(1874,927840490828922977),(1878,7600761203479598972961),(1897,6493952051612128206984),(1898,8265123232005697019962),(1899,138548129792097),(1919,14698029195)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577735 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4c41a84c10575 0x32416d833d068a 0xc216dc12d0032 0x154c47542e78e02) (w 0x2242176c8911246 0xca60fb82bd05b2 0x376444581fd122d 0x42407383290396)) (q (w 0x37c1728bad01e2 0x149400e85d30126 0x245a06fc4c70dce 0x222c48a8a3d0376) (w 0x24c0e281de8213 0x37c14481090ba6 0x1d9c57e84c70dce 0x6ee05e80df89aa))) (q (q (w 0x230472d82290169 0x16046968361125a 0x1e1c26386991482 0x2d626a8afd095e) (w 0x248c4758667100d 0x14d41a584cb016a 0x77c06f85990396 0xa2426a8afd0126)) (q (w 0x199c40040b58376 0x245c472834b038b 0x77c06f80b50453 0x135457e85d30126) (w 0x6416d81bb0512 0x39da194c5d1025a 0xc840bf853b0b9a 0x7407583011c8e)))) (q (q (q (w 0x135457e81df0b32 0x1dd4144819f049e 0x52408d417f895e 0x3a435184650116) (w 0x7241ab822d139e 0xff431184a5024a 0xb6403880c5080a 0x7cc03680fb0896)) (q (w 0x239448b866d0fc2 0xe240bf88fd122a 0x8740ef8329033e 0x6ec14485d30126) (w 0x1b9c3ba8afd01be 0x12bc26a86a90e46 0x742e8851f098e 0x1c600c82db025a))) (q (q (w 0x88c2da82370b99 0x3c00983390686 0x1c4045c33d0012 0xb5c04940718032) (w 0x96429a40e98bb2 0x246c16487e2824b 0x24420a4c1cb0616 0x187c0a4807f077a)) (q (w 0x49406884e304a6 0x176468785370126 0x1b4439a80e9075a 0x1892074c01d098e) (w 0xe1c0c984490982 0x1b4439a834b00de 0x742ec8093098e 0x4a60378128824b))))) (q (q (q (q (w 0x83c56080af12cd 0x245c24f87bb0b72 0x52441789151222 0x34412783b51466) (w 0x494094807b1cd6 0x3a42ec809305ae 0x1d6c26386d10a5e 0x13a43a984af0f0e)) (q (w 0xb9c4d88d48815f 0x288416b80930ae2 0x740578735075a 0x496132809281d3) (w 0x343c27182470292 0x3a414480d1033e 0x12bc3ba851f0e46 0x7ca074c3a1015e))) (q (q (w 0x19b4260872b07f6 0x9541d68ab50512 0x244448b87e105b2 0xe840748915118a) (w 0x2bc28f87230e6a 0x3b4c0b240e9803a 0xd2c13281010256 0x35345878dfb0136)) (q (w 0x24742d988e68253 0x2242095c88d1236 0x33429e82eb04fe 0xae2066c2890256) (w 0x18f4095c5b907ba 0x351425787870eb6 0x231a094c1290d72 0x72c1858d5d1a4e)))) (q (q (q (w 0x2bf4094809303be 0xe1c14480e909aa 0xb0c0494129815e 0x245c2ce8a5b1002) (w 0x222c47288c51222 0x1a6428f872f0252 0x1d4c2578787098e 0x4a607480af09d2)) (q (w 0xbb416c8b9505b9 0x1494073807b0146 0x131c34c851f0e5e 0x422073c4af0f0e) (w 0x2bf40738289019a 0x3a405784d50ece 0x2bc05e40cd8252 0xaa2066c0cd01d2))) (q (q (w 0x74587809b0442 0x1dd4057819f048e 0x3341448129095e 0x8cc08f851f0e46) (w 0x34428f872306c2 0x4a40668289033e 0x39e2578775015e 0x169400d83570589)) (q (w 0x16e406281f309b2 0x1f84336896f072e 0x24544728911122e 0x67c1c480e711fa) (w 0x4a4066828901a2 0x1c8c38a80af01d2 0x2bf425787750a3e 0x74274875309aa)))))) (q (q (q (q (q (w 0x22e409588ac8037 0x1e1c00d88b51152 0x4b403884af0eb6 0x212407c40718032) (w 0x46a057c87f0f56 0x24c07d813b0112 0xbdc04d8e3e819b 0xf241e185b481cf)) (q (w 0x5cc17f83ab0a6a 0x1c8c4bd8b390512 0x174426386990a3e 0x197a074c4170746) (w 0x3e624d82f5055e 0xf2c1ba82670329 0xb1c2ca85150882 0x14d47508c7b0072))) (q (q (w 0x128a01cc97b05ee 0x814106808505aa 0x24431782bd057e 0x1ec43ea8e8d01f6) (w 0x55414481d31182 0x24c0e58039015e 0x74074897b0ba6 0xe8c2e884c70dce)) (q (w 0x154c17b880081d3 0x131c34c851f0e5e 0x239444584af0f0e 0x47e07489170746) (w 0xa241c980cd0f75 0x55401c85d30fc2 0x23f4462811f12f6 0x17441d180e91116)))) (q (q (q (w 0x24bc582408b8116 0x2234241835500fe 0x7dc37d88211126 0x131c37386d10606) (w 0x176404984e90ea6 0x245c2ce8800819b 0x72c530888b1222 0x17640378093019a)) (q (w 0x147c397801d05ee 0x12bc3c384c70d32 0x2232066c3a30116 0x132c045889312de) (w 0xc455340e98a6a 0xc600e80e71a9a 0x51413380fb02d9 0x200c6d888e70512))) (q (q (w 0x55422089010fc6 0x24c0e581270616 0x165407c80e90062 0x22c17b8ea118f6) (w 0x239a073c0cd0746 0x135a074c8030f0a 0x86207cc185166a 0x71c663811f87de)) (q (w 0x1cbc073831905ee 0x1e1c26386990a3e 0xe8c04584e9095e 0x252c6eb40e7819a) (w 0x2004049831d0642 0x244448b859d14b6 0x39c44588e5118a 0x147c39783a3019a))))) (q (q (q (q (w 0x12bc3c384c70d32 0x33604584e90ea6 0x59c073c2b5112d 0x22b408780930bb2) (w 0x22c066887d1152 0x66096801900e2 0x22342908a310b3d 0xa9c03940719106)) (q (w 0x2a9414b889080e7 0x29404941278512 0x2ae11c80aa814b 0x24a094c239043d) (w 0x26c04940a18142 0x4ae12680928137 0x24a0a4c2390bb5 0x8e4135416d84be))) (q (q (w 0x5fe11c8b4082e7 0x24a0c9c23913cd 0x31a404941958b76 0x81611080928377) (w 0x24a106cc9f0125 0x328404941ef83de 0x87663880928433 0x3b210fcd4d0125)) (q (w 0x1af404940ed8472 0x8b611c89c88443 0x24a119c2390529 0x261404942379bf6) (w 0x93611c8aec848f 0xe4a12aca130125 0x13fc04942598472 0x2a6054809284bf)))) (q (q (q (w 0x24a089c1130125 0x25c049416b82d6 0x9966338092812f 0x24a08ac1150125) (w 0x8e4079416782ce 0x41e11c810681e7 0x24a0d6c2390359 0x8e405a42678ae2)) (q (w 0xc60188092816b 0x90a015c0010055 0x2052049c0b30162 0x114a11ccdf71cd6) (w 0x2002135c31f17ba 0x9fe3dd8325031e 0x4260fb81cb0211 0x204c44282791121))) (q (q (w 0xa26192840c84f3 0x2bc37381f701d5 0x2be0e5801d098e 0x3bfc6358d150db1) (w 0xa56192880081d7 0x3a9214bc7e1031a 0xc8c18f81bd17f6 0x24a473e819e837b)) (q (w 0x12bc26a877515fa 0x6f405742a78506 0x4b4015801d054e 0x17442cc805913ba) (w 0x31ac68a82cc815f 0x7dc12541bd9dfe 0x1b9c57e819f0d86 0x131c26a80d10eea))))))) (q (q (q (q (q (q (w 0x6f467881cb095e 0x4b4015800100b2 0x174466685d10b32 0x2332125c5d113ba) (w 0x27e465881d013e 0x3fc04681b50235 0x1a5c723854f033a 0x72c36184d515fa)) (q (w 0x22fa046c4c70dce 0x424046409f813e 0x13543b384c70dce 0x9e404f80590213) (w 0xac057824b0b32 0x17444ee85d1025a 0x221404688be813f 0x39b2057c12d0056))) (q (q (w 0x131c37381cf03ee 0x7dc0e9419d8396 0x72c0ce8885117e 0x27c2e884c70dce) (w 0x1f820cec12d0056 0x27840758801031a 0x1640ce81b591e6 0x1744666809f025a)) (q (w 0xbbc2b68620839f 0x27846eb8467167e 0xc8c750819d1116 0x27c0e7805909d2) (w 0x3ab20cec5d1199a 0x2340d682511336 0x1b9c28781f7015e 0x3a8477f802b098e)))) (q (q (q (w 0x17442cc81cb025a 0x27c02c819d036a 0x18ea046c1e9025a 0x72429f8745096e) (w 0x6b60fb8e6f0396 0x224c07884d10715 0x100c21181ad00d2 0x1d9c26386e705ca)) (q (w 0xc744cd406989aa 0x22f446686670fea 0x23944f081c4835b 0x39b40d681d3122e) (w 0x1a6750859900d2 0x23cc56f81f7015d 0x1b9c2cc801d110a 0x2be02c85d1098e))) (q (q (w 0x174405780691999 0x27c0ce808d00b2 0xbe2034c12d0056 0x8340c381ef020a) (w 0x74092809b065e 0x8140de82f8811b 0x49404d832f167e 0xebc666801d075e)) (q (w 0x154070409f80d2 0xd404b4055875e 0x61c5338683045e 0x26c197815902a2) (w 0x333413380d3046e 0x404f850f00aa 0x1a409683af046a 0x814199808c806b))))) (q (q (q (q (w 0x49404d832f167e 0x1a41d78ccd00ab 0x594190823a811b 0x61c06b8aa7023a) (w 0x34c11b809b065e 0x2346668001003a 0xd609683af006a 0x274046c01d0609)) (q (w 0xa5a04bc73505ae 0xc2c0878adf01d6 0x1a401a804f003a 0x135457e81df025a) (w 0xd4096802b012e 0x11ac259409780d2 0xb3c15e8dd915be 0x1b9c00e8615055e))) (q (q (w 0x4b40158035098e 0x26c16b82de8137 0x56407880330982 0x27460b8b431526) (w 0x1a401a80970e6a 0xc2c1f58ade812f 0x25c0c8801d0a1e 0x25e034804f006a)) (q (w 0x1a6429182a11115 0xc946e6409b898e 0x152c1448c6b12c6 0x4b426386d1020e) (w 0x27e04b803500d2 0x83c087849f0121 0xd400e809f0a1e 0x24604b8069009e)))) (q (q (q (w 0xd4096810f04f1 0x252404fc069009e 0x24426386d1020e 0x24604b803500d2) (w 0x25e1f6810f0f55 0x23604e87350119 0x9fc08783250875 0x131c368808d020e)) (q (w 0x1a4027803505ae 0x79414a408d825a 0x43c5308adf072e 0x2bf400e81df0616) (w 0x6442748a2309aa 0x4b40158035011a 0x2360348091009e 0xd404f84f91115))) (q (q (w 0x4ec0468069009e 0x27c3534091982e 0x1344038408d811a 0x288c08788831126) (w 0x2340c8407189d2 0x1a402780350122 0x43c04987aa811b 0x24626386d10396)) (q (w 0x1eec05980b11099 0x1b4404680911116 0xd4096801d098e 0x2082046c069009e) (w 0x3c40c38b4300fe 0x222c43f81cb04e2 0x7407082a10136 0x24626386990da2)))))) (q (q (q (q (q (w 0x1fc44b1818d0f9d 0x11ca049c8850636 0xcc26080930542 0x305c5a18a9302b2) (w 0x131c34c8735013a 0x4b4034804f006a 0x24e03480350292 0xaf444182cf053d)) (q (w 0x12bc3c381cb021e 0x13c01a84c70dce 0x239204dc09300d2 0x21fa04fc88b02f6) (w 0x221407880711686 0x24c04f810f0136 0x23404884c70d32 0xac034804f006a))) (q (q (w 0x58c5fe4071825a 0x25c44584f7041e 0x8e2048c01d0322 0x24e0c0843b12c6) (w 0x20046fb8e6b0db1 0x46427b818f12c6 0x244049830b021e 0x131c3688071020e)) (q (w 0xd4096801d011a 0x173c01ac069009e 0x1c6030803480d3 0x2360d9826d0c31) (w 0x1da048cd151029 0x19c40a407788da 0x19e27e8a931046 0x19c21d8eff0121)))) (q (q (q (w 0x2ac443f409198d6 0x86c76a83971342 0x3c40c1813b042a 0x24e01588830176) (w 0x49c049809103b9 0x288c15081e1110a 0x426384e90d32 0x4b40388069009e)) (q (w 0x19c0488c868127 0xacc3944067910a 0xb846c186190576 0x2d2a048c0011ac2) (w 0xc8c0488269008a 0x5742f240459dfe 0x8c40c2818702e6 0x246129896700fe))) (q (q (w 0x24413580f3117d 0xc2c19280450512 0xa3c26386d100ce 0x4b4038804f156a) (w 0xc7c00e86650baa 0x1160498069006a 0x18640b782b700e5 0x33c419582cf09f2)) (q (w 0xc8c1ba8bfb04d2 0x333418584d513b2 0xc7c022850f064a 0x13c01580010baa) (w 0x24c096807100d2 0x17542874045806a 0x1140854073806a 0x13c01a85d5156a))))) (q (q (q (q (w 0x234560409780d2 0x65c04b88f911f6 0x24c2af80730616 0x12bc3c3875b006a) (w 0x13c02284e90ea6 0x2092046c07100d2 0x3454523899d14b6 0x20e2049ce011bee)) (q (w 0x26e1dd80978002 0x95c02b409f803a 0x1fc14888810236 0x27c061814b030a) (w 0x33c40ff81a701f6 0xd400085d50126 0x1a6436884af0eea 0x2342748753098e))) (q (q (w 0x70c0e48197041e 0x11401580730616 0x1c40968069009e 0x24e2ea803480af) (w 0x76202bc057199a 0x23401a80570baa 0x13c0228073041e 0x71a02bc07100d2)) (q (w 0xd413d85d507d6 0x1a427484af0f0e 0x234022805714aa 0x2ad45fe8096806b) (w 0x24c287829104a6 0x74549815100fe 0x1a401a84c70da2 0x19a022c12d00e2)))) (q (q (q (w 0x13c07082a1156a 0x1a401a84c70d32 0x15e049812d00e2 0x3bfc04d8d151511) (w 0x2445fe4067803a 0x131c36880671ba2 0x22fc09c80f280cf 0xa843328ab500ce)) (q (w 0x11404980570a1e 0x131c34c804f003a 0x4b40388069006a 0x3a841908374808b) (w 0x24c28782a1199a 0x1a640278001063a 0x1c40348035098e 0x25aa02bc045025a))) (q (q (w 0xa8407081c707d6 0x11402b809300e6 0xd426384e90d32 0xd60388069009e) (w 0x8a022ccf10c9d 0x7401a8863007e 0x35201ac9750047 0x8c2e881e30baa)) (q (w 0x8c066801a80af 0x2e3d6800a80cf 0x174402b85d500cd 0x34202bc5d103da) (w 0x6400080230206 0x1a6081802280cf 0x1f8403f80fb0235 0xc0407c88fd08ce)))))))) (q (q (q (q (q (q (q (w 0xac02b806700d2 0x415689751c46 0x19e02c80230032 0xcfa038c0eb06d1) (w 0x11f438c83e509d6 0x10ac1ab858d081e 0x31413a826f0c96 0x7cc22582d900da)) (q (w 0x2004038866d0fc2 0x23f448a8917118a 0x9f41158d0f105e 0x15c00e84ab0192) (w 0x6401580010046 0x1c8c257878700ce 0x734015406d8a3e 0x2d411440718032))) (q (q (w 0x1c401180df00b2 0x19c26a8afd00da 0x3ec14d407380ae 0x19b43f081f305b2) (w 0x67c02c8109122a 0x1b406f807100e6 0x13543ba872315fa 0x15c00e84af0a3e)) (q (w 0xac00080230b32 0x19e2e780670032 0x173c01181e30115 0xab4332406780ce) (w 0x162036c023003a 0x1b445c8831028e 0x22d402b88970b02 0x6401580671152)))) (q (q (q (w 0x53401140678b9e 0x173c03380230116 0x25d4711808280cf 0x15c0d5831f08d2) (w 0x1c8c38a84af0eea 0x135457e851f0e5e 0xac000802300ce 0x1fc08d40198032)) (q (w 0x1c623b832680db 0x6401180670035 0x59c1f785c28033 0x225c45688a9021e) (w 0x15c00c800910fa 0xea4093401980ce 0xdd200dc0230206 0xea4191824f0092))) (q (q (w 0x388c3d581030093 0x6c18f846907de 0x19c02b887f006a 0x18400c401b8046) (w 0x1f8c27a802080e7 0x14dc08183a908c6 0x1a6403982a11236 0x8c033801d098e)) (q (w 0x230422340838036 0xeec663408b9cb6 0xa6404583a904b2 0x11a471180690092) (w 0xd40418061063e 0x8c03380570036 0xa84039401b8032 0x4c43e88ad0c16))))) (q (q (q (q (w 0x1a6400d833d0676 0x6e00e8067098e 0xd64e28b630ce5 0x1f3c39582110041) (w 0xe8429a8463005a 0x1c8c55a84c10a6e 0xf7401a80570a3e 0x74257875b0f0e)) (q (w 0x224c448888d0b72 0xb601180670036 0x14d453d84cb0c11 0x157c030893d0412) (w 0x92444884af0eb6 0x21fc441839f0b72 0x224c01184e90ea6 0x6c02b802d111a))) (q (q (w 0x1202016c0670032 0xd4214837f01ca 0x28c3f182631032 0x1dd427483a11a1e) (w 0x9dc54b8197095e 0x247430b84d50ece 0x7dc03082a11236 0x12626386e70d32)) (q (w 0x247402481fd11cd 0x1a6403082a11236 0x19c00c801b098e 0x1242024c02d0046) (w 0x12cc1f2837d0b1a 0x98c26583510c96 0x14dc1d0853508c6 0x1e1c419891b123a)))) (q (q (q (w 0x8c033801b095e 0x20e1d0802280d3 0x14d477f807f04c1 0x94c0bf82410a6e) (w 0x83c04184e309be 0x1b44687806100d2 0x8c00c801b098e 0x15c35c4069805a)) (q (w 0x199c401408380ce 0x12401680830182 0x19c48e806911ce 0xfec16840838036) (w 0x3ec1368615089a 0x8407a844b0c02 0x147c39184af0eea 0x20c13180bd0fc6))) (q (q (w 0x15c024801d1236 0x20e011806700d2 0x379a045c34b0045 0x165c2be800b0a76) (w 0xe1c68a8bfb06ee 0xc2c0e0808b18f6 0x6401680730106 0x15c01184e90ea6)) (q (w 0x47c03380690036 0x1e1c02b808b038e 0x1a6428f872f095e 0x1a400d84e9098e) (w 0x2e01680670106 0x344c2d284ad0899 0x22f44668e6901f6 0x1c8c25787870faa)))))) (q (q (q (q (q (w 0x83c27487530a3e 0x15041378c148117 0x2b446b7844b0b7a 0x83c49188ed0fd2) (w 0x95c1eb8966811b 0x16e456080c50b4a 0x24610788eb0fb2 0x2b446b785bf192d)) (q (w 0x22c0468ba90122 0x14dc0108463034e 0x1e1c3ba875b00f6 0x1b4428f8723095e) (w 0x13a43a984c70d32 0x70c0cb801d041e 0x2f407c407b8616 0x138c129896700fe))) (q (q (w 0x1cc041800b00f6 0x15c016804900d2 0x8c03384c70da2 0x2e00d80190abe) (w 0x16e41ee80350841 0x22d41a2833b067a 0x2c45680199172 0x12bc3ad87870036)) (q (w 0x78c005c02300ce 0xe8c005401b8046 0x132c4b7402d8046 0x223401180358a6a) (w 0x12600d80671126 0x14e263869900a5 0x131c34c82f701d1 0x124011800b04ee)))) (q (q (q (w 0x1b2034c02d00ce 0xbdc40180f9028a 0x239c48080490062 0x6c4bd87e301f6) (w 0x1a40aa802100ce 0x8c01680570016 0x15c4638cc7003a 0x50c533403180ce)) (q (w 0x1b444b382530656 0x1fc04a84c7009a 0xffc4bd815501f2 0xbdc0308ea1199e) (w 0x6c06680570a6a 0xb402480230016 0x74412c404d8062 0x14c0aa8061041e))) (q (q (w 0xb4018804d12f6 0x15c00d80cd0092 0x1c2005c00b0046 0x2c28f872f00ae) (w 0x227a00dc02300ce 0x59c1078a5b03e2 0xcec00d88b901ce 0x15c44b887d0672)) (q (w 0x2c2748753115a 0x74043400b80ce 0xcac18f813e8037 0x1ea408183a9047e) (w 0x219425783ef0eea 0x2c00e88630ba2 0xa8c1dc402d8046 0x4fc1578af907f6))))) (q (q (q (q (w 0x138c11f836103e6 0x14dc1d0802108c6 0x2534021886302ee 0x21e456587231062) (w 0xfbc3d484af0eea 0x219401680230036 0x2c43888770ba2 0x199c4344031803a)) (q (w 0xb443c80310093 0x10c3f7885f0036 0x6e00e800b0046 0x7400580870045) (w 0x1541d78a68805b 0xc600d800b003a 0x21a4026c14509f1 0x21cc02187ef12ea))) (q (q (w 0x217c00d8031003a 0xc600e800b0046 0x8c0188e1110f1 0x6c257878710e6) (w 0x78a00dc00b003a 0x7400d802310c6 0x218c1d140318016 0x21e40168049003a)) (q (w 0x10c3f7885f0062 0x6c011801d0016 0x21ca016c5cf0037 0x1844ba8869009a) (w 0xb400d80430fde 0x8c005801d10be 0x7401a88728037 0xb4011801b10f2)))) (q (q (q (w 0x1f2005c01d0016 0x61a00dcc1f18ea 0x4bc0aa40238142 0x1f6435d87e0805b) (w 0x1c8c0b440318faa 0x19e446640358a3e 0x19ea021c8bf0fea 0xbec005401b8036)) (q (w 0x13618a800a8093 0xc3c0ca85ef0765 0x2a029c00b0622 0xbcc00540558622) (w 0x19e0af800a80af 0x2a034c15b0015 0x53c005406d8612 0x1ce0ab800a80e3))) (q (q (w 0x2a03dc30f0015 0xc4c005407d862e 0x21e146800a8107 0x2a045ca030015) (w 0x2844005408d93fa 0x24e20d800a8123 0x2a04dcaf10015 0x15cc005409f8326)) (q (w 0x2c6504800a815f 0x2a059c2870015 0x12463e40b58986 0x2ee619800a8093) (w 0x2a060cae10015 0xcb400540c38a32 0x336160800a8193 0x2a068c22d0015))))))) (q (q (q (q (q (q (w 0x33c00540d38466 0x35638d800a819f 0x2a06bc24d0015 0x2f9400540df8d16) (w 0x3962d7800a81c3 0x2a073c13d0015 0x319400540e982c2 0x3ce12f800a81d7)) (q (w 0x2a054c0a90015 0x5ac00540f58226 0x41e4fb800a81f3 0x2a084c1150015) (w 0x81c005406380c6 0x166c36a817c8017 0xe9a085c28b09da 0xa2c085863f0a92))) (q (q (w 0x10a071c59b01c6 0x17cc45e410b87d6 0x44e0958a9c821f 0xebc1d980530cde) (w 0x2a402c80f900ce 0x46e2698214822b 0x1cdc010807d05e1 0x496054811f895e)) (q (w 0xd8423a840307a1 0x238447a8127917e 0x1d9c092886b11e6 0x841d784d513b2) (w 0x496054811500b2 0x8c0c180711b99 0x3c410f81bb0116 0xfc03b803503fe)))) (q (q (q (w 0xd605483af0042 0x11ac294840302e9 0x8403e80350de2 0x16409283af0172) (w 0x238201ac1150152 0x1d9c01a88f3024e 0xfc1d784d513b2 0x45402c81250172)) (q (w 0x42201ac0a90042 0x2a42358cf104aa 0x29404c407780ce 0x1a6c07880b10046) (w 0x1f421083c700ee 0x1cd40548021083a 0x8e01a806700b2 0x8c01ac0590469))) (q (q (w 0x6bc02684388047 0x29410e899f1696 0x8dc0c28077956a 0x1640118267048e) (w 0x134c290402380ce 0xebc011811e8213 0x47e02c82350152 0x49612382371999)) (q (w 0x334048835b148d 0x49e03980690276 0x1e8c09381bb0089 0x4ec054851f0e5e) (w 0x16405c807114aa 0x1f40118125075e 0x8844cf4023823e 0x1f6c04581bb0092))))) (q (q (q (q (w 0x147c1b08723018a 0x23cc47c83af117e 0x8408f803f0046 0x1fda011c01d0152) (w 0x236446788bb0212 0x22f408d87f48173 0x3cc08983b2818b 0x164033805301f2)) (q (w 0x19c0c24053875e 0xf1c07980ea81f3 0x3e405083b300ae 0xebc02c806700a6) (w 0x1a6c06e8cfc80a7 0xfec0788021044e 0x29412a83b30162 0xebc02c80530006))) (q (q (w 0x14e01a80670152 0xc4050c46d0241 0x2446e386b08063 0x1cc03480710276) (w 0x3c408280308163 0x2c439180dd84ca 0x4941d7851f0e5e 0x3e6054802100a6)) (q (w 0xfb43ec8d150f69 0x333468a8b028213 0x189452a8057134e 0x16439a80f90036) (w 0x1c402980a90046 0xebc092807300d2 0xe041b680508037 0x1cbc07f80fb01fa)))) (q (q (q (w 0x292411385450e2a 0x100c2c488f50a3e 0x209c477886b00b2 0x23cc45f836111c2) (w 0x6e00d803480a3 0x8dc0c2805900ed 0x6c0338267048e 0x1340b68438806b)) (q (w 0xc45fe80550336 0x1440c1823701e2 0x147c39186410042 0x2c2018c3af0152) (w 0x1c8c397803101ba 0x8432080510a3e 0xdd2018c3af0152 0x1cd404180b30336))) (q (q (w 0xd401880a900b2 0x6e00e80230036 0x99409380730df9 0xf140788d2d0306) (w 0x100c29b8463089a 0x1f407a83af021e 0x253428f87230042 0x6c05480590a5e)) (q (w 0x96c10c4023822a 0x61455a80a50063 0xebc02c806704ce 0x614052811c806b) (w 0x1ea028c0a90306 0xa9402b808b01e6 0x6140268c7b014a 0x14e054807d01ea)))))) (q (q (q (q (q (w 0x6ec11080310309 0x14c00d40318116 0x291a011c0350046 0x6ec04886fd09b6) (w 0x1cc034813b0036 0x1de03e869280a7 0x147c39780530152 0xebc02c80350036)) (q (w 0x4200dc02300e2 0x66c02880238106 0x91c00d803100aa 0x36dc0f5883e8063) (w 0x20c7488dd71b62 0x1460368624806b 0xebc2978ac7006a 0x2a403e80550336))) (q (q (w 0x16439a806700e6 0x854048401b8036 0x7400d8030806b 0x2cec027401b80c2) (w 0x3a446a78d468063 0x1962029cdb1107e 0x26dc1204061880e 0x20c6db40a58a5e)) (q (w 0x3dc22840b19d42 0x3ce2f4862e81bb 0x1fa2058c0550161 0x3d647689231b32) (w 0x2aa07bc1a101c9 0x2ae0c28183005e 0x4a207ccc6d0091 0x34407282930372)))) (q (q (q (w 0x25604a818481fb 0x26041098b03016d 0x2de010873d0e46 0x3e6039806901f1) (w 0x2c1a07fc1170929 0x2afc07b410f96fa 0x3de06f80f68227 0x2b60108cf10159)) (q (w 0x6c2a58c3b01a1 0x1600280fc822b 0x854062846d0211 0x1cbc0f384a70172) (w 0x19ba05cc51f0e7a 0x392061c0d70186 0x2ec07b406580ca 0x19c414140c5803a))) (q (q (w 0x15468580111d42 0x13400e818301b6 0x8403e8ccd0036 0x22c06285cf003a) (w 0x31600e80f70106 0x2d2006c0830019 0x2d605d801d0226 0x3966668b4d0599)) (q (w 0x1514026809f1a15 0x13c45f88e10806 0x35c00e807d0042 0x22c06b80b70036) (w 0x2d403e851f01ca 0x27e00e801b018a 0x27c00180950155 0x27e07c80038036))))) (q (q (q (q (w 0x2d604f86e91999 0x1f6205bcd151999 0x28610a88e10142 0x2dc05085cf0171) (w 0x2d403e802114aa 0x4ec0338071013e 0x1744001c01d0006 0x34408781a2813f)) (q (w 0xba400d854b022a 0x252408682aa8143 0x147c39e801f08c6 0x135457e84c70dce) (w 0x344c47d40b58b22 0x29542578787016a 0x740278bd9006e 0xfe438687c0816b))) (q (q (w 0x32a00fc01f03ea 0xdc05a801f1266 0x135457e851f0e7a 0x1f4050801d009e) (w 0x27c4bf801b0baa 0x7e001804d182e 0x90c24f85e91cf1 0x131c3688bd9006e)) (q (w 0x269a05ac4d515fa 0x371c02f80410b06 0x1a409d80910092 0x1754033807300e2) (w 0x7c033809f01fe 0x7e001801d0036 0x2d202fc5d50005 0x34461d818900fe)))) (q (q (q (w 0x13c0018107182e 0x17c00e809f0036 0x6c04f8107000a 0x82002c003003a) (w 0x295409d801d006a 0x1f4002806700e2 0x11b41bd4035803e 0x238447687f90fb2)) (q (w 0x258c25782150e6e 0x19c0388a55006a 0x1f401080050276 0xe00e8003003e) (w 0x23e440384850fcd 0x2b46788af51032 0x15468580111d42 0x134055808b01b6))) (q (q (w 0x6c06f808301ee 0xbc000807d003a 0x160018183030a 0x2ac02a8ea10045) (w 0x7404b8aa7015a 0x7e0c1800100fa 0x404011c06501f9 0x6c00280c3003e)) (q (w 0x60c0c28001003a 0x13420640058006 0x1346e689ba803f 0x41c60b801f0202) (w 0x6140178005079e 0x1ed2002c0030306 0xac10a87f9031e 0x1a43418048803f))))))))) (q (q (q (q (q (q (q (w 0x1f6201ac07300e2 0x1fe400f818d1a2a 0x295410a809111c2 0x1409d806700e2) (w 0xe001802b00fa 0xc1c475400592f6 0x286200fc8690fb2 0x3a84195824f03f6)) (q (w 0x4402680df04d2 0x3dc05d808300aa 0xc0c18185005e 0x94c0524049803a) (w 0x31ec152801b19ae 0x80c024825905fa 0x15403e807b0022 0x3dc02680bb01b2))) (q (q (w 0x1fc00e801b0106 0xc0c18185005e 0x60c08880228023 0x4400d801d030a) (w 0x2a9c06c80d08093 0x6c0088049023a 0x60c0c2802f003a 0x3dc00e80228023)) (q (w 0x61401780110116 0x4600d801d0306 0x1a437e81271339 0x2ae42da402380e6) (w 0x3a8429a834d05a6 0x4403380690106 0x173c20b800300aa 0x1f641ae87e88093)))) (q (q (q (w 0x118c01281210402 0x7459c85370042 0x131c368851f0e5e 0x17e0418006804b) (w 0x6c2e780490049 0x4403880670276 0x1a024c00300fa 0x19602a80831d42)) (q (w 0x6c012860500bd 0x19402a80710276 0x19c03e80490046 0x322012c0030022) (w 0x1a4048899d0332 0x1f4008807300e2 0x3d202fc0250093 0x9cc152409f86ba))) (q (q (w 0x1f463d805f00ce 0x4403880670006 0x1240028025804a 0x4c40418394800b) (w 0x9c01e849301de 0x1c40028105030e 0x9402a801100e6 0x962e880058006)) (q (w 0x1a40d78b4b00a5 0x12bc3c3807300e2 0x1a52013c01100ce 0xcac0fc805500c2) (w 0x9c041823b000e 0x1f402a80050ba2 0x8404f801e807b 0x1c8c39780f1022e))))) (q (q (q (q (w 0x154013851f1562 0xf400e80a3004a 0x19c038813b00fa 0x8200fc0050022) (w 0x12c0638989042a 0x74037853518f6 0x2d2c0d8899d09ba 0x40c4b18091019a)) (q (w 0x1c40398005003e 0x4409d806900ce 0x88c03140038006 0x2ec12280c1022e) (w 0x1b82002c0670516 0x4603384150c1e 0x331200fc0fb07e5 0x75c2624025812a))) (q (q (w 0x3b40c240278006 0xf603380eb045e 0x25a024c1a907cd 0x6c033803d010e) (w 0xe61d18038807b 0x894479876311c9 0x24e409b404b922e 0x14e001820b0516)) (q (w 0x145c07583e301a9 0xe942d88141042e 0x254666405f8b5a 0x19a406780eb0342) (w 0x19c02f80e1015e 0x1f400185d1009a 0x140aa405f803a 0x140bc40618ba2)))) (q (q (q (w 0x3a401240638006 0x14d42e882590e86 0xc00e801b00ce 0x2a038c69300df) (w 0x174466680b107d6 0x15475083748123 0x17c66680958106 0x17e00185d10122)) (q (w 0x18cc048c00b1999 0x12bc39b8a55013f 0x23e416c80a68147 0x174405140a58fb6) (w 0xc026800500fa 0x12447c400580be 0x82024c7db11e6 0x54c033801d05c6))) (q (q (w 0x33c42e780a38092 0x17c002807d0042 0x16026801d0036 0x3152029c06700a5) (w 0x23ea053c3eb0162 0x13c05380ab92de 0x25cc00680d2814f 0xc02a801b053a)) (q (w 0xc60188880801b 0x118c253873913e2 0x14c52a85d5001a 0x3152006c07d009a) (w 0x1a403982cd0dd2 0x175404885d5001a 0x1f4581810a801b 0x10dc1ab822680a7)))))) (q (q (q (q (q (w 0x10bc68584eb07f6 0x15043a2840907ca 0x22fc2bb80fb002e 0x1f6c47788fb0ff6) (w 0x157c026806700a6 0x1e1c03e80030baa 0x842748753095e 0x14027801d001a)) (q (w 0x3452a80a6801b 0x1402685d500fa 0x19c0508010801b 0x340a440118006) (w 0x3b5a00bc0050036 0xcc165861510a2 0xba460b80d316ce 0x295439a801b009e))) (q (q (w 0x2d0a019c003009a 0x118c3ae8015050a 0xc07389a707f2 0x295439a803300d2) (w 0x5c0558015809a 0x13403e801114aa 0x46002800d009e 0x3c402e830d057d)) (q (w 0x34c068856f04da 0x19c2a58033982e 0x3400e84d51322 0xc00b801b000a) (w 0x6c083803280a7 0x32da019c01d0006 0x19401b82bf01f6 0x1cc312826d00ae)))) (q (q (q (w 0x5c029803300d2 0x4401084d51322 0x74001800d0e6a 0x23ea006c01b000a) (w 0x1f46858d130c66 0x4602780670516 0x4404f807d14a9 0x12bc3c38737009a)) (q (w 0x5e2ea80118006 0x74001807d01c5 0x1400680108067 0x12c00a80a48023) (w 0x1cd4008807d01c6 0x264400e8003002e 0x1400684d515fa 0xb6409a40058036))) (q (q (w 0x24ac1f587db01f6 0xc02685d50086 0x33c400e802100fa 0x33c4051800d000a) (w 0x34002807d0042 0x16026801d0036 0x34b426e806d0c21 0x62c29b8463089e)) (q (w 0x26dc09d80670402 0x14bc12c801f13b2 0x1f4010803909aa 0x6c2e785d100c2) (w 0x36001804d003a 0x4600185d50059 0x614553802f01a5 0x74001801b0306))))) (q (q (q (q (w 0x1e8c308883a802b 0x5409d806d172e 0x13a43c38a230746 0x1754008807d095e) (w 0x142008c00d0006 0x2ce400a806700e6 0xc00680110e6a 0x2f40338026801b)) (q (w 0x2f2008c0030baa 0x5e39a80030066 0x41c1d4878d0131 0x2ec0088063002e) (w 0x2fa008c00d0006 0x19c349401784d2 0x134038401f802a 0x34008807d004f))) (q (q (w 0x1f4026801f005b 0x14006c00d0022 0x4600e81d4800b 0x7e00e80050815) (w 0x740418ea11589 0x21ac0598957005f 0x21da019c01d0006 0x7c39a80330662)) (q (w 0x1ac43484d30022 0xc02687ef0f9a 0x46002801d10d6 0x8443c846d0cf1) (w 0x1f34435801100fa 0x7402680050fde 0x7e03580bc8023 0x7400180110baa)))) (q (q (q (w 0xd6c4344033800a 0x5443c813b00ce 0x21cc432803300fa 0x143f785cf0baa) (w 0x7a019c01d009a 0x740088003000a 0xf3c3c6808c803f 0x1400e80bb003e)) (q (w 0x1540178a5e803f 0xbe002801d10ca 0x1dc033806f0029 0x7c008804d005e) (w 0x214403a8040805f 0x54434813b09ba 0x17441d188730e6a 0x44001804d0fde))) (q (q (w 0x7c03e88790066 0x56017801d000a 0x5403e80270021 0x48c4394011803e) (w 0x5443b8ce90022 0x21c400f807d10f2 0x1600e80050066 0x21c06d809b08e5)) (q (w 0x4603380970306 0x17440008a550089 0x1f4015801b0506 0x740028011009a) (w 0xb402f85cf0006 0x4600e8005007e 0x1400e80030079 0x175401840158022))))))) (q (q (q (q (q (w 0x1f402684af0f0e 0x5a008c011002a 0xd402a80070052 0x10345a1809d182e) (w 0x5c2003c005009a 0x3ab40ff80fb031a 0x2546788049000e 0xac000801b0106)) (q (w 0x4400a801d007e 0x14001804d081a 0x74002803f001a 0x15c0d286248003) (w 0x25f40478c6c800b 0x40458d150016 0x34545a68c6c800f 0x12005c0010116))) (q (q (w 0x16001806900ce 0x145a6800b133d 0x468a808b000e 0x282c3dd4005999a) (w 0x3aa003c1190f62 0x22c00181a100ae 0x40338183020a 0x1041af803a8017)) (q (w 0x1ec748823d0276 0x6c44ce899f0016 0x6bc0d08b4b034a 0x258c045810700ae) (w 0xc03e8005009a 0xe8400040058002 0xe1c1ba400b800a 0x1402a8bfb0106)))) (q (q (q (w 0x3600580030002 0x1ec43da839f0f79 0x173c27487530f86 0x1540ed82cb0a76) (w 0x1f429b8c1f12f6 0x341c3808b0016 0x460008003000a 0x56008801d00f1)) (q (w 0x82431183f7008d 0x38ac26e86cd0502 0x1fd44638e690aea 0x232c45e88cd103a) (w 0x1d4c26386e707de 0x118c0d384e913e2 0xedc00d84d5126e 0xb4413685cf036e))) (q (q (w 0x1540ed82cb0a76 0x1f429b8c1f12f6 0xe1c045800b009a 0x440008003000a) (w 0x1c3e04011802a 0x6c26a8afd0042 0x344bd801d070e 0x1e0088001000a)) (q (w 0x1c12e862f1a7d 0x355200ac01b0022 0x61c462881d01e2 0x1fc04480850102) (w 0x69c28f87230042 0xedc26a893708c6 0x440c58537036e 0xe1c26386d10016))))) (q (q (q (q (w 0x14006897b003a 0x2e003801b0002 0x1c005801500f1 0x1d0c15d4007803a) (w 0x258c0838057034a 0x22c4bd80070a6a 0x60018001000a 0x240004003867a)) (q (w 0x1e19d8000800b 0x2004c3370001 0x4c000400b801e 0x3e19c8000801b) (w 0x14005800d0599 0x1d8403e80188023 0x1904274852f13e2 0x173c456889b00b6))) (q (q (w 0x20c0df40138002 0x8c012805517f6 0x170c22282b100fa 0x225c2e7801307de) (w 0x228c002800d0002 0x4e000889707d6 0x151426583eb0a01 0x218c44d80930806)) (q (w 0x173c45680130dc6 0x4070889f112e 0x340038003000a 0xae2009c00f0016) (w 0xe7200ac32b059e 0x16c520801504a6 0x2bf400888971136 0x4c45481cb09aa)))) (q (q (q (w 0x3c406e40158002 0xd84079807f030e 0x1c8c44b80151a4e 0x2bf426386e70a3e) (w 0x400988a909aa 0x24c5ca8588802b 0x5437188631136 0x4c45488970022)) (q (w 0x1400580e1113e 0x40038003001a 0x2dbc33f4003801e 0x87c11b80f10276) (w 0xfac1f788a30b86 0x22b444d851f0e5e 0x227c00180590152 0x225c00988a901c2))) (q (q (w 0x1c0078001000a 0xa003c3cf0007 0x2e0078009165a 0x228c00583f90b85) (w 0xa005c0050002 0x4cc431400d8baa 0x97400688a90c5e 0x3c0058a330b86)) (w 0x1400380010006 0x3c00480031ce6 0x41d780028003 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z885 := (m.upC 17 0 [16, 19] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h40 h55 h56 h59 h61 h79 h80 h94 h95 h96 h111 h123 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577735 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3955,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1021,Z2070,Z2946⟩,⟨⟨Z303,Z4054,Z303,Z303⟩,Z1262,Z2252,Z3317⟩,⟨⟨(R u79 Z539 79),Z4143,(R u79 Z539 79),(R u79 Z539 79)⟩,(R (R (R Z1470 u30 30) u31 31) u61 61),Z2368,Z3637⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),(R u40 (R u34 Z1810 34) 40),(R u56 Z2652 56),Z3864⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3995,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1074,Z2114,Z2977⟩,⟨⟨(R u79 Z340 79),Z4085,(R u79 Z340 79),(R u79 Z340 79)⟩,(R u82 Z1316 82),Z2271,Z3372⟩,⟨⟨Z571,Z4166,Z571,Z571⟩,(R u96 (R u94 Z1540 94) 96),(R u63 Z2396 63),Z3721⟩,⟨(R u82 (R u65 Z862 65) 82),Z1880,(R (R Z2721 u55 55) u61 61),Z3896⟩⟩,⟨⟨⟨Z161,Z4017,Z161,Z161⟩,(R (R Z1153 u31 31) u55 55),(R u98 Z2161 98),Z3071⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z4106,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,Z1370,(R (R Z2323 u111 111) u125 125),Z3506⟩,⟨Z626,(R u98 Z1730 98),Z2512,Z3764⟩,⟨Z917,(R u34 Z1922 34),(R u56 Z2767 56),Z3916⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4036,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1211,(R (R Z2222 u111 111) u123 123),Z3177⟩,⟨⟨(R u65 Z452 65),Z4124,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u96 Z1421 96),Z2342,Z3575⟩,⟨Z663,Z1763,Z2598,Z3829⟩,⟨Z966,(R (R Z2006 u104 104) u111 111),(R u56 Z2872 56),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3960,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1027,Z2083,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z310,Z4058,Z310,Z310⟩,Z1274,Z2256,Z3325⟩,⟨⟨(R u79 Z545 79),Z4149,(R u79 Z545 79),(R u79 Z545 79)⟩,(R u94 Z1479 94),Z2374,Z3661⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u98 Z1829 98),Z2656,Z3874⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4000,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z1083 18),(R u34 Z2122 34),Z2991⟩,⟨⟨(R u79 Z346 79),Z4092,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u94 (R u82 Z1325 82) 94),Z2275,Z3437⟩,⟨Z595,(R u96 (R u94 Z1643 94) 96),Z2448,Z3733⟩,⟨(R u18 Z894 18),Z1892,(R u119 Z2727 119),Z3901⟩⟩,⟨⟨⟨Z186,Z4022,Z186,Z186⟩,(R u119 Z1162 119),Z2181,(R Z3093 u59 59)⟩,⟨⟨(R u1 Z420 1),Z4111,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R Z1390 u95 95) u123 123),(R (R Z2328 u111 111) u125 125),Z3536⟩,⟨Z638,(R u98 Z1736 98),Z2538,Z3784⟩,⟨Z934,(R u98 Z1948 98),(R Z2800 u120 120),Z3921⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4040,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u96 Z1225 96),Z2228,(R (R Z3201 u30 30) u61 61)⟩,⟨⟨(R Z484 u2 2),Z4130,(R Z484 u2 2),(R Z484 u2 2)⟩,(R u96 Z1427 96),Z2348,Z3586⟩,⟨Z678,Z1768,(R (R Z2620 u55 55) u59 59),Z3840⟩,⟨(R u18 Z972 18),(R u56 (R u40 Z2017 40) 56),(R u56 (R u40 Z2878 40) 56),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3984,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1039,Z2093,(R Z2963 u125 125)⟩,⟨⟨Z329,Z4063,Z329,Z329⟩,Z1283,Z2261,Z3331⟩,⟨⟨(R u79 Z551 79),Z4153,(R u79 Z551 79),(R u79 Z551 79)⟩,(R u96 (R u94 Z1527 94) 96),Z2378,Z3683⟩,⟨Z795,Z1852,Z2682,Z3880⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4006,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u94 (R u82 Z1113 82) 94),(R u98 Z2145 98),Z2997⟩,⟨⟨(R u40 Z362 40),Z4098,(R u40 Z362 40),(R u40 Z362 40)⟩,Z1341,(R Z2297 u61 61),Z3473⟩,⟨(R Z612 u80 80),(R u34 (R u1 Z1666 1) 34),(R (R (R Z2482 u104 104) u111 111) u128 128),Z3741⟩,⟨(R u82 Z903 82),Z1900,(R u119 Z2742 119),Z3906⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4026,(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z1176 u95 95),(R Z2196 u59 59),Z3112⟩,⟨⟨(R u65 Z434 65),Z4115,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1397,Z2332,Z3543⟩,⟨(R u79 Z648 79),(R u98 Z1742 98),(R u34 (R u18 Z2557 18) 34),Z3801⟩,⟨Z938,(R u40 Z1959 40),(R u127 (R u119 Z2846 119) 127),Z3926⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4044,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1239,Z2235,(R u63 Z3235 63)⟩,⟨⟨Z512,Z4134,Z512,Z512⟩,(R u96 Z1437 96),Z2357,Z3594⟩,⟨(R u94 Z703 94),Z1789,(R u119 Z2626 119),Z3849⟩,⟨(R u82 Z999 82),(R u56 (R u40 Z2025 40) 56),Z2920,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3991,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1063,Z2103,Z2968⟩,⟨⟨Z333,Z4081,Z333,Z333⟩,(R u18 Z1290 18),Z2267,Z3339⟩,⟨⟨(R u79 Z557 79),Z4159,(R u79 Z557 79),(R u79 Z557 79)⟩,(R u94 Z1535 94),(R u63 Z2385 63),Z3703⟩,⟨(R u18 (R u1 Z836 1) 18),Z1867,Z2700,Z3884⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4012,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1129,(R u98 Z2154 98),Z3007⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4102,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,(R (R Z1363 u31 31) u59 59),Z2307,Z3493⟩,⟨(R Z617 u80 80),(R u98 (R u65 Z1692 65) 98),(R (R (R Z2487 u80 80) u104 104) u128 128),Z3759⟩,⟨(R u82 Z910 82),(R u40 (R u34 Z1906 34) 40),(R u56 Z2755 56),Z3911⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4031,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1188,Z2211,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u65 Z446 65),Z4119,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1404,Z2337,Z3561⟩,⟨(R u79 Z657 79),Z1752,(R u98 (R u82 Z2583 82) 98),Z3823⟩,⟨Z952,(R Z1984 u55 55),(R u127 (R u119 Z2852 119) 127),Z3930⟩⟩,⟨⟨⟨Z289,Z4049,Z289,Z289⟩,Z1251,Z2242,(R u63 Z3267 63)⟩,⟨⟨Z521,Z4139,Z521,Z521⟩,Z1444,Z2363,Z3620⟩,⟨(R u94 Z717 94),Z1795,Z2636,Z3860⟩,⟨(R u82 Z1009 82),(R u56 (R u40 Z2031 40) 56),(R (R Z2933 u59 59) u61 61),Z3951⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3956,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1023,Z2076,Z2947⟩,⟨⟨Z304,Z4055,Z304,Z304⟩,Z1264,Z2253,Z3318⟩,⟨⟨Z542,Z4144,Z542,Z542⟩,(R (R (R Z1471 u30 30) u31 31) u61 61),Z2369,Z3639⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R u40 (R u34 Z1811 34) 40),(R u56 Z2653 56),Z3866⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3996,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1075,Z2115,Z2978⟩,⟨⟨(R u79 Z341 79),Z4086,(R u79 Z341 79),(R u79 Z341 79)⟩,(R u94 (R u82 Z1319 82) 94),Z2272,Z3412⟩,⟨⟨Z574,Z4167,Z574,Z574⟩,(R u96 (R u94 Z1541 94) 96),(R u63 Z2399 63),Z3722⟩,⟨(R u82 (R u65 Z864 65) 82),Z1881,(R (R Z2722 u55 55) u61 61),Z3898⟩⟩,⟨⟨⟨Z172,Z4018,Z172,Z172⟩,(R (R Z1154 u31 31) u55 55),(R u98 Z2163 98),Z3086⟩,⟨⟨Z406,Z4107,Z406,Z406⟩,Z1381,(R Z2324 u111 111),Z3515⟩,⟨Z627,(R u98 Z1731 98),Z2513,Z3765⟩,⟨Z922,(R u98 Z1936 98),(R u56 Z2768 56),Z3917⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4037,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u96 Z1213 96),Z2223,(R Z3198 u61 61)⟩,⟨⟨Z460,Z4126,Z460,Z460⟩,Z1424,Z2343,Z3577⟩,⟨Z664,Z1764,(R (R Z2615 u55 55) u59 59),Z3830⟩,⟨Z967,(R u56 (R u40 Z2014 40) 56),(R u56 (R u40 Z2873 40) 56),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3981,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1032,Z2086,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z316,Z4059,Z316,Z316⟩,Z1277,Z2257,Z3326⟩,⟨⟨Z547,Z4150,Z547,Z547⟩,(R u94 Z1481 94),Z2375,Z3665⟩,⟨Z788,(R u98 Z1839 98),(R u56 Z2664 56),Z3875⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4002,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1100 u30 30),(R u34 Z2125 34),Z2992⟩,⟨⟨Z349,Z4093,Z349,Z349⟩,(R u82 Z1329 82),Z2276,Z3439⟩,⟨Z599,(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R u40 Z2450 40),Z3735⟩,⟨(R u18 (R Z900 u2 2) 18),Z1893,(R u119 Z2729 119),Z3902⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4023,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u119 Z1165 119),(R Z2191 u59 59),(R Z3094 u59 59)⟩,⟨⟨(R u1 Z423 1),Z4112,(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R Z1392 u95 95) u123 123),Z2329,Z3538⟩,⟨(R u79 Z645 79),(R u98 Z1737 98),Z2539,Z3786⟩,⟨Z935,(R u98 Z1949 98),(R Z2802 u120 120),Z3922⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4041,(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1231 u120 120),Z2229,(R u94 Z3222 94)⟩,⟨⟨Z486,Z4131,Z486,Z486⟩,Z1429,Z2349,Z3589⟩,⟨(R Z694 u30 30),Z1777,(R u119 Z2621 119),Z3842⟩,⟨Z995,(R u56 (R u40 Z2019 40) 56),(R u56 (R u40 Z2879 40) 56),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3985,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1043,Z2094,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z330,Z4064,Z330,Z330⟩,Z1285,Z2262,Z3333⟩,⟨⟨Z554,Z4155,Z554,Z554⟩,(R u96 (R u94 Z1528 94) 96),Z2379,Z3684⟩,⟨(R (R Z802 u15 15) u32 32),Z1854,Z2693,Z3881⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4007,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1114 82),(R u98 Z2148 98),Z2998⟩,⟨⟨(R u40 Z373 40),Z4099,(R u40 Z373 40),(R u40 Z373 40)⟩,Z1343,(R Z2299 u61 61),Z3475⟩,⟨(R Z613 u80 80),(R u34 (R u1 Z1668 1) 34),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3745⟩,⟨(R u82 Z906 82),Z1901,Z2745,Z3907⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4027,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1182,Z2198,Z3113⟩,⟨⟨(R u65 Z437 65),Z4116,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1398,Z2333,Z3553⟩,⟨Z651,(R u98 (R Z1745 u66 66) 98),(R u34 (R u18 Z2560 18) 34),Z3803⟩,⟨Z941,(R u40 Z1962 40),(R u127 (R u119 Z2847 119) 127),Z3927⟩⟩,⟨⟨⟨Z275,Z4045,Z275,Z275⟩,Z1242,Z2236,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z515,Z4135,Z515,Z515⟩,(R u96 Z1438 96),Z2358,Z3595⟩,⟨Z704,Z1790,(R u119 Z2627 119),Z3854⟩,⟨(R u82 Z1000 82),(R u56 (R u40 Z2027 40) 56),Z2921,Z3948⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3992,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1069,Z2106,Z2969⟩,⟨⟨(R u79 Z334 79),Z4082,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u18 Z1297 18),Z2268,Z3341⟩,⟨⟨Z558,Z4160,Z558,Z558⟩,(R u94 Z1536 94),(R u63 Z2388 63),Z3716⟩,⟨(R u18 (R u1 Z838 1) 18),Z1872,Z2707,Z3885⟩⟩,⟨⟨⟨Z146,Z4013,Z146,Z146⟩,Z1132,(R u98 Z2157 98),Z3015⟩,⟨⟨(R Z402 u104 104),Z4103,(R Z402 u104 104),(R Z402 u104 104)⟩,(R (R Z1364 u31 31) u59 59),Z2309,Z3495⟩,⟨Z618,(R u98 (R u65 Z1694 65) 98),Z2488,Z3760⟩,⟨(R u82 Z912 82),(R u34 Z1910 34),(R u56 Z2756 56),Z3912⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4032,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u56 Z1189 56),(R (R Z2217 u111 111) u123 123),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R u65 Z447 65),Z4121,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1410,Z2338,Z3564⟩,⟨(R u79 Z658 79),Z1753,(R u98 (R u82 Z2586 82) 98),Z3826⟩,⟨Z960,Z1997,(R (R u119 Z2855 119) u120 120),Z3931⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4051,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1254,Z2243,(R u63 (R u56 Z3269 56) 63)⟩,⟨⟨Z522,Z4140,Z522,Z522⟩,Z1447,Z2364,Z3632⟩,⟨(R Z719 u80 80),Z1796,(R u119 Z2639 119),Z3861⟩,⟨(R u82 Z1010 82),Z2064,(R (R Z2934 u59 59) u61 61),Z3952⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3958,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1025,Z2077,Z2948⟩,⟨⟨Z306,Z4056,Z306,Z306⟩,Z1265,Z2254,Z3323⟩,⟨⟨(R u79 Z543 79),Z4147,(R u79 Z543 79),(R u79 Z543 79)⟩,(R (R Z1473 u31 31) u61 61),Z2370,Z3641⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R u98 Z1827 98),(R u56 Z2654 56),Z3868⟩⟩,⟨⟨⟨Z113,Z3998,Z113,Z113⟩,Z1076,Z2116,Z2989⟩,⟨⟨(R u79 Z343 79),Z4090,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u82 Z1322 82),Z2273,Z3432⟩,⟨Z588,(R u96 (R u94 Z1542 94) 96),Z2435,Z3724⟩,⟨(R u82 (R u65 Z866 65) 82),Z1886,(R (R Z2724 u55 55) u61 61),Z3899⟩⟩,⟨⟨⟨Z173,Z4020,Z173,Z173⟩,(R (R Z1155 u31 31) u55 55),Z2170,Z3087⟩,⟨⟨(R u1 Z414 1),Z4108,(R u1 Z414 1),(R u1 Z414 1)⟩,(R Z1388 u95 95),(R (R Z2325 u111 111) u125 125),Z3517⟩,⟨Z628,(R u98 Z1732 98),Z2525,Z3773⟩,⟨Z924,(R u98 Z1937 98),Z2787,Z3918⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4038,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u96 Z1216 96),Z2224,(R (R Z3199 u30 30) u61 61)⟩,⟨⟨Z471,Z4127,Z471,Z471⟩,(R u96 Z1425 96),Z2344,Z3578⟩,⟨Z669,Z1765,(R (R Z2616 u55 55) u59 59),Z3835⟩,⟨Z969,(R u40 Z2015 40),(R u56 (R u40 Z2876 40) 56),Z3937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3982,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1037,Z2088,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z319,Z4060,Z319,Z319⟩,Z1280,Z2258,Z3327⟩,⟨⟨Z548,Z4151,Z548,Z548⟩,Z1490,Z2376,Z3670⟩,⟨Z790,(R u98 Z1840 98),(R u56 Z2665 56),Z3876⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4004,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1103 82),(R u34 Z2126 34),Z2994⟩,⟨⟨Z353,Z4094,Z353,Z353⟩,(R u94 (R u82 Z1331 82) 94),Z2281,Z3456⟩,⟨Z601,Z1659,(R u40 Z2453 40),Z3737⟩,⟨(R u82 Z901 82),Z1894,(R u119 Z2738 119),Z3904⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4024,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u119 Z1171 119),(R Z2193 u59 59),(R Z3096 u59 59)⟩,⟨⟨(R u1 Z424 1),Z4113,(R u1 Z424 1),(R u1 Z424 1)⟩,(R (R Z1393 u95 95) u123 123),Z2330,Z3539⟩,⟨(R u79 Z646 79),(R u98 Z1739 98),Z2541,Z3787⟩,⟨Z936,(R Z1955 u104 104),(R Z2805 u120 120),Z3923⟩⟩,⟨⟨⟨Z249,Z4042,Z249,Z249⟩,Z1235,Z2230,(R u94 Z3223 94)⟩,⟨⟨(R Z509 u66 66),Z4132,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u96 Z1432 96),Z2354,Z3591⟩,⟨(R Z695 u30 30),Z1780,Z2623,Z3847⟩,⟨(R u82 Z997 82),(R u40 Z2020 40),(R u56 (R Z2881 u55 55) 56),Z3943⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3986,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1046,Z2096,Z2965⟩,⟨⟨(R u79 Z331 79),Z4079,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1286,Z2265,Z3335⟩,⟨⟨(R u79 Z555 79),Z4156,(R u79 Z555 79),(R u79 Z555 79)⟩,(R u96 (R u94 Z1529 94) 96),Z2380,Z3686⟩,⟨Z830,Z1860,(R Z2696 u120 120),Z3882⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4008,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u94 (R u82 Z1119 82) 94),(R u98 Z2151 98),Z3003⟩,⟨⟨Z385,Z4100,Z385,Z385⟩,Z1344,(R Z2300 u61 61),Z3488⟩,⟨(R Z614 u80 80),(R u34 (R u1 Z1669 1) 34),(R (R (R (R Z2485 u80 80) u104 104) u111 111) u128 128),Z3756⟩,⟨(R u82 Z907 82),Z1903,(R Z2751 u125 125),Z3908⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4028,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1185,Z2200,Z3117⟩,⟨⟨(R u65 Z440 65),Z4117,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1402,Z2335,Z3559⟩,⟨Z654,Z1746,(R u34 (R u18 Z2561 18) 34),Z3806⟩,⟨Z948,(R u40 Z1965 40),(R u127 (R u119 Z2849 119) 127),Z3928⟩⟩,⟨⟨⟨Z287,Z4047,Z287,Z287⟩,Z1247,Z2239,(R u63 Z3265 63)⟩,⟨⟨Z516,Z4136,Z516,Z516⟩,(R u96 Z1439 96),Z2359,Z3596⟩,⟨(R u94 Z705 94),Z1792,(R u119 Z2632 119),Z3858⟩,⟨(R u82 Z1007 82),(R u56 (R u40 Z2028 40) 56),Z2922,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3993,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1070,Z2109,Z2971⟩,⟨⟨(R u79 Z335 79),Z4083,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u18 Z1303 18),Z2269,Z3343⟩,⟨⟨Z562,Z4161,Z562,Z562⟩,(R u96 (R u94 Z1538 94) 96),(R u63 Z2390 63),Z3718⟩,⟨(R u18 (R u1 Z840 1) 18),Z1874,Z2710,Z3886⟩⟩,⟨⟨⟨Z150,Z4014,Z150,Z150⟩,Z1141,(R u98 Z2158 98),Z3016⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z4104,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,(R (R Z1366 u31 31) u59 59),Z2311,Z3496⟩,⟨Z624,(R u98 (R u65 Z1695 65) 98),Z2499,Z3762⟩,⟨(R u82 Z914 82),(R u40 (R u34 Z1916 34) 40),(R u56 Z2757 56),Z3913⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4033,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u56 Z1192 56),(R (R Z2219 u111 111) u123 123),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u65 Z449 65),Z4122,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1414,Z2339,Z3572⟩,⟨(R u79 Z659 79),Z1754,(R u98 (R u82 Z2587 82) 98),Z3827⟩,⟨Z961,(R u119 Z2000 119),(R u56 Z2870 56),Z3932⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4052,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1259,Z2249,(R u63 Z3270 63)⟩,⟨⟨Z528,Z4141,Z528,Z528⟩,Z1464,Z2365,Z3633⟩,⟨(R u79 Z761 79),Z1799,(R Z2644 u123 123),Z3862⟩,⟨(R u82 Z1011 82),Z2065,(R (R Z2935 u59 59) u61 61),Z3953⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3959,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1026,Z2080,Z2958⟩,⟨⟨Z307,Z4057,Z307,Z307⟩,Z1268,Z2255,Z3324⟩,⟨⟨(R u79 Z544 79),Z4148,(R u79 Z544 79),(R u79 Z544 79)⟩,(R u94 Z1478 94),Z2371,Z3644⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R u98 Z1828 98),Z2655,Z3873⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3999,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z1077 18),(R u34 Z2119 34),Z2990⟩,⟨⟨(R u79 Z344 79),Z4091,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u82 Z1323 82),Z2274,Z3433⟩,⟨Z590,(R u94 Z1551 94),(R u40 Z2446 40),Z3725⟩,⟨(R u18 Z885 18),Z1887,(R (R Z2726 u55 55) u61 61),Z3900⟩⟩,⟨⟨⟨Z175,Z4021,Z175,Z175⟩,Z1158,Z2179,(R Z3092 u59 59)⟩,⟨⟨(R u1 Z417 1),Z4109,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1389 u95 95) u123 123),(R (R Z2326 u111 111) u125 125),Z3531⟩,⟨Z637,(R u98 Z1735 98),Z2537,Z3774⟩,⟨Z926,(R u98 Z1938 98),Z2789,Z3920⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4039,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u96 Z1222 96),Z2226,(R (R Z3200 u30 30) u61 61)⟩,⟨⟨Z472,Z4128,Z472,Z472⟩,(R u96 Z1426 96),Z2345,Z3579⟩,⟨Z671,Z1766,(R (R Z2619 u55 55) u59 59),Z3837⟩,⟨Z970,(R u40 Z2016 40),(R u56 Z2877 56),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3983,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1038,Z2089,(R Z2962 u123 123)⟩,⟨⟨(R u79 Z328 79),Z4062,(R u79 Z328 79),(R u79 Z328 79)⟩,Z1282,Z2259,Z3328⟩,⟨⟨(R u79 Z550 79),Z4152,(R u79 Z550 79),(R u79 Z550 79)⟩,(R (R Z1499 u95 95) u125 125),Z2377,Z3682⟩,⟨Z792,(R u98 Z1841 98),Z2681,Z3879⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4005,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u94 (R u82 Z1107 82) 94),(R u34 Z2134 34),Z2995⟩,⟨⟨(R u40 Z357 40),Z4097,(R u40 Z357 40),(R u40 Z357 40)⟩,(R u94 (R u82 Z1332 82) 94),Z2283,Z3458⟩,⟨Z611,(R u34 (R u1 Z1663 1) 34),Z2458,Z3739⟩,⟨(R u82 Z902 82),Z1898,(R u119 Z2739 119),Z3905⟩⟩,⟨⟨⟨Z194,Z4025,Z194,Z194⟩,(R u119 Z1174 119),(R Z2195 u59 59),Z3111⟩,⟨⟨(R u1 Z426 1),Z4114,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1394,Z2331,Z3540⟩,⟨(R u79 Z647 79),(R u98 Z1740 98),(R u34 (R u18 Z2551 18) 34),Z3789⟩,⟨Z937,Z1958,(R u127 (R u119 Z2843 119) 127),Z3924⟩⟩,⟨⟨⟨Z261,Z4043,Z261,Z261⟩,Z1236,Z2233,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R Z510 u66 66),Z4133,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u96 Z1433 96),Z2356,Z3593⟩,⟨Z702,Z1781,Z2624,Z3848⟩,⟨(R u82 Z998 82),(R u56 (R u40 Z2021 40) 56),Z2912,Z3944⟩⟩⟩,⟨⟨⟨⟨Z88,Z3990,Z88,Z88⟩,Z1058,Z2102,Z2966⟩,⟨⟨Z332,Z4080,Z332,Z332⟩,Z1288,Z2266,Z3337⟩,⟨⟨(R u79 Z556 79),Z4157,(R u79 Z556 79),(R u79 Z556 79)⟩,(R u96 (R u94 Z1530 94) 96),Z2381,Z3697⟩,⟨(R u18 (R u1 Z833 1) 18),Z1866,(R Z2699 u120 120),Z3883⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4011,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u94 (R u82 Z1120 82) 94),(R u98 Z2152 98),Z3004⟩,⟨⟨(R Z400 u80 80),Z4101,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1355,(R Z2302 u61 61),Z3491⟩,⟨(R Z616 u80 80),(R u98 (R u65 Z1689 65) 98),(R (R (R (R Z2486 u80 80) u104 104) u111 111) u128 128),Z3758⟩,⟨(R u82 Z909 82),Z1905,Z2753,Z3909⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4029,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u56 Z1186 56),Z2205,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u65 Z443 65),Z4118,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1403,Z2336,Z3560⟩,⟨(R u79 Z656 79),Z1751,(R u98 (R u82 Z2577 82) 98),Z3809⟩,⟨Z951,Z1971,(R u127 (R u119 Z2850 119) 127),Z3929⟩⟩,⟨⟨⟨Z288,Z4048,Z288,Z288⟩,Z1248,Z2241,(R u63 (R u56 Z3266 56) 63)⟩,⟨⟨Z520,Z4138,Z520,Z520⟩,Z1440,Z2361,Z3613⟩,⟨(R u94 Z716 94),Z1794,(R u119 Z2633 119),Z3859⟩,⟨(R u82 Z1008 82),(R u56 (R u40 Z2030 40) 56),Z2932,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3994,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1072,Z2112,Z2972⟩,⟨⟨Z336,Z4084,Z336,Z336⟩,(R Z1311 u30 30),Z2270,Z3347⟩,⟨⟨Z565,Z4165,Z565,Z565⟩,(R u96 (R u94 Z1539 94) 96),(R u63 Z2394 63),Z3719⟩,⟨(R u82 (R u65 Z859 65) 82),Z1875,Z2719,Z3895⟩⟩,⟨⟨⟨Z159,Z4016,Z159,Z159⟩,(R (R Z1151 u31 31) u55 55),(R u98 Z2160 98),Z3017⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z4105,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,(R (R Z1367 u31 31) u59 59),Z2320,Z3505⟩,⟨Z625,(R u34 (R Z1729 u2 2) 34),Z2511,Z3763⟩,⟨(R u82 (R Z916 u66 66) 82),(R u40 (R u34 Z1917 34) 40),Z2762,Z3915⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4034,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u96 Z1210 96),(R (R Z2221 u111 111) u123 123),(R Z3123 u128 128)⟩,⟨⟨(R u65 Z450 65),Z4123,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1415 u32 32),Z2341,Z3574⟩,⟨(R u79 Z660 79),Z1756,Z2594,Z3828⟩,⟨Z963,(R u119 Z2003 119),(R u56 (R u40 Z2871 40) 56),Z3933⟩⟩,⟨⟨⟨Z300,Z4053,Z300,Z300⟩,Z1260,Z2250,(R u63 (R u56 Z3272 56) 63)⟩,⟨⟨Z532,Z4142,Z532,Z532⟩,(R (R (R Z1469 u30 30) u31 31) u61 61),Z2367,Z3635⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R u40 (R u34 Z1800 34) 40),Z2647,Z3863⟩,⟨(R u82 Z1012 82),Z2067,(R (R Z2938 u59 59) u61 61),Z3954⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
