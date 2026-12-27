import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s2564117 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 123157516910646) (lf 155659) (lf 155659)) (lf 401453) (lf 1744981) (lf 3260675)) (node (node (lf 5570453523) (lf 2031717) (lf 5570453523) (lf 5570453523)) (lf 3825655833) (lf 50033349713947) (lf 3350935)) (node (lf 10551960965571011592206) (lf 47834058006599) (lf 1859683) (lf 3506539)) (node (lf 12416524425) (lf 14832738507) (lf 7315742797) (lf 128653061865496))) (node (node (node (lf 1812045835) (lf 133053390143546) (lf 1812045835) (lf 1812045835)) (lf 92484965266054652776169490) (lf 16443416725) (lf 3211543)) (node (lf 12282175639) (lf 32439015923739) (lf 53332555817045) (lf 3342663)) (node (lf 123155906789520) (lf 15503909063) (lf 1941733) (lf 3342709)) (node (lf 129205167038635) (lf 12322848423588720623686) (lf 1990771) (lf 128653330300956))) (node (node (node (lf 43432789811215) (lf 15369617486) (lf 43432789811215) (lf 43432789811215)) (lf 7852236853) (lf 118211661586583) (lf 3309861)) (node (lf 32437673615379) (lf 4094124061) (lf 121510733455517) (lf 3473751)) (node (lf 125356406571176) (lf 15638143177) (lf 1044962122311188646) (lf 3506559)) (node (lf 11611234445) (lf 44535523123217) (lf 2007157) (lf 133051511095326))) (node (node (node (lf 13892968591) (lf 126458467762266) (lf 13892968591) (lf 13892968591)) (lf 1396146674501828646) (lf 119311441764505) (lf 3309875)) (node (lf 33537051025421) (lf 21475295280) (lf 6376054863) (lf 3162467)) (node (lf 15503581351) (lf 129207314784459) (lf 58830516477995) (lf 133050571571216)) (node (lf 97318524510375) (lf 50033618231379) (lf 1121530463204868280) (lf 11677491246)))) (node (node (node (node (lf 1368201) (lf 128655075131446) (lf 1368201) (lf 1368201)) (lf 97318524526737) (lf 6241853525) (lf 3350935)) (node (node (lf 1237015) (lf 16644882534) (lf 1237015) (lf 1237015)) (lf 101717107974297) (lf 12765570287955624935450) (lf 3506497)) (node (lf 87421510402190) (lf 12027664488512367419458) (lf 106994141370980030466244642) (lf 3408241)) (node (lf 32438747504683) (lf 15906513101) (lf 892973) (lf 10469269532))) (node (node (node (lf 5033287691) (lf 14630469699) (lf 5033287691) (lf 5033287691)) (lf 133602945179827) (lf 48934106587159) (lf 3490077)) (node (lf 14429708439) (lf 11584825526706189451290) (lf 6241869909) (lf 3244363)) (node (lf 352291) (lf 7047028807) (lf 57731273482279) (lf 3219847)) (node (lf 128655344107691) (lf 114912858300615) (lf 63228563054643) (lf 95668115193886))) (node (node (node (lf 43433863536651) (lf 16644685902) (lf 43433863536651) (lf 43433863536651)) (lf 16443154611) (lf 118761685827734) (lf 3162411)) (node (lf 50031738740763) (lf 4094074909) (lf 1008927827197329612) (lf 3359067)) (node (lf 56628540203047) (lf 50033081294923) (lf 7047274569) (lf 86871082516496)) (node (lf 12684992653) (lf 6510223437) (lf 136905641320661) (lf 12482723875))) (node (node (node (lf 10035389090457605750792) (lf 15033213024) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 101717107957927) (lf 136903762043081) (lf 3424567)) (node (lf 12684861595) (lf 811075) (lf 53332555800657) (lf 3408231)) (node (lf 3825541159) (lf 128657491853515) (lf 1630361895557480490) (lf 10200834072)) (node (lf 96768768688294) (lf 50033618214931) (lf 7315628093) (lf 123156980039726)))) (node (node (node (node (lf 1630351) (lf 113262180548666) (lf 1630351) (lf 1630351)) (lf 1466419) (lf 14564368595) (lf 3514795)) (node (lf 47832447000599) (lf 136901614297241) (lf 120410684874907) (lf 3195205)) (node (lf 10671562897) (lf 127007486189767) (lf 133056612303075) (lf 3539313)) (node (lf 58827831894059) (lf 8707854109071898132620) (lf 7315726417) (lf 10469531676))) (node (node (node (lf 15944059559947) (lf 15435874371) (lf 15944059559947) (lf 15944059559947)) (lf 133053122248883) (lf 52232641372183) (lf 3440927)) (node (lf 1253401) (lf 103366643826858) (lf 53332555767837) (lf 3490127)) (node (lf 434217) (lf 5973286921) (lf 1612345848116297766) (lf 3473789)) (node (lf 4094009387) (lf 114363102445710) (lf 1666395090623021106) (lf 113260301500446))) (node (node (node (lf 10671497359) (lf 15369683030) (lf 10671497359) (lf 10671497359)) (lf 16443220149) (lf 53332287348809) (lf 3359023)) (node (lf 120407194837147) (lf 499741) (lf 1008927826794610844) (lf 3318163)) (node (lf 100617059377319) (lf 50033081278475) (lf 136904835915945) (lf 9664225296)) (node (lf 26941189349415) (lf 114912858316945) (lf 16712114409) (lf 15033172003))) (node (node (node (lf 14027202705) (lf 133055940280416) (lf 14027202705) (lf 14027202705)) (lf 101167352135846) (lf 136903762026649) (lf 3211577)) (node (lf 14832607389) (lf 1679561) (lf 1585320401457315920) (lf 3539303)) (node (lf 3825541129) (lf 6241755211) (lf 129207851638955) (lf 10201096216)) (node (lf 1450033) (lf 120410953392339) (lf 208914457788476) (lf 128654538260526)))) (node (node (node (node (lf 891803995751956616) (lf 12483076154) (lf 891803995751956616) (lf 891803995751956616)) (lf 32439284424723) (lf 14832836821) (lf 3211535)) (node (lf 47832447049751) (lf 1116994424494424216) (lf 120960977551514) (lf 3342661)) (node (lf 15100780697) (lf 15503794375) (lf 893029) (lf 3473779)) (node (lf 90068884478223274941366282) (lf 52232104534087) (lf 202317388120144) (lf 123155772080156))) (node (node (node (lf 112161729937549) (lf 117661569302606) (lf 112161729937549) (lf 112161729937549)) (lf 7852171315) (lf 12617996332616565440534) (lf 3178789)) (node (lf 1269787) (lf 102816283967642) (lf 105180088500219139439820828) (lf 3342675)) (node (lf 1876137) (lf 15638012103) (lf 128108608413863) (lf 3383707)) (node (lf 7315267629) (lf 5436465229) (lf 134156727894226) (lf 10604027934))) (node (node (node (lf 113810124972175) (lf 16644751446) (lf 113810124972175) (lf 113810124972175)) (lf 31339772796967) (lf 12691760790363645214744) (lf 3506479)) (node (lf 119857371906203) (lf 4094107697) (lf 6510338079) (lf 3473761)) (node (lf 127005875314855) (lf 99740291179273090748661770) (lf 1117020815994978472) (lf 123154966773776)) (node (lf 1360113478899417126) (lf 1008921229322190992) (lf 16712016089) (lf 16241279011))) (node (node (node (lf 3422740499) (lf 15704342629) (lf 3422740499) (lf 3422740499)) (lf 100617260679318) (lf 9150593986187708924056) (lf 3440955)) (node (lf 1288046537603203086) (lf 1876173) (lf 15101272273) (lf 3342697)) (node (lf 15637749927) (lf 7315529805) (lf 1062978719843958954) (lf 123155503644696)) (node (lf 3288719401) (lf 119861130461395) (lf 3162371) (lf 12214362166))))) (node (node (node (node (node (lf 548875) (lf 12214640694) (lf 548875) (lf 548875)) (lf 3288670225) (lf 5973385299) (lf 3285391)) (node (node (lf 117108525703317) (lf 2031845) (lf 117108525703317) (lf 117108525703317)) (lf 3825639449) (lf 12765570287955625001034) (lf 3375425)) (node (lf 10671579287) (lf 56630151028807) (lf 63229100089443) (lf 3539307)) (node (lf 15637881001) (lf 15906480331) (lf 7315742765) (lf 133051108442136))) (node (node (node (lf 5033271307) (lf 16644522042) (lf 5033271307) (lf 5033271307)) (lf 92487031301390908245950482) (lf 9003002018649834406036) (lf 3244315)) (node (lf 14429659287) (lf 1414163272303001642) (lf 53332555817037) (lf 3424585)) (node (lf 123155906756752) (lf 1646665) (lf 2007269) (lf 3252619)) (node (lf 129205167055019) (lf 12322848423588720623630) (lf 64329148555347) (lf 133051376877596))) (node (node (node (lf 43433863553039) (lf 126457662455886) (lf 43433863553039) (lf 43433863553039)) (lf 12416622771) (lf 118761685926086) (lf 3326245)) (node (lf 50029859659795) (lf 499771) (lf 121510733389981) (lf 3490135)) (node (lf 1368103) (lf 15638012041) (lf 127558852591782) (lf 3539327)) (node (lf 15906218155) (lf 6510223439) (lf 7852679253) (lf 16644292638))) (node (node (node (lf 113811198828687) (lf 128657491050586) (lf 113811198828687) (lf 113811198828687)) (lf 1396146674501828630) (lf 123709622509769) (lf 3326259)) (node (lf 10478164998020038606868) (lf 581699) (lf 6376054815) (lf 3309923)) (node (lf 15503646887) (lf 129207314800843) (lf 1630362445917470794) (lf 16644177936)) (node (lf 97318524510351) (lf 63227757764691) (lf 7852630109) (lf 113261375242286)))) (node (node (node (node (lf 1630345) (lf 133053121708086) (lf 1630345) (lf 1630345)) (lf 97318524493969) (lf 7852466261) (lf 3416479)) (node (node (lf 17044108140563) (lf 133056611369066) (lf 17044108140563) (lf 17044108140563)) (lf 136901614297269) (lf 12765570287405265141786) (lf 3522881)) (node (lf 10671595673) (lf 12027736546106405347394) (lf 133606435250403) (lf 3457393)) (node (lf 58827026571307) (lf 15906611405) (lf 130307900154029) (lf 95667980976156))) (node (node (node (lf 2885902347) (lf 15033172035) (lf 2885902347) (lf 2885902347)) (lf 133603213615283) (lf 48934106488855) (lf 3522845)) (node (lf 118209782210711) (lf 1414162721943142426) (lf 6241869901) (lf 3342667)) (node (lf 417827) (lf 5973352521) (lf 57731273252903) (lf 3375485)) (node (lf 128655344124075) (lf 114363102478534) (lf 1666395641519816786) (lf 100066161770526))) (node (node (node (lf 43433863667727) (lf 119861129461846) (lf 43433863667727) (lf 43433863667727)) (lf 12685090997) (lf 118211594469526) (lf 3244331)) (node (lf 85232590831888008332066826) (lf 499765) (lf 1008927827197329564) (lf 3391835)) (node (lf 10846928735012546469922) (lf 58829174317131) (lf 7047274537) (lf 95667175669776)) (node (lf 15906349229) (lf 6510223433) (lf 136905641320629) (lf 13825064995))) (node (node (node (lf 10035389090457605734408) (lf 15369764960) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 101717107957911) (lf 119311441666201) (lf 3473719)) (node (lf 14832345243) (lf 630857) (lf 12986944728738600517712) (lf 3424615)) (node (lf 7046766631) (lf 128657491869899) (lf 130307900334283) (lf 95667712540696)) (node (lf 96768768688270) (lf 63227757748243) (lf 208914994790492) (lf 11677769774)))) (node (node (node (node (lf 1368215) (lf 117660227125306) (lf 1368215) (lf 1368215)) (lf 32439284441139) (lf 14832804051) (lf 3547567)) (node (lf 30238650327059) (lf 136901614280857) (lf 120960977617098) (lf 3227973)) (node (lf 15100797081) (lf 13893181639) (lf 1876069) (lf 3359091)) (node (lf 58827026554891) (lf 1695823) (lf 7315726385) (lf 113260167282716))) (node (node (node (lf 42333143965709) (lf 15704342595) (lf 42333143965709) (lf 42333143965709)) (lf 133053390684339) (lf 12617996333166656897094) (lf 3473695)) (node (lf 48932092846103) (lf 103366643826842) (lf 6510321741) (lf 3539279)) (node (lf 10773348927599370633250) (lf 99135754527527676485877768) (lf 1612345848116068390) (lf 3506557)) (node (lf 7315234859) (lf 113813011087502) (lf 134706483716307) (lf 117658348077086))) (node (node (node (lf 11745239183) (lf 126458199326806) (lf 11745239183) (lf 11745239183)) (lf 16443154581) (lf 53332287348761) (lf 3408175)) (node (lf 120409073885339) (lf 103916399665309) (lf 6510338139) (lf 3375457)) (node (lf 11745435815) (lf 58829174300683) (lf 1117020816129425608) (lf 113259361976336)) (node (lf 26941189349391) (lf 123709085573321) (lf 16712114361) (lf 1876003))) (node (node (node (lf 7674638247921714299016) (lf 16644833376) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 101167352135830) (lf 136904298930377) (lf 3326265)) (node (lf 8117414155484147122316) (lf 1745097) (lf 1585320401323098192) (lf 3178857)) (node (lf 7046897705) (lf 7315497035) (lf 129758144512202) (lf 113259898847256)) (node (lf 3288719405) (lf 133605092925651) (lf 3129438) (lf 133052584837166)))) (node (node (node (node (lf 1188972293469110281) (lf 15369453626) (lf 1188972293469110281) (lf 1188972293469110281)) (lf 63225878470707) (lf 16443449557) (lf 3244303)) (node (lf 10256777044238889312274) (lf 1531963) (lf 990912328639266970) (lf 3162439)) (node (lf 15100780689) (lf 127008023109831) (lf 958565) (lf 3539315)) (node (lf 90068884532266470469812234) (lf 43435743043599) (lf 202317388120112) (lf 10469810204))) (node (node (node (lf 112161730035853) (lf 119860592590926) (lf 112161730035853) (lf 112161730035853)) (lf 4094107701) (lf 119311441748167) (lf 3195173)) (node (lf 32437673631771) (lf 1548349) (lf 123709890978005) (lf 3359063)) (node (lf 1482925) (lf 13490512009) (lf 127008828350631) (lf 3408255)) (node (lf 7315365933) (lf 44535523155985) (lf 134156727894194) (lf 15369224222))) (node (node (node (lf 113811198713999) (lf 123159932829786) (lf 113811198713999) (lf 113811198713999)) (lf 31339772796951) (lf 12691792317210304249880) (lf 3522863)) (node (lf 119859250954395) (lf 175925887434800) (lf 6376087639) (lf 3490145)) (node (lf 15503532199) (lf 99740291233316286277107722) (lf 1925227) (lf 15369109520)) (node (lf 1360113478899417102) (lf 1008921229322158224) (lf 16712016057) (lf 2031651))) (node (node (node (lf 5570224147) (lf 15705350250) (lf 5570224147) (lf 5570224147)) (lf 1515577) (lf 1794139) (lf 3473723)) (node (lf 1288081172555055126) (lf 1876181) (lf 15101272273) (lf 3359083)) (node (lf 12416589993) (lf 5436448781) (lf 129207784521898) (lf 10201374744)) (node (lf 3288719377) (lf 133055269994707) (lf 3187075) (lf 113261912113206))))) (node (node (node (node (node (lf 1161964990027153418) (lf 15369420854) (lf 1161964990027153418) (lf 1161964990027153418)) (lf 401449) (lf 6241820755) (lf 3293443)) (node (node (lf 116560313385109) (lf 128658296356966) (lf 116560313385109) (lf 116560313385109)) (lf 3825541145) (lf 104575551798932480008470554) (lf 3408193)) (node (lf 10671579279) (lf 56630687899719) (lf 106993846205060452603936802) (lf 3285391)) (node (lf 15637749897) (lf 13758980237) (lf 7315742765) (lf 16644243480))) (node (node (node (lf 1812062219) (lf 13825065027) (lf 1812062219) (lf 1812062219)) (lf 92487031319405306755432466) (lf 1761367) (lf 3277083)) (node (lf 118209782161559) (lf 1414163272303001626) (lf 6510321755) (lf 3162443)) (node (lf 123155772539024) (lf 5436416071) (lf 1892455) (lf 3449251)) (node (lf 102266259734699) (lf 12322848423588720590862) (lf 64329148555315) (lf 16644276252))) (node (node (node (lf 25840603750411) (lf 128656685744206) (lf 25840603750411) (lf 25840603750411)) (lf 12685058227) (lf 118761685926038) (lf 3162407)) (node (lf 32437673615371) (lf 4094124085) (lf 123709890928797) (lf 3178841)) (node (lf 30239724216359) (lf 8560262142083443769480) (lf 127008761233574) (lf 83572547584016)) (node (lf 12685025453) (lf 53331750412305) (lf 7852679221) (lf 11677319203))) (node (node (node (lf 1187857) (lf 133055537627226) (lf 1187857) (lf 1187857)) (lf 1396146674501730326) (lf 136904298930391) (lf 3359031)) (node (lf 10478164998020038606860) (lf 614467) (lf 6375989279) (lf 3342691)) (node (lf 1384489) (lf 119860593524939) (lf 1630362445917470762) (lf 85772107743256)) (node (lf 97318524477583) (lf 63228026200147) (lf 7852630077) (lf 117659421818926)))) (node (node (node (node (lf 1237135) (lf 16644489270) (lf 1237135) (lf 1237135)) (lf 97318457409704) (lf 5973385237) (lf 3449251)) (node (node (lf 30238650343447) (lf 16644915306) (lf 30238650343447) (lf 30238650343447)) (lf 101717107875993) (lf 121510733439179) (lf 3547567)) (node (lf 10671595665) (lf 12027736550504451858498) (lf 128658297356515) (lf 3482023)) (node (lf 58827831877675) (lf 14832738445) (lf 130307833233580) (lf 100066027552796))) (node (node (node (lf 5033385995) (lf 827459) (lf 5033385995) (lf 5033385995)) (lf 133603213631667) (lf 52232641470487) (lf 3359007)) (node (lf 14429905047) (lf 103916399648939) (lf 6241869853) (lf 3359055)) (node (lf 811043) (lf 7047094345) (lf 56631493189671) (lf 3391869)) (node (lf 1417261) (lf 936862535504150670) (lf 1666395641519816754) (lf 102265185058846))) (node (node (node (lf 9961593097067841052682) (lf 123159664394326) (lf 9961593097067841052682) (lf 9961593097067841052682)) (lf 16443187381) (lf 1777753) (lf 3309867)) (node (lf 85232590957988797898440714) (lf 4094009373) (lf 1008927827197264028) (lf 3490139)) (node (lf 10847144907794660253730) (lf 58829979623499) (lf 13282128667113555558440) (lf 100065222246416)) (node (lf 15906218125) (lf 6510223377) (lf 1103514964915290292) (lf 14362001443))) (node (node (node (lf 11879456905) (lf 126458870415456) (lf 11879456905) (lf 11879456905)) (lf 100617327796375) (lf 136903762043033) (lf 3506487)) (node (lf 121506572230805) (lf 696393) (lf 1585320401457348696) (lf 3457383)) (node (lf 3825606697) (lf 1679437) (lf 130307900334251) (lf 100065759117336)) (node (lf 96768768655502) (lf 102157552558725185994768402) (lf 208914994790460) (lf 15369355310)))) (node (node (node (node (lf 1630359) (lf 119859250413626) (lf 1630359) (lf 1630359)) (lf 63225610018867) (lf 16443416787) (lf 3383707)) (node (lf 47830836371475) (lf 136901614182553) (lf 990912328639266970) (lf 3260741)) (node (lf 15100797073) (lf 127008023060679) (lf 827491) (lf 3391859)) (node (lf 58827831861259) (lf 44535523139599) (lf 7315529777) (lf 117658213859356))) (node (node (node (lf 112710479126669) (lf 16241279043) (lf 112710479126669) (lf 112710479126669)) (lf 1482805) (lf 12617996333166656897046) (lf 3490079)) (node (lf 12416393367) (lf 103366643761306) (lf 53332555702301) (lf 3162451)) (node (lf 1417385) (lf 14027399367) (lf 1612345298024710182) (lf 3539325)) (node (lf 4094042157) (lf 1712209) (lf 134706483585203) (lf 119857371365406))) (node (node (node (lf 13892722831) (lf 128657222615126) (lf 13892722831) (lf 13892722831)) (lf 9002857885867424759956) (lf 53332287332377) (lf 3440943)) (node (lf 120409073901723) (lf 103916399599773) (lf 6510338135) (lf 3408225)) (node (lf 127005338443943) (lf 58829979607051) (lf 1117020816129425576) (lf 117657408552976)) (node (lf 26941189316623) (lf 114912858284177) (lf 136905641238745) (lf 15435874339))) (node (node (node (lf 3422724115) (lf 15435874405) (lf 3422724115) (lf 3422724115)) (lf 828762948696850582) (lf 136904298930329) (lf 3359035)) (node (lf 1302559) (lf 1876169) (lf 15101305049) (lf 3211625)) (node (lf 11879653543) (lf 5167996941) (lf 129758144512170) (lf 117657945423896)) (node (lf 3288719405) (lf 133605361361107) (lf 2040033) (lf 16644423726)))) (node (node (node (node (lf 10268844169) (lf 126456320278586) (lf 10268844169) (lf 10268844169)) (lf 63225610002451) (lf 16443482325) (lf 3457297)) (node (lf 10671562903) (lf 33539064487963) (lf 120410617757850) (lf 3211591)) (node (lf 15100747921) (lf 14430101703) (lf 1876195) (lf 3277173)) (node (lf 102816082665643) (lf 52232104534031) (lf 202317387923504) (lf 15369207836))) (node (node (node (lf 1171471) (lf 123159127523406) (lf 1171471) (lf 1171471)) (lf 3825639445) (lf 119311441748119) (lf 3227941)) (node (lf 50029859676187) (lf 4094124085) (lf 123709890977997) (lf 3408215)) (node (lf 1876141) (lf 14564335817) (lf 127558852821190) (lf 3441023)) (node (lf 11879686315) (lf 53331750412361) (lf 134156727763122) (lf 126454441230366))) (node (node (node (lf 11745353871) (lf 14630559834) (lf 11745353871) (lf 11745353871)) (lf 31339772698647) (lf 123709622509781) (lf 3162419)) (node (lf 119859250970779) (lf 21475328056) (lf 6376087631) (lf 3514795)) (node (lf 12282355879) (lf 120410416455883) (lf 59930565173323) (lf 126453501706256)) (node (lf 1360113478899384334) (lf 1008921229187940496) (lf 16711884985) (lf 100067235512366))) (node (node (node (lf 3422773267) (lf 16241279077) (lf 3422773267) (lf 3422773267)) (lf 3825655861) (lf 51133398278171) (lf 3506491)) (node (lf 1288081172555055118) (lf 125358554317000) (lf 1843417) (lf 3391851)) (node (lf 11879653513) (lf 7315628109) (lf 1941613) (lf 15369175064)) (node (lf 401455) (lf 133055538430163) (lf 3195139) (lf 117659958689846))))) (node (node (node (node (node (lf 1237129) (lf 126456051843126) (lf 1237129) (lf 1237129)) (lf 401425) (lf 7852433491) (lf 3326211)) (node (node (lf 116560313417877) (lf 133056342933606) (lf 116560313417877) (lf 116560313417877)) (lf 11511025036863824265240) (lf 12765570287955625000986) (lf 3473729)) (node (lf 10671546511) (lf 56630687948871) (lf 106994141352965631956762658) (lf 3375473)) (node (lf 1400875) (lf 14832771277) (lf 893005) (lf 86871887822876))) (node (node (node (lf 2885804043) (lf 14362001475) (lf 2885804043) (lf 2885804043)) (lf 102816619602099) (lf 48934106587207) (lf 3326235)) (node (lf 12282224791) (lf 1414163272302936090) (lf 53332555816989) (lf 3195211)) (node (lf 319523) (lf 5973286983) (lf 57731273482311) (lf 3187075)) (node (lf 128654538801323) (lf 12322848423038629232654) (lf 64329148424243) (lf 10603487262))) (node (node (node (lf 43432789794827) (lf 133054732320846) (lf 43432789794827) (lf 43432789794827)) (lf 12148170901) (lf 972895731106496662) (lf 3309863)) (node (lf 50029859659787) (lf 4094124061) (lf 123709890863261) (lf 3211609)) (node (lf 56628003282983) (lf 1663051) (lf 1908841) (lf 85771570872336)) (node (lf 15906250925) (lf 5436465169) (lf 13724904574675183108148) (lf 12214255651))) (node (node (node (lf 10035389090457605750796) (lf 16644784218) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 1396146124410372118) (lf 123709622509721) (lf 3408183)) (node (lf 10537361557) (lf 680003) (lf 1843297) (lf 3359079)) (node (lf 3288670247) (lf 128656686547147) (lf 1630362445917274154) (lf 86871619387416)) (node (lf 792729753094504590) (lf 63228026216531) (lf 7852499005) (lf 119858445107246)))) (node (node (node (node (lf 1368207) (lf 12482797626) (lf 1368207) (lf 1368207)) (lf 97318323159184) (lf 7852499029) (lf 3482023)) (node (node (lf 47830836387863) (lf 16644980850) (lf 47830836387863) (lf 47830836387863)) (lf 136901614297257) (lf 121510733439131) (lf 3178821)) (node (lf 15100797085) (lf 118211393167559) (lf 133056343867619) (lf 3506545)) (node (lf 32438747488267) (lf 15906480269) (lf 130307430383788) (lf 102265050841116))) (node (node (node (lf 5033517067) (lf 1876035) (lf 5033517067) (lf 5033517067)) (lf 102266796671155) (lf 47834326425623) (lf 3408159)) (node (lf 963870386419859607) (lf 102816351084699) (lf 6510321749) (lf 3457359)) (node (lf 368681) (lf 7047159881) (lf 1612345848116297798) (lf 3416479)) (node (lf 3288703019) (lf 114363102478478) (lf 1666395641519685682) (lf 10603749406))) (node (node (node (lf 9961593105863934074890) (lf 14362124374) (lf 9961593105863934074890) (lf 9961593105863934074890)) (lf 12685058197) (lf 53332287348821) (lf 3326251)) (node (lf 102815008792731) (lf 499757) (lf 995415378645057692) (lf 3342685)) (node (lf 10847144912192706764834) (lf 58829979639883) (lf 136904835915977) (lf 102264245534736)) (node (lf 1433647) (lf 123709085573325) (lf 1117027413064843444) (lf 14630469667))) (node (node (node (lf 114910844559497) (lf 128657893703776) (lf 114910844559497) (lf 114910844559497)) (lf 828762948696850582) (lf 136904298930389) (lf 3522871)) (node (lf 14832345237) (lf 11953940565911115726914) (lf 1585320401457348688) (lf 3506535)) (node (lf 7046832169) (lf 5436448843) (lf 130307900137643) (lf 102264782405656)) (node (lf 96218677297294) (lf 102158438020455122562727954) (lf 208914994659388) (lf 126455514972206)))) (node (node (node (node (lf 1630375) (lf 123157785346106) (lf 1630375) (lf 1630375)) (lf 63225878454323) (lf 14295916693) (lf 3178761)) (node (lf 47832446984211) (lf 833265998702641304) (lf 120960977617050) (lf 3293509)) (node (lf 10537345169) (lf 14430052551) (lf 860261) (lf 3424627)) (node (lf 90067113590792198824411146) (lf 44535523106831) (lf 7047094321) (lf 119857237147676))) (node (node (node (lf 94568470151309) (lf 2031683) (lf 94568470151309) (lf 94568470151309)) (lf 3825639475) (lf 12617996333166656798742) (lf 3522847)) (node (lf 7969822186296669536392) (lf 846779546229620890) (lf 6510321693) (lf 3277139)) (node (lf 1482921) (lf 14564270279) (lf 128108608643271) (lf 3359103)) (node (lf 3288702989) (lf 53331750412365) (lf 133605898215603) (lf 123155906297886))) (node (node (node (lf 96217938927759) (lf 133055269191766) (lf 96217938927759) (lf 96217938927759)) (lf 1499191) (lf 53332287234073) (lf 3457327)) (node (lf 102265185861787) (lf 103915929829532) (lf 6510338127) (lf 3440993)) (node (lf 12282306727) (lf 99739700883462732043010058) (lf 1049465172316979368) (lf 119856431841296)) (node (lf 25841409253391) (lf 123709085573265) (lf 136905641238713) (lf 15704342563))) (node (node (node (lf 1812127763) (lf 15436914790) (lf 1812127763) (lf 1812127763)) (lf 101167352037526) (lf 136903761928345) (lf 3391803)) (node (lf 17044242358287) (lf 1745101) (lf 1843421) (lf 3309929)) (node (lf 12416524455) (lf 6241787981) (lf 129758144315562) (lf 119856968712216)) (node (lf 3288719401) (lf 133605361377491) (lf 2031840) (lf 102266795671606)))) (node (node (node (node (lf 13490135177) (lf 128655343566906) (lf 13490135177) (lf 13490135177)) (lf 63225878437907) (lf 14832803989) (lf 3490065)) (node (lf 100615985504407) (lf 33539064422427) (lf 1810525) (lf 3293511)) (node (lf 123155906789528) (lf 15503843527) (lf 1908965) (lf 3309941)) (node (lf 129204361732267) (lf 52232104501263) (lf 202317119488048) (lf 126454307012636))) (node (node (node (lf 25840603766799) (lf 13825253454) (lf 25840603766799) (lf 25840603766799)) (lf 7852204085) (lf 119311441649815) (lf 3260709)) (node (lf 50031738724379) (lf 4094124077) (lf 123709890977949) (lf 3424599)) (node (lf 1876149) (lf 15638077641) (lf 127558852821158) (lf 3473791)) (node (lf 12684992683) (lf 5436465225) (lf 133605831098546) (lf 128653464518686))) (node (node (node (lf 13892837519) (lf 15369715802) (lf 13892837519) (lf 13892837519)) (lf 30239992635415) (lf 136903762043093) (lf 3277107)) (node (lf 1286173) (lf 21475328048) (lf 6376087583) (lf 3539297)) (node (lf 127005875364007) (lf 129206509478091) (lf 59930564976683) (lf 128652524994576)) (node (lf 1360112928808026126) (lf 1728595) (lf 136904835801273) (lf 102266258800686))) (node (node (node (lf 5570256915) (lf 16242221170) (lf 5570256915) (lf 5570256915)) (lf 3825655849) (lf 51133398212635) (lf 3522875)) (node (lf 1288081172555022350) (lf 1630279) (lf 1843409) (lf 3457387)) (node (lf 15637815465) (lf 14027432139) (lf 893035) (lf 126454038577176)) (node (lf 3288719377) (lf 133055538446547) (lf 3227907) (lf 119858981978166))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fa2448c3f70885 0x1d2a449c75903fe 0xe8244ac20703fa 0xbf244bc3c309ae) (w 0xcd41d74899867a 0x28c224489b8766 0x227e39c86e6913b 0x1a0c316c7390c59)) (q (w 0x228e39c86829143 0xeba452c0c901f5 0x22a602d88a787a2 0xb84455c6130d15) (w 0xb843088688915b 0x81c17048af8c6a 0x22ce06488169163 0x112245ac50b0a79))) (q (q (w 0x22e61d888b7801a 0x1942235c46b05f9 0x136427848bb8e72 0x2184064881c917b) (w 0x230631686d2917f 0x1d042f948c381fe 0x231e31a8611118b 0x1cdc2f948c981fe)) (q (w 0x1ce436948cb8c2a 0x233e46088bc919b 0x1b4c468c7390e6d 0x235627888d38be6) (w 0x1d2246bc7390ce9 0x1b4432048d9879a 0xbbc46dc1330d2e 0x237e30786ec91bb)))) (q (q (q (w 0x233c07d48e18a6a 0x238e00783b0919f 0xeca328c8a30ca1 0xd8c24948e5801a) (w 0x23a613d827291cf 0x124a475c1790ab1 0x341d848ed87ee 0x23c61bf889891df)) (q (w 0x1ce438348f38762 0xf441ea82fc91eb 0x23e6309863691ef 0x1c3c30fc6dd0c3d) (w 0x23f60d181ee91f7 0x5240ec48ff82ba 0x240e11682729203 0x1c1a47fc06111fd))) (q (q (w 0x8b415849059176 0x24260fe82e0920f 0x17ca485c2ff0765 0xf34278490d89aa) (w 0x134c26a884a921f 0x213426d885a9223 0x32407e49119222 0x23ce47983b29227)) (q (w 0x5642a1818304e1 0x134c26c87b4922b 0x216c26f87b6922f 0x5842a14917922e) (w 0x246e1eb83b09233 0x18e432ec7270cb9 0x42248ec1330446 0xb0c16d491f8156))))) (q (q (q (q (w 0x93612685ce9243 0x248e19a833d0891 0x1b9e2cc88f50dcd 0x1a0a492c243045d) (w 0xd8c3d0492791ae 0x772494c7970f26 0x18cc495c60f0cae 0x57c29f492d81fe)) (q (w 0xb7c45080fe925f 0x24ce36e86da9263 0x24de27789358d12 0x1ac249cc70d0d5d) (w 0x24ee32c86b18dba 0x13ba334c60d0cd1 0x1cbc342493d9182 0x1ce4364493f8e5a))) (q (q (w 0x19da4a1c6d31283 0x251e31789458e5e 0x1a624a4c9410e55 0x252e32182ef0c12) (w 0xeaa4a6c3d305f9 0x12f44a6494f8636 0x254639e85f2929b 0x195a235c46108d5)) (q (w 0x24ac34349538c1e 0x135c270884c9257 0x255e13d826492ab 0x25663f284d50fd1) (w 0x20e24adc3cf05f9 0x1eca4aec7b109c6 0x25764ae84e509c2 0x257e43584d310bd)))) (q (q (q (w 0xb7a4b0c7390cc9 0x258434149639156 0x1a424b3c26512cb 0x25a617786c70e52) (w 0x158a4b5c2110549 0x1afa4b6c5150a32 0x18c6318896f8e4a 0x1c4235dc7390d75)) (q (w 0x1a2e345859f0c26 0xb7c4b8c8cb0d05 0x195c386873e92e7 0x25d60ee86578be6) (w 0x9e232dc6130cb5 0x1aec369497782be 0x25ee397872c92f3 0xa92308c6110c69))) (q (q (w 0x19d634186150cea 0x1ca431d497d85be 0x9ca4bfc1330ce2 0x18c0f549818522) (w 0x894301865e9307 0x21440a046038c7e 0x261e34782ee930b 0x182609986090c85)) (q (w 0x8f6177823d11b5 0x190e27184d50f6d 0x147446dc5230b75 0x262e46984ee9313) (w 0x7744c6c8bb0da5 0x264649a82de931f 0x204a4c9c0d50211 0x15da4cac81709aa)))))) (q (q (q (q (q (w 0x18c08449978346 0x199e4a286669333 0xb7a4cdc50b0ae9 0x1354277499d9256) (w 0x268639c86ac933f 0x1cbc36549a38da6 0x269e18783b0934b 0x150a4d4c9390c65)) (q (w 0xb444b949ab82be 0x2074160879e935b 0x26c6168878a935f 0x219a4d9c2d10f41) (w 0x21224dac7c309be 0x21624dbc7c309ca 0x3fa4dcc7c309c6 0x25fc14349bb915e))) (q (q (w 0x13643d9497f9102 0x1ef2321c643109a 0x1efa4dec86d09b2 0x27063e089bf8a06) (w 0x21c44e1c50310dd 0x21a4e2c9c109b2 0x136443549c7848e 0x148c2dc49c98f76)) (q (w 0x1b743a049cb8a3a 0xf7231ac635139b 0xec41d9833d06fe 0x2746307870a939f) (w 0x12b442d49d38b3e 0xe242c749d58f32 0xbdc1ee49d78a42 0x1ce437d49d985e6)))) (q (q (q (w 0x277618f83b093b7 0xb824efc1fb05c1 0x1272495c1fb1256 0x278e1a389e187be) (w 0x1c4a38bc7250e2d 0xc741d847138e72 0x1bee45186fa93cb 0x2182451c31d0031)) (q (w 0x13424f3c7ff0292 0xed41d849e9870e 0x90c12582b293d7 0x19d633a82dc93db) (w 0xae44f7c1bf034d 0x216a4f9c2b313e3 0x17e24fac83d09ba 0x1431c89f78e4e))) (q (q (w 0x62c0c989f98266 0x27f6397871493f7 0x14d438a872f0dd1 0x10b621684310b62) (w 0x10c60ed865105bd 0x1238ac1fb0586 0x1c222fcc5fb0bf2 0x541d845fb92f6)) (q (w 0x2806333826693ff 0x6a2501c95303b1 0x1cbc3294a05837a 0xa043c24a078cee) (w 0x249e49382a69413 0x282e41181910fe9 0x283643884d7108d 0x283e40084d70ff5))))) (q (q (q (q (w 0x284643984d71091 0x20ea509c0d5092d 0x27d64fa84d309ae 0x77a50ac21b0555) (w 0x184c33f4a178292 0x286614087748c27 0x286e13280890211 0x143a50ec1490a69)) (q (w 0x183c335450f8a3a 0x287e0c382a68cd7 0x20e2510c3630765 0xd8c511c83d09aa) (w 0x167a512c9551222 0x1ab2513c3cd03fe 0x183c34346ad91ea 0x135c26c87b08c1f))) (q (q (w 0x20f427287b691eb 0x245c1b188f591ea 0x28ae0c381ee9453 0x7aa516c2c10ce9) (w 0x5f44514a2f8346 0x183c3854a3182ea 0x199e33382608c1f 0x76a519c21b1459)) (q (w 0x13643d54a35807a 0x86c2d84a379002 0x288e4aa8a229473 0xb7451dc96504c5) (w 0x1fa426c87a8947b 0x21bc26c87be947f 0x1bfe38686fe9483 0x290e50a85690cf6)))) (q (q (q (w 0x29160df81c503d5 0x1bb2523c17503d5 0x19ae29a82610cd6 0x1bf2376c21b0549) (w 0x10541fd4a498e5e 0x293630982a29497 0x289c482c90503b5 0x17c5074a2783fe)) (q (w 0x204426b8816949f 0x294e06a82b894a3 0x210a52ac14904c1 0x1ad252bc86d09ae) (w 0x1c9c35246b58e4e 0xbbc1ab868f0d4b 0x296e048877894b3 0x12724a6c4bb1299))) (q (q (w 0x15fc2f84a5d86c6 0x298627f83b094bf 0x298e02f80130211 0x1bac2b483990a69) (w 0x1954305860d0dfa 0x140c0c881df0ca6 0x182e2bf859c8733 0xeca306c7250dd5)) (q (w 0x12f424c46558636 0x299625e82fc8dfb 0x112a533c4bd0925 0x29ae0098a69802e) (w 0xeba536c41905f9 0x5c1d64a6f80c6 0x5c2244a71801e 0x29d619b844494e7))))))) (q (q (q (q (q (q (w 0x83a53bc381092d 0x140c5214a798276 0x117423182fc9487 0x29f618e844a94f7) (w 0x1122239c47305f9 0x104c17e4a7f89fa 0x2a0e25d8a649503 0x159a542c3a90885)) (q (w 0xf4c4ad4a878dfe 0x2416482859c92b7 0xeca544c95303b5 0x1cac2f84a8b80c6) (w 0x27dc34746158c2a 0x27e24fbc2ef000a 0x219a546c2130432 0x9e2547c84909ba))) (q (q (w 0x8b415c4a91845a 0x1f9426d87e69527 0x1f74140876a952b 0x2a660a4877e952f) (w 0x21ba286c51d0a19 0x1fa254dc84509ae 0x13b254ec7e309ae 0xbdc26649919322)) (q (w 0x1b7438744cb8996 0x11ae235889c899b 0x125c44ec41d0b71 0xb044be4a9f87ea) (w 0x2a8e1b183aa9543 0xb8253aca750895 0x1d32552c26312ca 0x2aa63ee8aa7807e)))) (q (q (q (w 0x1ca301c6030265 0x22521c6c387071a 0x1272555c1f103d6 0x23c07d4a7794ee) (w 0x8b42df4aad89c6 0x14ee29d850e955f 0x13b2558c72f0c5d 0x269439d4ab391a6)) (q (w 0x2ade2f98483156b 0x27da55cc4d3094a 0x150a55dc34906a2 0x124a55ec33f066a) (w 0xb4416e4abf86ce 0x2b0e06a82b29583 0x2b162b482a10b61 0x185624186150d91))) (q (q (w 0x13c2563c57f0ac5 0x2b2e21b8ac992f2 0x27da558cab10d95 0x52a1f0c3e907c2) (w 0x52e29a852f0a96 0x13c2237c46f08e5 0x1041e280fd1182 0x2b3605d80fa88e7)) (q (w 0x2b3e17e83f106c9 0x1222568c31b0895 0x291c0f74ad3894a 0x121c4a184ec948f) (w 0x17cc31a80fc95ab 0x181c34086aa8c6b 0x1b6a56bc00506b2 0x8142cd44cd899a))))) (q (q (q (q (w 0x1b4432081330a96 0x90416782ef0d2e 0x1cac2f585f10816 0x8b42dd4ad98e0e) (w 0x2b7611f82dc95b7 0x1644f24adf8596 0x139c26a8a3f0fca 0xb2c56f85ec95c3)) (q (w 0x15241e5859895bf 0x2b9608689b095c7 0x8142cd817305c1 0x17c2573c7070d06) (w 0x2b842764ae595ca 0x153417784af15b2 0x1ca436886f50d2e 0xb3c099863b0c82))) (q (q (w 0x1d2c17082df0476 0xf241e683cb0fc6 0x166c2ce83b50786 0x1a0c3f587c50fc2) (w 0x1bd657387070da6 0x13b4099840b1295 0x1fac3e287e115ce 0x17ac1e583c90da6)) (q (w 0xf343a58ae10e56 0x252e1da83c30fc6 0x2b862738ae5147d 0x13bc4a582cb0be1) (w 0x1b4c37a889515c2 0x17242ac46f58e56 0x13c44d183a09297 0x231e46380fa95c3)))) (q (q (q (w 0x2322572c2bb0569 0xf0c2cc4ae78082 0x2bae1e184f095d3 0x17cc39b87390da6) (w 0x2bbe06488c695db 0x27362f989cd0d85 0x1cec2f94af1886e 0x2bd625b8ab295e7)) (q (w 0xa360ab828d04ed 0x166257bc4a51565 0x1cea57cc4ed099a 0x17cc396c72d0e5e) (w 0xbba57ec5eb15f7 0x5c29f46998d32 0x252c580c53d15ff 0x142c2dc858f026a))) (q (q (w 0x134c57b494b85ee 0x4dc2ab85e095ef 0x17ca492c22f124a 0x2c163868b038e7e) (w 0x3fa373c6e70a5d 0x2c143854b078132 0x1bd2585c5991613 0x24456548d191a2)) (q (w 0x1ce436984ee9597 0x12944c54b0d8e6e 0x1cdc46684ea961f 0x1fa2466c5f3094a) (w 0x1b743614b118bea 0x2bc604c8af08d87 0x1cb62f9872d0be1 0x17cc15586130e85)))))) (q (q (q (q (q (w 0x2c563978af29627 0x2c5e36f88ab1581 0x1d0c337c68d0cdd 0x111258cc5f304c6) (w 0x1fd258dc443002a 0x1fd258ecb1b08be 0xa442f04b1f8b92 0x2c8e2fa87f49643)) (q (w 0x2c961d780110755 0x1fa2593c8d309d5 0x23442f94b299646 0x15f43f6858f035a) (w 0x2ca4468c4a505ee 0x2c763f38b1d152a 0x2cae53e831d11c9 0x15ae2b58b1f0b71))) (q (q (w 0x1b6c36e87330be1 0x13542be89b109da 0x2643d447338fd2 0x1f74492826301aa) (w 0x1ce413d82910cca 0x6b42ab86f50bc2 0x15f43f6858f026a 0x1fd4229876b0422)) (q (w 0x2c6c2de87e50e66 0x12ec20c841d0fd2 0x1274249849f0982 0x10762b58b1d05ee) (w 0x6922b5c0150211 0xac43ef4665855e 0x249633782668e67 0x107620e87ed1295)))) (q (q (q (w 0x2b624a5c3c309dd 0x1ce438389b195c6 0x1f842f98ab30e6e 0x2c763f787eb0f8a) (w 0x1b4c38389b109d5 0x1f842f987370e72 0xf0c3f787eb0f8a 0x5413b49b18fc6)) (q (w 0x134c58e4b1f802e 0xbf41b6857d094a 0x167258ec7ed083a 0x2c745944b2d8786) (w 0x2ca60098272963b 0x124c3f34b2f84e2 0xbf41c58383163a 0x2c0258ec7ed083a))) (q (q (w 0x5042e78b318aa2 0x142c2dc85bf0492 0x107417e858b163a 0xf34277441d8fda) (w 0x15f459289b0963b 0xaec16187329363 0xe2425289b08e67 0x1cb2599c4d306da)) (q (w 0x70c2bd85b70e66 0x1fb4599858f094a 0x1cce269841d0afa 0x1c2c38686d909e1) (w 0x1fa2385c3b50b32 0x134c46847338e66 0x1ccc3f6838305fa 0x2b2421947338fd2))))) (q (q (q (q (w 0x26c2468c3c309aa 0x694069878b096e 0x126426a85b30af6 0xe0c1b6858b0716) (w 0x1fb41fa82fd0712 0x1ccc3f383f70fca 0x3ea564c7e9083a 0x18dc3d48b338132)) (q (w 0x1d0c3c5868d01a2 0x1f744d885f3096e 0xe2c24c80b909aa 0x1f941c4838306da) (w 0xfd417e87e907ee 0x1fb420e87330fce 0x1dac2268ac91642 0x1424373854708a6))) (q (q (w 0xbbc34b86d10dc6 0xf7c4688451089e 0x1f142d0855b0fc2 0x1f8c1e183070fd6) (w 0xe0c1c4836d164a 0x1fb41fa82fd0fd2 0x1ccc3f383f70fca 0x1fd42be87ef083a)) (q (w 0x1c9c34746378bea 0x1fd2347c2ef0dc2 0x1b4438f46378c6e 0x1cce0bd82768dcf) (w 0x502468c01504f1 0x10542e582fd0b16 0x2b260ac853e9363 0x8a42dd4b218aa2)))) (q (q (q (w 0x2cc44d84b358b96 0x142c20e87ed1363 0xc8429e4b318c6e 0x1f8c1e18af90a8e) (w 0xfe41c18389129e 0x142c2be87ed05fa 0x1a7a57cc41d0c6e 0x90418585c70dce)) (q (w 0x17ac21983c30796 0x1b4c39586bd09d6 0x1b2436587390e5e 0x15ec1a384830c2a) (w 0xfcc2c787e50386 0x129457c82f70802 0x1fac3f0847b09a6 0xf7c2be85a10fda))) (q (q (w 0x18dc2858525083a 0x15ec33284988d7b 0xbf41c1838b0b16 0x1f9c332c50b07ea) (w 0x142c59886bd0b76 0x2c443f6841d0c6e 0x1a4e34982ee8d7b 0x1f8c373c3c31315)) (q (w 0xfe41c18389129e 0x134c23d863705fa 0x2be620e87ed094a 0x1a5417783c909dd) (w 0x9042e3871d0e0a 0x1ce4369872b0bd6 0xd1c24186150d92 0x1f940e184510af6)))))))) (q (q (q (q (q (q (q (w 0xbdc20083f30b1e 0x1f8426984a515f2 0xf7c2be85a10fd6 0x107435e86370a16) (w 0x16ea30acb110fda 0x18543f386651362 0x18dc285841d0fda 0x185618f8544883b)) (q (w 0x18de29e88eb0a89 0x19da20ec41d0fe9 0x19de1538665962a 0x1ea235ec2c30545) (w 0x1d2c01e80591192 0x13bc1da83cd075e 0x17cc39b87390da6 0x2241af84d3094a))) (q (q (w 0x1b2657b844d088a 0x1f8c1e184d31199 0xbf43648b1b089a 0x2a742f946c98fda) (w 0x1b6c36e874109ce 0x2c6c1e1844d09d6 0x127c59587e3153a 0x1b243f383610926)) (q (w 0x2c443f682fd09ce 0x111e17f84468d93 0x1cdc39c86d3133d 0x2c942f983b50db7) (w 0x1d063f284d506be 0xf8455d80970871 0x225c228844f06a2 0x1b4c35f86af09d6)))) (q (q (q (w 0x1cfc39c87250e1a 0xc1c26a87370e7a 0x1f8c1a8c5f30786 0x1fac3e287e10e82) (w 0x1fbc3f682fd06da 0x12943f284d50fba 0xf0c36d85f28d7f 0x127c1c38b250fc6)) (q (w 0x1afc3f383610926 0x1f943f682fd09aa 0x299a35fc6c91622 0x14240a546db86c2) (w 0x1a5c36886e30c8e 0x13ac228844f05de 0x1ce439286d30dd6 0x1f143f087370e7a))) (q (q (w 0xf0c18384d50fd6 0x23360bc85568297 0x1d043f1814b0be5 0x1fbc1b6855b0b42) (w 0x12943f284d504ae 0x52c48687e48e83 0x127c1c38b250fc6 0x1d043f383610926)) (q (w 0xbf41b6855b0b42 0x1fbc36487e50fda 0x52e58886bf04ae 0x1f143f083510fb9) (w 0x32424443518fd6 0x1a5e34b82ee8d7f 0x16e2364c4df0be5 0x9242e747418a02))))) (q (q (q (q (w 0x1fd2475c5b90b7e 0x117c58d414b8296 0x1b3636e86cc921b 0x2a5459283b5161d) (w 0xd424d8c7e908f6 0x1f8c18388970692 0x1af43ef822d1362 0x84420e8577030e)) (q (w 0x1a3433f87e9094a 0x1cfc38686af0e86 0x2a543f787e50be6 0x164456c435188f6) (w 0x114421383c90a5e 0x1ce43698ab309de 0x1cf439286eb0e6e 0xd441a384830be6))) (q (q (w 0x17cc39d872f0d96 0x1f143f087e9094a 0x1f9423d8a950fd6 0x140448685f50fde) (w 0x52c2e485bd0b72 0xabc58987de86a3 0x15dc24e81870172 0x2c14357467f8422)) (q (w 0x1f8c18388970d7b 0x16f433f834706c6 0x24343f284d50b92 0xd443f385f50fd2) (w 0x52e0a587ef083a 0x108a1a8c09904c5 0x199415240838106 0x19fe58b84ec8847)))) (q (q (q (w 0x15ca365cab30fd1 0x52c3fa46eb86ca 0x1cbe1b18b2a8297 0x1b262528b0d0d91) (w 0x121a39bc49f1315 0x239a39cc5f3156a 0xc1c44b473b8976 0xab40df81a48e7b)) (q (w 0x26c618d8442921b 0x16e43fa85d11601 0x3f20a5c14b0a16 0xbfc1d24a678082) (w 0x22438684490d5e 0x1abe2f988c90e7e 0x173239fc28105c1 0x148c12645cd8a46))) (q (q (w 0x173e29185ce849b 0x154a2aac51f0aa9 0x147c2ab45538a3e 0x156628f85588aaf) (w 0x16322c7c5210b1d 0x4a40cc458d8a42 0xc36171830c8333 0xd621adc2e506b5)) (q (w 0xb941ab435985ca 0x66e094819a86af 0x171a2a6c5170a99 0x4ac11245c78a36) (w 0x88e0958222844b 0xfba110c12b0441 0xb9c1f643ef85ce 0x65e094819687db)))))) (q (q (q (q (q (w 0x5320a7c127029d 0xb8c185414d824e 0xc2617183088617 0x1412283c12d0a0d) (w 0x4b42844505825a 0x293e5278a368a13 0xa32452c4df1149 0x134c569428d8142)) (q (w 0x2476095891c952b 0x2b5a4bfc7db12fd 0x4a44fd4ab585ca 0x2aee1728aba93f7) (w 0x11ca569c4d715c1 0xb9c1f0447389ca 0x233e26c88ce87c3 0x1b2256ac4d315a9))) (q (q (w 0x114c56546c989b2 0x181630280049597 0x12303c6070009 0x17fc00245fd8bfa) (w 0x1630080048bff 0x4ca300c6390265 0x18f409946398c76 0x18f631f81328c77)) (q (w 0xbba099c6410265 0x1a54177463f8d22 0xcce351833285df 0xcca2f9c7430be5) (w 0x1c3430e43338e4a 0x18a636e86288c3b 0x1b82315c68d0c55 0x1c9c34d46418e4e)))) (q (q (q (w 0x191639386448d1b 0x1a9a324c7270c91 0x1ca42fe46918e52 0x18e639486388bfb) (w 0x17fa31fc7290c7d 0x1c8c31d45ff8e46 0x1a4e39186928c77 0x18f2002c7050009)) (q (w 0x1c14177463d8e0a 0x1a56368869e85df 0x1a5a302c6d10c09 0x1a0431346978da2) (w 0x193e340864e8c4f 0x19ca331c6810cc5 0x1a0430346738d02 0x141e17485068c0f))) (q (q (w 0x1422282c2e90a09 0x1454283450985d2 0x141628a85048a0f 0x1442284c5150a11) (w 0x138c59945118a3a 0x1a6e2718af08d03 0xe9a34fc2ff0755 0x24e4245843901ee)) (q (w 0x254458189a512de 0x58c11746a395e6 0x1b4619083f88d4f 0x2ada36ec2c105b9) (w 0x2c242ce46e1869e 0x1c36307859c8e0b 0x2c92330c6050cc1 0x104c44e472386ba))))) (q (q (q (q (w 0x16ec20a85be8e4b 0x1ca64d480fc8e4f 0x3f43d44743874e 0x2b1c37f8b02913b) (w 0x25430349a98fe2 0x182256bc0ff156f 0xc044fb4ad9859e 0xb0c30782de95c3)) (q (w 0x1d061ef874095e3 0x156257cc97105c1 0x181c3724b058306 0x2c3e35e83a2961b) (w 0x1ae2386c70d05bd 0xf7c2de4b118c0e 0xf1c39483a2962b 0x63446e47298082))) (q (q (w 0x1fc42bf872c962f 0x23a610888e88e5b 0x112a382c57f0e09 0xbc1ab4b318642) (w 0xb0c06987de9667 0x2cde56082dd0f16 0xb7259cc3df092d 0x2244634b3b92e2)) (q (w 0x2cfe0e1858e967b 0x2d0e2b98b418af6 0x10d25a2c0890891 0x1a5c37b4b478122) (w 0x18d602086349693 0x12625a5c3630931 0xfc458d4b4d81aa 0x2d462488b24969f)))) (q (q (q (w 0x2d4e2c4858711b9 0xc2a5aac57f0b31 0x2d0a5abc6070d42 0xf7c2224b5986c6) (w 0x2d76161897296b7 0x112a345c68b05c1 0xf0c5934b5f8022 0x2d861fe8442964f)) (q (w 0x4ca5b1c3150a79 0x142c4754b65859e 0x2da649984ec96cf 0x1daa5b5c50b0ae5) (w 0xdc41d04b6d822e 0xa43034b6f86ee 0xfba5b8c3a50742 0x2dce219843700f6))) (q (q (w 0x1ec1f78b710d71 0xc045bac433086e 0xc8c1774b77877a 0x2dcc1ef86b70296) (w 0x1fcc3f087eb0866 0xbf41fa814a85df 0x2041f64b798fda 0xd6a5bdc5ad0b56)) (q (w 0x2df61d283a10052 0x11c303808b16d9 0xef434c80fd01f6 0x12cc3e287e10fd6) (w 0x13c425b878b095e 0x3443d484730e96 0x127c1fb84970172 0x2cc2239c4b70f16))))))) (q (q (q (q (q (q (w 0x1fb42354b31815a 0xc84224446b86c2 0x2dfe17f844896db 0x2e061be83710ac5) (w 0x1be25c1c3f71635 0xd845bc4b858c12 0x2e2649a84ec970f 0x16b45bd80811621)) (q (w 0xbc42c740818b56 0x2dac2bd841d0386 0xc642a24b8b8a16 0x94612885ce971b) (w 0x1e2c5c7c4b709d9 0xe043754b9181a6 0x8c25c9c50b16d6 0xae415a8b95848a))) (q (q (w 0x2e6618b82fc972f 0xb8249ec93d01f5 0x2bec2f74b9b8d06 0x2e76183843295f7) (w 0x2d6a5cfc8b50fdd 0xd9c24c4b5b8112 0x2e8e11682709743 0x12dc3b5810b0f15)) (q (w 0x24cc27884ef08a6 0x1ea43f483c3118a 0x130c26082fc974b 0x15ec1c58b3e974f) (w 0x192c0cc4b3f8ae6 0x2a45b64ba98c76 0xc5c05484489757 0x125c24c8361159e)))) (q (q (q (w 0x12dc226878b01a2 0x231449984ef09e2 0x1ea41c987ed0786 0x2ebe24f86e6975b) (w 0x1fa45d287e5175a 0x2df43528986974b 0x11441838371175b 0x2ec620483c30e7a)) (q (w 0x1f9a5d9c3170891 0x2d242a64ba5974a 0xcbc25784b31693 0x167427784f102de) (w 0x23144e889330b32 0x1ab42ce4bb59606 0xf0c2bf8bb4976f 0x1fc43f087eb0a4a))) (q (q (w 0x16ac2f185629773 0x125c24c83df068e 0x252c25b878b01a2 0x231438b8a491266) (w 0x1fbc281895115e6 0x1fc43d487e71772 0x2e965d287e90fe6 0x9e413b82430465)) (q (w 0x2ef605381631777 0x2e925dfc44d09e1 0x23c25d2c7e9175e 0x25421c4bc18822) (w 0x117c17e4bc387d6 0x2ec42774bc588d2 0x2c0c49c855b09e2 0x2f1e1e188c51266))))) (q (q (q (q (w 0x261c2d7821d0bf1 0x2b422a85e30fba 0x1dac1ef84f109de 0x11c23584430892) (w 0x692235c2ff0606 0x2f262b9857b0b16 0x14145be84270b55 0x178c4c386410d4a)) (q (w 0x22f4277844f08a2 0x1c5c49c89330b0e 0x254458188c5176a 0x153c29e4bcb8786) (w 0x225c17e82ff179b 0x2f3e2b9834706c2 0x178c5e785010101 0x15f402384ef095e))) (q (q (w 0x1abc38b89391266 0x254458188c5176a 0x2d8a040c3c30a4a 0x2b45b646af8a9e) (w 0x1fb45a7808096c7 0x1fcc3e287e10fd6 0x1fa43fa87e7174a 0x58c54b40818fca)) (q (w 0x22ac21d8b370a86 0xd8436f84930932 0x17645e2846d117a 0x2f2c3f28081089a) (w 0x1f843f587ed0786 0x156c5d287e90fe6 0x2063fa85250fce 0x2a5e257844f09d5)))) (q (q (q (w 0x11de23b847105f9 0x2cde3f087eb178d 0xd1c1d1846b0741 0x11ae3e287e10fd6) (w 0x1a642a582010c11 0x2b8c56f85990b3a 0x2b7e3e287e10fd6 0x2b7c2be846b0ae5)) (q (w 0x1c5c27784af0966 0x24e4579897b12a2 0x23144998b0313a2 0xf0c3f985f31156) (w 0x2cdc3f283c3177e 0x143c3f38ba50fd2 0x2043f788c51266 0x10641c388988103))) (q (q (w 0x2045d787e888d7 0x22661fd84928103 0x14943f087eb1769 0x2d3e16182dc966f) (w 0xcbc5a4c16f1691 0xb7a5d2c5990b3a 0x85c2d64baf8586 0x193c30481970b8a)) (q (w 0x17aa5dfc7c50fd6 0x2efc34c84af0b86 0x16642ce81af0a96 0xd4c1a58ae30aca) (w 0x1fac4d483c30afe 0x1cac38385030fc2 0x29244a887171196 0x2ee43f787f115e6)))))) (q (q (q (q (q (w 0x20604087e90fe6 0x16625dcc2310561 0xd1c44c4bbf8a8e 0x2f2e2ca85f0978f) (w 0x11c5e7c6070d55 0xc1c5e183a516fa 0x1804324819697a3 0x254438b85aa97a7)) (q (w 0x2f5e2a3853c97ab 0x2063fa85f50101 0x2045ecc4a50dcd 0x4343a540818fd2) (w 0x2bc6578859e97b7 0x15d2040cb230101 0xb0c4c84bdd8a02 0x2e761f38b9c97bf))) (q (q (w 0x1b2a5f0caf70fd1 0x27345ce4be3889a 0x2e762858b00939b 0x2f9611681a10561) (w 0x2e1e2a78b871715 0xbb62e382ed0a99 0x2f9e1c583830925 0xaca5f4c38705f9)) (q (w 0x11345f04beb845a 0x18442398ab297c3 0x1fa446588c50da6 0x2045f087e7089a) (w 0x14bc280857288e7 0xc1c21986c111be 0xf7c1b08b6b0fde 0x1f9c0a5841d16f2)))) (q (q (q (w 0x1b061e18b54883b 0x10743f888cb0e0e 0x11343f485470682 0x11cc3f2808117c2) (w 0x1b0c2578b74883b 0xc1c4628b270d62 0x1f143f08b758786 0x2f8422687e90b42)) (q (w 0x20420e8b9d0fde 0x16f220ec4730fca 0x2d225bcc5cb0456 0x2a5c2ce84b316ee) (w 0x15fc3608b75164e 0x232c38386d30786 0x2d2646286c30d62 0x11cc3f2841d0fe2))) (q (q (w 0x1f143f087eb17c2 0x11343f480810b42 0x11ce06a82b4883b 0x1fa25bbcbd90fd1) (w 0x2f6646586d31296 0x2e7e17f8307173d 0x2e1c3f78bb116e9 0x1f843f586c10fe2)) (q (w 0x1c1c3f485a10f8a 0x1f9446286b11196 0x1f9c3fa8bd91706 0x151c20e808116ee) (w 0x1aa4228869296eb 0x156c5cf8b7d05de 0xbbe2d087e10fd6 0x15fc5a48adf1749))))) (q (q (q (q (w 0x1fac1e182ef0fe2 0x1a0c2d087c50fc2 0x1ac4465872b0e0e 0x12cc25788c50d86) (w 0x2f645c187e50fd2 0x10740408b770fce 0x8b4597408196ea 0x107628586ae85df)) (q (w 0x2063fa85f50101 0x2ae421983470d3d 0xbdc44c469387ce 0x1a4a56fcb59167e) (w 0x1b4c36184eb076a 0x14f2349c8cb118a 0xbc52c4b498636 0x2dde20888e696eb))) (q (q (w 0x227601e805f1139 0x6925c3c35d1131 0xc7445c4b9f8386 0x2e961da898a9173) (w 0x2ec64c386a506b1 0xeba5a3c453168d 0xbdc5c34bd980aa 0x2f862058ab2970f)) (q (w 0x13bc5f6c3b51171 0x1f8c46586d317df 0x2f8e5f187e90102 0xb427783c91761) (w 0x114422786d3090e 0x1a4c4658ab9134a 0x1f8c3f087eb15e6 0x1782349c3e70102)))) (q (q (q (w 0x2fce2e08bf184f6 0x1bd2349c55b0d25 0x1cb42bf88cb059e 0x1f9434986f58fe2) (w 0x1fcc3f487e717c6 0xf345ec874a8d27 0x1f8c46586d309de 0xd8c56f474b8102)) (q (w 0x1f8c1b1874a95bf 0x1a4c37a8ba50102 0x2e444e46938fd2 0x1d2e266859c8deb) (w 0x10ca5d2cba70931 0xc3c5b04bd98616 0x10645bb4be385e6 0x2fd618883aa96ef))) (q (q (w 0x1bd61b186f50931 0x12625fbc3631649 0x2d461b188e716a2 0x2e4219889d1215) (w 0xd8c473849907be 0x2fe618d88e29217 0x2fee10082050c11 0xeba5fec2371239)) (q (w 0x1c841764bff868e 0x5bc0da86090df2 0xbb612085990b3a 0x171a37cca910fbd) (w 0x29b238fc6970e3e 0xd8c5c54c018702 0x9041e4871e9807 0x2ae2176c5eb05da))))))))) (q (q (q (q (q (q (q (q (w 0x22d42a7814b07be 0x300c1a387e7063e 0x1cac176414b9716 0x15fc39688cb0e0e) (w 0x1f843f5814b0fe2 0x114429285a10f8a 0x234c5f787e5089e 0x2043f1844d0fea)) (q (w 0x904205871e8297 0x2e2e2e485b885db 0xbb42f54c0387e6 0x2fbc3f242ed8be2) (w 0x11343f480810fc6 0x2ae43f34bef8d96 0x109c1d5834706c6 0x1b8c284852f05fe))) (q (q (w 0xf2417686970b22 0x156c3f087eb076a 0x1834277844f08a2 0x168446589510e56) (w 0x2fbc04087e30fde 0x1a4c365814b11a6 0x6d431e44278fd2 0x16642ce871d0a96)) (q (w 0x102c12083c90b8e 0x1cac57185eb05da 0x15fc465872d0e0e 0x52c3f784270fe2) (w 0x1fa43e287e10fd6 0x52e36586930b42 0xeaa213c35f114d 0x22b436f45eb86be)))) (q (q (q (w 0x1a4e1c08a808c7b 0x16c232fc65f0441 0x1c2c5fc46cb8422 0xc6c5a485450a8e) (w 0x15945718b748e17 0x2c0c4d48a4913a2 0x1f843f5850315e6 0x1c763f8857f0102)) (q (w 0x25444b7830b086d 0x159c01480fc8e5b 0x1cb2453c195018a 0x1a644c3868d156e) (w 0x12cc25784e90796 0xecc47c86f48e5b 0xed4278831d0dbe 0x1f9c24f8b5106c6))) (q (q (w 0x1f8c3f4814b094a 0x1c2c3f746f58102 0x1fc4288871d0afe 0x12bc04087e30dea) (w 0x1fa40a584a50966 0x2f245ac46f58fe6 0xecc0068b6d0a1e 0xd8c24c80d3063a)) (q (w 0x112400985448e17 0x1c743f7831b115b 0x1bd4226870b0a22 0x1e2c25984af093e) (w 0x52c25287e7096e 0x1fcc04087e30fd2 0x1c2e18f83b28deb 0x226428789d900aa))))) (q (q (q (q (w 0x2a065a8836315be 0x1f7c2198b911671 0x261c453868d0616 0x1fac27883cb0e5a) (w 0x12bc24f87c50fc2 0x52c25287e70966 0x1b4c2bf80810fd2 0x231436186111196)) (q (w 0x2cda396caf31492 0x15fc3f7872d09d2 0x1f9454087f10e3a 0x127c04087e30dea) (w 0x12943f384b3095e 0x1bd63f987e90296 0x1b4c47c86bb1215 0xed43f484f10dbe))) (q (q (w 0x1f8c0a5849f16a2 0xf345da472d8102 0x1f843f5871d0afe 0x12641b18bdb0fe2) (w 0x1f8c3f3849f01a2 0x1fcc37a87a90102 0x12bc25984b70f16 0x1bd63f4814b094a)) (q (w 0x3443d48b3d14f9 0x127c1fb84970172 0x2043f184b70f16 0x52c25287e70dea) (w 0xd1c4d4471d8fd2 0x1f8c2928507164a 0xc7c2a148a78102 0x229a4d4c1631217)))) (q (q (q (w 0x13c41da83cb0d1e 0x1f843f588cb0da6 0x168425984af0e5a 0x1f9c37a871d0fca) (w 0x1a3e0a587e9094a 0x2b5c3ee80c50df1 0x227400787a90132 0xec434c803d00be)) (q (w 0x10cc04482ff060a 0x1f143f087eb086a 0x8440138b128df3 0xbf435b8727000a) (w 0xbfc189807b16e6 0x1ea41d880fb01fa 0x34c068889d0fbe 0x1be41ef84970172))) (q (q (w 0x13c41da8b2506ba 0x231436986110d86 0x1fbc396850d1196 0x1f143f087ed0d1e) (w 0x1f942d084b3095e 0x2043f186f50e3a 0x12943f384b70f16 0x1a3e0a5849f0fd2)) (q (w 0x16741a283d51129 0x232c2bf8707177e 0x1fc417e8313003e 0x125c1b1835d07ea) (w 0x2043f187ed0932 0xa9c16282228103 0x3f430380270556 0x18444a28099012a)))))) (q (q (q (q (q (w 0x198c4628af3118e 0x34c06887df0f52 0x1a643b580810172 0x1134274845108a6) (w 0x168438e87e50d1e 0x12cc3f3878b0dea 0x1fac25284b7095e 0x127c3f487c50fc2)) (q (w 0x10441fe40818296 0x88e15d82de8297 0x2792155c10b08f1 0x1a34184447980aa) (w 0xd0431b4663930e 0x4c224468f8a7a 0x1bd61888bcc8d6f 0x167a37cc38905f9))) (q (q (w 0xc4c1d8471d899a 0x1dae1f384348e5b 0x2023c5c3e70865 0x1d2c48740819646) (w 0xd1c39e474b879a 0xd040bf85588f53 0x1f7e1c280388f8b 0x143231bc50b0c6d)) (q (w 0x1f8e0d181ed02c2 0x135408480a90ff9 0x4223f5c801146e 0x1fac46547ed8152) (w 0xb7c341880d0bea 0x12dc27747ef85a2 0x1fec50783c50fe3 0x227640086891266)))) (q (q (q (w 0x1134453c31d0891 0x12dc4cf84f30ffa 0x20043448933079a 0x44c088874d113a) (w 0x13544b844f385be 0x20041d8831d0ffa 0x1804324819a913b 0x7f40f687dc933f)) (q (w 0xad43fb49e583e2 0x12945ef4a818576 0x2c8e1e187fa956f 0x6dc1bd840d0479) (w 0x6de07280e302da 0x15f42bf85771011 0xb7c5d78a80847b 0xe8c1a3823c86f7))) (q (q (w 0x10364e889390b3a 0x1034540c18703b5 0x1122206cb0312a6 0xf1c2064b3788ce) (w 0x13843a687dd03fa 0x196c540837a881b 0x12643ff437b9156 0x1fea59cc49f094a)) (q (w 0x17c02e8051081a 0x1a0c5d7440d807a 0x2d461608972967b 0x202233fc4b70cfd) (w 0x7f44c84b738346 0x4343c682d1096e 0x340088a7e96eb 0x2e4620687fd14ff))))) (q (q (q (q (w 0xdec36f8b3909dd 0x1b4c4d083a3068e 0x1134527803d09e2 0x10343fe800d0892) (w 0x17c3fd83c50022 0x1d340fd8b911002 0xae21bdc10500a2 0x1743ee440d8346)) (q (w 0x2ebc3fb437b86f6 0xf7c24387ff01aa 0x11b42fb4a4f8172 0x25045278445024a) (w 0x13bc36f86d31156 0x1e340328801096e 0x2ce62fa880c949f 0xc0c4c34a4f949e))) (q (q (w 0xcc01885f90a6a 0x39407180750b4a 0xb1c15485ef0b86 0x3541fb87f71016) (w 0x18ac309889f12f6 0x1b7c36986d50ffe 0x200425b84f115aa 0x1124403844d09fa)) (q (w 0x29ac00b816107be 0x7ac0f681870286 0x293c0f881fb0fba 0x200c3e387f90f1a) (w 0x2eba018c37b0172 0x81c019c4a5126e 0x33c40087ff0fee 0xc6018810f01a2)))) (q (q (q (w 0x1fea03ac50b0af5 0x38e1a3834f0766 0xec41d983d106d1 0x24de0c381ea8553) (w 0x184c0fe87dd054e 0x1fdc16081f10172 0x1d341bd810d0f1a 0x165425b85f0949f)) (q (w 0xb0408a880115ab 0x1d34086878d0fee 0x1fea39aca4f0e6a 0x1fc244ec3c3113a) (w 0x1e3408a88010e6a 0x293c36f874d021a 0x12441d9473581aa 0x1ff4527ca7d063a))) (q (q (w 0x200439a8a0f09aa 0x1d341bd8103022a 0x112420888f28e6b 0x1f725c8ca7d063a) (w 0x7c415481fd145e 0xaa400b89e48553 0xdec4f242a986f6 0x2024071848893cb)) (q (w 0x7ac36981a31282 0x7f41e187dd0fe2 0x36c15487fb002e 0x1e3425681f10172) (w 0x1ffc26989e5021a 0xdec08a88010e6a 0x250c3f840e38e9a 0x1fec1ef83c3090e))))))) (q (q (q (q (q (q (w 0x114c3fe8b91088a 0x1db405c8805089a 0x12b408a88010222 0xdec081810d0f1a) (w 0x2dcc11e42a98e9a 0x17c411ec7dd0afe 0x12241a382d116ea 0x1b4c36a894112f6)) (q (w 0x12b406d82a909da 0x4343c680b908f6 0xaa63a681151002 0x24cc3f883b51139) (w 0x1fdc16082df0d12 0x1e3415487ff01aa 0x45440080e3021a 0x1ff2071c37b0e9a))) (q (q (w 0xaa650784d51722 0x40c08a880101c6 0x38e1bd88050e9a 0x139c1bd88050551) (w 0x2e4401887fa8553 0xc6071837b100a 0x394011858707c1 0xb4454a85f1090e)) (q (w 0x1b54315894112f6 0x1f1c58e86df0da6 0x33c3fb40239006 0x81c01180330f1a) (w 0xf3401887fd08a2 0x40c15480e30172 0xc61e688d48047 0x8c08182a901c6)))) (q (q (q (w 0x81c2794023894a 0x1fdc3c681250582 0x8c3ff80d501a2 0x139c07180650206) (w 0x38e59c88008047 0x135401840238046 0x1ff404e876d08a6 0xdec01181090152)) (q (w 0x4c4f287ee8063 0xc43a6810d0f1a 0x38c1bd80230212 0xc6307860a8047) (w 0x39606080c50c0d 0xb2c16e823f0bdd 0xdee4938bae8553 0x31c30244f38586))) (q (q (w 0x250c242460f8186 0x131417e462b89de 0xa0c16e44c5898e 0x7dc0994735857a) (w 0xd7c45447dd83e6 0xad412282b88fdf 0x1fc62808bd6848b 0x106e20d84110b71)) (q (w 0xad244ec05303d9 0x10441fc49278346 0x25e64bc88bc93cb 0x7ba517c0291569) (w 0x10645324ab5802e 0x7b450281ee94cb 0x2c7603183b0940b 0xd925b9c37f06d1))))) (q (q (q (q (w 0x15ec5bac5750706 0x2efe4d183a2976b 0x2d065b5850b1681 0x2f3611585cb0b75) (w 0x3f23a0c741158d 0xbf25ebc0bd09be 0x177422443118622 0xc7447a4bdb84ee)) (q (w 0x11b43bc4bdf8c86 0x1f0a5f7c28110e6 0x27241ae8bf9978a 0x136448b88f50c86) (w 0x15dc0c38a26980b 0xbf428885470712 0x15142a18749147e 0x1841fb83f11246))) (q (q (w 0x2cac006800f00aa 0x253c18d83b3007a 0x245c47a86431392 0x248c37c4a2789b2) (w 0x1f0a37ccaa30ae6 0x7740a48a3717b6 0x1843a48a3f03fe 0xecc01e800f00aa)) (q (w 0x136418e8a27137a 0x2902603c64311ea 0x7fc37c87070c16 0x289c603850f1176) (w 0x1540308749147e 0xfc459283b3076a 0x272418e8a7d07ee 0x1edc48b88f50c86)))) (q (q (q (w 0x301e20c8b1a944f 0x245c17e83f10926 0x110a604c9c90c86 0x30241d48c05980a) (w 0xbf41f887b711ea 0xf5448b86431392 0xeb21e8c8f507a2 0x190a604c31d00aa)) (q (w 0x2fe41a24c0b815a 0x11e43214c0d8a8e 0x190a1e8c8f507a2 0x2cac3214c05980a) (w 0x1edc6028c0f91ea 0x304647a8643063a 0x16aa609c5c10bc1 0x22ac38988b117e6))) (q (q (w 0x81c30587110e0e 0xf3417e8bc5067e 0xecc0068a26982b 0x30541ae8a2791ea) (w 0x1d243db88f51392 0x1f041f883df07a2 0x3056321891707ee 0x245c47a835d0755)) (q (w 0x2b1c1a383aa982f 0x23d42cc870713b6 0x1edc1e88749079a 0x1c60643d18afe) (w 0xbf45e2844907a2 0xfc44e48c15182e 0xfdc4e28a410f86 0xc746088643122e)))))) (q (q (q (q (q (w 0x2a8a003c8f50c86 0x15ec0e18bdf13ae 0x190c1fb850f0ae6 0x2cac514891711ea) (w 0x23d432180071452 0x18ec35440078a4a 0x18ee1ab823907a3 0x289a606c57d0b39)) (q (w 0x1ada513c8f5063a 0x2724288854517f2 0x190c00387bd0636 0x23d448b835d1452) (w 0x2fe41fb8c0497f3 0x1ef418d87b7122e 0x289c32188f5000e 0x2f1443940078c86))) (q (q (w 0x110c6078a2786ba 0x23d448b800709b2 0x23d418e89c90c86 0x7c41114bf98c86) (w 0x30160f682b30447 0x51c0c9818b0c75 0x76c56385b10b56 0x196c4ed871303ba)) (q (w 0x271430587110e0e 0x149428786f91482 0x1f44434847b0726 0x10f41fb887107be) (w 0xbf41b683b5007a 0x28fc24883ab067a 0x23cc03080551126 0x10ec4e4891707e2)))) (q (q (q (w 0x136447a8bf90c86 0x196c0ed463b800e 0x15dc38881870df3 0x15142a385110b3e) (w 0x224c31d886d0a86 0x3c02a8389147e 0xed419e82fd00c2 0x124447983ab007a)) (q (w 0x1c26c88f51392 0x10ec48b83f107ee 0x126231dcbf90c86 0x2fe41f889c911e2) (w 0x18ee31d8643122e 0x272431d8a270755 0x245c5fc843b11ea 0x18ee00384d90c86))) (q (q (w 0x18ec32188e50891 0x190c47a831d11ea 0x23c637f8ac68e27 0x21c41ef85b10e32) (w 0x26f44e28a41068e 0xbf418786b7157a 0x23d44e483f106ba 0xfdc00384d90c76)) (q (w 0x28a4321891717f2 0x22ac6024a278e26 0x6fc2b481a70e06 0x205c15c82b3030e) (w 0x271451382110436 0xfdc4388abd137a 0x28a45208491068e 0x302c51b800d0d6e))))) (q (q (q (q (w 0xd7417e830f0892 0x13644e48bf907e2 0x1c4c31d8643000e 0x18ec45c88f5122e) (w 0xeaa003c64311ea 0x1c24688f517be 0x226a187c91717f2 0xbf4491848d001a)) (q (w 0x2fe41f88007070e 0xc3c4e489170c86 0x1841d9400791ea 0x18ee02e8006861f) (w 0x7bc0f8818709e5 0x205c05c8a6b03da 0x1c51189f501aa 0xb041bd46438c76))) (q (q (w 0x7b40f781f1030e 0x1c4e0f88aa08e07 0x11b447ac2810ef1 0x19e433482611422) (w 0x1c4c0f58187142a 0x5742248a0f0436 0x28343818143002e 0x1e64054864307ee)) (q (w 0x2e406a80d1102e 0x1c31d89f51446 0x245e1408a3c8c87 0x18ec51186430fd9) (w 0x24dc50a4643800e 0x245a491c21b0e26 0xad415c82bb0422 0x26f62bf8566926f)))) (q (q (q (w 0x21bc00a8a8b068e 0xae420689db030e 0x245c16e82110d06 0x2743bc80890502) (w 0x190c40b80d50212 0x8a48bc0070c76 0x3540848917014e 0x245e00388170c76)) (q (w 0x2e444e2c0a9000d 0x18ec43589171222 0x21ac5c849178c86 0x1c321863b0152) (w 0x289e1408aa49393 0x29c0f6802303e2 0x274108877914c6 0x35408482b30112))) (q (q (w 0x245c15d89c91222 0x205c321863b000e 0x259e4b382e0922f 0x2fa24e4c14b0891) (w 0x28a624e84990826 0x28945024335866a 0x2a400a80131516 0x190c31d8a37800e)) (q (w 0x280251fc9170536 0x86c2818923085a 0x16e4124822e885b 0x213421688710b7e) (w 0x1244437850d14d6 0x21b44008a8b06c6 0x50c0b0815d002e 0x2e406887990e06)))))))) (q (q (q (q (q (q (q (w 0x18ec0038a3f0212 0x10b648b829b0c86 0x2a2c500cb730761 0xec45e08448947f) (w 0xc7453e8a8b1483 0x18ec43580071543 0x28dc21689110c86 0x18ec32189170536)) (q (w 0x18ee1fb85be885b 0x190e108821b10e2 0xfdc2dc82490b7d 0x2a960d889f8922f) (w 0xfdc48b822f0b7d 0x11b4140877296e7 0x19e433482611422 0xfdc50689230436))) (q (q (w 0x50c00b8a6b0892 0x35440880b90e06 0x2a408480d10f26 0x27d402e84d51072) (w 0x248e21684d7000e 0x2eba2fdc5fb14bd 0x1c0a5e0c2070062 0x414408879302ba)) (q (w 0x1c05c80d501a2 0x283c4fa842d09ae 0x17448f4bdf9246 0x1c4918a0f17be) (w 0x10b426a84d71072 0x2f7e0af82769247 0x18c5f4c0a70211 0x167a5fcc0071246)))) (q (q (q (w 0x274413285690a52 0x1a1c429896113b6 0x28644588abd0d06 0x61c42a875507ba) (w 0xd741da81f100e2 0x7b40f7834706c6 0x2743f58a8b0762 0x2fe405480150026)) (q (w 0x10b426a81090112 0x1fae491800700c6 0x8bc2df8a4310ad 0x1ff40c381a90276) (w 0x16fc42b41a990aa 0x7ac38982110436 0xd8c248850d0352 0x1ff45458853068e))) (q (q (w 0x1c0c0ae801702c2 0x10b426a89950f2a 0x1fac06a80d10172 0x6a6003892300c6) (w 0xc7453e84911515 0x1fac06a8a370352 0x6a6003892300c6 0x1c0e03180a91541)) (q (w 0x212a389c28112cd 0x6a442f84d50e06 0x1c491842d09a6 0x86c58685088353) (w 0x14d40c8818f00f2 0x227c0ec826504c2 0xb8434188bb12c2 0x2fbc400442d8292))))) (q (q (q (q (w 0x29f420884488fd7 0x7ec21648b1863a 0x10b443649238502 0xecc285827f05fe) (w 0x21c41b1857b0266 0x84c10d886f0c0a 0x6440c4818f0432 0x235c0ec82a5030e)) (q (w 0x20ac16f86831176 0x6a43f487d110d2 0x1f740c786048313 0x22ac30982db054e) (w 0x19ac37882190426 0xa920c7c1490a6a 0x63c28086430cce 0xc843f58a570292))) (q (q (w 0x20ac225844505fe 0x6a43f487d110d2 0x283a16dca0f1446 0x10b6108821b04f2) (w 0x15ca321ca070545 0x150a333c57b173e 0xc6c2a2466b8682 0xc840c78a568fbb)) (q (w 0x2dcc225850105fe 0x283c5198a0d07ee 0xbfc29a418f8582 0xecc19a83ae940f) (w 0x286618a82fc866b 0x28b2519c1fd03b1 0x9e413b821104f6 0x6a40fe87e8945b)))) (q (q (q (w 0x51e0a389f88fd3 0x1c081895f1721 0x257e0038103149e 0xd1c51bc57d0aed) (w 0x293e32486009487 0x492331c2e30cc5 0x7f43894a8b81be 0x27f42d74aa18292)) (q (w 0x2c3632d81d88b5f 0x4225cfc21b04c1 0x257e4af8007138a 0x147428f8b4910ed) (w 0xacc1088a26938b 0x7f439f4bef81e2 0x19545208ad08e7f 0x19440ec46558636))) (q (q (w 0xba428a89f88ca3 0x2f3e5e783569483 0x2fe642084d710d5 0xb043b9810b0f25) (w 0x30160fe873f05be 0x86c50683f705b5 0xb7c34188d7054a 0x35440b80b90582)) (q (w 0x1c4fa80d10f32 0xc8452b42db84ae 0x2a740a181490032 0xb6a605c1a912be) (w 0x1c4af81090fd2 0x15a452486e885b7 0x140c1cf839d0a6a 0x29ac1fb8a0d0732)))))) (q (q (q (q (q (w 0x6a454e89f50286 0x143c0d486668733 0x28b40b18a6b07ee 0xe621cec9f5102e) (w 0x12441ce8a9b0322 0x28b40b18a6b14ae 0x20f43cc82db141e 0x2e40d48a9d102e)) (q (w 0x1c08480d101aa 0xdea16dc95f13ea 0x2a6c0c882c103fa 0x199c1bdc1a9153a) (w 0x29ac1fb850f0352 0x135c4088a2d02c6 0x28b4535849113ea 0x1e4c06a88110172))) (q (q (w 0x42406882db09ae 0xe66003895f13ea 0x1d4c33d81ff1405 0x6940de838d142a) (w 0xd842bc8493030e 0x143c5088bc517ce 0x6a454e89f5141a 0xe364af881117f2)) (q (w 0x14d437888ab1809 0x302c1c68b730a02 0xc840058a5706f6 0x2a74225844505fe) (w 0x204450787930352 0x27d406a80d10732 0x135c00381090172 0x199a1c6c95f05b6)))) (q (q (q (w 0x1e4c1bd83f70a1e 0xe3424880b901a2 0x35416d84d71022 0x257c4fa80070212) (w 0x28421bdc5250352 0xa040c7438d92be 0x283c0d48a9d13ea 0x2db41c6846d0ee6)) (q (w 0x1e4c1cc837b14ae 0x20fc41287cb1022 0x35406882db09ae 0x27d400381090172) (w 0x63e00380a912be 0x284216dc5570bc1 0xf7c13b84450bba 0x1c5c0ef85b10286))) (q (q (w 0xa8c33d867912a6 0x1c0c78107007a 0xb0c0d48a9d0322 0xdec007842c86f7) (w 0x140c003818f020e 0x86c321437b94ae 0xb0c1bd8a0f142e 0x2a740c7803d0322)) (q (w 0x16c21bdca570352 0x29244fe856913c6 0xe362818a170ca6 0x283c1c68187172d) (w 0x1c0c78105007a 0x27d450681a9153a 0xe6624f8a5e871b 0x3c13b827b05b9))))) (q (q (q (q (w 0xe3408282b50576 0x1c6c455837b14a2 0x41c5af83df0b62 0x295c281818f000e) (w 0x2f6c508439d941a 0x61c0ef81430022 0x16c438d865b073a 0x6a454e803d071a)) (q (w 0x1c0838b5f07be 0x294452b8503031e 0x27ca1c6ca0d06f6 0xdec528838d0422) (w 0x63c08281a9141a 0x12621bdc55b000e 0x2f141b0838d967e 0x41400884491422))) (q (q (w 0xdec54d850f17f2 0x1c0838b5f07ee 0x163a1bdc9f5031e 0x11345bf439d8396) (w 0x3c0088544873f 0x150c2ec85f6885b 0xdec5b68011001e 0xdee003818f020e)) (q (w 0x15e60c382bb0861 0xdea321c1fb175d 0x63e003818f00be 0xdee0c781a912b1) (w 0x27445128a370b39 0x2f04343818710aa 0x7fc0c786430e2a 0x26541e684d506f6)))) (q (q (q (w 0x542a24643831e 0x52428088530ca7 0x276c0ee8ac70286 0x182c38887070cb6) (w 0x19e61a3836310aa 0x1dd41d68bef13d1 0x1264209809d002a 0xdec5118679093a)) (q (w 0x1c06a81090112 0x63c3fe818f1222 0x190c06a8109014e 0x13540c78911000e) (w 0x17c1e6837b03fe 0x190e0c78a23000e 0x19e62be83b50b39 0x21545128577075e))) (q (q (w 0x1a1c0c3819113a2 0x288c16082df0862 0x19ee1bd81fd031e 0x1ba65118a250669) (w 0x244400380d510a2 0x2a0415c46f1831e 0x289c34182111176 0x1ff238ac1fd0e7e)) (q (w 0x22438a8959814e 0x19ec40980d50212 0x44408687750f2a 0x1c321875500b2) (w 0xdec0c789111446 0x3545f4464389aa 0x289c04e87748cf7 0x27bc15982110e2b))))))) (q (q (q (q (q (w 0x424044867b0ffa 0x22438a467b81aa 0x8444ac80d50212 0x354084867b0572) (w 0x17ee2fd860a8cf7 0x135437881a90cf5 0x24440038643007a 0xf34305467b831e)) (q (w 0x15dc33c8b248de3 0x64442a8679944a 0x235c4e882a7030e 0xb0416f86830d0e) (w 0x288c05c80d10f2a 0x7f433d89951222 0x63c003837b09aa 0x63c37489108e2b))) (q (q (w 0x151c2a088528dd3 0x167c0a185010a52 0x276c4e881d90ad2 0x2ebc34186871176) (w 0x21540c883b50752 0x190c01e87150dd2 0x7f433d899510a2 0x288c1a3837b09aa)) (q (w 0x27744294959831e 0x4343ba87551246 0x1f3416087950216 0x2fa43fe82ff104e) (w 0x84c2c18a409247 0x15a40a2802500fa 0x76415382a30ace 0x1a0c45d88d713b6)))) (q (q (q (w 0x2fa43fe892305be 0xcd41a389590762 0x6443e689111446 0xf438a86e910aa) (w 0x19ec4ca88510c86 0x1c1bd84d503fa 0x1945454643831e 0x1864312804d0196)) (q (w 0x1362fe8005013e 0x288a032c3b517fd 0x28d2065c18f0e16 0x15dc0658625830e) (w 0x15f42bf886f144a 0x190c3f4837b031e 0x5145cf871e8197 0x1bdc2a6813104fe))) (q (q (w 0x103c1bb832d0d2e 0x17c42f6859d0b36 0x20ac1bd85250196 0x1a0c4b088bb10d2) (w 0x1a1c4e8868512f6 0x190c16187e905be 0x1ba405c81888197 0x7740c8803d10de)) (q (w 0x63c4888a2303b2 0x1a0c45d886b06f6 0xb0c32187e905be 0x524065886c8263) (w 0x2004321837b0262 0x13408440cb8c86 0xf401280b900fa 0x3d40ed82a3054e))))) (q (q (q (q (w 0x63c488847b12aa 0x32c3e8882b06f6 0x1a0c46b88bb000e 0xb0c32187e905be) (w 0x32e1da8b24809b 0x61c0c8867910dd 0xb7c34389d1009a 0x1fa41bd818f1446)) (q (w 0x9da026c2c30c86 0x288c5318131814e 0x1344ca800701aa 0xfea0a2c18f1222) (w 0x17c08441898826 0x354511826b0cf3 0x19ee0c78911000e 0x10c401e86e9034d))) (q (q (w 0xae415d8187037e 0x6a40a2867b0566 0x190c3f4886b06f6 0x1344ca800701aa) (w 0x288a0a2c18f1222 0xdee0c7800700be 0x1de2218c0d513e1 0x10c4156809d126e)) (q (w 0x1ba40a288010352 0x424044864310d6 0x1344ca80d506f6 0x6a60c78911000e) (w 0x84404e8a270ef1 0x42404481a90566 0x3540a2880106f6 0x190c3f4804d132a)))) (w 0x1e0c78911000e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1805979736741134346),(3,1835103),(17,12215115830),(24,176478797561904),(25,3579091738697774096432),(50,113808983597131),(58,1094503917571096746),(64,11677712430),(65,73752592536779443454320793),(101,13893189713),(113,12214599734),(114,15089733922307694649371),(152,101167352037535),(153,14905419600110310195234),(163,17115838850114959986196219847254360074),(165,133055538471123),(166,1324114368627277863),(167,1324114369164148775),(196,133055739773139),(203,10994520702001000833034),(204,10994736874783114616842),(205,10994736881380184383498),(219,25942769225122153660684405521167855167062856146970),(272,11289668611578937106450),(273,21476384945),(274,11289920815357093109778),(286,7453326878971850571822),(290,102816485294234),(294,136355885252793),(296,136355885252797),(326,12282306713),(340,208928684867637),(341,74961665934849711505924253),(365,75264635318065311360942248),(374,7707597932361278720592461202784322),(375,133603213639863),(388,1468220762757857351),(389,1468229558850879559),(390,1468229559387750471),(391,113813011087535),(392,8523422699330979070151),(409,127243279833567804797796360),(410,8412701699742960402574),(424,11437373169657520209951),(427,12175256455500821782538),(428,12175328513094859710474),(429,12175328519691929477130),(454,1058470171944501402),(460,208922041212988),(462,15906472125),(463,118207567044679),(488,12212194965348715659298),(496,247615514129579597174357114890),(502,12470404365078758055954),(503,12470512453668838203410),(518,1058448728716075162),(525,133605831155925),(526,9187573052624927908041),(529,423371354281492506),(531,1058459725644046478),(534,15503999119),(547,972895731106103367),(565,125359158403281),(567,1121521666642092236),(569,986391685037899935),(571,1121521666105114777),(572,118211460325521),(610,1026944424931295389),(613,123160135155868),(614,3023201),(633,32438814588954),(642,194620672491619),(643,194621209362531),(644,194621209395299),(646,15705358563),(647,16242229475),(648,16242262243),(669,133056142303399),(678,1621353597059530792),(681,136355080093896),(682,136355080093864),(683,128108541313192),(684,136355079848104),(693,109412078534798),(700,851274341038809102),(710,15906717868),(711,15906472108),(727,1878064824006098994),(739,1675403390463148084),(742,134706416484532),(743,136355885252788),(757,1058460275534569670),(761,3539038),(764,1751936541212688394),(765,481935743032721456),(766,1769950939722170378),(767,1787965338231652362),(768,14315123789751604543522),(769,2312442300355490579888528234397714),(770,1823994135250616330),(771,1842008533760098314),(772,15089887040847405711394),(773,202317320814640),(774,3449191),(775,14942272563556993196059),(776,3514655),(777,3547451),(778,127008761307302),(782,3481873),(783,3514641),(786,1360181105307025455),(787,3350811),(788,3514653),(789,240188780772735499330029961242),(790,3383583),(792,2810143),(794,423381797762711569),(795,74962366992199753001402566),(796,14499591230488700059682),(797,1094498968963571890),(798,23689887792),(799,14499591248083033849922),(800,3187043),(802,3186983),(804,3186987),(807,3350827),(808,1445681871819456550),(809,127008760971415),(810,8523422700980246069390),(811,2482270),(813,3547439),(814,3186995),(815,14757656497436332810258),(816,1382641371768307722),(817,30226318708691662164000839),(818,2580574),(819,1058470170803519662),(820,3449143),(821,1040450824424702118),(823,3547447),(825,3350841),(826,270248416993755162),(827,423371354281426970),(828,113810125045910),(831,436900846807482397),(832,1288077325875011610),(837,57179973812272),(838,3187015),(839,9150625517433354133702),(840,3219787),(841,1026942225236975816),(842,3318087),(843,14942313105852063088706),(844,15052993570294320398402),(845,396364600662482975),(847,114363102478407),(849,232760233658150531925342208031),(850,3187019),(851,1040433780585029799),(854,3023183),(855,1121523315976626377),(856,3514703),(858,3187027),(859,118761685827751),(861,3383639),(862,2744414),(863,104575551798932479471476767),(864,1657383493724545103),(865,3514711),(868,53332421509151),(869,1666430276136091730),(870,3514715),(872,1040451374918820039),(877,1058469622188753101),(878,175925820325917),(880,3948026620722459328591),(883,53332622934095),(885,8707921672962785788108),(886,11585073225236054728730),(888,1657383493254381585),(890,1121523315976560841),(892,1950085030084952078),(893,2974017),(894,1013430326440575130),(895,3481963),(897,1026938926433427615),(898,58830180974640),(901,127007486197902),(902,59378997100592),(905,247724370334785558),(907,3449203),(910,194070782279728),(911,289712427268365160154757873716),(913,120410483581133),(914,133605831188693),(915,133605831123122),(916,3468343710911968788497),(918,114363102470286),(919,1058466323385434319),(921,824256049930616982),(922,175925820301337),(923,121502545199184),(924,423388948615282714),(925,8670983144970466771151),(926,12322888965331752706122),(927,175925551816729),(928,13356541721272637874250),(929,28412671679812289127727118),(933,3984933620768070565905),(949,103367400751576146292432918),(965,103367400751576146292432966),(980,12323339328593695793231),(994,136355079987377),(1006,1040455773166624934),(1007,111611974123661),(1009,8375664079363223412878),(1013,8265118744350733107257),(1014,118208171557006),(1015,1058459725644292241),(1016,127006881423459),(1096,1094495120471548102),(1097,1008901983707070513),(1098,11678122033),(1099,1504255607157899334),(1100,8929215044004330766538),(1101,113813011112078),(1102,96768768655505),(1103,3383655),(1104,2629919),(1105,7933032288087505485960),(1106,1288079525166702614),(1107,118761685901462),(1108,932357836364963985),(1109,3547457),(1110,1040455773233799366),(1111,19260702768),(1112,118211795869846),(1113,8264979067335235330075),(1114,1094503917638443206),(1115,118761685827727),(1116,118761685909711),(1117,3383599),(1118,1585320401054597151),(1119,8486484160886587252763),(1120,2892063),(1121,1589822347588845582),(1122,3506270),(1123,51679127093270),(1124,51679127060494),(1125,3383390),(1126,1049465172316979367),(1127,3579064711049407315990),(1128,109413689344166),(1129,2891870),(1130,53332622901328),(1131,3383611),(1132,711647912471961630),(1133,133606032556210),(1134,2028448957264014187371642338213922),(1135,3481959),(1136,1914086473058533414),(1137,114363102445735),(1138,113813011087511),(1139,1058466873409683663),(1140,100615380738099),(1141,9150679560628882538706),(1142,1094495670428688586),(1143,114363102445719),(1144,233653402353738),(1145,8412692695292820635790),(1146,1008889885857620023),(1147,1026937277300465809),(1148,3547423),(1149,3023121),(1150,1058448728514674830),(1151,1058459724436398255),(1152,11142297321521979711530),(1153,1094477526137757846),(1154,3984857034282886316046),(1155,1094478076094898346),(1156,21475295279),(1157,127558852665510),(1158,103915862737067),(1159,1585320401457315857),(1161,10551960998558575091726),(1162,1040440377856114857),(1163,1094498968963571893),(1164,127558852591791),(1165,1013423728900579470),(1166,282280554095039643588122443794),(1167,968374535870169230),(1168,175925820325936),(1170,1950088878576943126),(1171,1058449279075868826),(1172,7490080713748104462364),(1173,252227420206276622),(1174,28411527860064937010446350),(1175,1044962122311065775),(1176,3468258128225397555214),(1177,3514721),(1178,2892097),(1180,3481935),(1181,2744623),(1182,29319919527915763146113046),(1183,3121473),(1184,3383643),(1185,2892123),(1186,3416379),(1187,2580767),(1188,3121499),(1189,1585320401457348687),(1190,8412728729038447321295),(1191,1040449725382910154),(1192,3440734),(1193,3481903),(1195,1396217593001721878),(1197,1026944424327389391),(1198,117661569892447),(1200,3383607),(1201,29058629680),(1202,2629943),(1203,252231818924048406),(1204,12728703817006916894786),(1205,1414228693312036890),(1206,199018786103370),(1207,3449175),(1208,2629726),(1209,6308724784),(1210,423364756406321166),(1211,1040432131183337622),(1212,1544788004408262687),(1213,3416445),(1214,270248416591085594),(1215,74955503988154381854113816),(1216,1121496924475826326),(1217,932341891634380959),(1218,963869287847886934),(1219,14315123807345938333762),(1220,16309330098),(1221,53332622934096),(1222,2892079),(1223,1589797059895279630),(1224,3579091739248066789424),(1225,986391133402873998),(1227,1062978718233223343),(1228,932341340804694166),(1229,1094504467595583658),(1230,270242369075724302),(1231,2150183023526277184971203076702218),(1232,3383631),(1233,2892111),(1234,3416411),(1235,968388282987126926),(1236,127558852665527),(1237,1044962120432017583),(1238,6308626461),(1239,1035930179346415677),(1240,1040450275608510671),(1241,128653330300989),(1242,136354072871007),(1243,136353267564639),(1244,136353804435551),(1245,3468240113826888073230),(1246,199018785882154),(1247,8633787858466026315806),(1248,8929278060856559296542),(1249,8634085096041432768608),(1250,125908511481958),(1251,116560246309013),(1252,8929206034605851328662),(1253,16309330130),(1254,34760417766588171598618703),(1255,8265118739953760731278),(1256,3481969),(1257,233653200879664),(1258,1008926173768187997),(1259,15906513068),(1260,123159598211216),(1261,3383659),(1262,127007553347726),(1263,175925618925585),(1264,120410080493651),(1266,119861331804371),(1267,8486484158686758821927),(1269,113812742193233),(1270,102816753819802),(1273,1053945129088696474),(1275,247613398103517356855681761290),(1276,247607957051759260403119570954),(1277,264949393987766175309473579026),(1278,3416435),(1279,114363102060686),(1280,8634058125027915120782),(1282,1053944579131490446),(1283,1612398074918617126),(1284,136349642858551),(1285,1116994973847085099),(1289,990912328639144095),(1292,8523422700980582056135),(1293,93697617778381612376317990),(1294,13208332681418425950255),(1295,1414224295265525786),(1296,1058466322848465038),(1300,8412701700842472407194),(1301,96218408665131),(1303,32039412254177977467813903),(1304,7933032294136094572686),(1305,166029410254886),(1308,13651108582383788974135),(1309,1445686270402904086),(1310,270246767659204630),(1311,70730204160225930347012238),(1313,129204025663563),(1314,103915594293390),(1315,96218677321870),(1316,3416427),(1317,134706416500947),(1318,1950091627960090666),(1319,11031603344631304355874),(1321,986391134678106271),(1322,11437445227251558137903),(1324,2028463814962558657141726528421898),(1325,8264825944947636494359),(1326,1058466323049865370),(1327,208914390679612),(1328,123708951281806),(1329,113810661957786),(1330,8412728729038447386824),(1331,10551960991959626235921),(1332,118211594215574),(1333,14430126247),(1334,1026942225639637192),(1335,936862535503962271),(1336,114363102478503),(1337,118761685573782),(1338,118211594494102),(1339,120410617782426),(1340,99517681959056),(1341,1026944424662982860),(1342,118211594543254),(1343,15101255823),(1345,1026944424931451080),(1346,7969961829225159319755),(1347,1914089222441615402),(1348,1914056233065988110),(1350,2028404386284037923462673126932490),(1351,136354073264223),(1352,1094477526070509718),(1353,1094477526070542490),(1354,1558298803491651610),(1355,12986944728738264948816),(1356,8486186851289478258712),(1359,1094498968963555482),(1360,463901001343246358),(1361,1058466322915647686),(1362,2028404386888390116774549011972106),(1363,6715263390866586460175),(1364,6715398548333900587023),(1365,93468153200689),(1366,1288077324264357913),(1367,1094498968359362743),(1368,2842911),(1369,53332622934104),(1370,109413152407694),(1371,3579091738698310967344),(1372,53332421525578),(1373,247615514018881117783834509330),(1374,127007620407462),(1375,8634067138824709456076),(1376,21475295261),(1377,986391685037965471),(1378,7505387856700126030729720984199195),(1379,199018786078794),(1380,1044962122311065769),(1381,29319919505397767626743833),(1382,10551960980964509982742),(1383,68916704768358342830153928),(1384,1040449725517127830),(1385,3579064711052628934726),(1386,14019962389717362024477),(1387,8296213658008971232580548327227402),(1388,15089887045795744907298),(1389,1099011914909311159),(1390,175929712672821),(1391,8929282601847367581903),(1392,16617114724944771795730637837180223498),(1393,1657384043413250121),(1394,102815746965565),(1395,423381797762678801),(1396,1657384043480358991),(1397,1585320401457315919),(1398,53332622901327),(1399,423388396711567382),(1400,57179973836848),(1401,3407966),(1402,53332622901277),(1403,6510305368),(1404,6308692016),(1405,63777983397948),(1406,63778922938460),(1407,127558852821191),(1408,15571149026),(1409,3473502),(1410,136355079848121),(1411,10551960996359283400718),(1412,3022942),(1413,59380607991888),(1414,1950085030084952102),(1415,423382350740144142),(1416,1526756559844163594),(1417,423370803921633306),(1418,134156727500883),(1419,145657470096019569166547312004427082432546),(1420,423369154989801494),(1421,14497276114),(1422,936862535235526815),(1423,13356171447),(1424,1121523315976364201),(1425,927841585306673206),(1426,13960339658),(1427,436900847076180047),(1428,101167352135847),(1429,118211594543306),(1430,1657384043010449456),(1431,12349530290),(1432,127008023134391),(1433,12175256455500821782571),(1434,1121529913046130869),(1435,1013428126947156118),(1436,15100985398),(1437,6308724792),(1438,27649335344),(1439,129207784677578),(1440,1094503917571113162),(1441,129207784538314),(1442,118761685827607),(1443,103366736668787293322403865),(1444,1044962122311327951),(1445,1058466873409659034),(1446,990912328102273183),(1447,21475319864),(1448,51681006321693),(1449,269901154809080565501125787682),(1450,202317321011280),(1451,252563344724350999822212415498),(1452,1058470171944542412),(1453,118761684885527),(1454,6308716592),(1455,118211594076303),(1456,8929206035155875692742),(1457,127008090284215),(1458,14905419605058649391138),(1459,74962366992199753001500882),(1460,1932097572764876888),(1461,1094504467595583690),(1462,127008090284182),(1463,12322848430735546228806),(1464,8296332500252484433236495423520786),(1465,8966135553749580988598),(1466,8670987648019868508330),(1467,1058466323519676623),(1468,1121529911972421813),(1469,916177787583101432530488442964),(1470,6775141880085588885621298107613254),(1472,1630361895557636173),(1473,133605361385687),(1474,13318999609771288756258),(1475,8929215044004330725581),(1476,1445708813008863320),(1477,1121529913046376658),(1478,127008761258150),(1479,1585320401457315869),(1480,1026938926433222798),(1481,73450951463264434129682638),(1482,133053592027315),(1483,1089973926376063130),(1484,1026938926769209543),(1485,27649310768),(1486,133606435258599),(1487,11437499272096421175334),(1488,8634067138824441004186),(1489,1094477526137757862),(1490,8412701696994047139994),(1491,1026942225773822109),(1492,2150183021712667094620374800023562),(1493,127008090284191),(1494,3724368744495445259213762556098501381221564482),(1495,21475319856),(1496,2150183031385254387290908018622474),(1497,118761685852310),(1498,1058470171877425322),(1499,184175446065200),(1500,8929070911221921120426),(1501,1089973376687325334),(1502,1089998115900416159),(1503,13023824698389683585038),(1505,103367400751573946060759059),(1506,1121521666105204940),(1507,8929215044004330766411),(1508,8670987640872774353070),(1509,1711418441371975729),(1510,1121529913046163637),(1511,222852783929093840212819329034),(1512,255945292832306852942358054504686526229012144997023775),(1513,2028384577127457100133599765872650),(1514,522480785271013458),(1515,1288079523287638030),(1516,6937391252185562137352696987500616),(1517,9187446931491174793366),(1518,129758144053347),(1519,1040432681274695830),(1520,526974489025282133),(1521,8929206035155875651785),(1522,8966176069101918019757),(1523,130306826453197),(1524,100615985512590),(1525,1094478076094898330),(1526,118761685901393),(1528,1121530463204868153),(1529,1121523865060548665),(1530,1040445877025063113),(1531,129207314809039),(1533,1842027226665984034),(1534,282280554205729115229634494482),(1535,114363101986891),(1536,1026942225639629000),(1537,1121529913046393045),(1539,121510465020114),(1540,968388282987135121),(1542,202326044966960),(1545,1121523865061097589)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2564117,get4 s2564117 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2564117 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa8a026c14910d9 0x27720a2c213058a 0x17d4003418f80be 0x84e26d88670353) (w 0x7bc1bdc2af04f1 0x190e28185ac8863 0x19ee2ba83830af5 0x1ba6021804b0e91)) (q (w 0x1ba43d8803f0ea5 0x1c5618383a48dd3 0x167a3f4c3c30ea5 0x195c0ef4911878e) (w 0x248e02588c88caf 0x200249bc14912e9 0x2efc278404d809a 0x26421a49558786))) (q (q (w 0x257e168879892b3 0x20237ec3610df9 0x2344dd497594aa 0x278e55c87b6932b) (w 0xd924f4c3c30745 0xabc33d857b0922 0x15d41ce82b493df 0xcfc2f0439d8cf6)) (q (w 0x29342f949f1867a 0xe72501c2c313eb 0x27be2dd85b913de 0xd1c2be8bb7112d) (w 0x28361e1857b0aea 0x283e0cb86050c99 0x7a2508c81b0281 0x67450ac1eb001e)))) (q (q (q (w 0x288e3dd8140942f 0x28960ae80a104f1 0x9362dd87270499 0x62513c05d1489) (w 0xcec2a14a2d863e 0x142c2a2433b8686 0x28de285853e946b 0x7a2520c24b0561)) (q (w 0x1512526c17b02ee 0x104c1fc4a5185fe 0x7bc0cf8a0494ab 0x2a0602e810894af) (w 0x2a2e0ce8a450569 0x7ba520c2431481 0xd3c1d04a9b82ba 0x29ac00b89c8953b))) (q (q (w 0x2dfe0bb81ec9393 0xd9e24e8a7706cd 0x9e25dbc0a91501 0x12dc3cb4bbf82ba) (w 0xc1c3fd4bc1894a 0x2fe6281880697df 0x2c525dac1a31769 0x2f044ea4b158b82)) (q (w 0x30162bf87be93ab 0x10b4605c16103d9 0x30460a9889c981f 0x7aa60ac19d1446) (w 0x79a60acc1500a6 0x4c0f64c1780a6 0x70c5114c19801a 0xf6417883da9837))))) (q (q (q (q (w 0xf6e346860087b3 0x2c3e26e834f161d 0x307627380071565 0x307e5798a490ac9) (w 0x125a610c34f0911 0x15fc5854c2381a6 0x139c0038ab69617 0x60c1a08558956f)) (q (w 0x12943da45df8bbe 0xd0419b88b4984b 0x309e2a8853e8683 0x30a617e836107f1) (w 0x306a615c93b03b9 0x2c0433d8b6b0aa2 0xc8418c82fd1852 0x172c2e4850b0f76))) (q (q (w 0x154457f4c1b8f86 0x2bfe3e1850b1446 0x175c00a8277045d 0x2bfc0d08b010a72) (w 0x17243dd82fd0cf6 0x142c2df87c30b96 0x1d9a29ccc1b0632 0x1edc05b86c3168e)) (q (w 0x1eac2fa85d9118a 0x16ec1148243048e 0x172e28585b907be 0x8bc2ebc5db04ed) (w 0x2bfe2858b010b76 0x288c57f81a113dd 0x5458085510b96 0x1ecc4ae80170016)))) (q (q (q (w 0xc7c28585390642 0xbc45a045398f86 0x5840d245cb8ab2 0x288c2e5895d979a) (w 0x15140bc81c30ade 0x172e29c88b50a16 0x151409d895d0f85 0xfe24aec50b0a72)) (q (w 0xbf41b086b7082a 0x1c9c2e7854f0baa 0x2dac3dd86a70b76 0x257451181a10b96) (w 0x22d4285854502f2 0x1a9c2a245cb8a72 0x17542e585be8bab 0x5e44ae8a230342))) (q (q (w 0x14e445a850b0a8a 0xd1c2fa89e28b97 0xfd43da83df0af6 0x153c17e85c90b72) (w 0x172c33d8539116a 0x14e63e187bb0a16 0xeba2e5c363075d 0x2be22eac3d700b6)) (q (w 0x238458146a78502 0xcfc2ac48e18a06 0x1e14229887292bb 0x20e24f7c85913c7) (w 0x1e0257cc77308a6 0x21c257fc86f08a6 0x9c25b5c78308a6 0x14e43e04c1b8466)))))) (q (q (q (q (q (w 0x5fc0bc81ec9853 0x127c24b89d4985b 0x254c01781da985f 0x12943528b0306b6) (w 0xb9454b84eb130e 0x167428b858711a6 0xe941808b090b3e 0xf0c26b86bd0746)) (q (w 0x1bcc322814e89d7 0x1fea0b5c16b0a9a 0x118c53246bd8096 0x233628f88cc8de7) (w 0x256235fc4df0d7d 0x136c3b548d389c6 0x25660568bbe8ed7 0x244a532c4e514cd))) (q (q (w 0x138c5e1491389be 0x2a5e2718b0694cf 0x23aa583c4d91189 0x135456548eb9396) (w 0x1c7e28d871e9597 0x27325d8c2e51761 0x4a450749cd89ba 0x1ca62728728941f)) (q (w 0xca5a9c51916a5 0x134c315403389a6 0x51e09381468c57 0x1a8a271c4e315ad) (w 0x135c57546a389ca 0x2bae2728bd095af 0x1e2a26ac4d5168d 0x11a45f144db89b6)))) (q (q (q (w 0x27a626b89e88f17 0x25524a5c4d71295 0x135c593495589ae 0x1b8626e86e0964f) (w 0x13a51fc063147d 0x16ea30dc5ff0c36 0x2d7a5a3c7270b9e 0x5745dd4bbf801a)) (q (w 0x2f4624f84969787 0x23725f1c5030a61 0xc1c29945818b02 0xf40a181ec9863) (w 0x30d600682769867 0x30de36a897b14bd 0x30e629f8b8d0ab1 0x15d261dc05b0761))) (q (q (w 0x2e142a64c3d834a 0x30fe0ae8130970b 0x31063ac83c71079 0x163a621c06113fd) (w 0x502622c5750cf6 0x27446064c479106 0x216c3b5884c981b 0xd3c2b44c4990e2)) (q (w 0x313613482b09897 0x16aa627c22d0499 0x131c53d4c5187ce 0x313662681e698a7) (w 0x502034c8fb00d1 0x89c0a048fb8a3a 0x315e20a85cc98ab 0xbc62cc1b117a5))))) (q (q (q (q (w 0x105c20a825498b7 0x317e06c82b498bb 0x1c2a630c08f0ed5 0x68c50a470b80c2) (w 0x31961fb85b898c7 0x126261bcc371295 0xb4452f4c6781a6 0x315416a82b498d3)) (q (w 0x14c0f74c6b8572 0x31be62a8b2e98db 0x4c0ab8c5504e5 0x31ce5fd869898e3) (w 0x1114225833714d9 0x31d6190854294db 0x3c61a4c778a1a 0x31e618983ac986b))) (q (q (w 0x15d263dc9fd0b59 0x9c263ecc45038e 0xf7c5e84c7f82be 0x9dc0ac8c549903) (w 0x2c542f74c8384e6 0x1b343958b15890e 0x1ec2642c8c51196 0x14e43df4c87860e)) (q (w 0x86c13145398f82 0x290452688fa9913 0xa2c14788fa9917 0x323e3be8140991b) (w 0x1fea648c8410281 0x1e5a649c8430292 0x140c4304c958176 0x20f41a7885a992f)))) (q (q (q (w 0x32560648c949933 0x326e04c808d0ee9 0x327605f80c90f0d 0x327e26e84df0f61) (w 0x204a650c0bd0f1d 0x328e3b787ad011e 0x326c3b6808f0ff9 0x524046877e9937)) (q (w 0x329e4358140994b 0x5024c6c98d03b5 0x24ec1d14ca990ee 0xd1c2b3493b83b6) (w 0x2c3658685f29957 0x5244444cad8292 0x29b424b4caf901a 0x230a536c3f714ee))) (q (q (w 0x1d0a461c94b0096 0x264132474389ca 0x7640138aa49963 0x174c56d4cb383ba) (w 0x7f416f4c4f989e 0xa940158198996b 0xe3c2c74cb78546 0x5a411f8132871f)) (q (w 0x12c41e4cb98a36 0x32f602580fe9977 0x16f2624c6c31891 0x28ec39f45bd845a) (w 0x54c0f64a3b8502 0x330601f87b2997f 0x2cba661c0071195 0x280c409424d849a))))))) (q (q (q (q (q (q (w 0x2152662c211045a 0x14042be855d0ae6 0x174c597455d868e 0x1c2808cc50b76) (w 0x15ec42a4cc58bea 0xd1c28081870ac2 0x331465687fc998f 0x7f42fa8007198e)) (q (w 0x20e43918b58995b 0x2c32662c3b50786 0x17d40038cc983fa 0x932665c7fd0292) (w 0x12bc34b424d845a 0x333e1b1884a999b 0x285256cc2cb15b1 0x204c668c1a318fa))) (q (q (w 0x1c4b94cd38586 0x335e050827699ab 0x684637c28d18dd 0x159a66cc8510aea) (w 0x61c6554cdb830e 0x32ae02d81eb075e 0xfe266ecbfb0e41 0x17ca66fc2b301aa)) (q (w 0x22ac42c85f5000e 0x338e013819a99c3 0x14a40ee858903b2 0x2d4a672c59f0b3a) (w 0x2ae4142828307ca 0xf2c66c884b0eea 0x167c2be855d198a 0x21343e688270b36)))) (q (q (q (w 0x1c1c42b850104f6 0x21642fa80071196 0x333e54a8cce99b3 0xe7450680b91072) (w 0x7640c38cc70af6 0x17d442685270a52 0x140442c8cd10fca 0x15d40c38cca941b)) (q (w 0x28342cd8cd90afa 0x17cc462865b0d9a 0x17d400388cb0e0e 0x140442c8cd10fca) (w 0x61c5578cca998f 0x15f455c857507be 0x2834662859b1096 0x1c1c32d86cd19ca))) (q (q (w 0x32b446585f3118a 0x1b943278cd10fca 0x204c66385a10a12 0xb842808007175e) (w 0x21642fa884d19c2 0x2f2c4c54a0d90aa 0x32b6465872b1797 0xc9c501821716a5)) (q (w 0x15742ba8897030e 0x14043e688270afa 0x1c5818939109a 0x2eb22aec8590bea) (w 0x15742cc8ae30a4e 0x209c42b8adf1072 0x2c0c49c89d1109e 0x21544258cc5000e))))) (q (q (q (q (w 0x140442c85f5109a 0x2fec11b8cb68a4f 0x168428486e50c9e 0x212c66288d50a4e) (w 0x32b425284b3095e 0x1f3442785f30c26 0x204c1028201000e 0x213467082dd19a2)) (q (w 0x7f43f28cd30bea 0x140442a8859141a 0x82410589848a4f 0xbb457b455d9956) (w 0x2372506c57f094a 0x1ff417e827d0802 0x212c39182ef0626 0x62c01e83b1141a))) (q (q (w 0x15743f281d903ba 0x1d5459e8813179a 0xf34294854b1072 0x9ec1da83c90786) (w 0xb84305859b15c6 0x1c1c395865b0dfe 0x232c2f98b030d06 0x1f34428884f104e)) (q (w 0x17d442680070a02 0x140c42b88590afe 0x8fc38f45298a4e 0x17b416e84b3095e) (w 0x1a622aec57f14be 0x1c7a46ec4b3095e 0x2bf455983c90816 0xb2c5fd88dd1316)))) (q (q (q (w 0x1c1c3958ae30aba 0x15762bf88cb0d06 0x283641c83b51955 0x32ae11f8cdd0b8d) (w 0x149c281855d0a51 0x1c3e6884f104e 0x149e42c85f5109a 0x6b4294c1871889)) (q (w 0x331605382788abb 0x331e0ec8ce303b9 0x3332665c5f510b1 0x332c6614ccd8966) (w 0x1dd40b18cd699b3 0x182413f82850ffa 0x9ec16f82cb059e 0x1dd63e6884f05c2))) (q (q (w 0x1414372885319c2 0x7f43f24cdd8a4e 0x199465b4ce399a2 0x8045fd82dd046e) (w 0x213c2fa800703fa 0x1996161864f0f9a 0x149c28286e510b2 0x204a282cce119ba)) (q (w 0x2154280850519c6 0x168460d450599ba 0x330e2fa8cc299bb 0x2cf2671c1610c29) (w 0x33845d74ce59986 0x2c2c19788d499cf 0x8fc5fd88dd0796 0x1cac52f85ed05ba)))))) (q (q (q (q (q (w 0x17d46618007109a 0x15fc3e6884f104e 0x1414673885919d3 0x33ae40982c319c2) (w 0x2164676cce905bd 0x2f7a677c50519c2 0x5cc5c24cf19832 0xb84305859b0796)) (q (w 0x33ce2bf87cd109e 0x28364a58a0d09dd 0x127c2528c671095 0x61c2b38347141a) (w 0x81c3f28755142a 0x1bfc67981f103fa 0x1b4c383857f1606 0x17d46618007109a))) (q (q (w 0xb2c168879510b2 0xb3c293850519c2 0x762282cceb19de 0x60c678414f829e) (w 0x24bc0af8c3902fe 0x14fc6168c388a4f 0x7642ae8cc6941b 0x1c66989728abb)) (q (w 0x194c2eb4cd38bea 0x2962670c92f02be 0x129425984af0786 0x297c3058ae3005e) (w 0x25ec4e88ac70aca 0x2cf4342868713b6 0x29662bf82c3175e 0xb3c2a5802f17a5)))) (q (q (q (w 0x166c56385650596 0x1a0c38386ff05be 0x29642bf88cb1606 0x334c42a8ce110a6) (w 0x209c2fa8007109a 0x73c28287cd109e 0x9f462d4a5990b2 0xb7c563856504fe)) (q (w 0x2c0c34186ff05c2 0x14143e6884f1196 0x334c42a8ce50afe 0x1ff40e785f5000e) (w 0x215a52cca5910b2 0x2e8c1088b3d8b5a 0x50c13d85e504e2 0x1a0c0ec82e105be))) (q (q (w 0x2bcc465895313fa 0x2d7440985051606 0x15f42ba8187000e 0x2aca669c5f50fca) (w 0x333434b828708aa 0xb3c31c81330ce2 0xcb41e481730596 0x166c2ce82e105be)) (q (w 0x2c0c46589d10d06 0x1c3e6884f104e 0x334c31cc5f5109a 0x2a544254cd384ae) (w 0xe741a380b901a6 0x33862fa884d0af6 0x334e52c8cd310b1 0x2cf266ac5f519a9))))) (q (q (q (q (w 0x166c4c285e5179a 0x214c58085470aa2 0x33840a482590342 0x196c4d289fd0aba) (w 0x1ff428285f315e6 0x330c38385f5000e 0x19243f288551026 0x1a0c170827f0c02)) (q (w 0x1ff43e6884f1986 0x1e5416182cf0596 0x2d2a2aeccd505a2 0x157442c4b3d81a6) (w 0x157652c885519a6 0x15742bf863910b1 0x2f8457e4a5984ae 0xf2c0998ccd0d2e))) (q (q (w 0x9fc13e82cf0792 0x1c1c1708ced0c16 0x330c003884d0d06 0x1f3442788270bea) (w 0x157442c8b4b8afe 0x53a2aeca590ffa 0xbf20a7c6010c8a 0x2cf43ca47fd87ea)) (q (w 0x127c25284b71096 0x1d5402d85ca94b3 0xed41e183cd1072 0x20e41938b7c97c3) (w 0x12942598a5911ba 0x213c41384f109de 0x333a669c6ab10aa 0xd1c2b882b50172)))) (q (q (q (w 0x335602a89dc999f 0x170c559840317a9 0xf241e5869911ba 0x2c0c3ba893919a6) (w 0x213c4138007109a 0x142c42b8ccb0a0a 0x336436986830aba 0x1dd642a8ce71026)) (q (w 0x332e2ce85e909dd 0x1644667869f0a5d 0x2bcc17688df134a 0x141442788271606) (w 0x29641e583c9076a 0x296427683c31072 0xaec66583c31072 0x17d4003884d05be))) (q (q (w 0x214c28785a110b2 0x157467388130eea 0x1cac38386d30d06 0x18e22aec85519b2) (w 0x157442c857f1696 0x239c3fe88568abb 0x178c41c8b7b0fde 0xcbc193859916fa)) (q (w 0x1ae45f0832311aa 0x199442586990d56 0x127c25284b3095e 0x274449c88ab13fa) (w 0x2c0c2f98af3195a 0x214442788270586 0x1c10387550a0a 0x7f43f285f5109a)))))))) (q (q (q (q (q (q (q (w 0x204a2c8c8550aba 0x1f940f8859118c6 0x216442a855d03fa 0xb2c1618c5a8b23) (w 0x1bfc6748ac70aca 0x15fc6618b030d06 0x1f3442785f5000e 0x157410281fd0a0a)) (q (w 0x1592282c8590b22 0x1294277455d8dfe 0x181c350830c8b23 0x18e60308a04861b) (w 0x184332c15d03d9 0x1a8661a86648d3f 0x309a3bac0c50bf1 0x15fc60f47cd82aa))) (q (q (w 0x1ff626c8b3a8fcb 0x266242bc3270a5d 0xed45374a598172 0x2dee10389109697) (w 0x2f862df872707f1 0x2c564bd89a51629 0x79a60fc3cf0e45 0x316e01e8c278286)) (q (w 0xf342c84cad84ce 0x1dd606087748b23 0x136406484a51279 0x31ce1e48c729987) (w 0x108a322c6450c01 0x7f45ae4ccb8436 0x77c07b8266999f 0x33662bf859a99a7)))) (q (q (q (w 0x17e2670c7750c01 0x14242984ce58126 0x17be25285ee99cf 0x14d24fac19113e9) (w 0x1143024ce98a12 0x166c196854c99d7 0x33b60da81bb0b3a 0x2c52677cc9b0f65)) (q (w 0x3244b584a50192 0x18fc363845892d7 0x6f40e3857699e7 0x33d60c882a2838f) (w 0xa9c151807d17f9 0xc0c1de83a099ef 0x33e6355869906b6 0x16c267dc217196d))) (q (q (w 0x60c5644cfd8a06 0x25c64b889089593 0x140c5798a490ad1 0x3406181852e99ff) (w 0x9da681c04b1225 0x19841124d058112 0x19862528866844b 0xb5a683c60f0265)) (q (w 0x342615982b9037e 0x188e2ff86230199 0x7c4685c06103d9 0x33431386b89a1b) (w 0x10e2066c07f07de 0x202313c2e305ce 0xf40a181d503da 0x1f41124d0f83e2))))) (q (q (q (q (w 0x18460542258256 0x344e17f83ac9a23 0x345613f820305c1 0x15da498c03f1261) (w 0xb443c9458b8b16 0x34661838a1c9a2f 0x2b6268dc27d0c01 0x11c3114d1d84fe)) (q (w 0x31b60d18c6c9a3f 0x7ba2c5c1a10b15 0x7ec4984d2180c2 0x19063208ce89263) (w 0x116a3f4c3cd0fd1 0x15442a1496992d2 0x3ae07582b299d3 0x45c3ac4d2381e2))) (q (q (w 0x232c34189de9a4b 0x2bee2528afa93bf 0x349e0ce820903d5 0x203235ec6bd0f55) (w 0x1f3c3114d299412 0x326c04887669a57 0x5440f64d2d884a 0x7f44b94d2f8416)) (q (w 0x1b3421484869a63 0x56e0ad8b8c9a67 0x2acc4628d33118d 0x1b0c23e84349a67) (w 0x34d64628ab3118e 0x2cb269bc7e91315 0x13344a54b2d83fa 0x13345744d39965a)))) (q (q (q (w 0x12943ab4d3b9296 0x252c49a89089a7b 0x12d425886989a7f 0x12d60648d328963) (w 0x30ae0a48c2b0e29 0x306a699c2110845 0x9ec13b415982b2 0x306e0ee82e10286)) (q (w 0x350642580990ffd 0xc2a6a1c0c313ed 0xdbc2444d45864e 0x128c579898b134a) (w 0x1540b18a2c9a8f 0x15d2516c01d0142 0x2da432c4d498342 0x2da656c88dc8cb3))) (q (q (w 0x22326a5c0c90fed 0x188404d4a0b9416 0x1886196871e8137 0x14d2618c1491861) (w 0x15fc4224d4d860e 0x354649a894a9a9f 0xeb26a9c4a510c5 0xf7c24d4d55807a)) (q (w 0x355e1f189f68937 0x356606383550915 0x2f8a6adc1bd0281 0x12c3d64d5d8292) (w 0x15f44824d5f9022 0x23c69a4905830e 0x217c0a04d3588a6 0x358e3ad81409ac3)))))) (q (q (q (q (q (w 0x1e4a6b2c4b70f49 0xda463c4d67896e 0x35a6229877e98f3 0x199a6b5cd4f0be1) (w 0x345484d6d86c6 0x29a653482769adf 0x34f26b8c41b11d5 0x1a3c2244d73807e)) (q (w 0x35de02a8b909aeb 0xfc3ab80c90e9d 0x25526bcc0ff01f6 0x27146ba49558096) (w 0x25741d84d758636 0x35f60098c389af7 0x5626bac5251ae9 0x147c29e4159826e))) (q (q (w 0x360618d84489aff 0x24426c1c31b11e5 0x1e5a488c1ff1612 0x2bf2566cacd114a) (w 0xfac3114b098afe 0x361e3ce81409b0b 0xbdc1b08b3f1131 0x362e1e687469b13)) (q (w 0x36361da83b10fd1 0x204a6c7caff10a9 0x1e52409c76f08a6 0x4c26c8c76508a6) (w 0x16dc2a0413182c6 0x7360e6838e8a83 0x34b21c7c1271971 0x138438a4cb984ae)))) (q (q (q (w 0x2a7626e8a9c8e2b 0x1642696c4df1ab1 0x145c5c2459189a6 0x2f4e0948bd2970b) (w 0x34aa62cc12918b1 0x136449e4d2b9052 0x230e26b88c289b3 0x2a32097c12f19d9)) (q (w 0x1394491493d8256 0x18d627286349247 0x30824b5c4d312d5 0x134c57d44dd89ba) (w 0x135e26b8cf889a7 0xfec20982f71741 0x3544e44a8d86ce 0x70c0a049c98156))) (q (q (w 0x2bee0a1826e8387 0x21ba5d0c1bd034d 0x321c3de4c218afe 0x189e3138826990f) (w 0x30e20e5c1cb1889 0x1432f4ced82be 0x197e17f8b44800b 0xeba5a2c3cd1a79)) (q (w 0x29ec58d41e383c6 0x35f267cc3f70db6 0x2d243ee8d7502f2 0xb1c05d82a482f3) (w 0x177c2a082789693 0x356625388668a83 0x4926bac19d0281 0xf0c3d84d7d80ae))))) (q (q (q (q (w 0x36561168be09b27 0x2f2a328c65105bd 0x1cac5ae82c3094a 0x152c4bf4bcb9196) (w 0x4ac09685b09b2f 0x33f61f38cfc9b33 0x1ec26cdc49f0925 0x12526cec7bf09ba)) (q (w 0x1c94264449586ba 0x2bee13d8afa9b3f 0xa926abc3eb1aad 0x1a2433e82dd11d2) (w 0x23a608a80068cfb 0x1c06d810f01b9 0x235c1088cf481b7 0xb7c0a1868304f2))) (q (q (w 0x20ea6d0c1910ca2 0x327e64f87b509ca 0x138628284e11091 0x13fc2e54da38352) (w 0xb043d245cb800e 0x2aac44688231b42 0x6ac3fa810901aa 0x43c47481a90b96)) (q (w 0x368c02f810901aa 0x83a0d5c007014e 0x30fc0f68a5702f6 0x42406a88e902ba) (w 0x368c0d580a700be 0x208c0c884f28357 0x13ce44a888d0fea 0x26e22e5c3630669)))) (q (q (q (w 0x18520d5c1ab0352 0x8b448a461582c6 0x319422e85ce9557 0x6a40038b83122e) (w 0x220c53d45cf8356 0x18e26d0c007122f 0x13944204da382ba 0xfc45cc44e58f76)) (q (w 0x1c53d8b1b0892 0x369e0d489b69b4b 0x2b1c0c9808b179d 0x23e437f81db01f2) (w 0x16c438d87190cb6 0x1e143e181ff0a06 0x1d8c444888d111e 0x8443fa87db106e))) (q (q (w 0x29c405c803d04f2 0xd7424c8c09075a 0x36841b684bd079e 0x14342e7847b0352) (w 0xf7c0038b370726 0x2b418e844914fa 0x13e41d840f98356 0xc7422480f900c2)) (q (w 0x3e60d580ad000e 0x7b40f7817b1ae9 0x6a407c89b689f3 0x13ec24883ac81f3) (w 0x29f402f8449123e 0x6ac0568007063a 0x2eec06a891e89f7 0x1c66056815d00ba))))))) (q (q (q (q (q (q (w 0x42238dc4fd000d 0x29fe00380d514fe 0x29fc5dd871b14e5 0x173c0d580ad01f2) (w 0x14442a240f98a1a 0x58c598832107ee 0x369207cc1ab01f2 0x1c1fb86db1396)) (q (w 0x36945ac84e48b9f 0x1c4ad8b2489cb 0xbdc1b089b70db7 0x143c0d484e505f2) (w 0x6ac05680f90b9e 0x26de0d4888289cb 0x25f641182c312f9 0x21243fa80431255))) (q (q (w 0x844139827b0ec6 0x3545dd814312fa 0x26dc6d286fd0172 0x23a427d8719112a) (w 0x173c0d4800709ca 0x13960d580ad01f2 0x4d413a8c830465 0x147c2ac85df026e)) (q (w 0x2d8c190854308c6 0x3e42e784e502c6 0x6a400381ab015a 0x3e4109850481f3) (w 0x11241f98b988357 0x13960038a7b1636 0x13ee07c81a91369 0x17c48f824d01b5)))) (q (q (q (w 0x173e0d580f90352 0x6ac07c80db123d 0x1c660d48a8e81b7 0x13ec28685cf01f2) (w 0x22c41fe8a7c89f7 0x6ac05687190b9f 0x1b6a27dc4fb01f2 0x139438c82f706be)) (q (w 0x13ec07c81ab015a 0x1eec02e80da86bf 0x217c56d84df187a 0x1474291813d0a42) (w 0x36e27d80f906be 0x6a406d85cf151d 0x36e0d580ad01f2 0x16dc2a185df04e9))) (q (q (w 0x150409841a98fba 0x58c05681a9193e 0x2d8c22e83fd0642 0x36c59880f9000e) (w 0xb0c67a40db8356 0x4c621d83aa81f3 0x124a0d4c4ff000d 0xe0c44c41ab950a)) (q (w 0x7f40ee435f85ee 0x10ee6bf868e8707 0x56226fc1fd0b35 0x1adc5c641599592) (w 0x29ea27dc31509cb 0x1506003888306ba 0x17d42a081310925 0x369c45c8da7000e))))) (q (q (q (q (w 0x4c42fa89b88263 0x119448b4131800e 0x256a2efc0070a83 0x17d40d583f11106) (w 0x369c09883cf0bbe 0x1c2fa89b9000e 0x7c40f44131936a 0x1c2fa81308357)) (q (w 0x177e65c8cee8263 0x4c600384f70261 0x1c944758693167d 0xe440e080368d1f) (w 0x44c69446938aee 0x4c406d80070db7 0xc61e380308e33 0xc23ddc103092d))) (q (q (w 0x1e943b18ac1040e 0x4c4003810f022a 0xc6424888d0e32 0x1112349c3610d25) (w 0x1a4a3ddc1310f76 0xf1c17e8687181a 0x1d8c1f88ac1040e 0x43c08a87bb0f4a)) (q (w 0x1c644418131000e 0xc442488831506 0x1384547871b000e 0xc427e88b88063) (w 0x4141d74693800e 0x13ca082c1310932 0x42405c80d5140a 0x17c1d88015002e)))) (q (q (q (w 0x2a0c08a810506c6 0x1a4c2828213000e 0xc644181310062 0x1c28284631171) (w 0x41654782130062 0x20343fa8caf12cd 0x81c2fd421381b6 0x3694054813088c7)) (q (w 0xc408282f505e2 0x84a17ac4e1020b 0x2441038313163a 0xc40c787850ec6) (w 0x14140898d29022a 0x1c06d8023020a 0x2242018c13105ea 0x17d401840db9432))) (q (q (w 0x140c5634007800e 0x1e0d480068063 0x17ea082c2070e9d 0xe242b941318586) (w 0x121c52f88628353 0x84e003897b134a 0x1efa17ac011116d 0xe263da87b10dc2)) (q (w 0x138600380c9090d 0x13ba279c2f5123d 0x12c49b44ef800e 0xb0c62084628bf7) (w 0x297a231c86f0eb2 0x1edc16186bf1292 0x1a4e42d886f1932 0x297a35fc94109b9)))))) (q (q (q (q (q (w 0x1cac2b384dd053e 0x231446586ff0d9a 0x1c66003857f1606 0x1b544bd82c314bd) (w 0x1d7a38dc00709da 0x24ea3ddc207021a 0x4343a747f58086 0x41608681049133)) (q (w 0x22de0038d331909 0x142c1c58725099d 0x2fc45b44cf9726 0x245e16188b691d3) (w 0x1322495c00716b9 0x245a49dc2f105e6 0x32445b49498192 0x25f60f8892a92cf))) (q (q (w 0x195e00381490cad 0x2e4c285838b1b3d 0xef4154871e936b 0x22ac4bd840b076e) (w 0x2bcc2698af71316 0x35aa4dbc0070be6 0xd3c38c49b98586 0x1efa4e5c7a10e33)) (q (w 0x34dc23147198e32 0xb1c4744a19800e 0x32408787c2858f 0xb1c3d282c3116e) (w 0x1c5e548b7893e 0x29ce36a894a91d3 0x22de45b88e910e5 0x29ee09f851d168d)))) (q (q (q (w 0x1c6245bc8b710cd 0x272c2fa8a19021a 0xb1c064897b1372 0x22dc24f891715e6) (w 0x148426242c7800e 0x2e4c20e84cf136a 0x1ec220ec8b7058e 0x2f2c41e44cf9292)) (q (w 0x23d45a74719800e 0x17cc455810b136e 0xb940118719000e 0x121c05c84f30906) (w 0x2bcc4d28b1b07be 0x168424f82c3000e 0x13ce45b85f50996 0x8e438f832f1a01))) (q (q (w 0x15dc28081870546 0x2c9c269840b0ae6 0xd1c1a4838b0586 0x13243de87af0f6e) (w 0xf7c20984e10906 0x133c58d8007093e 0x183416385f509e6 0x2bcc4a88613134a)) (q (w 0x168424f841d0be6 0x1fc2163c007116e 0x2a742b186c105fe 0x1cc44d089db13a2) (w 0x297c2bf83c30e56 0x24cc4a54349869e 0x133e4a2896a883b 0x1cda269c08d1185))))) (q (q (q (q (w 0x1c661e184f3800e 0x262a398c5f5116d 0x1c6442d4737800e 0xb1e163883b0e62) (w 0x7f409844f589ea 0x1a4e60e86928263 0xaaa231c10d08c5 0x259c3db42ab8832)) (q (w 0x127c1558af70586 0x2acc42d42ab889a 0x113424f82ab0e33 0x13d4163893b0996) (w 0x1eec4c842ab800e 0x113424f82c30e36 0x13d42658463000e 0x127c349849f058e))) (q (q (w 0x118e16384f5089a 0x8045a7828119ed 0x2d744a288ab040a 0x1c1618af30be6) (w 0x21a42d08577030e 0x2bda349c46d0ef2 0x118c349871b889a 0x13241c583810556)) (q (w 0x1c64163841909ea 0xb1c27a844d093e 0xf0c41d42ab800e 0x10661a78ac6858f) (w 0x2c02231c0071195 0x2eca27ac51d0a3e 0x364c4c54693815a 0x142c27d4719800e)))) (q (q (q (w 0x1cc60ae827689f7 0x13b23ddcd2905c1 0x1c4b947f1800e 0x230e0038b3a916f) (w 0x1d02265c4f70995 0x2c243708a490b82 0x34c23a0c34f15e6 0x1c3a048f5800e)) (q (w 0x245e49f8cb48e83 0x24ee3ae81490e99 0x2db249fc22b1ae9 0x24fc15949499832) (w 0x58444e493f856a 0x111e1ef8446913b 0x259e0b180ad1521 0x25d24b5c6e110dd))) (q (q (w 0x16fc33487eb0422 0x25ac1ef89511636 0x1c286886d1002 0x20042fd87b692e7) (w 0x17da2fdc00710da 0x1074380497589ee 0xac35f8706883b 0x193c5fd81970c16)) (q (w 0x2b1c2b385070dca 0xf0c16782cb083a 0x205c1a783490afe 0x1f24408881f1032) (w 0x23ea1a4c1cf0a4a 0x6742ed855104aa 0xac4190891901da 0x3b62d985b70566))))))))) (q (q (q (q (q (q (q (q (w 0x5040b0855118ed 0x147407682d305aa 0x16842fa83491636 0xc8448c40ed893e) (w 0x3b607685d904ab 0xd264228d4f0ac9 0x15122d9c15519d1 0x3b435fc32102c2)) (q (w 0x3b626589750556 0x207c40b841d0831 0x2e2439f441d9022 0x1c41e87fb0ee6) (w 0x106437d89088e03 0x1efa37dc86f0fd6 0x276c65e898b8832 0x13b436f86d311f2))) (q (q (w 0x2a404087010df6 0xc844b3844b0112 0x107458d844d08da 0x25d42fa80ed0a02) (w 0x1bee003849f0556 0x134e40484d30f01 0x107437d85b701d5 0x132c4ba85f50a02)) (q (w 0x3672075c49f0556 0x3aa20ec4dd09a6 0x34e2075c4cb01e2 0x207c40b80810afe) (w 0x297a269c0071022 0x31043fa46fb922e 0x1c4378759069e 0x22b619088ac8feb)))) (q (q (q (w 0x1de40fe804b1329 0x1c40087eb0f6e 0x10724cacc1d122f 0x33c48b84ed1286) (w 0x1c22687010172 0x1fd432c81da883b 0x7f40848187007a 0x1c08680a9056a)) (q (w 0x204380841d132a 0x11342fa849f12ce 0x22b4078800708da 0x17d407680eb09a6) (w 0x132c155849f12ea 0x150c2a38d3a81d7 0x218c2bf832102c2 0x3b469c87e681db))) (q (q (w 0x15fc43385f510b6 0x127c075883b10c6 0x3b606787ec81d7 0x1d0220ec0cf176d) (w 0x134e408881f093e 0x3072276c5f512e9 0x25ec3838ae305da 0x353c4218af31196)) (q (w 0x1c41e883f104a 0x1d0460e886e8cb3 0xf0c3644741889a 0x2c6c1ef896b0712) (w 0xdb432c841d0e82 0x13b428687250992 0x132c07582ab09a6 0x1b9a1c4c49f0b42))))) (q (q (q (q (w 0xe244b98741800e 0xdb42d0849f0cb2 0x143439284ed0992 0x8b4691438981d6) (w 0xaac26584d30712 0x25ec2a482ec8713 0x20a45798b271616 0x1c1e1857f10ba)) (q (w 0x13b4264885b06da 0x20ec39285a1093e 0x14341c4886110c6 0xaac41140eb81d6) (w 0x134e37388168713 0x2852276c413180d 0xe044cb465983e2 0x13b426446e78716))) (q (q (w 0xe2407584f70dce 0x1a3c62984fa89ef 0xe0a27ac50b09ea 0x21243e18caf0096) (w 0x43c0038b0312a6 0x3ac27b84f50102 0x131227ac0070996 0x8b453d8c530d26)) (q (w 0xe261c484cb09ea 0x25c2262caf71001 0xe242fb44f5800e 0x204227bc5f50713) (w 0x13dc155849f09a6 0x324c66442ab800e 0x3c415a44d3800e 0x7f40ed44fb819e)))) (q (q (q (w 0x13ec0c380ed007a 0x1c2f9865b0102 0x1a3e025898c89f7 0x134c0fe87410bf5) (w 0x61c04082f501da 0x1a3c4a540ed800e 0x13ec48b81fd0e32 0x3b4226846d0e02)) (q (w 0x1c0c38081093e 0x132c15586e70aee 0x13241c0838b0712 0x13dc07589b509da) (w 0x3234056890281db 0xe042b982ab0b16 0xe2427684c90716 0x3ae07680eb09ee))) (q (q (w 0x26ea076c00712a1 0xaae0038041040e 0x1ce21c0c65905c1 0x7c462d4389800e) (w 0x19bc17080ff04ca 0x132600388ab11f2 0x9e413d82110ce9 0x3ea265c15f17be)) (q (w 0x1c07f40fb800e 0x10ce003843281ff 0x3f2269c00709e1 0x1c08040fd800e) (w 0x13b6003890e8203 0x121a244c0070911 0x1c2424487800e 0x120e0038482890b)))))) (q (q (q (q (q (w 0x10e221bc007086d 0x1c21a4439800e 0x122e003848a886b 0xe921d1c0070745) (w 0x1c1d043a5800e 0xe9e00383a68743 0x24b2278c0071191 0x1c4dd44f7800e)) (q (w 0x162e00389ac89f7 0x2c622fdc0071321 0x1c2f94659800e 0x19d60038af28be7) (w 0x2c0a347c0071189 0x1c5be4693800e 0x1c660038b708dcf 0x231a39cc0071625))) (q (q (w 0x1c5b74741800e 0x1fb60038bac8fcf 0x1d2a040c0070101 0x1c5ec474b800e) (w 0x22b600388d48feb 0x2c2a462c0071405 0x1c47048c7800e 0x232e0038bd49193)) (q (w 0x2bf2353c0070d4d 0x1c21148d5800e 0x1f9600387e48847 0x1c12470c00713e9) (w 0x1c6674705800e 0x243e0038b149207 0x2c3248bc00719fd 0x1c25a492d800e)))) (q (q (q (w 0x24de0038936896b 0x19fa4a8c0071855 0x1c687467f800e 0x25ae0038d4692cf) (w 0x24c233bc0070ced 0x1c5734931800e 0x25ce0038b5092e3 0x332a4bac0071a69)) (q (w 0x1c584498d800e 0x244600389109323 0x35e24cac0071599 0x1c5c74997800e) (w 0x26d60038af4935b 0x277a313c0070c4d 0x1c57649b7800e 0x26ee0038aee9373))) (q (q (w 0x7ba003c0071979 0x2a6a4e5c26d001a 0x1b3434749df801a 0x280e0f5808093eb) (w 0x1eaa50cc6c3086d 0x2022efcc9b0bbe 0x18c421c4a7b83da 0x3ec4528ca08c63)) (q (w 0x1d56660875494ff 0x2e12542c04101fd 0x2a3e2cf859d0376 0x253a54dc03f01fd) (w 0x197c1d2494f86ba 0x2ace46084ee8cbf 0x115622a84570d31 0x115222bc2ff0749))))) (q (q (q (q (w 0x33c40404ac981ca 0x32d416e827b03e2 0xdf42ce4acd85be 0xf24369870709de) (w 0x2b9e05688a695b7 0x13ba576c04b0749 0x315a577c3b70946 0x92613984450492)) (q (w 0x2bce34489330fe1 0x31aa57ac0bb01f9 0x1b4c2694afd81a6 0x1c1e18b038c5a) (w 0x101403f89f69613 0x7660b481d893ef 0x1dc01581691549 0x3fc07e81dd03b6))) (q (q (w 0x2a9611d88f90cb6 0x76c03b802b0c0d 0x18b445d800701fa 0x268c2774b0b8096) (w 0x2c4e0b98b84961b 0xb7a0a7c1d9029d 0x76645582e1154a 0x306a552c61101f5)) (q (w 0x178258ac8ab0cb6 0x233413b42498492 0xa4422482490672 0x23e42f9424988da) (w 0x19d2466c1010673 0x22ac2f94b1992f6 0x2cc636784b8964f 0x1ce259dc1f1116d)))) (q (q (q (w 0x268c1d24b3f8322 0x22da4d1c3c309a6 0xb4465a4b478576 0x2d760fe81d896a3) (w 0x2a8a5b7c8f50fe5 0x120a19ec33d066e 0xbbc4e44b71894a 0x2df635d84349393)) (q (w 0xeca5c4c15d1a41 0xabc5464a019402 0x1ab635683a4971f 0x15121ccc2bb0731) (w 0x272413b4b9382be 0xf9c1c449c98152 0x2eb61f3848a9733 0x2ece3c2811d0ec5))) (q (q (w 0x122a5ddc5031119 0x7740404ab19562 0x1acc47c80fc9797 0xda40f181a6979f) (w 0xa4c0a041e3837a 0x17c0904bd5852a 0x301e01285f897b3 0x2e6a5e7cbcf0745)) (q (w 0xfc07e4b9b88c6 0x30361f384869813 0x10e24a3c947054d 0x2642784c1b87ce) (w 0x314e05c87409857 0x1cda62bc27b1735 0x29fc40a4c5b876a 0x114c4564995932a))))))) (q (q (q (q (q (q (w 0x31ae38b80ec94ff 0xe0263bc49f09dd 0x274434943818346 0x3216361868e9907) (w 0x19b264fc2070b39 0x12b4487466d954a 0x2a966428438895b 0x1d02650c66f0be5)) (q (w 0x2c642f64cb98132 0x2d765ae85f2997b 0x3306347861101f9 0x16bc33a4cc98096) (w 0x122c6968d428b5f 0xc044d284ab0952 0xd3c35186750dc2 0x146c28a88ca8953))) (q (q (w 0x4a409685688957 0x12ac17184a89997 0x292466583e70d46 0x10e2254c34f0cea) (w 0x40624581010736 0x3f2255c9390d25 0x1a4a351c7b30eaa 0x12943f84a87950e)) (q (w 0x33a637f8692999f 0x1a4a65ec57f1979 0xa044db4cef91be 0xec41ae831099eb) (w 0x13ba188c8f7075e 0x4742ef4cff879a 0x180e03c86029a03 0x1bc2687c1611a41)))) (q (q (q (w 0x8431146f1840e 0x348e1da88ac8043 0x2a1a59ecba71679 0xaec4614d2d869e) (w 0x34ce0a4892c9a63 0x122a69ac4a50e6d 0x1fec40483e7069e 0x2c642f84d378ffe)) (q (w 0x350e1b783569a77 0xa9c013818d13f1 0x2514347861101fa 0x114434c4d478cea) (w 0xee434c4d75889e 0xf466043b9877e 0x35e625b8736877f 0x1a3a6bfc207116d))) (q (q (w 0x36761838a199432 0x34ea6cfc2071255 0xcdc6004d3b8586 0x232a600c3af0762) (w 0x33a42b44da18a06 0x369647a808099d3 0x1ce2492c9250be5 0x25945a74da78436)) (q (w 0x158c4194da99912 0xfba6d5c2e505d2 0x36b621b84390806 0x171a593cb27169d) (w 0xb0c69d85ed081e 0x244a6d7c4630e56 0x338407e4db18672 0x23e413e827f057e))))) (q (q (q (q (w 0x36ce2f98b9b116e 0x339415282bd0c01 0x1dd468d4db581ee 0x24f46da87410cb2) (w 0x11c68dc5f30c26 0xb846d982bf04fe 0x36ce231868305be 0x26ea22bc4570891)) (q (w 0x7c05b4db5811a 0x36de1b1889a803f 0x13ee140808d09f5 0x68c0f5817511f9) (w 0x36ee49984ee9b73 0x3ea6dec0911475 0x13bc42d48c19182 0x370602583a69b7f))) (q (q (w 0x9926e1c03f09ed 0x7f453d4dc58502 0x18c454b4dc783e2 0x84421146318132) (w 0xf0c3824dc984e6 0x210c67e88389b97 0x373641d8847108a 0x10d24e1c9c310d9)) (q (w 0x1d044b780451b0a 0x36164da80ed09e2 0x36126e7c2bb11e9 0x1ed4425885b08a6) (w 0x248c41e484b8eee 0x1b043d84d858f6e 0x114c3a24dd18f7e 0x22b44f587b09ba7)))) (q (q (q (w 0x37563b384531372 0x25bc60e8c810869 0x7f43054dd781da 0x1e046edc3b51bb3) (w 0x114c1d983b106c6 0x2e44e88dd715f2 0x37543a089230d26 0x9ac61a80890a0a)) (q (w 0x29c00a80ad0142 0x27446ed83b09bbb 0x3614510886f0d26 0x541358c350112) (w 0x2bfa6c2cddd014e 0x16746108dd70c16 0x1a4c62189d1076a 0x277c0f882af171e))) (q (q (w 0x20447e86a10a0a 0x9b4044822d1b0a 0x2b4050826b186a 0x16742bf8d52971f) (w 0x1a4c4e883c31296 0x21ba6c2c68f1266 0x1edc438885b0952 0x3b438b8dcd1b0a)) (q (w 0x1a8428881f10a8a 0x361628288fd1402 0xb3c16582851a0d 0x23d40fe8b9b0e82) (w 0x1f443db877910b6 0x35d2683c8691056 0x333c3bd87690c0e 0x212a6edc9750186)))))) (q (q (q (q (q (w 0x376a425c8650f9e 0x1d0442586c90792 0x13c4022868f1266 0x3754076896f0c4e) (w 0x14146c280811a0e 0x9b4044829b0422 0x2b4050826b186a 0x29c1168b8f002a)) (q (w 0x9b61838c1a84d7 0x69a1c2c3850075 0x167a425c0730382 0x17d41354b8f9906) (w 0x1d74168893084d7 0x190c43149318f3e 0x306e2c18bd28c87 0xad2683cc250f6d))) (q (q (w 0x12c3de4d859b9e 0x1fa63f48c409b9f 0x1edc620cd070e6d 0x2c6658c8a5e9bab) (w 0x1ef44e08c7b0ce9 0xb443a349c18f82 0x376e0f88b9a98f7 0x2be26eec1a30ae9)) (q (w 0x224c6e14ddf8786 0x2246e448938eb2 0x378e0fe859e9bc3 0xe926f2c4a50969) (w 0xcb45894de7878e 0x5dc4f681409bd3 0x57c2168a569bd7 0xc9419485989bdb)))) (q (q (q (w 0x29c653882769bdf 0xdfe1d9837f0761 0x1d8a471c01711c5 0x169c2f74df1807e) (w 0x37843a044e189c2 0x17be13582768b4f 0x378600b80151521 0x150c55e85db0ab1)) (q (w 0x14346274915922a 0x32342fb4df385de 0x241c15c80d905aa 0x37cc5108be10ae2) (w 0x341d883b3122a 0x8b400980ad014e 0x36fa48acde105de 0x1a244a08933090a))) (q (q (w 0x16f448483df0d06 0xb542fb89d50ba6 0xae452080b911f6 0xbbc13d8571120e) (w 0xd1c0ae808102ae 0x8b413c800f1442 0x37cc1da8c4f1bc2 0x3c0b188e30766)) (q (w 0xbbc116891504f2 0x378453044859bc2 0x3c6b74485890a 0x150c2ed88488b7b) (w 0x212248acc4f0a1a 0x27b40df8c91051e 0x2ab405c8a9317d6 0x20448486830c5a))))) (q (q (q (q (w 0x20e43d8891511fa 0x28405680a70ee6 0xbbc13d8de11522 0xb543c949158b7a) (w 0x1adc57c867f17ca 0x1774148883d1922 0x378442485f50516 0x24540ab82ef04f6)) (q (w 0x212216ac5bd090a 0xb5428685bb0ba6 0x16f4242891502c6 0x20216ac22d05de) (w 0x23ec46d448589ea 0x8b454981bf1bd6 0x9e45f5824b02ee 0x7a0dfc22d04e6))) (q (q (w 0xeca00fc29108ee 0x92e030831d06ba 0x19c03b80e10041 0x865328041150a) (w 0xa3c033c5ef04e1 0x14840e140e182ae 0x174e5be86828387 0x2ea21afc38b06bd)) (q (w 0xabc4e545ef8252 0x236e17389f68cff 0x7a48ac2e71aad 0x294124401f8142) (w 0x9262338b82814b 0x18c24e5c46d1705 0x32fa4fbc3070082 0x2745404a4180c2)))) (q (q (q (w 0x2a46088874e9503 0x35ea5bec9830101 0x2464688817f00c2 0x39c0434ba9863e) (w 0x259e4b38cb081cf 0x1ada5f2c8f708f1 0x1f74216831b1b06 0x22b46bc8d90989f)) (q (w 0x114c2528776991b 0x230a648c4d309de 0xf7c2434d578502 0x1ddc04687fe890f) (w 0x35ee69380809adf 0xce3da80330f59 0x20043bc8db5102d 0x1cca6c8c7b710b6))) (q (q (w 0x6740f7473382ea 0x36d601e86e90102 0x35ea6dfc08d0e81 0xf46da8de18096) (w 0x21bc6108d2c9b6b 0x8926f5c85b107a 0x9f45fd4df3846e 0x37de13d88c29beb)) (q (w 0xcc6fcc2070e91 0x2c0e58180fc8067 0x1dca65dccbb0f6d 0xb443c74dfb8d4e) (w 0x129441d4dfd8586 0x380618384329bff 0x4cc5fd828505c1 0x380e67986970d32)))))))) (q (q (q (q (q (q (q (w 0x167c2cd83c31a9d 0x12640c4849c9c0b 0x3b430685348313 0x15cc0e1857a9c0f) (w 0x382600b88fc8387 0x1ef2705c9d907f1 0x1dfa706c8070132 0x39c00f4e0f8122)) (q (w 0xdc417287ec803f 0x2fbc70640e78742 0x321c21a843311a6 0x225445b4bef8866) (w 0x134c1de88dc9c23 0x6e43004e138fe2 0xb740b685f10552 0xcbc46e4e1585be))) (q (q (w 0x2c2c4a58ad715e2 0x24cc34181fd0786 0x2c2e1618cb50d12 0xa8c01581af0bdd) (w 0x42f74e17854a 0xcac0db4001923a 0x8241058a22836f 0x136c05984389c33)) (q (w 0x7fc4a84e1b87ce 0x16044464e1d8086 0x152c2a487db106e 0x16062cf859d0a2e) (w 0x8270fc9f509b9 0x1a3c45b861d0c22 0x32743c740218d26 0x2f664a8815017a)))) (q (q (q (w 0x1e4a30ec03d1bc1 0x29943a64c958582 0x1a3c04c86110ff6 0x64433b4c9d8e82) (w 0x388614087769bc3 0x327a6a5cd4b0ffd 0x7f42ce4e23878e 0x198e331852e9c4b)) (q (w 0x389e42489b910e5 0x13bc45e84510961 0x1e9408687629c53 0x5cc0b485309c57) (w 0xcc4034859e9c5b 0x1112034ca8f065e 0x1392198c3f308c2 0xd0628583150682))) (q (q (w 0x139640f85031039 0x2802547cbf91011 0x18c0f78bf9802e 0x2ddc19e82fc9c5f) (w 0x2dde35883a6867b 0x2efa718c64d0335 0xf43184e3387ee 0x38d662a82788c63)) (q (w 0x1c1c11d827f00d1 0x118c7088b9b115a 0x15cc482857a80d3 0x335e1488cd6920b) (w 0x10ee29e85d90875 0xfd406b8ba711cd 0x122a29ec2f30b96 0x38e61f38e378192))))) (q (q (q (q (w 0xb5271dc0a70cf1 0x7c462b4e3d8726 0x9ba720c1ed1c7f 0x6241d982af002a) (w 0x3484030839305aa 0x245c4444e4382ba 0x18546908187111a 0xe4c16a88ff0a22)) (q (w 0xd1c447815d00ce 0x57472080671c86 0x39061c982d500c2 0xdcc0dd83d106ad) (w 0xb343cf43738a32 0x159428a8503029e 0xa4093816906e6 0x17cc32d81db125a))) (q (q (w 0xdce11d86930dfe 0xd5c3ae837500d5 0x1aac71681711a86 0x146c1f5860713f6) (w 0xac410885ad0b62 0x4a40c385610326 0x27f434988df06e6 0xaec5cd823b0cea)) (q (w 0x762035c2e5116e 0x1f043b08171807e 0x1ac43e87d906e7 0xdca035c5f305ca) (w 0xfac3654373906a 0x38b40c389fb0562 0x1a4c46f8503122e 0x1ef21bac67513fa)))) (q (q (q (w 0x8ec2f9837502e2 0x332c45b82bb1736 0x1eba1e8c6930dfe 0x1d721e8c3d11812) (w 0xdcc1e8875106ea 0x2e6c11d86a30be6 0x1bfc66588b70576 0x1a8c035896d0d26)) (q (w 0x11ec05c80d301aa 0xdca035c6930dfe 0x1464174814f06ea 0x159c67481ad0eaa) (w 0xad40c381a703b6 0x2e6c45b823b0576 0x17cc32d808104ae 0xd1c34986ff1996))) (q (q (w 0x95c03581891c76 0x185434786110c3e 0xb5472080810a22 0x390404081fd0726) (w 0x5c60fd817080d7 0x1efa1b9c0d51c75 0x21e43eb875f02e2 0xdcc2f9806b1066)) (q (w 0x2c12035ce410102 0x28840068c350bae 0x58c18f89a9157a 0x2b7a1b9c363164a) (w 0xb5403583730a1e 0xdec2bd406b8726 0x6242878017002a 0xb541b183731442)))))) (q (q (q (q (q (w 0xa621b9c0550726 0x9dc00e8181044e 0x38920c0c01904f2 0x127c5e343758afa) (w 0x21ac2818737158e 0xbec43f887710f6 0x35921bdc6930dfe 0x28400e80b70522)) (q (w 0x124c6338417191a 0x24cc269844d0e6e 0x10842f043d18d1e 0x28400e8291016e) (w 0x363c0188b6a8843 0x3842ab85050842 0x6cc2c04031889a 0x7f447a8e250476))) (q (q (w 0x57404089091466 0x28400e80190286 0x196c455803113de 0x1bfc23187070be6) (w 0x24cc26984010d26 0x10843bf40318d1e 0x2d5422985471112 0xea4018888510a6)) (q (w 0x134c22683d1068e 0x1a3c49983d500aa 0xdec47b84630e0e 0x144430a83b507ae) (w 0x2e22018c39305aa 0x38942b28081030e 0x3084438886f1386 0xc41bdc5110c2a)))) (q (q (q (w 0x118c38386930dfe 0xe4c16a83b507ae 0x1c1c37f837b09e6 0xed41eb84630d26) (w 0xc61c982d506e6 0xdce43789c3158d 0x21543df8aad0f01 0x36145d0884a86f7)) (q (w 0xb443cf43a98102 0xeb400a8a7087a3 0xec413d8b1e89e7 0xc603580550062) (w 0x7c448486650101 0x1542f98b9b1156 0x19a018c06b0062 0x7f45c7406b8bb6))) (q (q (w 0x16062a383b50af7 0x277461a827b09e9 0x144447f80810b02 0xe4c16a89a90c2a) (w 0x60c2ed85548b03 0xcfc63c45558b02 0x3842ab45d785e2 0x314442745538aa6)) (q (w 0x146c28a885d10fa 0x2eb42c587968c2b 0xec419f85528c3f 0x16042aa8c35163e) (w 0x89c2e685e08aa7 0x17d459789cf13b2 0x2c7c1d8839305aa 0x29842fb4555986a))))) (q (q (q (q (w 0x30d458f85530aaa 0x280411388d08aa7 0x1840ae88ff09f2 0x67409c820e8aab) (w 0x574690855503da 0x154c13d848500c2 0x3453845538062 0x22b462444f389e6)) (q (w 0x60c62a45558d1e 0x160628f827704f2 0x1e922e6c8951735 0x25d425387c3021a) (w 0x30742a9885910ce 0x27bc43987850062 0x1e1463087c28ccb 0x1a8e42c888f10ce))) (q (q (w 0x32cc002852d0b61 0xa1470d80250186 0x242455681d90476 0x1f0c1f381fd11ea) (w 0x223c43387db0f0a 0x95c4448859106e 0x1a3c36186110536 0x18542f9865b1156)) (q (w 0x454018867513fa 0x38f404085530cca 0xb8413d8c6e8ccb 0x19942f988ab03e2) (w 0x6f60de8c5e8d97 0x6f410681390d95 0xc40f888b70576 0x19942a981170222)))) (q (q (q (w 0xec21383a8837b 0xad201dc055003a 0x1cc01d81c90382 0xc408b80d9037a) (w 0x154c02a801d0222 0x8ec6cb403b8cca 0x7f447a8909171e 0x17cc45582571112)) (q (w 0x23d40dd8e2480e7 0x1c1c01d83b500e6 0x20433280b108c6 0x27bc55585548077) (w 0xc41da83d712ba 0x6040448a2d1352 0xec18f805502c6 0x15401d89dd0aa6))) (q (q (w 0x175c2ac403b8aa6 0x9ec61f86a280e7 0x7b40f889ef1736 0xec0ae868f0d86) (w 0x606018855300aa 0x78c62182f91c69 0x34bc6368d2107ae 0x154693815d03da)) (q (w 0x6f46ca8180837b 0x34bc03989a90a1a 0x154c636803100aa 0x9ba039c03b02ba) (w 0x6066ad8c550512 0x2840c0813f188d 0x34bc0f68d2700e6 0x15401d815d1a42))))))) (q (q (q (q (q (q (w 0x1c6c653403b8aa6 0x147c42f85f50bc2 0x1082039c523027a 0x238c1bf88f708ee) (w 0xbcc2ab418180aa 0x6f605b8117138e 0x6040de847111e5 0x7451680e100aa)) (q (w 0x28413980670aa6 0x1cc01d8291163e 0x2841488273044e 0x7601d80e10062) (w 0x118c6a4870706e9 0xdfc1d983b506d2 0x2c7c2878c7111c6 0x15401882ef00ce))) (q (q (w 0x1ce040803b0aa6 0x1cc0e0c27b0909 0x58c03589a880e7 0x333a039c03b00e6) (w 0x1df442f8ca708a6 0x21443478933003a 0x4fc01d80e1027a 0xec2fa803100e6)) (q (w 0x7b471f8066803b 0x15401d801d02ba 0x2adc6b0401d8aa6 0x23ec17c845316b2) (w 0x5046538c8f1422 0x745028a570a0a 0x1840ae81ed03e2 0x1f7c0e685728077)))) (q (q (q (w 0x34bc61f812280e7 0x5740f6803b02f6 0x1c4621403b80c2 0x4dc03081ed041e) (w 0x295c0ae828b04ee 0x7401d806102ba 0x205a01dc15d19ae 0x5c42f941c99256)) (q (w 0x107c07784d082e3 0xa440508477016e 0x15d4098887a81df 0x4f4290881b034a) (w 0x7424f80ef0a3a 0x3c1bf80090102 0x335c47183b5002e 0xb0c47040ef8076))) (q (q (w 0x2cbc2ba821110f6 0x4f4290881b034a 0x6f40c041318a3a 0x55c0b182910142) (w 0x20520abc009002e 0x724019892b0d92 0x42c4f885b5092e 0xf7444a89c7003e)) (q (w 0x91c119815713b2 0x3bc47183b5165e 0x2040988477016e 0x5c007837f003a) (w 0x28466b80090076 0x240c40b40098522 0xce58f83b0803f 0x13b41da874f00aa))))) (q (q (q (q (w 0x2440b8813115a 0x2600e868f1266 0x22077c2c30549 0x70401d80811206) (w 0xed401940098076 0x22844524033915a 0x9ec2e64131969e 0x60600689fe82af)) (q (w 0xc742fa805f139d 0x35cc0ee41bd95ce 0x307413b865b0286 0x6f41fb88d90be6) (w 0x11340568a7d112a 0x73c2fa800915ce 0xbf41e6875a837b 0x13cc0de85cf06ba))) (q (q (w 0x11a405688b1076a 0x22b42fa800915ce 0x17d40048ae7089a 0x220abc1cf02ae) (w 0x177457341bd8bea 0x2b46bb41bd837a 0xca0e4c0090383 0x148c28f85e1089a)) (q (w 0x7240ab81bd00aa 0xec2019c5f502ae 0xc744e7801900de 0x7b401d8ae7015a) (w 0xee2fa806102ba 0x204019886b0381 0x273a0abc5f50076 0x55c2fa8ae7063a)))) (q (q (q (w 0x17c0b887b6837b 0x20ac0ab8759037a 0x17d401987d110d2 0x17d4004803b0102) (w 0xce0568a7c8013 0x37f404081f1142d 0xee16e890905c2 0x1e520abc00f0211)) (q (w 0x27243cb89d51732 0x17d40ab80b901aa 0x8b43d1826b00ce 0x2040258b5c82af) (w 0x1e443c4879b02ba 0x55c3c380670f26 0x57404041578012 0x19c0ab8b28837b))) (q (q (w 0x1cdc2ca8d3a82af 0x37f46e441c19256 0x72605c81570f1e 0x55c0e480a701ad) (w 0x78e48180808393 0x7260e48c3517d1 0x1a82106c5030fc9 0x1e4c585808112fa)) (q (w 0x1e3c0e487870012 0x1e443c4879b02ae 0x24f20abc5f50f32 0x61c33b88c5018a) (w 0x2043a3805303d6 0x7f410382050402 0x1e443cd892b03e2 0x72616181570f1a)))))) (q (q (q (q (w 0x235c15380b91435 0xa0416e868312c2 0x50c0c381110eca 0x1d1c02b81ed03d6) (w 0x7c40fe82070102 0x1e1c16181570f1a 0x31ca0e4c92b0392 0x230c25783cb0596)) (q (w 0xa0460e88ad0d4e 0x1e6c226846d0eca 0x17d43cc87910f12 0x1e4a113c1570f1a) (w 0xed41e18d8b08f2 0x9be60c8080848f 0xa045cd81f103fa 0x1e3422480a30eca))) (q (q (w 0x94c16d428982ae 0x94e20b8087026e 0x94c05b86a70ec9 0x5418b800b1b8e) (w 0x55c3c68289002e 0xa2216dc22705ea 0x89e11382db0642 0x1e1c3c982070041)) (q (w 0x1843a38d8b08f6 0x23f463683ff00ba 0x1e643c88789146a 0x1e4a010c1610f1e) (w 0xed41e18d8b19aa 0x151c46389288513 0x10541a385e11572 0x15447b83b305b7)))) (q (q (q (w 0xa241ef879d19aa 0xc5e3c985f50f32 0xfec510800f1469 0x63c090437587f2) (w 0x1c143d0837513b2 0x1e4c18b8747040e 0x17d43cc8289044e 0x2040218068831f)) (q (w 0x81c38287a10042 0x14943cc87890e8e 0x1e1c0258c2a80d3 0x2e6c14087650222) (w 0xc5e0fe81570f1a 0x14c6e387050f41 0xc5c04081610042 0x1e64144818f00d2))) (q (q (w 0x55c0e4878d0bea 0x2a92010c2270f2a 0x4443c380698132 0xc1c565876507be) (w 0x1e640ab878d0786 0x63e11387950bea 0x31f415885b707fd 0x249c63181a301aa)) (q (w 0xaec04087870f42 0x35fc70e89f70e0a 0xf0c0c78747040e 0x1e3c3c685f50f32) (w 0x1e541ef81570392 0x18f844e 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,18943649122957368540276134029824450600),(2,163425616602537183590800834570),(3,1288072927291629590),(4,16711803063),(14,117661637238967),(15,123157785346095),(16,616563963000145929962505076764),(17,12215115830),(24,986405980031377591),(25,118211594543287),(29,175933471555640),(38,8486511180284925698087),(50,113808983597131),(51,1121499123901980838),(52,391858252256043039),(53,1121524412870746278),(57,1058470168789909645),(58,1094503917571096746),(64,1425454),(65,73752592536779443454320793),(77,14462634693044667080722),(82,9187568546275447464089),(94,8043618172539943247899),(101,13893189713),(102,282277532887434866873424109578),(109,601708682971479263127449272524),(112,136901748514985),(113,12214599734),(114,15089733922307694649371),(115,55497419007054343473973257905663180870),(117,1094496220117393614),(118,420),(119,172627285393434),(124,1414189110826254383),(125,157232243359766),(126,157232243359758),(127,157232243326990),(128,57496048109911269118111202800784588822),(130,837756952401887281),(151,1657522581810946093),(152,409860005442084886),(153,14905419600110310195234),(162,1414162722278776874),(163,2089335797133173826439968242941962),(165,133055538471123),(166,1324114368627277863),(167,411078048925822023393198867443441444667426),(171,1121497474567208988),(172,8929264587446643253417),(173,127008761258153),(181,472934040799199271),(184,3689646078158121984017),(188,1117019716349255887),(192,13960339607),(196,1089991520709853338),(199,75263417625757871812239388),(203,10994520702001000833034),(204,10994736874783114616842),(205,10994736881380184383498),(212,1058470171273437386),(213,96218677297201),(219,3166841946426044148030950735741819418986127386),(222,12282290222),(223,1094477526070411414),(224,6510313531),(225,1058470170803470504),(227,129206173704365),(228,1121497472754475036),(229,1067482319471222954),(230,1941645),(236,1072086299601816100144589037582),(241,1425467),(262,63229100089386),(265,126039150752886889338339354),(272,11289668611578937106450),(273,21476384945),(274,34456821090472030252523530),(275,9187446938638067400732),(286,7453326878971850571822),(290,102816485294234),(291,968359688301846556),(292,1094498419207757977),(293,986406529787338927),(294,1117026313418793143),(296,136355885252797),(297,616563660768691027404723028117),(298,127558852731055),(309,1121499123834839191),(310,103367400792108542871592982),(311,11812397102),(326,12282306713),(340,208928684867637),(341,355815158968401937),(355,981897974974726225),(362,133603213631566),(365,2776736816577057750812657192516567702876831772),(374,7707597932361278720592461202784322),(375,133603213639863),(378,14497276047),(388,1468220762757857351),(389,1468229558850879559),(390,252565762575990229080561827850),(391,113813011087535),(392,69823878784447326914224270),(395,616549755907858870619206967324),(408,1094492921246458006),(409,127243279833567804797796360),(410,8412701699742960402574),(412,287),(413,127007083249801),(414,8670996655769617293516),(416,1094503917571203273),(420,13356496664934795034666),(424,11437373169657520209951),(427,12175256455500821782538),(428,12175328513094859710474),(429,12175328519691929477130),(431,1090001416650145997),(435,1053962723422486682),(441,109416420787301503696896074),(445,86446830142529673938944026),(447,113813212414094),(448,1441281085925613624),(449,166029410222094),(450,111611974221965),(452,50583642456090),(454,1058470171944501402),(455,1819518574713471015),(460,208922041884779),(462,1058470169796755610),(463,118207567044679),(464,1504246261309063238),(465,1504246261309063182),(466,1504246261309030414),(467,1504245711217672206),(476,15052993570294656000066),(479,9596821530),(488,126454307012669),(492,123159329751184),(493,12064621012759039246370),(496,247615514129579597174357114890),(502,12470404365078758055954),(503,12470512453668838203410),(518,1058448728716075162),(524,1630361895557619791),(525,133605831155925),(526,968376735967207581),(529,32989308665882),(531,1058459725644046478),(534,15503999119),(536,56524034363536096271450254),(537,1540279456911474758),(538,1540279456911474710),(539,1540279456911376406),(540,1540278906820018198),(541,127008761389254),(547,972895727079022663),(554,123314123386405014953541657),(555,100953275899617767240359950),(561,413),(565,125359158403281),(567,1121521666642092236),(569,986391685037899935),(571,1121521666105114777),(572,118211460325521),(577,1558296054712647754),(578,1425464),(579,1558361475721682970),(580,1558296054712582170),(581,1558295504352788506),(586,8117553796213210980506),(589,990912328102002771),(596,4243233072146943696927),(597,335),(598,126039482614135679782985754),(600,123314123386407213708361757),(602,3579082731498989117471),(610,1008906378196746294),(612,130872677099352133174812694),(613,69822218379288214724108314),(614,3023201),(615,126039482249344109966221343),(617,193520556769360),(618,12618009843415447429145),(619,4549806655356813774617112663118893514687528970),(620,3579082725447916797974),(621,12618090910408166268998),(622,12765628834750780792858),(623,202317388120111),(624,63145347798261896322271409214503411743),(625,1012721393541574235948121702410),(626,8634112156672665083962),(629,262472608026645086610494185486),(630,193520556769297),(631,193520556802128),(632,2080555022),(634,458799),(635,1771099121151404851214),(636,68915671633582329186009230),(637,247724369865023502),(642,1753174),(643,194621209362531),(644,194621209395299),(646,15705358563),(647,16242229475),(648,16242262243),(659,1117019716348993711),(660,129207784276011),(668,1040418382992457758),(669,133056142303399),(670,4929207434422672393067064959680654),(672,123709622509772),(678,1621353597059530792),(682,73148277209932459366023190),(683,128108541313192),(684,136355079848104),(686,1914089222441812010),(693,109412078534798),(700,851274341038809102),(701,6979977263),(704,8597025012095827361942),(709,393245),(710,15906717868),(711,15906472108),(712,193520556793873),(723,6789226010846232305690),(727,63779392602162),(729,1121523314097250473),(734,133603213631631),(739,1675403390463148084),(741,8670996655768945770638),(742,11678122040),(743,1089990971021189270),(745,1445703864736694294),(746,1013423729169260689),(751,963870386419859479),(757,1058460275534569670),(759,262473513392659557448776220682),(761,432),(764,1751936541212688394),(765,436899747295887408),(766,1769950939722170378),(767,1787965338231652362),(768,14315123789751604543522),(769,2312442300355490579888528234397719),(770,1823994135250616330),(771,1842008533760098314),(772,15089887040847405711394),(773,202317320814640),(774,3449191),(775,14942272563556993196059),(776,3514655),(777,3547451),(778,1666464917665529957),(781,193138595101796551330933891082),(782,6899861486022802268175),(783,856720399398554260308465418266),(784,289712427452832603640900894772),(785,222849156487367541195838472202),(786,1360181105307025455),(787,188030850195478),(788,3514653),(789,29319845736436971480891418),(790,3383583),(792,5276160663333187805215),(794,43432789884945),(795,74962366992199753001402566),(796,1053956124741853350),(797,1094498968963571890),(798,23689887792),(799,14499591248083033849922),(800,117581244339748101828427814),(801,916146359274931756155043266610),(802,10884029392041627942946),(804,3186987),(807,3350827),(808,270242369075757094),(809,127008760971415),(810,8523422700980246069390),(811,463901001343385614),(812,30790016974870),(813,3547439),(814,3186995),(815,100953275899579284265820174),(816,136354072371293),(817,59485062437019639940397353020015870024),(819,1058470170803519662),(820,3449143),(821,1040450824424702118),(822,170976138706966),(823,3547447),(825,3350841),(826,416),(827,32989308600346),(828,113810125045910),(829,129207784546474),(830,15791237168294584082458),(831,6899906540717217112215),(832,1288077325875011610),(837,57179973812272),(838,3187015),(839,428),(840,3219787),(841,424),(842,3318087),(843,14942313105852063088706),(844,15052993570294320398402),(845,396364600662482975),(847,113811735838895),(848,101167352119471),(850,3187019),(851,3691380761),(854,1661872248266997774),(855,1121523315976626377),(856,3514703),(858,3187027),(859,118761685827751),(861,3383639),(862,7600878300365559554063),(863,127008761372847),(864,1657383493724545103),(865,3514711),(868,53332421509151),(870,3514715),(872,1040451374918820039),(877,1117016414861123641),(878,175925820325917),(880,481935743771099215),(883,827043686533867342118183862342),(884,927828394320977935),(885,8707921672962785788108),(886,11585073225236054728730),(888,202317320953873),(889,8412728729038447386839),(890,1121523315976560841),(892,1950085030084952078),(893,58830046593071),(894,1058469622188712090),(895,3481963),(896,554659403994859957114383220783),(897,1026938926433427615),(898,7181303856),(901,127007486197935),(902,59378997100592),(905,247724370334785558),(906,12322888959833724805134),(907,3449203),(908,1012735900393213761054998544402),(910,194070782279728),(911,35365286459720864111280180),(913,120410483581133),(914,133605831188693),(915,133605831123122),(916,355825054573084689),(918,114363102470286),(919,1058466323385434319),(920,101167352111254),(921,100617193595030),(922,175925820301337),(923,6510313552),(924,32438948806682),(925,8670983144970466771151),(926,12322888965331752706122),(927,175925551816729),(928,2080587798),(929,2914918868503522131982),(933,486442091975933969),(949,12618090910408166268950),(954,14351864159359312584731),(965,9187568539678377894089),(980,12323339328593695793231),(989,1441288232415461424),(994,136355079987377),(998,1121523315976298665),(1006,1040455773166624934),(1007,111611974123661),(1009,8375664079363223412878),(1010,7181451306),(1011,1504253408134668358),(1012,123159127916625),(1013,8265118744350733107257),(1014,454634856505781752285016908601761049657410),(1015,1058459725644292241),(1016,193520556802136),(1018,846849518089030855946956030024),(1022,53330340937759),(1033,7896044216647773003834),(1067,13208337187768711716937),(1096,1094495120471548102),(1097,554649731186098264157559447574),(1098,11678122033),(1099,1504255607157899334),(1100,837756952401887248),(1101,113813011112078),(1102,127005405601937),(1103,3383655),(1104,2629919),(1105,7933032288087505485960),(1106,1288079525166702614),(1107,118761685901462),(1108,932357836364963985),(1109,3547457),(1110,6510280784),(1111,19260702768),(1113,8264979067335235330075),(1114,1094503917638443206),(1115,491568),(1116,118761685909711),(1117,3383599),(1118,1585320401054597151),(1119,8486484160886587252763),(1120,194065882890262),(1121,491576),(1122,3959832618),(1123,7181500496),(1124,517972787932479526),(1125,63779392733266),(1126,17044175241230),(1127,3579064711049407315990),(1129,12617969311018801094687),(1130,7785513052),(1131,3383611),(1132,711647912471961630),(1133,247616118444883924500303011850),(1134,15052993577442286829634),(1135,3481959),(1136,481918149437308975),(1138,113813011087511),(1139,1058466873409683663),(1140,6510305339),(1141,1117026313418997970),(1142,1094495670428688586),(1143,114363102445719),(1144,233653402353738),(1145,8412692695292820635790),(1146,491567),(1147,1026937277300465809),(1148,3547423),(1149,124806650757288),(1150,1058448728514674830),(1152,11142297321521979711530),(1153,483375),(1154,71032730740451889146880014),(1155,1094478076094898346),(1156,21475295279),(1157,127558852665510),(1158,103915862737067),(1159,126039482614136231619428378),(1160,57179906629649),(1161,1288079525166702606),(1162,284756435391235138336973930506),(1163,517972787932512298),(1164,127558852591791),(1165,1013423728900579470),(1166,282280554095039643588122443794),(1167,968374535870169230),(1168,175925820325936),(1169,43433863667734),(1170,30239925518358),(1171,1058449279075868826),(1172,7490080713748104462364),(1173,483376),(1174,26391433527334),(1175,1044962122311065775),(1176,69518990660566599514447894),(1177,3514721),(1178,2892097),(1179,463901001410535438),(1180,3481935),(1181,8486322008206566809616),(1182,247607957310063223078939590666),(1183,73450656103665879947215002),(1184,3383643),(1185,2892123),(1186,3416379),(1187,1292566082363932698),(1188,1040450275608232111),(1189,193520556802127),(1190,8412728729038447321295),(1191,8523382168583667310797),(1192,255041945181199821217651351566),(1193,3481903),(1194,3579064710502537355295),(1195,1396217593001721878),(1196,118209782366383),(1197,1026944424327389391),(1198,136355079921832),(1199,123155772080189),(1200,3383607),(1201,29058629680),(1202,2629943),(1203,93694961005834405492809743),(1204,247617025360645595355291336728),(1205,53332421484570),(1207,3449175),(1208,43432789852177),(1209,3959816221),(1210,436899197472727065),(1211,1040432131183337622),(1212,1544788004408262687),(1213,3416445),(1215,74955503988154381854113816),(1216,1121496924475826326),(1217,932341891634380959),(1218,963869287847886934),(1219,14315123807345938333762),(1220,16309330098),(1221,109416420462973059682918430),(1222,517946946456313882),(1223,1589797059895279630),(1224,7785504860),(1225,986391133402873998),(1226,10552519497145680912406),(1227,86446239720610822038478870),(1228,932341340804694166),(1229,1094504467595583658),(1230,270242369075724302),(1231,2150183023526277184971203076702218),(1232,3383631),(1233,436897547668733966),(1234,3416411),(1235,968388282987126926),(1236,127558852665527),(1237,1044962120432017583),(1238,193520556769309),(1239,1035930179346415677),(1240,1040450275608510671),(1241,128653330300989),(1242,6510280733),(1243,3758481425),(1244,6510280783),(1245,50031738740758),(1246,199018785882154),(1247,8633787858466026315806),(1248,73148646198826344638726174),(1249,8634112177563386011744),(1250,125908511481958),(1251,116560246309013),(1252,7932942225992777457819),(1253,1121529912576630937),(1254,4243215057748501389391),(1256,3481969),(1257,233653200879664),(1258,123159933321309),(1259,15906513068),(1260,123159598211216),(1261,3383659),(1262,127007553347726),(1263,100617059385495),(1264,120410080493651),(1265,1117015863091470423),(1266,119861331804371),(1267,8486484158686758821927),(1268,1504255607157899278),(1269,113812742193233),(1270,102816753819802),(1271,1117015867252736089),(1273,1053945129088696474),(1274,347),(1276,247607957051759260403119570954),(1277,264949393987766175309473579026),(1278,3416435),(1280,1053962173465280654),(1281,96768432914478),(1282,1053944579131490446),(1283,1612398074918617126),(1284,136349642858551),(1285,1117021362932006955),(1286,9150625516330419536014),(1287,19949416053143706691321866),(1288,837768498281513018),(1289,990912328639144095),(1290,11812593834),(1292,48384350666774),(1294,13208332681418425950255),(1295,1414224295265525786),(1296,1058466322848465038),(1297,810742502202261534),(1298,100617260753049),(1299,103915594293407),(1300,8412701700842472407194),(1301,96218408665131),(1303,32039412254177977467813903),(1304,7933032294136094572686),(1305,166029410254886),(1306,1094503917571063974),(1307,1094503917638443174),(1308,13651108582383788974135),(1309,247725470450393110),(1310,270246767659204630),(1311,8634058125027579388063),(1312,113811266068649),(1313,129204025663563),(1314,103915594293390),(1315,96218677321870),(1316,3416427),(1317,134706416500947),(1318,101716571013289),(1319,11031603344631304355874),(1320,127008760971335),(1321,986391134678106271),(1322,121510666354899),(1323,837765749569536142),(1324,932341340804661275),(1325,8264825944947636494359),(1326,1058466323049865370),(1327,208914390679612),(1328,123708951281806),(1329,113810661957786),(1330,1288072926217846801),(1331,12618090908207934595091),(1332,968389380955103382),(1333,14430126247),(1334,8966144560948835467414),(1335,936862535503962271),(1337,228704928890959),(1338,118211594494102),(1339,120410617782426),(1340,99517681959056),(1341,96768164479022),(1342,118211594543254),(1343,53332153073689),(1344,96217939001497),(1345,1026944424931451080),(1346,1288072926217814033),(1347,59380809154602),(1348,1914056233065988110),(1349,842269349196808334),(1350,8929278094399113904282),(1351,8634112154473641828406),(1352,837756952133451792),(1353,1094477526070542490),(1354,1558298803491651610),(1355,1288077325875011598),(1356,8486186851289478258712),(1357,1288055334031769617),(1358,12322906976431257542726),(1359,1094498968963555482),(1360,463901001343246358),(1361,1058466322915647686),(1362,47834259308566),(1363,6715263390866586460175),(1364,6715398548333900587023),(1366,1288077324264357913),(1367,1094498968359362743),(1368,1292583126337929242),(1369,157786428899408),(1370,109413152407694),(1372,53332421525578),(1373,247615514018881117783834509330),(1374,127007620407462),(1375,8634067138824709456076),(1376,21475295261),(1377,986391685037965471),(1378,7505387856700126030729720984199195),(1379,199018786078794),(1380,16617317561419301641935026824696520729),(1381,3579060207452397428761),(1382,175937364090940),(1383,68916704768358342830153928),(1384,1040449725517127830),(1385,3579064711052628934726),(1386,14019962389717362024477),(1387,193520556769359),(1388,1842027227269890082),(1389,226505905512496),(1390,175929712672821),(1392,16617114724944771795730637837180223498),(1393,1657384043413250121),(1394,102815746965565),(1395,118761685901495),(1396,1657384043480358991),(1397,31243321878943707634555287773012210295862385197087),(1398,12322785372643577421855),(1399,1585320401255915597),(1400,57179973836848),(1401,176478126571608),(1402,1288061931101593614),(1403,6510305368),(1404,7896134288640320413774),(1405,824256598410469415),(1406,68916852234211894783967389),(1407,8634085116382599127127),(1408,15571149026),(1409,3579064711049407315982),(1411,28723388447),(1412,3579064710500725284886),(1414,184174707966032),(1415,481935193277063182),(1416,1526756559844163594),(1417,31738066224965565326655522),(1418,15975704609030874193934),(1419,145657470096019569166547312004427082432546),(1420,7181402172),(1421,14497276114),(1422,936862535235526815),(1424,1121523315976364201),(1425,927841585306673206),(1426,13960339658),(1427,483384),(1429,118211594543306),(1430,1657384043010449455),(1432,123313975794438577060413468),(1433,12175256455500821782571),(1434,1121529913046130869),(1435,1013428126947156118),(1436,15100985398),(1437,1450044),(1438,71032804604059206840443037),(1439,481917599077490714),(1440,1094503917571113162),(1441,129207784538314),(1442,981863890114289745),(1443,1548336),(1444,1414162721943052317),(1445,932356185285451857),(1446,990912328102273183),(1447,21475319864),(1448,21475221533),(1449,32946327961798488759795746),(1450,202317321011280),(1451,252563344724350999822212415498),(1452,1058470171944542412),(1453,118761684885527),(1455,118211594076303),(1456,8929206035155875692742),(1457,127008090284215),(1458,14905419605058649391138),(1459,74962366992199753001500882),(1460,247617327739620402908436430882),(1462,127008090284182),(1463,133052584837180),(1464,1558298803491717194),(1465,8966135553749580988598),(1466,8670987648019868508330),(1467,1932087675817869326),(1468,1121529911972421813),(1469,202317119479825),(1470,932341891298746414),(1471,833262699832221838),(1472,1630361895557636173),(1473,133605361385687),(1474,31738066224962816010682402),(1475,8929215044004330725581),(1476,113811735830698),(1477,1121529913046376658),(1478,127008761258150),(1479,6979977264),(1480,1026938926433222798),(1481,1040455772025577647),(1482,133053592027315),(1483,1089973926376063130),(1484,517964540790104090),(1485,458800),(1486,133606435258599),(1487,11437499272096421175334),(1489,1094477526137757862),(1490,8412701696994047139994),(1491,1026942225773822109),(1492,136354945687727),(1493,127008090284191),(1494,12765664862997775466522),(1495,21475319856),(1496,262473514573395310948597170186),(1497,136354541535248),(1498,8670987648019868377263),(1499,118209245339802),(1500,8929070911221921120426),(1501,1117021358166696035),(1502,1089998115900416159),(1503,14430126223),(1504,119857237205085),(1505,1089973376687399062),(1506,1121521666105204940),(1508,8670987640872774353070),(1509,1360182748199043086),(1510,1121529913046163637),(1511,2951834876848101343246),(1512,120410617364573),(1513,247605539200129040543652315146),(1514,1121521663957368985),(1515,1288079523287638030),(1516,1008920126454628495),(1517,9187446931491174793366),(1518,129758144053347),(1519,1040432681274695830),(1520,1094498968896454834),(1521,13208386729564038815782),(1522,1026938926769234065),(1523,130306826453197),(1525,1094478076094898330),(1526,118761685901393),(1527,846820507706706249576388157522),(1528,1121530463204868153),(1529,1121523865060548665),(1530,1040445877025063113),(1531,129207314809039),(1532,1053962173465026702),(1533,1842027226665984034),(1534,282280554205729115229634494482),(1535,114363101986891),(1536,8412710712440176369806),(1537,1121529913046393045),(1538,128653464543262),(1539,14351864145614947368975),(1541,127005405601934),(1542,12765664863547799822362),(1543,127008761053359),(1544,96768768680081),(1545,1121523865061097589),(1546,56523923687580201645121566),(1547,792729753094504593),(1549,2211047596191724694479830755115018),(1550,6510313560),(1551,123709756661965),(1552,128657893728352),(1553,990912328639144093),(1554,981871586695684126),(1555,792729753094307879),(1556,1058472916629209118),(1557,47832447049742),(1558,128104850071694),(1559,1008921775722152029),(1560,108202698242195238399959087),(1561,96768767614991),(1562,12349530255),(1563,481938492617252924),(1564,1117019716348870822),(1565,936862535235526801),(1566,8707921672960638042284),(1567,101167352111263),(1568,8265123216608574701598),(1569,114363102257303),(1570,129207784276138),(1571,136351522848936),(1573,13355924648408021327914),(1574,465521978879489530049099808910),(1575,8523422707028097401039),(1577,10402127894),(1578,8412557571359201657000),(1579,1515568),(1580,247606446115881703097323814922),(1581,14026547292),(1582,7859263338288086687922),(1585,129205167063215),(1586,1099011914909573335),(1587,990912328102273181),(1588,208914390679581),(1589,371),(1590,1058448728514674833),(1592,8412557571909225906343),(1593,2028481146123219314910669719347234),(1594,127558852731046),(1595,193528878342224),(1597,85771571142672),(1599,1040432681274720431),(1600,120406858768467),(1601,369),(1602,343),(1603,8486430102296889712670),(1604,11437499272096421175318),(1605,8375664084311025746090),(1606,963856092365594704),(1608,12987489696179685089360),(1609,8486430115490425069607),(1610,927827290380279867),(1611,8486484121854260568154),(1612,8265123242997524987979),(1613,963870386016215063),(1614,7600878292671192621082),(1615,202317387923473),(1616,311),(1617,7896044219949998620695),(1618,69518842685763405895426071),(1620,1035926881885814886),(1621,35365286531782855188946978),(1622,767576023550124882096065527823),(1623,1117019163639275559),(1624,11437373169657520111647),(1625,411077715929231053555777641852316439298066),(1626,21475328047),(1627,777516413555760094553181634604),(1628,47832447049754),(1629,8265069173412978876431),(1630,7785504828),(1631,96768768680078),(1632,2080587790),(1633,3579078221850168516630),(1634,100617260679327),(1635,747805852612901954708832616486),(1636,43433863667738),(1638,14942313113000029519938),(1639,193520556793944),(1640,129207784399023),(1641,6288294709540321106910483858055195),(1642,127007553347729),(1644,202317321011248),(1645,1630397080600928330),(1646,6863017558368784269427),(1647,64685353719232801715667103),(1648,2028404386283927211470834052096027),(1649,127008761307311),(1650,117570471175457090184601610),(1651,108211921663782136115421222),(1652,58830449360938),(1653,122406174417886809864421391),(1654,9150625516330956480680),(1655,359),(1656,1040432681274704047),(1657,247614909629780805311978291224),(1658,30239724085265),(1659,52174511276858908223245567086349860904),(1660,8966176091094701007063),(1661,6369414462570566893675908771987500),(1662,111829881547431942942285874),(1663,193520556802065),(1664,8301998703555718029335),(1665,10551947481162623344671),(1666,101167352037399),(1667,1008926173902381086),(1668,842272098311438490),(1669,113811266068646),(1670,113811198885937),(1671,127007485976746),(1672,127007485984943),(1673,936862535503691847),(1674,175925551767569),(1675,113260167282749),(1676,108202661326189092844003375),(1677,16616688732438838410733783526651584522),(1678,15089887045796080574498),(1679,14955417426364607916704153666395979791),(1680,113811198918822),(1681,14026547288),(1682,1008892638462214160),(1683,842269349196734606),(1684,136351656902713),(1685,65889777844154731103141898),(1686,486447589735653418),(1687,824254950418817166),(1688,1548344),(1689,463901001410535466),(1690,6510305360),(1691,7018293144695921571928420030791706),(1692,486442092244623407),(1693,7248511035),(1694,981863890114289680),(1695,436899746691874863),(1696,8043744286519219970071),(1697,12175256457150223441930),(1698,1468229559589126215),(1699,145657469730896578290034604044681771958290),(1701,8043618185727237677083),(1702,13208332681419566997542),(1703,128656685768782),(1704,176478126571599),(1705,1053962166686457949),(1706,936862535504150543),(1707,4026982425),(1708,1117012560865632285),(1709,1026919682966642856),(1710,108203104088588605979025455),(1711,7600896314764337471503),(1713,810742502202146832),(1715,927827291655610446),(1716,8486186877131357364311),(1717,14020579451587936239676),(1718,8670987648569691291822),(1719,8043600154838469697559),(1720,1117026313419038930),(1722,123314123386405015691821122),(1724,6510215197),(1725,842268247806033966),(1726,8264929562378313597071),(1727,491537),(1728,1040450275608486038),(1729,69823878775441777262977166),(1731,810742502202245148),(1732,8929282601847367581901),(1733,702640713217220636),(1734,891791900586811473),(1735,8634085150470546735193),(1736,67707889516604968001536096),(1737,927828391167139870),(1738,8966135553199758074039),(1740,203417369329699),(1741,120410617757789),(1742,463919145969901590),(1743,483345),(1744,522480785875066962),(1745,1053956124741918895),(1746,1425468),(1747,517946396431958042),(1748,517946396499173398),(1749,199027308986435),(1750,846853145309220564801958363154),(1751,1675401740792848436),(1752,50031738740750),(1753,247611886577249404253492232223),(1754,510087819850964791080725504015),(1755,1058466322848489614),(1756,1058448728514699406),(1757,235851754471504),(1758,391843407506825241),(1759,30238650351641),(1760,12322780866295170981919),(1761,1771099121151404851217),(1762,1396146123604959254),(1763,11141234737),(1765,58830382293040),(1766,7505090787060779112545627602010162),(1767,8486213898727913283599),(1768,111229809408600771780157470),(1769,5608458770086332391440),(1770,1008926173902274590),(1771,8080367511959618904086),(1772,202317320814639),(1773,1450040),(1774,1062978719843836079),(1775,7896134288640320413777),(1776,481918149437284378),(1777,202317119488047),(1778,436899197472956447),(1779,1504245710948802574),(1780,31738066265497961972989986),(1781,8634085152673193787434),(1782,8523413677836462317741),(1783,202317387866183),(1784,1116971875579453455),(1785,34456821090474779031592970),(1786,15089887043596923052066),(1787,1515580),(1788,86871082672158),(1789,927825091356975152),(1790,12483526717),(1791,981897974974750798),(1792,12618036865563303231567),(1793,435578046814095950483532989541381893881890),(1794,13577857593819712462896),(1795,56631426072614),(1796,1058455326389821582),(1797,8265123247402551746704),(1798,8486322015906839584791),(1799,8486186877130685997079),(1800,11678122044),(1801,123323420558933362301591618),(1802,117279825469321911720181794),(1803,52174349017582079009859655311515041832),(1804,6641625099887354978334),(1806,31133049948876931300974609),(1807,481935743771074586),(1808,981868287690743863),(1809,202317387915281),(1810,202317387923503),(1811,136354475917400),(1812,8276094658304262991257189004599325),(1813,136350112382992),(1814,1612345298024603689),(1815,8634058125026035843231),(1816,14905446625006609326090),(1817,133605361377423),(1819,12765556771658043711519),(1820,104576326557677776622018591)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2564117 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17d41d88a211c15 0x81c38287a117b2 0x17d43cc87471b16 0x1e7c0c78793044e) (w 0xb6c47b42898042 0x1541d883b3076a 0x1e7c0c787930512 0x17d43cc879d0042)) (q (w 0x2b646ba402187be 0xf24361827f0866 0x1c143478b9b116e 0xd1c55c8928831f) (w 0xed41e18793075e 0x94a144c5f50f32 0x1e4c05b831f0626 0xa2456583170eca))) (q (q (w 0x63c3d08c6d0102 0x1e643c887890f36 0x7243c7878d0bea 0x89c3ca83df02ae) (w 0x371c005801505fe 0x94e0108011002e 0x21c4e3824f19bd 0x1d9405b8121082e)) (q (w 0x2c1298d8b1596 0x1e6401082ff002a 0x1e3c0ab878d0bea 0x2e11387950392) (w 0x1e841da8bf70f25 0x1b4c0c784d315ae 0x442198dc70d76 0x1e243cd82ff002e)))) (q (q (q (w 0x1e640ab878d0f22 0x11343ca83df0bea 0x86113800b13ca 0x362c3c9805511e5) (w 0x17d43cc879d0786 0xf42758792810f 0x19e410386f10102 0x3543a38a810212)) (q (w 0x1d943c380890222 0x274426a88d3086a 0x134c36986d90d76 0x10444f28021010e) (w 0x89c3ca800b089a 0x7243c7878d07be 0x2e2fa879902ae 0x2a5c3c9805f0f0d))) (q (q (w 0x150c3ca879f0e2a 0x8601e800f177e 0xb8413281431b8d 0x1d943ca82810122) (w 0x55c3c6847108be 0x63e4dc8792810f 0x2684010808711e6 0x1b4c45588f90cde)) (q (w 0x11342ec84d30dbe 0x1e640ab878d0f3a 0x1e1a010c00b0bea 0x30bc50980b90d02) (w 0x1cdc308849f1782 0x7243c7878d0d1e 0x2c2fa879902ae 0x89e58d80878f2a))))) (q (q (q (q (w 0x84113424f8016 0x32e43c340218016 0x2f046178a130172 0x7243c7878d093e) (w 0x2c2fa879902ae 0x93c22689b88017 0x21a0e4c5f50f32 0x840e48793063a)) (q (w 0x2e6c68e8d748043 0x5c6e38c1d116e 0x1e5402a83b10016 0x362c1e482470f26) (w 0x1e6c01083b50786 0x17d43cc87910f12 0x30ba005c1570f1a 0x280a010cbc107ee))) (q (q (w 0x1e4a043c1f103fa 0x24cc4a584ef1696 0x17d43cc803b0d12 0x13e20abc00b04f6) (w 0x361c14a81771afa 0x72600585f50f3a 0x30744b58bfb08a9 0x3543b287971736)) (q (w 0x8d44f682930172 0x1e243cd81570392 0x9ec2fa87990f22 0x36fc3b241578016) (w 0xa2c14980b90f1a 0x1d1a113c00b13da 0x290460887930556 0x1e3414b808d02f6)))) (q (q (q (w 0x93e3b2800b04f6 0x361c3c98d510075 0x17d43cc828f0012 0x1e4a129c00b04f6) (w 0x24cc4a584ef0196 0xa546c3803b0d12 0x9ec3cc8253049e 0x1e1c2fa82270016)) (q (w 0x315c00540cb82ae 0x32e065808103fa 0xf402d81db0101 0x16542bb83af030e) (w 0x15f43c983b51b16 0x17c44a584ef0f42 0x22ec4bd893314be 0xb7434186850d12))) (q (q (w 0x2c13d85f50f32 0x230a065c0cb1bfa 0x2c13d8b4d1bfa 0x127c2fa87991782) (w 0x187407e41578196 0x1e4c01d86830c5a 0xa2c14780090282 0x2e4005827b0f3a)) (q (w 0x12640ab80d70f0e 0x127c2fa87991782 0xa546c3424f8196 0x1a0c3b2803b0526) (w 0x9ec3a08463011a 0x2f0424c80b90016 0x32c24f85f50f32 0x55c3c3824f0f1a)))))) (q (q (q (q (q (w 0x55e1038b9a8197 0x2c13d80cb0e8e 0xc465c878c8197 0x361a018c7950f26) (w 0x89c69384f902ee 0x1d1c01e804b0102 0x2c6c0188729179e 0x17743ce80d90922)) (q (w 0x32c3c383470016 0x1e5c4fa8a9482ef 0x3641238030844f 0x17d43cc81770786) (w 0xf45bf40318f0e 0x3f40f880811b0e 0x23e417089090076 0x17cc005827b1156))) (q (q (w 0x2c3c3803113da 0x16437887468063 0xf44f487931252 0x98c3c64059868e) (w 0x164084808904d6 0x1e5c06a8d090422 0x26844a089d1152a 0x1e64341868712c2)) (q (w 0xd1c005827b0bea 0x72404040598196 0x9ec02c89090076 0x89a02cc0310016) (w 0xc402c89ed01aa 0xd1c00585f50f32 0x17454540318196 0xc405c89ed0392)))) (q (q (q (w 0x2c13d84850016 0x26846da89e880b3 0xec00486830f26 0x1e6414782691b0e) (w 0x32c1a3827b0bea 0xc405c89ed1a12 0xee02c87870016 0x8c4123802109dd)) (q (w 0x258449983510a0a 0x17d43cc86830d12 0x27b4684821104f6 0x1e1c00580310172) (w 0x8601d878d00b2 0x1e840c3857f150d 0x7c40408c63142a 0x9ec01082e11212))) (q (q (w 0x8606583470016 0x846fe8df70015 0x8609b8a788017 0x2c6a018c2ff0c61) (w 0x4c329403b9ae2 0x10b40b08a0c80b3 0xd0c0c285588197 0xb844b38a9682ef)) (q (w 0x61645588f90cde 0x2e6a08fc0d5023d 0x2c3d241c99b8e 0x57421881088017) (w 0x91e053822780ba 0x93e484893515ad 0x351a0e5c1cb0ae9 0x1e412d88030ff2))))) (q (q (q (q (w 0x1d0410182370252 0x24ac46186770846 0x81c3af42038586 0x9a60098b9084a7) (w 0xbf2144c7dd001e 0xfcc58d429586fe 0x17c6c1429788be 0x271414a42db8a3a)) (q (w 0x250c24142958636 0xd0e6b4886c862f 0x2e4c00a82271779 0x1ccc1218d5a86eb) (w 0x2f821d4cc3f04f2 0x17d4411441f8452 0x7860f083a88843 0x4a40968c4b0fad))) (q (q (w 0x21bc70f883c8753 0x11a638e84ee8863 0x1694242c7211b5d 0x5142b288c517f6) (w 0x184c34986ff0afe 0x13ae1618cbd0be6 0x2d3a242cbfb0909 0x17cc45584f384fa)) (q (w 0x2d2406484b88aa7 0x1a6410d86ed0796 0x184c5fd84850d9e 0x34ec1bb82c30be6) (w 0x18842cd44b98aa6 0x159446284eb0b4a 0x1a4c37f89d1028a 0x32f420785f30c26)))) (q (q (q (w 0x15fc69d83770586 0x5141968b16828b 0x1c142cd827f06ee 0x22ac34989d11242) (w 0xb0c65e840f0be6 0x14120a2c57f1a76 0xe84219884902f2 0x1b0c35885610b46)) (q (w 0x16c403f86048867 0xcbc2a488890866 0x20dc3ed86990652 0x19d44fe868f1102) (w 0x34ec1618cbd081e 0x10ce41181950afe 0xbac5c085031709 0x1a4c37f85970866))) (q (q (w 0x15fc2428bfb1a76 0x1f6c10081331046 0x2122175c881040a 0x12e41dc87c31306) (w 0x1bb428882eb118e 0x2040c385a10436 0x7f42758bfb090a 0x20dc3ed814503e2)) (q (w 0x103c2f986131102 0x15fc69d82c3197a 0x22ac2798823111a 0x7a2175c8230be6) (w 0x282c0c381f102ba 0x1f6c13e89f88773 0x1dc4068881106e 0x50c130826702da))))))) (q (q (q (q (q (q (w 0x19bc40681f103d2 0x61c45b83b90be6 0x22340c68a0b032a 0xee6411829f0542) (w 0x3382219c77501f5 0x18d43e044b98e6a 0x211c0f7876100ba 0x68c687816118da)) (q (w 0x68c15a80b90a1e 0x7fc4c78cfe89d7 0x154e004884689e7 0x1cdc35383c31016) (w 0x223c3c187f303fa 0x17a459685528ac3 0x202c3f9869313a2 0x1fcc0fe88f50d4e))) (q (q (w 0x154e2b0888f0f06 0x1a9a2b0c28109e9 0xa145cd45a383e2 0x17d444745a583ee) (w 0x21c22a9c55310e2 0xb443d145d78bea 0x1fcc47a8553022e 0x1d0403d848a8bbb)) (q (w 0x187634786cd0186 0xd1c24f8b0d0745 0x124a24ec49d092e 0x18b41a386d318ee) (w 0x127405c80fd179e 0x20d43ec81708927 0x1fcc2ee876110fa 0x17761a38a94893b)))) (q (q (q (w 0x154c168810b0f45 0x12765b7849d0f82 0x35e44618629036d 0x6de25b868f136a) (w 0x23f22a9c5e9116d 0x35e2310c013001a 0x25408046298786 0x10ac1d2410187d2)) (q (w 0x18c64dc83c307d3 0x2f7a121c24312ed 0x8fc461409f813e 0x194e5fd8ad9197a) (w 0x22b4332c32f11ba 0x231c0b788350e6e 0x222c23187070c16 0x2082351c7d910fa))) (q (q (w 0x6d46318133058a 0x1f640b785930bda 0x16720b7c49d10fa 0x118c38381b58aa6) (w 0x179c56e871e858b 0x1cac34182c502de 0x1a8c456840908c6 0x1cdc41a8ccd0966)) (q (w 0x318c410416f90fa 0x73c4618237196e 0x12742ad8675128a 0x17a40dc82c597f6) (w 0x19340b785990b3e 0x20d43ec8ccd11ba 0x1cdc231870710fa 0x3444443416f8d46))))) (q (q (q (q (w 0x1424373852f108e 0x154e24e86e50d56 0x6e42a9864f0589 0xcbc2cc859f0bd2) (w 0x1f64259816f064e 0x1c1c076860d10fa 0x22b4349893908c6 0x34d4351855b0e6e)) (q (w 0xe045a7882082df 0x7c40da41b9893a 0x118c383873702de 0x222c2758cd082df) (w 0x20d456d82ed0afe 0xaec395849d10fa 0x1a0c5d78821116e 0x5bc274832b08c6))) (q (q (w 0xad466d888a836b 0x319c0698347124e 0x3074432849f0bd2 0x1e8c41081b515ee) (w 0x1a0c24e82d1175e 0xaec34986ff08c6 0x30ec3b041b5916e 0x12741e183cd108e)) (q (w 0x121441042c5876a 0x6e4668880b04fa 0x159c443888b02be 0x50c29d81870a66) (w 0xebc0f681eb068e 0x211c3b082ff00b6 0xf342ca8597058a 0x1f640da81f10786)))) (q (q (q (w 0x3b4306849d10fa 0x1a4c37f84630d06 0xc3a0b7c16f076a 0x150a0dac363063a) (w 0x17aa0bac17f02ea 0x5bc2eb417f879e 0x714645416f911e 0x230c14e86588373)) (q (w 0x6e4158429d8e82 0x6e60af81e918fe 0x61c24c83990569 0x15fc5638565068e) (w 0xc3e1088c7e858b 0x1e121ccc4ab1539 0x81c3a243cf8bea 0x13ae4ac8080893b))) (q (q (w 0x14ee020865f1509 0x261a2a9ca3502dd 0x36a251c4a10946 0x36e26184c1178a) (w 0x5ba2cbc63b02dd 0x1043fd44cf899e 0x10442445d78e9a 0x22b43db45e78ec6)) (q (w 0x197e52d88008bd7 0x4221e7c08d079d 0x16fc0b746a396be 0x1b2e281816e8b7f) (w 0x16fa367c93d0545 0x16a61ef85010b52 0x5ba2dfc1cf1879 0xf1c70e45bb8b76)))))) (q (q (q (q (q (w 0x18ec3658ce88ddb 0xabc446850d1402 0xd1c44481870346 0x18ee18e80610766) (w 0x220c31d82691a41 0x1c0c06e426980c2 0xc7403088831442 0x158c2f285ac81bb)) (q (w 0x3b434987170dfe 0x5bc10d8503131a 0x28046d18b73101a 0x2e4444888d0a1a) (w 0xc7403083b3068e 0x37613480dd1046 0x109400e8cb91019 0x343c06e88590172))) (q (q (w 0x18c27887c284d3 0x2cec0f5463b807a 0x249231dc2bb0c76 0x203431d82b10422) (w 0x18ee69081431712 0x2912365c061148d 0x91415a8c4700c2 0x9a613486cb8d96)) (q (w 0xb3468a86410c01 0x17ec455889f0592 0x10bc21486df0da6 0x129c31584ef07ce) (w 0x2443c2811310e6 0xed403887630c76 0x2164406855b068e 0xec443381431112)))) (q (q (q (w 0x5743d28a010766 0x7bc68780dd002e 0x1f0c03080cf01aa 0x2e450a81f104d2) (w 0x9a63ed88810d96 0xaec164cb3b03d1 0x22345878866859b 0x2346948a3c8853)) (q (w 0x20343e182bb0f0a 0x19bc65684f0885f 0x113471345fb8be6 0x6ac00b8449166e) (w 0x17ec044809910b2 0xaec13488b703e2 0x844217880d0f86 0x6ae54982b50572))) (q (q (w 0x289c62381530591 0x91415a82bb0356 0x2e540ae82cc8357 0x232a0d5c2b50356) (w 0x1bfc2b186e10bc6 0xae2164c34f0d26 0xb360d181ab8356 0xefa217c0b91981)) (q (w 0xb3402e87c30172 0xefe08587a4859b 0xb3471985110d7d 0x127c1688e148bf7) (w 0x126431185f90c57 0x61c674834706a6 0x17ec44481ab0a06 0x184453280b900ee))))) (q (q (q (q (w 0x1a3c4b886830e56 0xa6c719816f08c6 0x22343ed8881106e 0x11ec16688490f86) (w 0x17ee02e80530ec6 0x184453280b91519 0xb3442487c30d1e 0x17ec02e80530ec6)) (q (w 0x2640df880c8c77 0x18ec21789710112 0x14c3b185fb10b2 0x212402e87c3007a) (w 0x17ee08c83ce885f 0x1b84444840f1b41 0x5bc28883e51726 0x261c2fd880d037e))) (q (q (w 0x1e9405c80c70bf2 0xe9c5eb8a6505fe 0x24e4308808910e6 0x18741e083c50776) (w 0x10a4349868f12e2 0xd3c3ed8881106e 0x1f0c01e888d10ce 0x10bc166884900ba)) (q (w 0xb340298762859b 0x37e45cd42cd80c2 0x207c6e588108777 0x3be06480ee8783) (w 0x385a080c0c30201 0xf960b6821b04fa 0x2492214c0890cb1 0x10be6d3821b03ae)))) (q (q (q (w 0x17ee49d80431925 0x5ba31dc99b02dd 0x168411943f787ee 0x8a6114816e8467) (w 0x5ba115c22b02dd 0x142c0b745b98b72 0x14462d085108a17 0x8c22dbc5b702dd)) (q (w 0x16841fe42318b42 0xfce1f9816e87fb 0xfea1fac3f502dd 0x16841ff43fb8b42) (w 0x16d62da816e87ff 0x5ba116c22d02dd 0x168452545c98b92 0x143e2d0850e8c83))) (q (q (w 0x5ba365caaf02dd 0x23ac0b7471b953e 0x1c7e5b3816e8e3b 0x5ba394c5a116c1) (w 0x1c940b74755916a 0x1c9e393816e8e4b 0x5ba3adcc0302dd 0xbbc0b747619122)) (q (w 0x18de31b816e85df 0x1e2a20dc41b02dd 0x2dcc0b747838b42 0x1e2e5a0816e8f0b) (w 0x5ba3cacbcd02dd 0x2e0c0b747a3973a 0x1f66632816e8f83 0x5ba3f9c90702dd)))))))) (q (q (q (q (q (q (q (w 0x2de40b7480b9746 0x20d6536816e9043 0x5ba423cb3502dd 0x243c0b7484b97c2) (w 0x1d603a816e909f 0x5ba428c5a11771 0x16846c4486599f2 0xd7e2d0835e90e3)) (q (w 0x5ba2e7c5a10b9d 0x16840ac424d849a 0x3ae075816e82b3 0x5ba43bc8ed02dd) (w 0x2a4c0b7487d927e 0x221e2d08a8c90ff 0x5ba052c5a10149 0x2fac0b7488b946e))) (q (q (w 0x22462d08b86911f 0x373216ac2d502dd 0x12b40b748b18b42 0x6fe0df816e895b) (w 0x52a45ac5a1172d 0x272c0b7414b8b42 0x238e2d089c091a3 0x5ba2dec5bd02dd)) (q (w 0x2e2c0b748eb9312 0x6262d0818891db 0x5ba1a0c34102dd 0x168430a441f883e) (w 0x23fe2d08bc28c2b 0x5ba1bac5a106e9 0xcc40b742498492 0xee01d816e8663)))) (q (q (q (w 0x5ba14bc29702dd 0x14f40b749079b2a 0x15562d085548a7b 0x5ba2d0ce3302dd) (w 0x22545e540db81b6 0x15340d9890082df 0xcbc34b86f70266 0x254c712859f06fa)) (q (w 0x220441b87db13a2 0xcbc2cf454d83fa 0x1c343438b5313a2 0xf7c1c4489585be) (w 0x1cdc22682c7088a 0x89a487cdeb183a 0x228c48742278152 0x1b60c3820f00da))) (q (q (w 0x6740368a31121d 0x7bc0f688fd030e 0x10744ea80a90172 0x2edc06a805d0bea) (w 0x30741c4885a80db 0x29ac22688a387be 0x275403680170d6e 0x35405c841d0bea)) (q (w 0x2e4451406d976e 0x35453584fd089a 0x275400b86b7176e 0x107400b86b709fa) (w 0x21ca27ecbb701aa 0x243e00588a39ab2 0x37444684dd1091 0x2e434786cd10ce))))) (q (q (q (q (w 0x2eac3e2825481bb 0x37648780dc89bb 0x3743e2c1130f75 0x7c4231868309ba) (w 0x1b427e81ed11fa 0x1745db80d5083a 0x32641b9406d844e 0x89e1fb836681bb)) (q (w 0x287a20ec44d0bc1 0x328413244dd8c26 0x24866948b9a89fb 0x1572492cd2d0ff5) (w 0x21142aec6930a06 0x325c2b249299086 0x24d634986ff1a5a 0x1672492c9251011))) (q (q (w 0x166a49ec7b711b2 0x27aa49fc59d1bd2 0xf2c6394943807a 0x259e1e18ad292c3) (w 0x25b640b89b91021 0x1e324bec9b90ff5 0x260e400844d136a 0x11944c4c9b51001)) (q (w 0x263e406878d089a 0x2fea4cdc18719d1 0x284c3fb89730e6a 0x1d0418087ab0d32) (w 0x125c44880b90ff6 0x1a0c3fc87c71006 0xf8c1ef8a1908c6 0x11d43b6836d086a)))) (q (q (q (w 0x1ffc402846f097a 0x113434786c30ed6 0x26243c6898f0a0a 0x162a180c78d089a) (w 0x1e3408a874d040e 0xc044c184750bbe 0x1fea180c80d131e 0x2ab454280b9092a)) (q (w 0x1ffc1ef811b0e9a 0x1844361876b086a 0x326c263876d0d1e 0x119423784750a0a) (w 0xc042268805101a 0x32143b5446f8f56 0xc04087846e88eb 0x12560148bac88df))) (q (q (w 0x14ea25ecb270fed 0x1d32263c62d1342 0x61c04347359b3e 0xb0c49586770ed7) (w 0x260e2858cd09123 0xbb22f1c5e30e6d 0x1cac39b8c1d0796 0x5cc5b4498988c6)) (q (w 0x26242ce832d865a 0x22dc5cd8adb0b36 0xa8a4c4c4630e0e 0x9642d643b98772) (w 0x270601f8936931f 0x1a22487c90f0e6d 0x53413049cb9b76 0xcde19b866a939f)))))) (q (q (q (q (q (w 0x1c72217c42f1199 0x19ae20d83f708ca 0x2e43d588c11359 0x308c24b8a130f1a) (w 0x11341fb844b0112 0x1e143b0866b1002 0x29dc5e287c08ec3 0x47a460c80507ee)) (q (w 0x1c7446080d311a2 0x1c94273878507ee 0x47e3e0866b1002 0x1fec392c9671001) (w 0x1f0418e844d0cd6 0x21dc3b0834705fe 0x2194392411f823e 0xbfc19087fb0a1a))) (q (q (w 0xfdc402844b14fa 0x113443b8347023e 0x1d043d5411f8f82 0x2e408f80890152) (w 0x200208fc3f7092e 0x1fec379866b9372 0x1c96402811f089a 0x201423585a11801)) (q (w 0x47e3e08725023e 0x1fb2392c11d0e99 0x1a3c39b86b10fce 0x200c456844f08a2) (w 0x47c282847b0ff2 0x1d86071855b0786 0x141421589b901c5 0x348a3b0c761023e)))) (q (q (q (w 0x33542378801089a 0x200445683cd0e9a 0xd5a3f6c44d08de 0x2a3c2ae8563032a) (w 0x308c3fb87ed100e 0x11ec18082fd0822 0x201419e88090afe 0x1a9433a8a49093e)) (q (w 0xddc25783cb130e 0xe4c22688ad183a 0x1fe4401846f1002 0x157459985628603) (w 0x15fc4048807151e 0xc8c37a89870d4a 0x20243fd87f91006 0x1fec19e83010a22))) (q (q (w 0x19d452488ad06ee 0x1ffc60e84af100a 0x1134237880115ee 0x200422688ad0786) (w 0x103c465430188de 0xf9c3fa433d87c6 0xc06180880c86af 0x1ffc180872312f9)) (q (w 0x113445683b515ee 0x502180c46f1002 0x377c60e43e3985a 0x19ac3fd44118e6e) (w 0x19ae0d1851088df 0x7ba352c8fd0a21 0x20f237ac05d02c2 0x374c3ac472395f2))))) (q (q (q (q (w 0x200467a87588fdb 0x22458a47f58ef2 0x27542088dea9183 0x198633088728823) (w 0x338a466c1a30de9 0x16ba335cd0f0cd6 0x2cec605496787ce 0x28624d6c2bb12fb)) (q (w 0x141404e89ef14a2 0xaca4f5c8cd0a22 0x203432c82110206 0x40e4f581131a52) (w 0x187c68b834f10cd 0x2e406a80cf111a 0x187e33a89a50212 0x141430f80890205))) (q (q (w 0x5840f681f1119a 0x17433589ad12fa 0x42406a84108207 0x54088810d022a) (w 0x7b42a28187041e 0x14443e6866b03de 0x1ffc71082648823 0x23340b084108c3f)) (q (w 0xdd2208c05d0206 0x174208815f0d4a 0xd1c1d044118102 0x1a962fa88828cd7) (w 0x169a466c1b30335 0x8bc47545a784f6 0x2b447f422f827e 0x26b605685ce92fb)))) (q (q (q (w 0x206c35288e910d5 0x1df4140880493d7 0x10f4236823304e6 0x127c13d84970bc2) (w 0x147c29181c1169e 0x118c341813f10d6 0x27b635285f71036 0x224413d800d04e5)) (q (w 0x108c402821105ba 0xb0c4f680b9131a 0x217c40d84630d06 0x2b8c46e427393d6) (w 0x1f4c289857f0ca6 0x814352886b105e 0x70c3d488409123 0x217c448887b16b2))) (q (q (w 0x14740e08baf094a 0x206c352886b05f2 0x4fc09c868f0d62 0x1c1c13989850f53) (w 0x4e465484630d06 0x206a139c13f027a 0x14a446249eb83c6 0x147409e881b0a53)) (q (w 0x27ac49788050436 0x9cc40d851f0a3a 0x9ec20e84d293d7 0x86c0a2826112c2) (w 0x24bc29f88050286 0x147c28985230a3a 0x24cc139882f0fa6 0x171425788830d1e))))))) (q (q (q (q (q (q (w 0x2c642f9866f197a 0x206c16189eb10f6 0xb0c6d286a510d6 0x1ea465442739036) (w 0x8444708081125e 0x1f6411788eb130a 0x1294341870710be 0x148c28e8b1908c6)) (q (w 0xb0c352886b0a3e 0x206c09e813f0272 0x844294422f84e6 0x9cc117887b11d6) (w 0x8be40d813d0a3a 0x252c36082050cc9 0x1f4c2898dcb1372 0x1c1c352886b105e))) (q (q (w 0x5cc56c427388c6 0x237445b8b9b0b36 0x20bc3e985131122 0x15fc231870715c6) (w 0x380a0b9c6a510d6 0xaa4167840b0792 0x2c644c88c1d09de 0x21044e28ae302e6)) (q (w 0x1f4c289857f04e6 0x2c1c4998425105e 0x4fc09c806d1446 0x1a0c352886b027a) (w 0x21ec231872b0e0e 0x8bc290851d1bba 0x11342f08c4682e7 0x21ac28f8523183a)))) (q (q (q (w 0x4e427a827b0d4a 0x5cc040813d027e 0x3894196859a84e7 0x20bc3e985130bd2) (w 0x23d40fe86a510d6 0x204231870709ea 0x22b20b9c27302e6 0x8fc4b08bfb1aea)) (q (w 0x1f4c28988c3116e 0x12bc0b98985105e 0x4fc09e81390966 0x21ec65e86a510d6) (w 0x8bc290851d1bba 0x214079423f9b4a 0x4fc086810b0072 0x34c17d82f9027a))) (q (q (w 0x9ce1e68c9e8073 0x2614229808f1bad 0xe451180d302e6 0x12dc3ce823f0576) (w 0x1a9443584a510be 0x4f409c822f093e 0x45c3be4039827e 0x17a41398d630072)) (q (w 0x1e742318707047e 0x4f4352886b096e 0x315a01cc139027e 0x113c15485e112c2) (w 0x1a0c395844d188e 0x148c2318c1d0e6e 0x20bc3e9851f0a26 0x5cc4c286a510d6))))) (q (q (q (q (w 0xe409c813f027a 0x4e60ff89c08073 0x1e1a09ecb37079d 0x4643c3413f96a2) (w 0x7fe00487c282e7 0x2b9a117c31709dd 0x224278423f887a 0xbee01f84f085f3)) (q (w 0x370a18bc0c91561 0xc5c452432d83f6 0x10762a38de2862f 0x10d46f883d713dd) (w 0x20427880ed12de 0x6042828a211b46 0x224004801d001a 0x28411f81ff07be))) (q (q (w 0x265c48d89ee8a27 0x1a3c4b78611086a 0x1476040850501da 0x174a28fca610245) (w 0x9ec2ea82e113de 0x8a420f82710ae2 0x7c428f8d2f0282 0x7b46d189df14ae)) (q (w 0x7400685050a3a 0x7fc1ef80890012 0x8fc28983ff0026 0xbf20ffc0a10072) (w 0xdfc2888abd07ea 0x342a28a210302 0xc5c40b423f8072 0xf7c552431790b6)))) (q (q (q (w 0x1104044850505fe 0x26520ffc1ff083f 0x13fc0c045138232 0x1d746ae875e89ff) (w 0x30b42ab451d8e9a 0x18e414984f88a3f 0xa4e01c851f0bc2 0x20420e80b50bc1)) (q (w 0xbcc23187070526 0x288400983fb0c82 0x2bc23b8181076a 0x7fc00a800d06fe) (w 0x30144c440b58072 0x1ee43d787a70f6e 0x1d7c09c88848527 0x7f414987051012))) (q (q (w 0x16d415942938102 0x207c13d82bb0bc2 0x94c4958b9b1afe 0x343438243fb8ebe) (w 0xa4c1fd83b50026 0xfd417e88f7067e 0x28840578477016a 0x6041da837f09fe)) (q (w 0x3400a83b30922 0x13fc2fb803903fe 0x2d600a8013047e 0x1d2446383cd0f6d) (w 0x15244b4423f8f7e 0x167c21a848306fa 0x1c1c36186cd0b3a 0x37e4149c4630d1e)))))) (q (q (q (q (q (w 0x1ee43d787bd0f6a 0x144a19fc4e707be 0x1d8a1bec0890c42 0x17d41be80811536) (w 0xed419f868f0c22 0xda400985530302 0x341d9834705ee 0xffc1fc8401002a)) (q (w 0x141405780b1016a 0x60219fc08903fe 0xbdc179833f07ba 0x13ba19fc0b507f2) (w 0x8ba1bec7591a7a 0x6041d983b5068e 0x1ed2117c00d002a 0x10d21fdc7b71572))) (q (q (w 0x2ae4433441d92f2 0x129411744e790e6 0x151c5b4846889f3 0x9f413f85e1112a) (w 0x371c2288b9b04f6 0x1f3c42e87ff083a 0x4c0448ab91052 0xecc1a38181076a)) (q (w 0xa4a20ec00d002a 0x21b441588691b8e 0xfec273841d10b6 0xed41a383690aa6) (w 0xf7c04481810766 0x3400a80130a0a 0x100417b83ff0162 0x279408e83f9082a)))) (q (q (q (w 0x7fc05780b5067e 0x2bc1f98be4815f 0x279c19640b58072 0x2ba0c0c7b50eae) (w 0x13444942938146 0xcb427c8180865b 0xf7c04080891baa 0xed40098553016a)) (q (w 0x10f40ff88b90882 0x10cc4c340b5815e 0x20a43e7885d102a 0x102430884a50966) (w 0x375439b868f115a 0xc8c1da80891b22 0x1104006837f05fa 0x2bc21e88b907e6))) (q (q (w 0x7fc14980b50c42 0x309411740b58072 0x48a0c0c7b70f6a 0x2f2091c0af0146) (w 0x1d0405c82b701e6 0x72c0e6813b0462 0x2f62878575188a 0x21743bb8ac91029)) (q (w 0x13e425988290f9e 0x2243a08737115a 0x187a0e5c089062e 0x7362f9866f13ce) (w 0x7e40fa82150265 0x134480860f19a6 0x20043e8882b10d2 0x196c33781cd0d92))))) (q (q (q (q (w 0x188404085f30e82 0x21b20e5c0890396 0x61c0e5886109f2 0x104c20b8089017a) (w 0x11e41da843d0e52 0x341d983470246 0x7fc14981810882 0x2f61ef80af016a)) (q (w 0xc5c310857b0101 0x72e1da80890d92 0x232c38385e30b31 0x151c0e5885b08c6) (w 0x2f43ee85430a02 0x4c05a83df0302 0xd1c0918479076a 0x2bc220800d0766))) (q (q (w 0x2f669484f4816b 0x110405a800d1441 0x110447240b5815e 0x304c3b14123815e) (w 0x147428185471196 0x3b430681390ebe 0x17cc337814912ae 0x72e17d875c8303)) (q (w 0x72c0c08aa909e1 0x10f41ef80890102 0x8e403e80048303 0x232c2d88ac5004a) (w 0x202454784f10e82 0x3b438b87c70ff2 0x15a2002c6751492 0x12c467f41cb9456)))) (q (q (q (w 0x1d7c43786230c0e 0x87410d81cb1066 0x232c2d8851b0256 0x3b438b84630da6) (w 0x342a0e5c6751492 0x7d63c081cd8b46 0x7d428181cd0efd 0x13c43a080250396)) (q (w 0x14443ee80890146 0x2240068181000a 0xc8c1a3847b07be 0x1f741f8835d05fa) (w 0x2d428881230026 0xe405783f703fe 0x1447b88ee800b 0xe405783f10882))) (q (q (w 0x61c45a87ac800b 0x29242d885690436 0x3b433a89bf0e2e 0x143d587bf0f7a) (w 0xd1c24880130fba 0xf7c1fb85110246 0x1605a80af03fe 0x14220800d1401)) (q (w 0x2982002c0b5015e 0x140578441001a 0x1f7a057c0a7000b 0x9c205ac385021a) (w 0x43469e412384f6 0x123452a418193aa 0x4c02f81c88397 0x2bc4008281000a))))))))) (q (q (q (q (q (q (q (q (w 0x120e6c4ff0ef2 0x13342c841f58152 0x1a9c3c041f98c16 0xed40fe87051012) (w 0x2145a380f283ff 0x8405a89d9024a 0x342c54581f100e2 0xec40ff80810c72)) (q (w 0x17c00981cb09fe 0xda42488015000a 0xfe2038c0af03ea 0x1dda05ac2f706ba) (w 0x1b4c35d84d509f2 0xec41da8c910046 0x5405a807106c6 0x7340fa850500be))) (q (q (w 0x274057800507be 0x41c1d94071800a 0x160028071083e 0x23ca038c3cd03f1) (w 0x2be01c843f08c2 0xbdc26183fd01d5 0x17cc2fd86f8816b 0xe417e4107925a)) (q (w 0x73601c895a8397 0x23ca0fac039159d 0xe438f41f98072 0x50601c814083ff) (w 0x11aa117c0391789 0xe45d342938072 0xbf601c847685f7 0x2e4218bc0390c6d)))) (q (q (q (w 0xe4381432d8072 0xe1601c8654867f 0xcd21d8c0391451 0xe44a643358072) (w 0xff601c8c5487f7 0x20d21ffc03918e1 0xe443244138072 0x105e01c8ba4882b)) (q (w 0x2a0a20ec03910f9 0xe45ea441f8072 0x10f601c8afc8867 0x356a21fc0391679) (w 0xe447b44418072 0x11ae01c8be488c3 0xc4223bc039189d 0xe42e543118072))) (q (q (w 0xa2601c8288891b 0x14f20f0c03903c1 0xe406d44b18072 0x130e01c86f281b7) (w 0xfba01cc03907c5 0x2a94201807f1622 0x1d0401283071b3a 0x103c65543e389e2)) (q (w 0x32f458c88c3116e 0x103e6fc82de87df 0x4ec14583ff00cd 0x139e12e8b9a87ff) (w 0x189a27cc4ab1b81 0x33a227fc8270132 0xba417280810322 0x146c04513901e))))) (q (q (q (q (w 0x147e117851d9362 0xb0c5a783e5175d 0xb9c1748a388a43 0xb9c1728e368a47) (w 0xb9417184f88a53 0x148e635852289f3 0x2dc229ecab91051 0x14a22abc2e705ca)) (q (w 0x29643d7456993ea 0x203a2bac5290916 0xb942ba45238a46 0x524703457585ce) (w 0x15ee41882e905c6 0x166617482e31439 0xb942dac8f10d25 0x1cfc3b845cb85d2))) (q (q (w 0x1664418851d08da 0x25bc306882509fe 0x118c34180ed09f2 0x12322e9c7e10f5e) (w 0x209406a8a530c4a 0x20ac2ab88971052 0x1b342d882110bea 0x1a3c38b865b1272)) (q (w 0xb8c07685f30d26 0x174c17382e905ca 0x172c41981fd106e 0x6c44cf45578fc2) (w 0x18ec0d081408ba7 0x151c2a8859b0afa 0x20dc580850b0f2a 0x1f840fe84630e0e)))) (q (q (q (w 0x155c2bd88330a16 0x20aa2abc7e10b96 0x225c0218751022a 0x13e449c87af074e) (w 0x12ac44b44f98d26 0x13e22e5c2e505c6 0x13e63f082e505c6 0x14722eac5570a45)) (q (w 0x117423b446588ca 0x1f842bd850b0a3a 0x20cc2ea84f9104a 0x1dc222ec5570a26) (w 0x189c2f1c0910226 0x1176642845d104e 0x20c42858d6d0a79 0xb94076860d0b32))) (q (q (w 0x13e441287e105ce 0x155c28988330baa 0x11da22ec45d1056 0x14f6285851d0836) (w 0x321441984ff0af6 0x11743d785130baa 0x1f842ab84f9104a 0x1f042b4882888bb)) (q (w 0x50c69044f9901e 0xb8c076860d0a6a 0x229a289c1a305d2 0x13e622e84f90c42) (w 0xbd418e87c11401 0xc740fc44f989f2 0x143420d81f980c2 0xcb220dc4f908ba)))))) (q (q (q (q (q (w 0x117431084f980c2 0x15a40da88288aaf 0x117420d8557101e 0x106c19f87ae8837) (w 0x2242ba433f88ba 0xb8c3478aa50d9a 0x266c717441b85ce 0xba417285131066)) (q (w 0x209c414841b101e 0x106e22e8831067e 0x2664289c0891549 0xcfc41382e705c6) (w 0x97436e455788ba 0x2a9430688ab0a6a 0x1e4440780ed0be6 0x106c2ab80d101aa))) (q (q (w 0x20c417382e905c6 0x1eba20dc33f104e 0xcfc413841b00d2 0x33a2034c2e705c6) (w 0x33444198dab1836 0x14bc2d8854b042a 0x1a4c30687170dfe 0xb94171829b01da)) (q (w 0xb9c001882d05d2 0x143c291845d039e 0x20aa001c83100d2 0x1a644b88370bea) (w 0xb9417186931272 0x343a001c003104a 0x61c687433f8346 0xb9419f883319d2)))) (q (q (q (w 0x148c22e800305d2 0x5fe0bf8540867f 0x209220dc5f5106d 0xb94171833f00d2) (w 0x1e42034c68f0d62 0x122c3d780bf021e 0x2fe17382e50a52 0x13fc31385e30f5d)) (q (w 0x2fc4148785104e 0x142c34786cd0d86 0xc0348983101e 0x117205fc25708ba) (w 0xc034850b19c6 0x225c05f882a8007 0xb941718003104a 0x20ca001c68f0d62))) (q (q (w 0xba417280030b6a 0x1fe400488368007 0x20ac2e588250006 0xfdc39740038836) (w 0xd840fa849680d3 0xffc0708140817f 0xbcc1fc81fe83eb 0x17d421d83170d6e)) (q (w 0x30e2171c5530a16 0x142c2c78135002e 0xb8c33d863b05cb 0x7fa173c5f50a16) (w 0x7fe17185f50da2 0x7fc17b831f0dd5 0x1e2a171c2e30a16 0xb9c171856f05ee))))) (q (q (q (q (w 0x134455f41ff83fe 0x11c06380fc85c7 0xca4016830c85cf 0x2c244d18b0300ee) (w 0xc1e1804b12aa 0xbce6ff870085d3 0xc363bc8dbf0f6d 0xb72074c0e90fe5)) (q (w 0x305a19fc0fb1142 0x111c2d8441b8412 0x22bc07e44478a5e 0xb7c33f8ae488bb) (w 0x9ec341827104ee 0x7c407e845d0c5a 0x68c47e81e9007a 0x6a45fb427182be))) (q (q (w 0x4220d4cb5906c6 0x373c649405180a2 0x2a2c122814088bb 0x216a268c1a31b72) (w 0x13fe60e88171376 0x10d2291c94701f5 0x946f9452991b6 0x1a0454b82671962)) (q (w 0x150600188f90cde 0x1b4c2698b451839 0xf343f6455788c6 0x118c36985571922) (w 0x15a631e8cfe8aaf 0xbfc18d869b0a09 0x1d542ec83168adf 0xd065b683210682)))) (q (q (q (w 0x307445684a7058d 0x10ec2db844a894f 0x76221dcb6d0642 0x77409384e71006) (w 0x254c2f989230096 0x7722bac0030d26 0x7f43498953195e 0x166608e8d288af7)) (q (w 0xf0c4a584090a99 0x9fc2cc88731c4e 0x15ec0218763101a 0x24cc34984f50476) (w 0x153642488f50d1e 0x15022bdc0890709 0x13c42f98b9b03aa 0x183c07d45b58132))) (q (q (w 0x30c5ab45cb8006 0x1d045528451004a 0xc1f3847509e2 0x178e08a874e8bab) (w 0x1b122fdc1110fd1 0x116c1d3848b180e 0x1f5222dc0031576 0x122e093812d1a9a)) (q (w 0x230a30fc34310a5 0x114c26945a78b4e 0xb9c67284a28c4b 0x22b460e8611077a) (w 0xe62313c0030d1e 0xc27484a3064e 0x18de0018ae089d3 0x1a0401e80b909a1))))))) (q (q (q (q (q (q (w 0x19b41314639952e 0x4c19085528c77 0x100c241463d8682 0x147423681788807) (w 0x12ae2558aec82f3 0xb7c16e816d19ed 0x22b2320c8ab0c26 0xe3a1cbca19072e)) (q (w 0x2641a882670c0a 0xc4551438f8006 0x2346d44031891a 0xb0c2d346558502) (w 0x19b608e83ce8ccb 0x17fa34dc00313f5 0xc30245ff8006 0x181e00186068c0b))) (q (q (w 0x1a5a271c00309c5 0xc4c346978006 0x1a6600186988d4b 0x17e231fc0030c7d) (w 0xc2fe45f98006 0x1a9e00187188bfb 0x2baa176c00305d9 0xc5a946b78006)) (q (w 0x183e001860e8d8b 0x283a072c00301c9 0xc0a346c98006 0x1b460018ccc828f) (w 0x2372375c0031965 0xc26b46f38006 0x1be60018cea89af 0x1dd2380c00319c9)))) (q (q (q (w 0xc31147038006 0x89600182248c47 0x76238cc0031a3d 0xc22a41d98006) (w 0x1c7e0018d4688ab 0x36ca394c0031a35 0xc679472f8006 0x1d560018d748ea3)) (q (w 0x258230dc0030c35 0xc70947718006 0x1df60018e288eeb 0x5120b8c00302e1) (w 0xc25c41458006 0x6de00181b68973 0x1b3a3c5c00316d1 0xc25146cf8006))) (q (q (w 0xe00183e28947 0x7b2074c0e910fd 0x2021f1c08103e2 0x386460a41f983f2) (w 0x40e03681028f23 0x4dc0c1823304e9 0xa7c0ed418392ba 0x22ac32d80fd05be)) (q (w 0x8ce34785f30c22 0x19da13ac6831599 0x81c3b1479d8176 0x236439b47a9916e) (w 0x2a5c1da8ab28f5f 0x35e43c340318062 0xfdc24b47d38f6e 0x1f762fc86a48fb3))))) (q (q (q (q (w 0x312c2b181b30d91 0x10c0ed47df869e 0x33bc5f147e183f6 0x1fe60ec85f28fdb) (w 0x1a9c402c7e70ea9 0x236a407c0970856 0x2ff240dc32506ee 0x209e0b68825835e)) (q (w 0xb7416181570e9d 0x9d2414c4630d06 0x20ae161827588c6 0xd92416cc5704ed) (w 0x17d40e3855905e2 0x143c2a187330b02 0x2ed40d185bd03d2 0x184006801102ba))) (q (q (w 0x30d413d8828838f 0xaaa0e3c053038e 0x2314408874f1946 0x9ec14c8a4d030e) (w 0x67c6ed81e88533 0xa3414c83ba8557 0x9ec0ae82ab0282 0x30d413c82290422)) (q (w 0x340ae85a10bea 0x71c030805d00a6 0x71c00688fe838f 0x2e413883ba801b) (w 0x71466882b50a1e 0x17413d8a4d0282 0x7a402980210b7a 0x30d40ae800d0346)))) (q (q (q (w 0xc1c5338718801b 0x24ac21041c784da 0x3447e81ed03e2 0x2b4196400d82ba) (w 0xa660068da484e3 0xaae151802b0549 0x1566211825b0e81 0x1fc22c0c3850a09)) (q (w 0x1aec49984351902 0x180235dc6830d12 0x18c3a947338bf2 0x15fc696482980ae) (w 0x124e1e18492905f 0x6de16881b7116d 0x20c61838b770d1d 0x8ec419c32f1625))) (q (q (w 0x1b4c16f82e115ae 0x90c5ef48358d06 0x16740dd88348487 0x22c30241bb8b3e) (w 0x20de0ec86de8117 0x37f2420c9ab0101 0x17e42514853822e 0x30c23f83a1064e)) (q (w 0x17f404d43a185ce 0x20204dc2e7114a 0x2ea4040485f9992 0x21ae37c813290cb) (w 0x99a2fec5fd0d39 0x2bc28e469d8286 0xc540e540af870a 0x21ee3688132862b)))))) (q (q (q (q (q (w 0x52e224814b0895 0x110243eca050101 0x7b60f681ef02f6 0x202220cdfd1319) (w 0x16c04041e783ce 0x22460fe87f89107 0xe22449c01d1b45 0xd6a44ac74116b6)) (q (w 0x134a1adc5ff0d52 0x1bcc3aa8437064a 0x2e46eb46a98966 0x229e0638bb0912f) (w 0x99a457c0c30e81 0x10ac35348b98436 0x67404048cb812a 0x236e183861e833b))) (q (q (w 0x20246eca8b0101 0xc43045b38b66 0xb0c6ab48e18f9e 0x99c10885a891cb) (w 0x13c22d4c1491a32 0xafc0a74397872e 0x23be15f82de91d7 0x202065c0cb0101)) (q (w 0x134404046398c72 0x23c64c1808089a3 0xc9401283770a51 0x1d042788c1d0d86) (w 0x155442d868f1432 0xdde23a87cf10ba 0x22b441f87cb1035 0x13c40128397183a)))) (q (q (q (w 0x1a3c36184350e82 0x2b32294ca1908eb 0xfd447645558586 0x216c30386a89037) (w 0x13fc23e87cf10ba 0x10d403f80251266 0x13c434786c30e82 0x20f423a8436886b)) (q (w 0x10de3478d9d0d86 0x10dc421839710d9 0xe061c08080886f 0x128a23ac78b1aad) (w 0x136c19283570d1a 0x1a3c60e88ad0d86 0xd5e35a86a4864b 0x11f621b8c871431))) (q (q (w 0x11c07e802d1061 0x1f9c1de8e01122a 0x22b447c896f1272 0x17cc0768693183a) (w 0x181432343bd860e 0xf9c40a414d829a 0x13fe2d685ab0436 0xf92323c8b310b5)) (q (w 0x56467642d985b2 0xf9604c88b882b3 0xf0c18387e70d6d 0x128c67f468d9296) (w 0x702251c5f90c36 0x25430346b59a0e 0xc942ea896b0eaa 0x126e24f849a864b))))) (q (q (q (q (w 0x2643e383bd0ff5 0x175235bc0991006 0x1ef43ea88611c1a 0x22e64dc88429167) (w 0x201646588051295 0x1a9223ec6b708f9 0x140c29785f90a2e 0x1a343f38a6706a6)) (q (w 0x122c4a583070e7a 0x1ade56d891486a7 0x1ed43df83e70591 0x1482164c7b3137e) (w 0x19d44a284630d06 0x202425487fe8a43 0x1cf648185208953 0x23b6094812703bd))) (q (q (w 0x352c19284951b61 0x1a3c36688010fee 0xf9c33a89fd1b32 0x1a042ea8646864b) (w 0x18546cc83250132 0x1a3c33a861113fa 0x34da192c50507ce 0x7b45ef44958d02)) (q (w 0x23ce16183ee8bab 0x1f4443488f790de 0x251e47988629237 0x1f4a04fc291013d) (w 0x23cc40442919b26 0x1f4e40187c70fee 0x1f0c4248a850ec5 0xe924a6c68f0c22)))) (q (q (q (w 0x10ac3e188490bce 0x1a3c4a688ad0d62 0x2643b087fa874b 0x222400188488857) (w 0x19144e747618fb6 0x232e46587548c8b 0x17524a6c1f30c81 0xf4121c15f0486)) (q (w 0x18443a080fd0112 0x1c0427445d58d1e 0x2204406888d0c4e 0x189e347861105ce) (w 0x179a29dc44d0a75 0x2556406866d8cda 0xc3a265c0890995 0x251409880ef04f6))) (q (q (w 0xb0c26588a50c5e 0xd04282430f8192 0x15ea1a0c0890132 0x132e4dd8db1007a) (w 0x217a2bdcde51001 0x212442fc0c9061e 0x256e6ff81c092af 0x255e411895710cd)) (q (w 0x8144aec7010c01 0x26ec15f82bd004e 0x108c39c872f1b62 0x22043ed880d0436) (w 0x255c41188490192 0x11c10287288e73 0x1ce639c886692c3 0x57c678802119b9)))))))) (q (q (q (q (q (q (q (w 0x5c40ab808104f6 0x25a63e488190e9e 0x208a4bcc51d0a09 0x132c411482b9056) (w 0x1ce41c98525064a 0x2482265c8671056 0x81c4b987a50232 0xf3c31d47399046)) (q (w 0x1ce43b1811d1a52 0x208c40680c90436 0x147418d817e8c77 0x20ac31d84ca82ff) (w 0x20d42cf44cb90ce 0x142c293463b8786 0x20341a086268e73 0x1b4c4dd894b0fb6))) (q (q (w 0x255c411887308c6 0x189e43388490996 0x208c6d889551375 0x189e313895710ce) (w 0xf404482431415 0x235c48988a5054e 0xb0c56686830c5a 0x1ce40f142438192)) (q (w 0x90c41148359046 0x166a121c4cb106a 0x219a265c5170a32 0x2642c042438486) (w 0x36c44dd803d0112 0x208c1218627101a 0x12cc277424390ce 0x11543ba4581876e)))) (q (q (q (w 0x11562c082830c12 0x1814326462792fe 0x14ea0ccc1990c9b 0x1a3c45688f90d62) (w 0x2fc20b453b8be6 0x1dd6383863a817f 0x20d6440873d1019 0x7641a386b313d1)) (q (w 0x3d46af81fd120a 0x24161e187c91032 0x1b4c07285810ea9 0xe5e1cb84630e82) (w 0x13c44aac20112c1 0x23bc3ba49578e5e 0x255c40647758d06 0x2242477c8810fb6))) (q (q (w 0x1c2c04049618096 0x228645080fa92e7 0x208a119c1fd0465 0x20ae2ad882b106a) (w 0x30e417281351879 0x199c1b081630aa6 0x20ac12187390a16 0x10ac4778822826b)) (q (w 0x4d428587850a0a 0x4d642482431056 0xb9620f83fb17e9 0x239c002818317ed) (w 0xd8c17281631352 0x208c04c842e8307 0xc5c04081831672 0xf4c18f80b90e16))))) (q (q (q (q (w 0x14141728bf70932 0x17dc09a836302fe 0xf1429d41358486 0x8ce02582328307) (w 0x2ba2172ccbb1121 0x231218bc5170a32 0x282c47543c58256 0x20444087db1046)) (q (w 0x156436e43d38476 0x118c34180bb0582 0x127c05c87d887f7 0x2b440448c1d0e82) (w 0x107e28e83f7089a 0xb92215c04b0925 0xb9643487d101ea 0x1d02217c4130a09))) (q (q (w 0x49c519453b912e 0x1f6c4b088488aa7 0x357c44846679102 0x1c2e07a88190f92) (w 0x1a0c25f8dfd1599 0xbe44bb473988c6 0x125c50285b7007a 0x57c2ea85270172)) (q (w 0x46c481896885f3 0x2042fb88f51bfa 0x56609a851102b2 0x17da13acdfd04e9) (w 0x24222eac2430e72 0x20456681fd07a6 0x17cc17c86830cb6 0x175412b852508c6)))) (q (q (q (w 0x5661218159026a 0x17dc09a82eb1671 0x1f64282413582b2 0x16e02d831082b3) (w 0x202121c43110b5 0xb043ce42f991fe 0xf4e61380808623 0x187430c869106b1)) (q (w 0x1802027c61b009e 0xd66064870310ba 0x38e404a8371145d 0x11c07e43719732) (w 0x180438087030863 0x80410288c3057a 0x2034397895705b2 0x1a34040850512fa))) (q (q (w 0x1f6c44088490cce 0x118c36988231112 0x1a3c36186b10c22 0x15a216cc5f30c26) (w 0x25f40404569840e 0xf6e1ed83088bab 0x25044bd84e101dd 0xb0c341868511ae)) (q (w 0x7c434f82d889c3 0x24ac2528081101a 0x22040e089030e7a 0x21cc2ad81351046) (w 0x6342c2856485b3 0x15966d18080831b 0x194c2bf8ae30de5 0x22244468a5f0b0b)))))) (q (q (q (q (q (w 0x1cac38388810fb6 0x24ac5a7816d08c6 0x208c23186830586 0xb6643982d9026a) (w 0x6bc013821f0331 0x2bd45a4812903a6 0x184c34786110622 0x46c00541998be6)) (q (w 0x367c3b1855b0332 0x14ba0ccc8231256 0x170c34c85491bde 0x2c6465e86531702) (w 0x664446857f0a06 0x274446f86ff02da 0xb0c349892b1186 0x22043ed88891046))) (q (q (w 0x1c7a0ccc13505b2 0x1d042118079042e 0xf0c1d0894a83a7 0xb660648866843f) (w 0xc4641880f70005 0x10ba297c0ad0825 0x72a217c0890132 0x2c0a230c461134e)) (q (w 0x186601e82f5089a 0x256413b822903d9 0x204380c0ad02ba 0x21241e186190cce) (w 0x1c7e4aa872e8c33 0x20239cc03d0e01 0xfdc01944f989f2 0x186630c88728067)))) (q (q (q (w 0x2b5c3cec44d0f81 0x80410280009057 0x3bc5d78cb5046e 0x18bc31689450d06) (w 0xb0c09888a50a46 0x184433e40018192 0x3600680808263 0x404481311a06)) (q (w 0x22042ad82570c32 0x208c43380c90586 0x230a098c1990726 0x209a30cc80d0ab2) (w 0xa9c5a78baf00f2 0x18b44a2868301de 0xa9e06482c30c5e 0xa9c07e803d04e1))) (q (q (w 0x156c09888490002 0x186412b88810332 0x208c16188670192 0x5b404a88248003) (w 0x1d0433b84231186 0x95c00085051256 0x219c16180c90c32 0x60cc88811046)) (q (w 0x4ca098c0530101 0x1a7c04042a78c1e 0xb0c16c85a68cfb 0x113444a469f9046) (w 0x1ffa412c4a515ee 0x1e4013861b0136 0x3f46f085590256 0x80c3a084230cee))))) (q (q (q (q (w 0x2d3c69480b105b2 0x184421288230586 0x118c341888d0d1e 0x15ea000c69f0002) (w 0xb6434087ff1672 0x184400085051046 0x188a000c69f0d1e 0x1dc24c85f90c56)) (q (w 0xc440018347005a 0x118c395868308f6 0x37f414c409b8172 0xdbc016835a8407) (w 0x14ba14cc715074e 0x3dc14c42d98172 0x1ac44248761060e 0xd6e44487db0d1e))) (q (q (w 0x307439b83790ea9 0xf424f84e31a76 0xd6c1b1848d0932 0x31405c847b0ab6) (w 0x220434786110182 0x1d521adc8730fb6 0x160470080f709c6 0x118c36988490ec2)) (q (w 0x220434786c30c22 0xde643988890fb6 0x224c0408a0b1299 0x1c741ef8379074f) (w 0x11ec1ad850d0e36 0x141406280b904ae 0xb0c16c85f31256 0xd8c1d3435b9102)))) (q (q (q (w 0x12641a383111092 0x22243d2835b097e 0x95c23d88810fb6 0x17cc49585050172) (w 0xb6616180bb05b2 0x17b2188c7310101 0xb621adc51b0a32 0x208c0008199026a)) (q (w 0x5b40d7862685b3 0x1b4c1528baf046e 0x18bc31689450d06 0xb0c07d833f0a46) (w 0x1d0a19fc7db1102 0x1c041a380810096 0x35c17d82ff10ee 0x104c53a8b5f0896))) (q (q (w 0x3d412b833f0112 0xcc42440d787ee 0x1054286403381ae 0x251415282110b2e) (w 0x9ec0448a6881af 0x1a143178b4f01f6 0xb0c019887301ae 0xd6c48e403387ee)) (q (w 0x1cac04a8237035e 0x1d04211867702da 0x141449584631186 0x208c16182d90066) (w 0x40cc813504ae 0x13c403e87188067 0x32e4282407d8cb2 0x2e4051841281af))))))) (q (q (w 0xb0c461811f0ab2 0x212424682ea85b3 0x26454b8003007a 0x11ec3ed8889101a) (w 0xb64282868f0c22 0x208c16188c31a52 0x66400081350066 0x208c16186190172)) (w 0x18066 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16644522015),(1,282281462117727569246540783638),(2,14161666199),(3,1288072927291629590),(4,16711803063),(5,1277980),(6,129207717257262),(14,117661637238967),(15,123157785346095),(16,12148154512),(17,12215115830),(24,319901816720906870535434266008458533003278),(28,1049437680969285774),(29,1117016966831947890),(38,8486511180284925698087),(39,17614116836565685034329617799277830154),(40,87421510402193),(44,15503999127),(45,8523382166934332498065),(50,113808983597131),(51,1121499123901980838),(52,1058466323385409650),(53,1121524412870746278),(54,118210050777247),(56,481938492549890065),(57,1058470168789909645),(58,1058472919582457970),(62,14955417406556963600005025497440542742),(64,1425454),(65,73752592536779443454320793),(67,11409670193),(69,14942015839136175546378),(77,36389928834352762759538035704551694363),(79,9187518980838338584729),(82,9187514494831434080371),(87,1040449725315358862),(90,8154429270511809306781),(94,136351656902703),(95,581898317464849825274986209434),(101,136354945843246),(102,282277532887434866873424109578),(107,117651435413530),(109,75264155662188648540119154),(110,7342811701981790002521733363228768),(112,136901748514985),(113,12214599734),(114,1842004685469507611),(115,55497419007054343473973257905663180870),(116,842273747042017394),(117,995415378846400626),(118,420),(119,1414180314733232159),(124,1414189110826254383),(125,157232243359766),(126,157232243359758),(127,157232243326990),(128,856757880895007686586643243027),(129,74961924054142260266393715),(130,837756952401887281),(131,69520835506133846121111594),(143,986406528108871734),(145,100617260679225),(151,1657522581810946093),(152,9731956782),(153,14905419600110310195234),(154,136354945515551),(156,463901001343295505),(158,68010010345069779467100183),(159,1441238752646520862),(160,12081004712),(162,32342455289248690408390690),(163,255045873156951779398740230154),(165,981902929555538035),(166,30829305680793253087166474),(167,411078048925822023393198867443441444667426),(171,458769),(172,990912324880449622),(173,127008761258153),(181,472934040799199271),(183,1360182754641494030),(184,450385803542257681),(185,1013396787844857884),(186,127006882013353),(187,16644907145),(188,1040455773166624921),(191,1058472921126330575),(192,8265123217158330621968),(193,968327251500458001),(194,1950106471165779999),(196,986405979695562867),(198,1630361895557357613),(199,927827291655569436),(203,10994520702001000833034),(205,10994736881380184383498),(206,102815948431406),(212,129207784661199),(213,1116995523670524058),(218,1058466323385409711),(219,450413291332935706),(220,69823841746828046554751146),(221,8357263911404589683403341886259234),(222,12282290222),(223,842273745968218226),(224,6510313531),(225,1058470170803470504),(227,3813583975953095399874167421898407295639011343),(228,11141234744),(229,14228750536),(230,123709286916303),(233,2332742053813708535521707353694234),(236,130869909538296972991258638),(240,6752305564330484818070),(241,1425467),(243,792727004046802990),(246,833264898855452814),(250,136901748514988),(252,977399330868158510),(255,1058472921126355058),(257,1058469619973939356),(262,63229100089386),(265,126039150752886889338339354),(271,479173073694522140766168832452562491007003),(272,11289668611578937106450),(273,21476384945),(274,4206118886174890352650),(275,8634062633025789968498),(276,100617462112370),(277,102816485367922),(278,102816619585650),(279,136903762043084),(280,100067639189619),(281,43434669105183),(286,7453326878971850571822),(287,8634085119683684270110),(289,70730425570698803507068954),(290,102816485294234),(291,102816619552927),(292,1013430327111262322),(293,986406529787338927),(294,1117016964952678514),(295,436897547668619311),(296,136355885252797),(297,128652524994609),(298,127558852731055),(308,1117006519592149162),(309,1121499123834839191),(310,103367400792108542871592982),(311,11812397102),(312,118211393020046),(313,202317388062737),(314,127006076756124),(324,127008761372879),(326,12282306713),(328,8265069173417005817886),(329,14832836817),(330,69823399137573463825432678),(331,136903627808882),(332,454634856566628982002629350540937854599182),(334,265743168031678486),(339,247615512838131851835461591067),(340,208928684867637),(341,1414163272303001611),(354,114861309292490270379434082),(355,981897974974726225),(356,579421832738645061460455710750),(358,136351992635535),(362,102816619053134),(365,69823841881953629843873951),(369,579423646312085170754906849436),(370,1008919572671488031),(371,1288079526508879883),(372,2129905577471137752055272991637535),(374,940868888227695156322321924168),(375,102816686727282),(377,4543799555341497610360748660867119),(378,14497276047),(380,837770146072125486),(382,136903761952921),(384,119309226369078),(388,1468220762757857351),(389,1468229558850879559),(390,8264852997332330274842),(391,8523220016998996467743),(392,101167351906350),(394,1040449725651321031),(395,202316918300751),(402,37222805977165799085346668970703962143),(406,118211392749710),(408,968391028141899890),(409,127243279833567804797796360),(410,986402131404865678),(411,127008157278374),(412,287),(413,127007083249801),(414,517967839459205205),(416,8671010108833265868823),(417,8486511163792654278743),(420,13356496664934795034666),(424,11437373169657520209951),(425,267919560966108545567843638119397616498675825521524767),(427,1526775254897754184),(428,539759690702924679678257258523),(429,25502195772),(431,1067473522573025395),(435,1053962723422486682),(440,3858185466848698294028083097479201133080797199),(441,109416420787301503696896074),(442,8523413676186657874035),(443,554663031952743786334015184918),(445,86446830142529673938944026),(446,12987516754064487088144),(447,113813212414094),(448,1441281085924638766),(449,166029410222094),(450,1040449725315334286),(452,50583642456090),(454,1058470171944501402),(455,51509958094007308731010578846201298954),(459,247617327518290995371210694678),(460,481935193277063238),(462,1058470169796755610),(463,118207567044679),(464,3724613747799689189566023328769629919654436891),(465,1504246261309063182),(466,74961001586313289639059536),(468,1630431714076123171),(472,986403230916870298),(476,777501306705948848661551530011),(477,86871082729502),(478,2332732150294759442171193404440607),(479,136350113407004),(480,8634004070280399896624),(482,3959767075),(487,1013393482733314071),(488,126454307012669),(489,792727002435403815),(492,123159329751184),(493,2028453909628634261218054658916386),(496,247615514129579597174357114890),(497,91268994965550),(498,93695994163116321102151711),(500,100948589850123809736286222),(502,12470404365078758055954),(503,513469188103700514),(505,118211795902578),(506,120410819158130),(507,120410953375858),(509,32439284260893),(510,842273747646120104),(511,136901748514997),(513,12765561280206480253002),(518,1058448728716075162),(519,1441238751841320990),(520,69823362131476081516896302),(521,986406526230118514),(523,986399382491603098),(524,1630361895557619791),(525,788225053955506321),(526,6936818041063652671602),(527,69823546725036846612226079),(528,15101018170),(529,32989308665882),(531,1058459725644046478),(532,83016886444082),(533,8080619713538147344415),(534,15503999119),(535,8080367521303252688919),(536,1288072926217846795),(537,136901614207129),(538,67707889516553286189309974),(539,69521499696976107013398550),(540,1540278906820018198),(541,1040449723436286066),(542,8080516178031825715357),(543,8670956116774760177821),(544,6862891420187701469210),(547,61484056442545548688442607980019204146),(554,7139655797812611033232186573864985),(555,100953275899617767240359950),(557,258938448018291339841239269359849318492178955393761298),(558,569514684466311547505743290383),(560,7933054828629254611086),(561,413),(562,1121523315909517519),(564,468427693735149616),(565,118211728760977),(567,1008919578443186230),(569,986391685037899935),(570,247617327739620396859713142809),(571,1040455773166665935),(572,118211460325521),(574,313097000129772400314103021027011087491103),(577,1558296054712647754),(578,34458370806129254562406434),(579,1558361475721682970),(580,1558296054712582170),(581,1612415116274950179),(582,1058466322848104590),(585,8080619713538147213326),(586,57494912166266088324436146942078345242),(589,986399379404070995),(590,83572547788824),(593,479134189942247728222914736001257008390154),(595,981897974974709789),(596,579421831557859770564293869599),(597,360331405596942367),(598,126037084249175721389563930),(600,581898015011997952938223976562),(602,3579082731498989117471),(604,6490618679009670944675045876916249),(606,102266795655222),(609,1013431426891849943),(610,1008906378196746294),(611,124829560836968210466332689),(612,130872677099352133174812694),(613,24696889392),(614,3023201),(615,126034722989373092901904415),(616,1058448727105191982),(617,193520556769360),(618,12618009843415447429145),(619,555396320233986056471815510634630555992074),(620,3579082725447916797974),(621,12618090910408166268998),(622,1950152650922614810),(623,202317388120111),(624,97020540212110691964248095),(626,8634112156672665083962),(627,30239791308823),(628,960673812940915499691307376719),(629,118209782366254),(630,193520556769297),(631,193520556802128),(632,2080555022),(633,3579082707306444627982),(634,458799),(635,1771099121151404851214),(636,118211392749614),(637,247724369865023502),(638,30790016876566),(639,916141522391061676920597569591),(642,1753174),(643,194621209362531),(644,194621209395299),(645,129208120270962),(646,15705358563),(647,15436898419),(648,15705333875),(649,83018967040070),(654,127008090284239),(655,1121523315238363340),(656,4243228573493239406638),(657,2213875024314985824278),(659,1117019716348993711),(660,7600495455916540551190),(668,1040418382992457758),(669,8080110801832988893206),(670,1058472920455176306),(672,1072090531616993042837090328598),(678,1117019165250994223),(681,166029410254883),(682,175937364090939),(683,8265123213313194074199),(684,2213875032562933686298),(686,517973337956999210),(688,3691372569),(690,1053956124741918766),(692,53332488421393),(693,109412078534798),(695,8523328116583991533599),(698,819698566112337951),(700,851274341038809102),(704,193520556695629),(706,7464191684445751428183154479136802),(709,393245),(710,15906717868),(711,15906472108),(712,193520556793873),(715,1017933926738837618),(716,1117016414861008953),(720,120410952818802),(721,11878719513),(722,3154452505),(723,824191721117311002),(724,7261870192064704909931283600498710),(727,63779392602162),(729,1121523314097201198),(730,34457595853725325345546271),(731,124808731189362),(732,134155586912370),(733,134155586650226),(734,102816619290738),(735,8707921672960638025775),(739,1675403390463148084),(740,136905641074802),(741,14943150779228225789974),(742,11678122040),(743,981902930159517811),(745,2150183024433192946639856491315210),(746,968376186747904046),(747,7600878292668978028559),(750,1558357078010716186),(751,963870386419859479),(753,1013412181410529296),(755,1117005966949474319),(757,1008893183855820830),(759,262473513392659557448776220682),(761,432),(764,213857293451274),(765,1008919576900214865),(766,179772432990218),(767,218255339962378),(768,14315123789751604543522),(769,2312442300355490579888528234397719),(770,222653386473482),(771,224852409729034),(772,15089887040847405711394),(773,202317320814640),(774,3449191),(775,1824007879146070043),(776,3514655),(777,3547451),(778,1666451723256750181),(781,23575750736072334194630666),(782,50032745373715),(783,8486511197880870289497),(784,129205167054999),(786,1585320400987488281),(788,6510207005),(790,3383583),(792,12322861938235893014542),(794,43432789884945),(795,2028456387322359838346022978994186),(796,86446866914381592246206495),(797,1020173817310130576035485679650),(798,129208120172658),(799,1769969634775760968),(800,1072090532096617398152890515498),(801,916146359274931756155043266610),(802,421967084667289578646179748031015021772834),(803,8265123232001669980187),(804,3186987),(806,164379270201354),(807,3350827),(808,270242369075757094),(809,15089918592433411915810),(810,517946396431867929),(811,463901001343385614),(813,3547439),(814,3186995),(815,8264961083723387428887),(816,136354476015709),(817,59485062437019639940397353020015870024),(818,100609273618458),(819,136353266655263),(820,3449143),(821,1504313881341321286),(822,74961702778711940018659343),(823,3547447),(825,3350841),(826,416),(827,32989308600346),(828,113810125045910),(829,129207784546474),(830,113811735838766),(831,6899906540717217112215),(832,1288077325875011610),(837,57179973812272),(838,3925396716716939080327383695711194064605167647),(839,428),(840,3219787),(841,424),(842,3318087),(843,1824012830304206920),(844,1837523629186318408),(845,32342455257719094366240786),(846,1396207697397170198),(848,101167352119471),(849,968389379277144214),(850,1747451636638908488),(851,123624987840968476691021842),(852,1010265470147019751397685649430),(854,1661872248266997774),(855,1121523315976626377),(856,3514703),(858,8265123216608574529566),(859,68457574507644914914953834455820943370),(861,97024377391585950889074710),(862,7600878300365559554063),(863,127008761372847),(864,1657383493724545103),(865,3514711),(866,4021768550023289962530),(868,2140029502325308669962),(869,1017928977057505394),(870,3514715),(871,6368924221690545846916723656425482),(872,1824012831176761416),(877,1117016414861123641),(878,175925820325917),(880,481935743771099215),(883,827043686533867342118183862342),(884,927828394320977935),(885,50180385232885341968731617219062284306),(886,3800421135786149535761),(888,202317320953873),(889,1837523630058872904),(890,127005338452127),(892,14942074387581001416719),(893,58830046593071),(894,1058469622188712090),(895,3481963),(896,968374536943812722),(897,1751932692922097691),(898,7181303856),(901,927843781712404511),(902,59378997100592),(905,247724370334785558),(907,3449203),(909,1017933926604423282),(911,30226060341671992343388175),(913,8265105228602035347534),(914,1013409981984587792),(915,124259109585010),(916,2028387053914156230609479691001866),(918,114363102470286),(919,30226060341671993282936863),(921,30225064149929771279728650),(922,100065222287414),(923,6510313552),(924,968374536943583247),(925,8670983144970466771151),(926,517972237975248951),(927,175925551816729),(928,2080587798),(933,486442091975933969),(936,30226429398166602210934808),(938,15052993577442018517068),(941,1121520566459342962),(944,614087780320748475737228697622),(949,9529860139),(952,30226724537062931430776866),(954,124523122992990440267317282),(958,1010265461218782103424949542941),(961,9187460451637516640371),(962,8338914727845095194738),(965,30226724577590380878692386),(968,6899893027718170812446),(970,1121520564580032626),(974,120410952581209),(977,129208187412594),(980,16644177980),(983,711647912472051742),(989,1441288232415461424),(992,120411020517490),(994,11807033223588974157872),(998,1121523315976298665),(1001,1053944579600826422),(1004,990912328974418034),(1006,30226244885683268952932362),(1007,7342497225312352008643822783447050),(1008,1360130521329647633),(1009,8375664079363223412878),(1010,7181451306),(1011,1504253408134668358),(1012,123159127916625),(1013,8265118744350733107257),(1014,517972787999858726),(1015,1058459725644292241),(1016,193520556802136),(1017,846779546565165170),(1018,8264961083726608728111),(1020,3689565013364829315086),(1022,53330340937759),(1026,3925385788800913608120100188999533370135535639),(1029,842274297670320242),(1031,454633859523945113938808465196839636058135),(1033,7896044216647773003834),(1037,1121520566727778418),(1040,1121511768487010418),(1042,968327252305764378),(1044,788217355561451536),(1045,12987494234415069667407),(1046,100616455241776),(1047,58829979639850),(1049,31738066301526758991953954),(1050,1116992770864398395),(1051,106691393146004389497135118),(1056,1044962120432017454),(1059,1121520564311597170),(1061,1017933376915914866),(1063,126037084249176273226006554),(1064,6936818044912748806259),(1065,102264850227261),(1067,13208337187768711716937),(1071,8523219970818702794783),(1074,136354945687598),(1077,2028369720335754596056372753874959),(1080,8670987648570161209459),(1083,990912328974811250),(1085,247617327739620395210714185762),(1086,1053944578527313966),(1087,842273747041992818),(1089,113809185431598),(1091,8634062632476034154611),(1093,1058473471284396146),(1095,846779546565034098),(1096,450385803542257678),(1100,837756952401887248),(1101,113813011112078),(1102,127005405601937),(1103,3383655),(1104,176473696845846),(1105,1117015867520688157),(1107,17614299410440977953203345825040949275),(1108,932357836364963985),(1109,3547457),(1110,6510280784),(1111,50029859618835),(1112,7505070978810781986970028349177906),(1113,4665494005708967104870682232283214),(1114,842273197286178931),(1115,491568),(1116,1035941170838773848),(1117,3383599),(1118,1585320401054597151),(1119,8486484160886587252763),(1120,15975704552955713871886),(1121,491576),(1122,3959832618),(1123,7181500496),(1124,517972787932479526),(1125,454633859523935209813773013425043617865751),(1126,10994750418568285085706),(1127,3579064711049407315990),(1128,1121516718168154226),(1129,12617969311018801094687),(1130,7785513052),(1132,711647912471961630),(1133,569520125813064405312535650375),(1134,842268248410013742),(1135,3481959),(1136,569518308734706944349917405206),(1137,70730646661362233630933022),(1138,3959873561),(1140,6510305339),(1142,166029410197518),(1144,1058472918575366190),(1145,513469188103692322),(1146,491567),(1147,70730425102266168143994914),(1148,3547423),(1149,124806650757288),(1150,1058448728514674830),(1152,11142297321521979711530),(1153,483375),(1154,4766925868022441877353279363866655),(1155,8338910223695779127410),(1156,21475295279),(1157,127558852665510),(1158,103915862737067),(1159,9150593986733705797712),(1160,57179906629649),(1161,1288079525166702606),(1162,284756435391235138336973930506),(1163,517972787932512298),(1164,127558852591791),(1165,1053965465758203963),(1167,968374535870169230),(1168,136351656902704),(1169,43433863667734),(1170,70729761325728686972256298),(1171,1058449279075868826),(1172,70730646877534465519370282),(1173,483376),(1174,26391433527334),(1175,1044962122311065775),(1176,69518990660566599514447894),(1177,3514721),(1178,69521277926230652866912298),(1179,463901001410535438),(1180,3481935),(1181,8486322008206566809616),(1182,111229440257538819161980958),(1183,911156513674562002119505051682),(1184,3383643),(1185,113812741693455),(1186,3416379),(1187,70730203741337283226722338),(1188,1040450275608232111),(1189,193520556802127),(1191,8523382168583667310797),(1192,255041945181199821217651351566),(1193,3481903),(1195,30226060341671992343388182),(1197,981897974974627899),(1198,2028377149487147582856308617043978),(1199,123155772080189),(1200,450403396600741919),(1201,29058629680),(1202,2629943),(1203,522480784801194034),(1204,69822329095778159156477983),(1205,53332421484570),(1206,1008919578711621690),(1207,3449175),(1208,43432789852177),(1209,127007486197806),(1210,436899197472727065),(1211,1040432131183337622),(1212,127008090218582),(1213,3416445),(1214,968376186748395635),(1216,1121496924475826326),(1221,109416420462973059682918430),(1222,517946946456313882),(1223,111829918476946136319320103),(1224,7785504860),(1225,986391133402873998),(1228,932341340804694166),(1230,270242369075724302),(1232,3383631),(1234,3416411),(1237,1044962120432017583),(1238,981902930159788147),(1239,1035930179346415677),(1241,128653330300989),(1242,6510280733),(1243,3758481425),(1244,6510280783),(1245,50031738740758),(1246,199018785882154),(1247,8633787858466026315806),(1249,8634112177563386011744),(1251,116560246309013),(1252,7932942225992777457819),(1253,176478126571600),(1254,4243215057748501389391),(1256,3481969),(1257,233653200879664),(1258,123159933321309),(1259,15906513068),(1261,3383659),(1262,127007553347726),(1264,120410080493651),(1265,1117015863091470423),(1267,8486484158686758821927),(1268,1504255607157899278),(1271,1117015867252736089),(1273,1053945129088696474),(1280,1053962173465280654),(1281,96768432914478),(1282,1053944579131490446),(1283,1612398074918617126),(1284,136349642858551),(1288,837768498281513018),(1289,990912328639144095),(1290,11812593834),(1294,13208332681418425950255),(1296,1058466322848465038),(1298,100617260753049),(1301,96218408665131),(1305,166029410254886),(1309,247725470450393110),(1311,8634058125027579388063),(1312,113811266068649),(1313,129204025663563),(1315,96218677321870),(1316,3416427),(1319,11031603344631304355874),(1321,986391134678106271),(1326,1058466323049865370),(1327,208914390679612),(1329,113810661957786),(1331,12618090908207934595091),(1335,936862535503962271),(1337,228704928890959),(1339,120410617782426),(1341,96768164479022),(1343,53332153073689),(1344,96217939001497),(1346,1288072926217814033),(1348,1914056233065988110),(1351,8634112154473641828406),(1352,837756952133451792),(1355,1288077325875011598),(1356,8486186851289478258712),(1357,1288055334031769617),(1360,463901001343246358),(1362,47834259308566),(1363,6715263390866586460175),(1370,109413152407694),(1372,53332421525578),(1376,21475295261),(1377,986391685037965471),(1379,199018786078794),(1382,175937364090940),(1384,1040449725517127830),(1386,14019962389717362024477),(1387,193520556769359),(1388,1842027227269890082),(1389,226505905512496),(1393,1657384043413250121),(1399,1585320401255915597),(1400,57179973836848),(1401,176478126571608),(1403,6510305368),(1404,7896134288640320413774),(1405,824256598410469415),(1407,8634085116382599127127),(1418,15975704609030874193934),(1421,14497276114),(1422,936862535235526815),(1424,1121523315976364201),(1425,927841585306673206),(1426,13960339658),(1429,118211594543306),(1430,1657384043010449455),(1432,123313975794438577060413468),(1436,15100985398),(1437,1450044),(1439,481917599077490714),(1441,129207784538314),(1443,1548336),(1447,21475319864),(1448,21475221533),(1450,202317321011280),(1457,127008090284215),(1458,14905419605058649391138),(1462,127008090284182),(1466,8670987648019868508330),(1469,202317119479825),(1470,932341891298746414),(1478,127008761258150),(1479,6979977264),(1481,1040455772025577647),(1484,517964540790104090),(1485,458800),(1487,11437499272096421175334),(1493,127008090284191),(1494,12765664862997775466522),(1495,21475319856),(1496,262473514573395310948597170186),(1497,136354541535248),(1498,8670987648019868377263),(1499,118209245339802),(1501,1117021358166696035),(1504,119857237205085),(1508,8670987640872774353070),(1512,120410617364573),(1513,247605539200129040543652315146),(1515,1288079523287638030),(1517,9187446931491174793366),(1518,129758144053347),(1523,130306826453197),(1526,118761685901393),(1527,846820507706706249576388157522),(1528,1121530463204868153),(1529,1121523865060548665),(1531,129207314809039),(1532,1053962173465026702),(1533,1842027226665984034),(1535,114363101986891),(1538,128653464543262),(1542,12765664863547799822362),(1543,127008761053359),(1544,96768768680081),(1545,1121523865061097589),(1550,6510313560),(1551,123709756661965),(1552,128657893728352),(1556,1058472916629209118),(1557,47832447049742),(1560,108202698242195238399959087),(1561,96768767614991),(1562,12349530255),(1563,481938492617252924),(1565,936862535235526801),(1567,101167352111263),(1568,8265123216608574701598),(1569,114363102257303),(1570,129207784276138),(1574,465521978879489530049099808910),(1577,10402127894),(1579,1515568),(1580,247606446115881703097323814922),(1581,14026547292),(1582,7859263338288086687922),(1585,129205167063215),(1587,990912328102273181),(1588,208914390679581),(1594,127558852731046),(1597,85771571142672),(1599,1040432681274720431),(1601,369),(1604,11437499272096421175318),(1606,963856092365594704),(1608,12987489696179685089360),(1609,8486430115490425069607),(1610,927827290380279867),(1612,8265123242997524987979),(1614,7600878292671192621082),(1618,69518842685763405895426071),(1623,1117019163639275559),(1626,21475328047),(1628,47832447049754),(1629,8265069173412978876431),(1630,7785504828),(1631,96768768680078),(1633,3579078221850168516630),(1634,100617260679327),(1635,747805852612901954708832616486),(1636,43433863667738),(1639,193520556793944),(1640,129207784399023),(1642,127007553347729),(1644,202317321011248),(1649,127008761307311),(1651,108211921663782136115421222),(1652,58830449360938),(1656,1040432681274704047),(1661,6369414462570566893675908771987500),(1662,111829881547431942942285874),(1663,193520556802065),(1664,8301998703555718029335),(1666,101167352037399),(1667,1008926173902381086),(1669,113811266068646),(1671,127007485976746),(1673,936862535503691847),(1675,113260167282749),(1676,108202661326189092844003375),(1680,113811198918822),(1682,1008892638462214160),(1684,136351656902713),(1685,65889777844154731103141898),(1686,486447589735653418),(1688,1548344),(1689,463901001410535466),(1690,6510305360),(1692,486442092244623407),(1693,7248511035),(1694,981863890114289680),(1695,436899746691874863),(1696,8043744286519219970071),(1697,12175256457150223441930),(1698,1468229559589126215),(1703,128656685768782),(1705,1053962166686457949),(1706,936862535504150543),(1707,4026982425),(1710,108203104088588605979025455),(1711,7600896314764337471503),(1715,927827291655610446),(1717,14020579451587936239676),(1718,8670987648569691291822),(1719,8043600154838469697559),(1724,6510215197),(1725,842268247806033966),(1727,491537),(1734,891791900586811473),(1735,8634085150470546735193),(1736,67707889516604968001536096),(1737,927828391167139870),(1740,203417369329699),(1741,120410617757789),(1743,483345),(1747,517946396431958042),(1750,846853145309220564801958363154),(1752,50031738740750),(1755,1058466322848489614),(1758,391843407506825241),(1762,1396146123604959254),(1765,58830382293040),(1768,111229809408600771780157470),(1770,1008926173902274590),(1771,8080367511959618904086),(1772,202317320814639),(1775,7896134288640320413777),(1778,436899197472956447),(1779,1504245710948802574),(1781,8634085152673193787434),(1782,8523413677836462317741),(1786,15089887043596923052066),(1787,1515580),(1788,86871082672158),(1789,927825091356975152),(1790,12483526717),(1791,981897974974750798),(1792,12618036865563303231567),(1794,13577857593819712462896),(1796,1058455326389821582),(1798,8486322015906839584791),(1799,8486186877130685997079),(1800,11678122044),(1803,52174349017582079009859655311515041832),(1808,981868287690743863),(1809,202317387915281),(1813,136350112382992),(1814,1612345298024603689),(1815,8634058125026035843231),(1816,14905446625006609326090),(1820,104576326557677776622018591)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2564117 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a12019c06104e1 0xf42464199899e 0x1a0454b82718172 0x2224136886685b3) (w 0x122452185f084db 0x196c47681d885d7 0x200438f8db085f7 0x1f44434883d10b6)) (q (w 0x67c0a0433f902e 0xe9e641831686f3 0x37fc16184e11599 0x105616383c31022) (w 0x205c41e885f10b5 0xb8610282e08897 0x33c40f4828b06f1 0x167c5aa81f1103e))) (q (q (w 0xde60af85470aa2 0x2b3469a82c31029 0x1054244c4630d06 0x86c07744158896) (w 0x17cc1e186131022 0x205225fcb23058e 0x250424344cf9a6a 0x22418086d3088a)) (q (w 0x330c4c6850509de 0x121e0648de5094a 0x814100827d06b1 0x1ffc4c6872f1186) (w 0xe9c16184870f9e 0xb0c2434359899e 0x12fc26783591076 0x204219fc415067e)))) (q (q (q (w 0xc3c0f143598786 0x1b9a187c2c706b2 0x18fc193832f16aa 0xc3c24444158d22) (w 0xf0c4ad430f8896 0x9fc170444b86b2 0x112e2258d3485c3 0x205442e87cf12ad)) (q (w 0x121c1a08946890f 0x20543ff885d0f9e 0xc3c19f844b1076 0x26ec1a088f68897) (w 0x1f44434885b1002 0xcfc187844b102e 0xa663588298861f 0x2092225c3591a69))) (q (q (w 0x122622584878192 0x13a430e82e70bf1 0x22b439b834f0c22 0x20441ac881f0d1e) (w 0x136a25fc8190f92 0xdc431b86070eaa 0x25ac2508029012a 0x12d471c89bb1b62)) (q (w 0x1b0c2ad844b0192 0x1c5c6cc868f0d9a 0x136a1b8c3e701da 0x1a643aa88b9060a) (w 0x128401480950c0e 0x38e44dd8db112d6 0xdc425f80c9096a 0x1b3438b86151b32))))) (q (q (q (q (w 0xf9c34780ed0d86 0xdc618784890a0a 0x116426b83270d4d 0x1b1c06280c108aa) (w 0x10542d382050402 0xb0c4958b4f0b02 0x1cdc204885d0f9e 0x156c34786b1115a)) (q (w 0x1b4c341855b0d1a 0x1b0c35884630e0e 0x2fca244c7cf0d1e 0x231c65e8b4f0a8e) (w 0x11441a944a18586 0x128443143538a0a 0x22b4341844d0912 0x2184163883b08c6))) (q (q (w 0x41878371102a 0x122639c8db086e3 0x7f41618199175d 0x14120ccc4890102) (w 0x112c0cc84899bca 0x9ec350419986e2 0x112e5d78b4f03e2 0x574380801117b5)) (q (w 0x3dc14c415d815a 0x1a3c2d38307012a 0x57428288e10586 0x258404088150ab6) (w 0x21843e7885d1076 0x2174479881482bb 0x40ae88630f9e 0x57618783710332)))) (q (q (q (w 0x5743238665102d 0x6661ac84ce82bb 0xa660cc84870911 0x2246a0871f08ad) (w 0x1a3c4ab844d0d62 0xb1c41d87ff115a 0x66414c87cf10ba 0x34943cc429982ba)) (q (w 0x36446d883fb0082 0x205c41e885b1002 0x10607a815d0532 0x2d8a0aec16318e9) (w 0x76436f88bd089a 0x20644be808103fa 0x357c2ea42998f92 0xa661ac80f50532))) (q (q (w 0x2e4c1bc82ff0d59 0x764388430f925e 0x2b320ecc1fd1bb2 0x22b4341881310a6) (w 0xd6414c846312d2 0x2046f68a108533 0x142c5908905108e 0x544d543719022)) (q (w 0x16dc63f89770bb6 0x2812187c30f0926 0x20440af830f007a 0xc3e000835906e2) (w 0xc3c0408d5f03b1 0xd6414c8371103e 0x407a88190f92 0x7f457841d98082)))))) (q (q (q (q (q (w 0x1a0c2aa81d88533 0x17143b841d988c6 0x1f2c479430f895e 0x169a1b8c845107e) (w 0x21d4161839701ee 0xde6076860d0916 0xd4a1dec7550779 0x1ac4361860d12fa)) (q (w 0x3b404084090da6 0x1cdc45684630d1e 0x11ec40e83590e16 0x25f4119808086a7) (w 0x8ce02081d906a6 0x1a3c358863109e1 0xef2243c37908af 0x181c161858106b6))) (q (q (w 0xc1c5338457008e 0x1b0c231872b0da6 0x183424584870d1e 0xd4c119850501da) (w 0x1d02119c1d90082 0xafc25c81330116 0x1dcc0228285057a 0x29444884f511ea)) (q (w 0x20fc000897d0102 0x204423186830f96 0x15241e583328117 0x1bcc00d8755060a) (w 0x367c0e082050966 0x1c0c07286171256 0x210c27880fd011e 0x3b43e58811107e)))) (q (q (q (w 0x186a00dc68f0c22 0x367c2d380c50182 0x1f2c0e7801b0586 0x8cc04585051022) (w 0x8cc40881e303b2 0x22e3ce89b88037 0x1d52047c0410036 0x2963f380950d4e)) (q (w 0xc1c00188051371 0x1b4c40c881d06b2 0x122c34786b108c6 0xa0f1c0ed0c1a) (w 0xc5c1bc8307014a 0x115c1e189b91296 0x23c282848b03c6 0x1b4c38386b10c1a))) (q (q (w 0x11ec231868f01da 0x23e020801b03b2 0x19040c38c3503d5 0x7c4100808104f6) (w 0xb0c4958903169e 0x204423185f30d06 0x95c00d808f107e 0x258422580808037)) (q (w 0x1f4440b84630d06 0x6e00d883d10d2 0x1df203ec07d0e81 0x71c3038915076e) (w 0x11445338aa5008e 0xc1c04c8a970d02 0x207440887f708fa 0x1b4c07a88190f92))))) (q (q (q (q (w 0x1a3c361861108c6 0x29643c8520811f 0x264161835b072d 0x181a0e3c4630e56) (w 0x1d5453380e50862 0x200c23e83070b02 0x3d424581c7100e 0x1b0c30884630da6)) (q (w 0x3d6076860d0d1e 0x118c38381bb116d 0x81c26387748377 0x1c7c07280fc83b3) (w 0x952072c68f0c22 0x13720f5c1cb0a9e 0x1e342bb86df0176 0x127c05a838b1296))) (q (q (w 0x28ac29140b58ff6 0x2db4044801300a6 0xd8405a84990172 0xb0c58d83f103d6) (w 0xc0459181d90e9a 0x14943fb87fb0f8e 0xcbc0b540538a22 0xa640fe82e9133a)) (q (w 0x2d616184250096 0x2d404080530d7d 0x1fec3fb87c71646 0x400d85250082) (w 0x2040f8889c80a7 0x1c2c3a781bb016b 0x60c29287c906b2 0x14dc5f8829c8177)))) (q (q (q (w 0x5ae22284430112 0x8bc3f883611b35 0x17041ef816b089a 0x1b4c10d85ad0b62) (w 0x1404076871708c6 0x2ec408416b8a22 0x1afc04040bb82d6 0x10405d870b02d7)) (q (w 0x1cf205dc0530002 0x2920c1c55b074e 0x118c34189610942 0x1f5a0ecc3a70786) (w 0x4b6094812d0fca 0x26e4096844d03b1 0x402980bb0306 0x11b43b884a08177))) (q (q (w 0x2d3c257877304fa 0x195439e81c11256 0x2ec41f88110f96 0x402984630d06) (w 0xe5c2c088ca80a7 0x1fdc3e3846f1646 0x118c36987fb1006 0x1d5205dc68f0d62)) (q (w 0x16040dd807d1bea 0x20643e483590c52 0x1f604c84630da6 0x1f41f28127038d) (w 0x26429480ed0cd2 0x71e6bf861a8307 0x240c0ecc0c10586 0x940c188110f96))))))) (q (q (q (q (q (q (w 0x184405d8a970d02 0x149402985050d1e 0x14e00d804108f6 0xc8c21180b9017d) (w 0x20241438459042e 0x80433886c708aa 0x5b4250878d093e 0x24ac2c084af082a)) (q (w 0x2c8c16186290382 0x1f1c180846f097a 0x11ec3fd88030fee 0x118c38386d30d06) (w 0x7ae212868f0d62 0x15f40468ae30ea1 0x124405c85730e82 0x118c3838b1b017e))) (q (q (w 0x1d4205fc44d084a 0x207a10bc40908ea 0xc8c2a488c7017e 0x1e3c24f8409042e) (w 0x18a42c082e11296 0x1f2440e896d06b2 0x118c36986831032 0x2fe28781eb084a)) (q (w 0x118c34184a10e79 0xe9c119c9b9089a 0x2fe0f580bf0786 0x70449582e10b09) (w 0x20fc40887cb0e7a 0x1a0c0f580bf1086 0x76205fc4630e0e 0x1a043e58c93004a)))) (q (q (q (w 0x2ec07a83e5152e 0x19a405f8505011e 0x14c34780ed0c22 0x14e00d80410002) (w 0x29dc04680b9119d 0x1134236822f0ede 0x47c1fb83590f82 0x4b418b871e811f)) (q (w 0xfdc23187070926 0x142c04783710a16 0x6c020811f0f0a 0x1412047c00100a6) (w 0x4a41e240bb8176 0x13c403e83170e3e 0x1f623187070132 0x24ac0e08df50d51))) (q (q (w 0x20fc40887cb053a 0x1a3c36986c300fa 0x2ec04c853b08c6 0x11ec292808f0a0a) (w 0x2ea03ec01b0082 0x49c0a6408f823e 0x333c16340bb82d2 0x2bdc3bc40f589a6)) (q (w 0x536226846d1ade 0x111422483f10629 0x30405d826682d3 0x22b205dc21b1912) (w 0x7662b784f11286 0xf46b789130edd 0x141428e838508da 0x7ae0448099011a))))) (q (q (q (q (w 0x149428e845f0529 0x13c430881ea850b 0x126c52f42958d1e 0xa8414f83470b62) (w 0x201c547820d158e 0x2ad41d942998172 0x9042a58732853b 0x16c42d6844700f6)) (q (w 0x3b438b860d054a 0xa8604485f30c26 0x297c1f684b306ad 0x63414f8407071e) (w 0x140c10686430b62 0x1c5c334872b0436 0x31433a8a4901da 0x32442e87cf0182))) (q (q (w 0x118c383857f15c6 0x32641288608183 0x11340a686611839 0x6542d6851b0542) (w 0x86c6d385030362 0x2340768717131a 0xd1c48b414d8e82 0xa7e412883a832b)) (q (w 0xa866db84b10395 0x19a42788c3304cd 0x127c01842a581da 0x78c0ac403187be) (w 0x252c10f849f102a 0x1f2440c88111372 0x1ac430884630da6 0xc220acc0b90d1e)))) (q (q (q (w 0x78e04c80930bfa 0x99c10e82150d35 0x89210fc0ed0cd2 0x208a112c265046e) (w 0x66211bc44508da 0x1d3c11b83f708d6 0x1414198881d0272 0x1fdc046876f0132)) (q (w 0x894133408d8112 0x38c209cc0250292 0x24dc01581af0c0a 0x89604980f70cae) (w 0x11c07e802d13d1 0x3ec09c80fe805b 0x2882023c8f90cde 0xf9c55c405580aa))) (q (q (w 0x8de2c8893a8273 0xba640a85910e9d 0xc163da85910e91 0x253c1ae838710ed) (w 0xc1c18b80e68613 0x114422783c31296 0xc566c98c4081cf 0xc8e41580e70a09)) (q (w 0xa12198c0e71371 0x29bc04043338f06 0x1e3c1e68d7886a7 0x364c2f543578e9e) (w 0x5460a8808086e3 0x2020cfc19f0101 0x18404041a38346 0x5860b0808080c3)))))) (q (q (q (q (q (w 0x2020a9c1530101 0x17404043799232 0x7a60f4808080bb 0x69a0d2c1cf0349) (w 0x7bc04041a7839e 0x57e0af808083df 0x20202bc0570101 0x18c04041e583ca)) (q (w 0x5560aa808080c7 0x202105c20b0101 0x22a404042098412 0xe2e5238080870f) (w 0x2f221c7c1cf1219 0x1fbc0404397839e 0xede3f18080874f 0x2021e2ca3f0101))) (q (q (w 0x2ed404043e5942a 0xfc6512808087db 0x202203c8fd0101 0x266404044158f22) (w 0x10c661f80808847 0x202223cb1d0101 0x32fc040444b9886 0x115e293808088ab)) (q (w 0x20222ccd210101 0x73c6b6445f989a 0x11d6264808088d7 0x20220ec41d0101) (w 0x73c4f9447d8f9a 0x122644e8080890f 0x202249c9490101 0x249c040425584aa)))) (q (q (q (w 0x103620680808963 0x20225acc630101 0x343c04044b98cfe 0x92e1258080897f) (w 0x202263ca810101 0x73c70844c99482 0x135e608808089a7 0x173226dce090101)) (q (w 0x303c04044dd839e 0x138e717808089c3 0x2020f0c1e10101 0x3344040437586ea) (w 0x91e12380808a47 0x202293cd0b0101 0x6e404045298c42 0x6ae0d580808373))) (q (q (w 0x202166c2cd0101 0x6d4040426984d2 0x5be0e7816e836b 0x2020e7cbb70101) (w 0x338c04040398072 0x15be37a80808a5f 0x202036c06d0101 0x106c04041038206)) (q (w 0x27e04f80808837 0x2020f6c1ed0101 0xa94040457b9052 0x161661d8080854b) (w 0x20214ec29d0101 0x16c04040338066 0x1134229897880b7 0x164600087c28103))))) (q (q (q (q (w 0x2e6c36e82071c55 0x1ea22d3c4630d06 0x42c3d282c10222 0x208c2c885a71412) (w 0x1736548876e8b4f 0x176e03180d10919 0x128a2f1c2070bc5 0xddc40a84510186)) (q (w 0x2e4012803d091a 0x205c3408a970132 0x1b4c3e488190f5a 0xe4c2f988f908c6) (w 0x4443b744a38a0a 0x50c13280910bd7 0x7c41038a7b0e9e 0x17b62f9866f1736))) (q (q (w 0x24dc48080270ba5 0x16b22e9c7c9103a 0x1d3a28ac51b0a2a 0x2e6c2f6820700ae) (w 0xa04089876e8a37 0xb8413e85d28bdb 0x206427a81fd11ea 0x17cc32d84630d06)) (q (w 0x118420087708ba7 0x6d41d38883099e 0x2e6c0ab82cb0e9e 0x17c640c87c90ffa) (w 0x20541e683c9009d 0x2e4012848d099e 0x9742788741007a 0x13e1c987c90ab6)))) (q (q (q (w 0x14cc2d785471825 0x112422282ff07be 0x17cc33782670112 0x1d42222c0ed0c1a) (w 0xe9c2308af70802 0xba440a83cb0792 0xf405c848d099e 0x111412d84f10e82)) (q (w 0xa043b7846d009e 0x128c21285f104f6 0x205c40c87ad00a6 0x20742d3868f1266) (w 0x416082878e809f 0x118c3418ac11736 0x42c08883568803 0x13c20082810ede))) (q (q (w 0x1454290404f902e 0x156c076871706af 0x13e02784458436 0x156c230c9030ba5) (w 0x13e2d385f5009e 0x18440da82d90a09 0xd1c20142d98d1e 0xaa41d782ed0d8a)) (q (w 0x12941da83cb0792 0x20544418d3515ee 0x1f2402782d905d2 0x1a3c49986cd1032) (w 0x118c34182e10e56 0x1a0441585048553 0xaa440881590332 0x1eb434786111266)))))))) (q (q (q (q (q (q (q (w 0x13c20acc04f102e 0x152138c55904e2 0x9c43de840f140e 0x9f470b825904b6) (w 0x24ac5a7835b02da 0x156c0d485010586 0x184c231872b0d06 0x9c6076860d0be6)) (q (w 0x13c42ac8025038d 0x118c3418b4f0586 0xaa635a87b6838f 0x4ac12d8219038e) (w 0xd6c0b6827d1c2e 0x9c4161892b169e 0x1a0c0ac855b0726 0x17cc30984630e56))) (q (q (w 0x9c619189b8838f 0xd6c6cf89570c35 0x156406284f10e56 0xb0c2318683169e) (w 0x385c10c825b0256 0x5b42f9861304fa 0xd6c3418b4f1256 0x86616184630e56)) (q (w 0x70441586a90a09 0x8643db87b117f6 0x9f470b812b04b6 0x24ac5a7835b02da) (w 0x1b4c341855b0586 0x17cc30984630e56 0x1eda0b6c68f0d86 0x96e0208219862a)))) (q (q (q (w 0x56402781c702da 0x126401e803082b3 0xc61b1848d14ba 0x11a0b6cbfb0d51) (w 0x95c40e87ad011a 0x5642f9801f009e 0x169c2fa81591206 0x7c400b8a7a811b)) (q (w 0x176c5108dfd116e 0x9c4408415980c6 0x1b4c2ad8817103a 0x1a3c35884630e0e) (w 0x4443bf41c788f6 0x1b9428485310eba 0x81c2428bfb0b26 0xd6c076860d0ab6))) (q (q (w 0x964231872b0586 0x9fc13e8e170256 0x23944958b4f06b6 0x156c0ac81c70586) (w 0x1cac341808d009e 0x5662f9861308c6 0x100417482810bd5 0x118c369808d102e)) (q (w 0x2e453141c782b2 0x2df453d81870cee 0x71c161892b03e2 0x205a046c08d00c6) (w 0x34d443041998332 0x1b94284853110da 0x12145fd85950b26 0xd6c49580ed0c1a))))) (q (q (q (q (w 0x964231872b0586 0x9fc13e8e170256 0xb0c4958b4f06b6 0x184c0ac808d0332) (w 0x118c2f986830e56 0x156c230804f0ab6 0xd5a027c5a70bea 0x4e440a408d8436)) (q (w 0x264001412b902e 0x4e61b189728007 0x156c41182571069 0x59c093864482b3) (w 0x2e6c5cf82bf057a 0x14542f9866f1186 0x59e10d80ed0e2e 0x32a0e3c0d1082d))) (q (q (w 0x2dd403a42718a16 0x9c4481882280eb 0x14a0acc04f02b2 0xf419941b5836a) (w 0x13c12b833f052a 0x22b43fa427182b2 0x3b438b84fe852b 0x205c0c18810857b)) (q (w 0x23402785250f5a 0x23607687170ab6 0x6ec2c08bfb0ea9 0x205c4b6881106b2) (w 0x118c36987c91032 0x43410784e08307 0x60c10d82a31bfa 0x6a423d8525011a)))) (q (q (q (w 0x11f40a08235030e 0x184c282804f188a 0x16fc0b581590be6 0x377a151c04f0b1e) (w 0xe5c0b542bf8bf6 0x13c151836110e2 0x1eb40da88168547 0x16c405c89e0836b)) (q (w 0x3b438b821b1b4e 0x6d4140840085b3 0x15c405182d90ede 0x1eb20dac501030e) (w 0x110a199c81700a6 0x17041ef85e10a6e 0x32242d685b104f6 0x17cc33785010436))) (q (q (w 0x21a19fc0ed0e2e 0xccc0dd835780ba 0x1f2440b881106b2 0xa8c29281b5067e) (w 0x8bc0b480890a3e 0x6ea0dac04f02b2 0xe5e408835903fa 0x6d400f833f0f92)) (q (w 0x147c11781690112 0xa8c02781590a4a 0x6d609c804e82d3 0x14040c3857105b1) (w 0x6d423d808c85b3 0x60c13e851a811b 0x15ba0c1c04f0a4a 0x6d4046818305b2)))))) (q (q (q (q (q (w 0x6942bb408d809e 0xe5c40b418386c6 0x60c0d2c9030f92 0x13c1518525011a) (w 0x2362c781690a0a 0x13c046836112e5 0x18a40e3878e82d3 0xb6440b88110666)) (q (w 0xa8c2bb8169038f 0x5a6046836105e2 0x16c410d856f0665 0xf7c02780ed0e2e) (w 0x275c5f3856d129e 0x1404027816906be 0x71a0b4c08d0546 0xbc415185770306))) (q (q (w 0x60e0b4808d06c2 0x16c410d8b2d1021 0x118c07687070e2e 0x2f9c4a783df003e) (w 0x60c2be835f13ae 0xa8c280804f02d2 0x220c1ee408d811a 0x153c29b83ab0766)) (q (w 0x10cc15e85c10bc2 0x15cc3b7850105fa 0x4ac1f3834709aa 0x1b0c2228817102a) (w 0x14142c7808d0d1e 0x4ae0ac804f0a3e 0x2340b4c4450331 0x183c26c412b8256)))) (q (q (q (w 0x42c09987ad03d6 0x1dbc16f8dfd059e 0xa0413f88ab11f2 0x15a410386df04fa) (w 0x1d3c25282e9079a 0x1f2440c8817102a 0x60e0ac804f04ae 0x23409583a7088a)) (q (w 0xc92095c08d02d2 0x95c40a87ad04e2 0xe4c481804f0a4a 0x37f41e6889882d3) (w 0x240c40a88f51a6a 0x6620b4c01f02d2 0x23409581691206 0x147c19287ac811b))) (q (q (w 0x60c10483a716fa 0x13c2928257102a 0x2340cf839302b2 0x263a095c445036a) (w 0x192449f8cc70bca 0x1804383865b0e2e 0x9fc23185f301da 0x13d40fe88f504fa)) (q (w 0x14942ad87c91032 0x11ac2808903009e 0x2340d6812b02d2 0xccc08281ba811b) (w 0x205c40883590c52 0xc9c37341058f92 0x1112095c6ab0d32 0x23429281051206))))) (q (q (q (q (w 0x2360ac85f5009e 0x4162f685e31735 0x2340b4c50b0a5d 0x2b6434c4183809e) (w 0x113c228827f0792 0x10d42da8d3511ea 0x20540c1853d0a0a 0xd043e48819102e)) (q (w 0x13c046850b0352 0x60c48181688307 0x13c046855b0a72 0x66603e88168307) (w 0x1f44434871f1079 0x6641a0807d09e2 0x2342ad85390306 0x1b1449f4183809e))) (q (q (w 0x9fc1e58707089e 0x118c57b82cb059e 0x7f447a84f51a6a 0x13c29287c9102a) (w 0x18f4282801f1206 0x13c28581a902d2 0x203c0b64199811a 0x9f436986b10d86)) (q (w 0x1a3c4dc81bb0e6e 0x1f24292840108c6 0x5b602788171032 0xd640b6863d0a09) (w 0x60c0cc88171022 0x13820b6c04f011a 0x5b4285892b03e2 0x6640d2808d009e)))) (q (q (q (w 0x5642fa804f0a4a 0x141178442809f 0x23627c831d0496 0x9f45e941598b22) (w 0x158c0c3858308ea 0x9419a834719d2 0x2a5c340803d0172 0x207c3d682e10132)) (q (w 0x118c341881909ca 0x19d452485f311f2 0x5b60ac8505009e 0x6340c1cae310f5) (w 0x238c60281c10b8a 0x6663de87b7137e 0x2ec39485030319 0x26454b8681018a))) (q (q (w 0x29242f9866f11f2 0x1c5c10d85150cea 0x4b4170819901da 0x292423187070d06) (w 0x1c5c10d85150cea 0x5b40ccc0a501da 0x56602781590a0a 0x16c41a584051661)) (q (w 0x270c1b98d3b01ca 0xfec3e88c21107a 0x19d45248257017e 0x1c5c10d851508f6) (w 0x85a05fc04f01da 0x26e417085810a92 0x1e9c3d88dd10382 0x109405f87bd0f6e))))))) (q (q (q (q (q (q (w 0x118c38386d30d06 0x1c5c10d85150b22 0x2fe027833301da 0x2643e889571079) (w 0x1c5c10d851500a6 0x364c11940e581da 0x141407287b70f62 0x86c28a80a5017e)) (q (w 0x3b438b81590666 0x19205fc591009e 0xba42678ac71106 0x1b4c272881f102e) (w 0x13c33a8a4908c6 0x3040a64065817e 0x306027812d04ae 0x30606088bf0191))) (q (q (w 0x1412072c0ef10b5 0x29407280c10332 0x2fc02785f30c26 0x19415480650436) (w 0x19605f825b017e 0x15c14e80870781 0x2b1c3a78187068e 0x207c40b86f1041a)) (q (w 0x118c383881d09ca 0x19402786751492 0x2e400a8422817f 0x138c0c38a011b4e) (w 0x2e406884408183 0x21f4044869c81cb 0x3be02780630846 0x5362d883470935)))) (q (q (q (w 0x15fc0e085c50305 0x1c1c28185ad031a 0x86c28a86751492 0x1a0c17080ed0e2e) (w 0x804419415988c6 0x1dd413e86c102db 0x5640b388b91086 0x2942318707025a)) (q (w 0x3942f9866f01de 0x2fc027821b00ca 0xdcc0a68d3a81df 0x3940778c211386) (w 0x19d452480ed0e2e 0x2fc10d8065009e 0x13c03180c081cb 0x30607280bf00ca))) (q (q (w 0x1c1c37881810381 0x394052806508c6 0x29406e80bf009e 0x292405f80e50182) (w 0x2032c04f0cea 0x4143d680018bea 0xb2c62c40bf80ca 0x376140877e8183)) (q (w 0x194072c5f50b21 0x536161840e81df 0x44c472849d1255 0x2fc0778065022a) (w 0x184c1dc898c80cb 0x2fe10d804f0be6 0xed401e83ad1021 0xe0c17f83470736))))) (q (q (q (q (w 0x52450e8ac71bb2 0x1c1c40e84e5103e 0x18342f9865b08c6 0x13c33a8a4901da) (w 0x240c03240ef80ca 0x31405d406581de 0xefa05dc0990d02 0x2fc50487c30582)) (q (w 0x2fe2928167026a 0x1fac44184ed0e89 0x14740bc8285089a 0x14bc19940c58d5e) (w 0x4032804f0a22 0xcbc37940018f5a 0x804155895c81df 0x20f40a282c312ae))) (q (q (w 0x184c032807d0fa2 0x1c5c10d85150be6 0x5b456b407d81da 0x1e9c3d8892b1ba2) (w 0x194292807d0f6e 0x13c23187070da6 0x1daa03ec27f04fa 0x53449588c51106)) (q (w 0x1f406285050176 0x1b4c341851104ae 0x17cc33788f908c6 0xa0402780a50436) (w 0x405f852502ce 0x405f85f500ca 0xa042e6400180ca 0x1c1c40b84010de2)))) (q (q (q (w 0x13c40f800108c6 0x73a03ec001020a 0x296161898d0172 0x15ec13386310eb1) (w 0x280c0a1803d00ae 0x7c4103818703d2 0x17cc337892b118a 0x141410d868f0d62)) (q (w 0x603e8001014a 0x1f400085f5017d 0x4a42a9400180ca 0x15fc167893e80af) (w 0x242447a827d00fb 0x14943e4881f03fa 0x118c383868300ca 0x1cf2032c04f0002))) (q (q (w 0x3b438b821b0a2a 0x86c30980f8814b 0x42f98065014a 0x307420585c68003) (w 0xcbc46340659322 0x1943c583cb115a 0xfbc1658ad90e42 0x108440c87c9102e)) (q (w 0x207c231868305c2 0x147a052c001009e 0x1baa05dc31b06fe 0x1c1c49f40bf8126) (w 0x23d4231827d059e 0x3072062c1fd09ea 0x9fc395878b05da 0x23d423183cb0792)))))) (q (q (q (q (q (w 0x15fc0fe870509ea 0xbdc16d847681f3 0xe8a082c51f0a3a 0x388c02183c70abe) (w 0x11b428e41358fc2 0x11c41fa8082828b 0x16e02d85c90982 0x80447985ef0d9d)) (q (w 0x24ac2f98613025a 0x9f439582c306b6 0x118c3418b4f04fe 0x221412c8ce68107) (w 0x23cc15585930dca 0x4b4041848517f6 0x3b430685f30c26 0x1cac161835b1256))) (q (q (w 0x118c3418b4f04fa 0x20e0278001014a 0x22b402d812b1a9d 0x354c3d087810ebe) (w 0x12bc25284b30b2a 0x12145fd88f3096e 0x24ac09681c11afe 0x1cac1ad868f0d62)) (q (w 0x230c13e82c308c6 0x169c027800111ca 0x246c05282c30106 0x16e02780a50002) (w 0x16e02d89030149 0x1e843cd878911e5 0x29400083fb0232 0x23ca041c04f00b6)))) (q (q (q (w 0x4b63df87a70f72 0xd6c3c0876911e5 0x20c0a6c2c311ca 0x29409684630e56) (w 0x532041c04f0002 0x29408984630e56 0x20c000804f00b6 0x62c0f989008003)) (q (w 0xb2c0fb8602809f 0xb745cd826104ca 0x17cc33784630d06 0x20e0b0890a80b7) (w 0x1ffa052c0a705f1 0x43fb880111d2 0x566000880c829b 0x6f433e81e108b1))) (q (q (w 0x42c88023014e 0x5b6000802282cf 0x5e628781a90299 0x5e40c0c00902cd) (w 0xa6471681d282f3 0x1eac0a684bd0586 0x2a3c40488030f8e 0x1fdc40384630e56)) (q (w 0x3b438b860d0002 0x8c0bc86751492 0xa820bcc1810002 0x367c1b1874d070e) (w 0x43fb8179029a 0x53600081790fa6 0x1fdc0a688830e69 0x1bc43ab414d8002))))) (q (q (q (q (w 0x240a6417990c6 0x59c004816d02ce 0x12841878cbc829b 0x1a0c161892b0382) (w 0x1f1c09c880908c6 0x4e618088011006 0x147409c83250ffd 0x43fb83010f56)) (q (w 0x53429281670726 0x240b681670012 0x5a43e9413982ce 0x604000814d0272) (w 0x5360008b390273 0x53209cc139001a 0x80a09cc1390aca 0x5642c885f7021e))) (q (q (w 0x13d457d8a32829b 0x208c0c88b3f0422 0x29c44685f30cb6 0x164405386790172) (w 0x5360ac814d0272 0x4e400089030fed 0x1fc209cc14d0012 0x24cc4bd814d85da)) (q (w 0x1c3c38483cb0792 0x5320b3c59b08d2 0x536369872b15b6 0xba203ec23b00f9) (w 0x14c4004169821a 0x14e09c80010f56 0x4ac304864f19f5 0x102425982050402)))) (q (q (q (w 0x24ac69a8939128a 0x1a4c33a88ad0e6e 0x1ec43db82c30786 0xccc00d87a70f72) (w 0x4ae029855b0272 0x1eac400808f0081 0xc8a020c1390002 0x26e44e889390da6)) (q (w 0x11ec2ad869308c6 0x30a43de81390f62 0x4e400d87b7062a 0xcca047c12b0082) (w 0x4ae09c808f1206 0x10400d89030f59 0x23e09c808f0256 0x26e4463865301dd))) (q (q (w 0x8141e187b90f4e 0x30141618c370e1a 0x1ec41e187bf0666 0x4e4047801b0f6e) (w 0x4e400d405380a6 0x1eb200dc0530082 0x14c047801b025a 0x6c05281588037)) (q (w 0x14e69a87fe8083 0x1754047c16d0035 0x2be40858d66814b 0x1e7c085834281df) (w 0x3bc69a8d7901ce 0x1c1c36988ad0e6e 0x4ae34786b108c6 0x1fa40e0810d1acd))))))))) (q (q (q (q (q (q (q (q (w 0x6c09c83c306b2 0x27c2aa8812825b 0x1a0c09688ad0256 0x141400d813908c6) (w 0x23c020855b014a 0x22b407787368083 0x29400d812d0272 0x1bcc1028652813f)) (q (w 0xc5c228812b1b96 0xf0c24589b91296 0x1b4c383860d013e 0x14141ba846301da) (w 0x4e40208511014a 0x10c2020c08f0036 0x1a0c5a7809f84f6 0x104400881708c6))) (q (q (w 0x37f2020c01b0002 0x2ac00b814b01a2 0x9ec01e8277123e 0x7f427a88f5162a) (w 0x23c05580410be6 0x1f6c0dd40178036 0x2042052c3c303fa 0x104055c1391206)) (q (w 0x152c339828681a3 0x2e3c31281bb0eaa 0x8ec56d83c31372 0x1c1c26584f511ea) (w 0x344077c1fd08c6 0x17cc499865b00ae 0x400b85050d1e 0x7f458a40178082)))) (q (q (q (w 0x5c00f40d1807a 0x5a44ea40178082 0x5c408894b0116 0x4e423186d30036) (w 0x9e411481ec8083 0x6f4053805d0862 0x5e00b808f0036 0x6e00b89030081)) (q (w 0x24cc32d805701dd 0x2ac000868f0be6 0x7c00b801b0a0a 0x9b44244017802e) (w 0x7e0f8882c8037 0x4e43a98c951afd 0x22e2fa80168083 0x2ce2047c0e5002d))) (q (q (w 0x230a000c0170002 0x5c0878dfd013e 0x23a000c08f0002 0x244204fc017022a) (w 0x14ac0ee40ab8a56 0x1d3c5bd80431bce 0x39609c8811103a 0x379c0ee80ab135d)) (q (w 0x43c3a380410086 0x23c00b80e50582 0x24e426981fd13a2 0x404f869312a6) (w 0x408782748003 0x22c00b859102da 0x5e4c587b48003 0x10641e89b50f25))))) (q (q (q (q (w 0x1d4a045c29b0001 0x12c409882bb1afe 0x7a2047c00109a2 0x3c04fc2bb1676) (w 0x40d184d10962 0x3962c5800a8157 0x2ac1f280d303e2 0x2482077c0010346)) (q (w 0x140c444412b83e2 0x4e61348000825b 0x15720a5c20d1111 0x1e7a0acc86d1842) (w 0x5a610688430c52 0xcd20b6c8b50001 0x17a41394181868e 0x94c3af88b719fe))) (q (q (w 0x60e23187070da6 0x26429d81171b1d 0x1efc404808d0a0a 0x22dc56a8d78822f) (w 0x60c08b89b30f42 0x159a08bc4630e56 0x2a5c2bf803d0302 0x17cc47c820d100e)) (q (w 0x60628286930dfe 0x1d020c1c20d0f79 0x60410680b91c1a 0x60c0c3808d0a0a) (w 0x61c2fb80ef022e 0x5660ac886e822f 0x45e0c380ef022e 0x20c0c22b0001)))) (q (q (q (w 0x684000418385a6 0x6460d18000831b 0x2069c0d30001 0xabc00040d581aa) (w 0x33e06780008333 0x20cfc2b10001 0xadc00041a1856a 0x69615980008347)) (q (w 0x66a0d6c2b90001 0x22c110419b8116 0x65e0458196836b 0x20e0c22d0001) (w 0xab4000419d833a 0x73e3658000838f 0x20e9c2ef0001 0xe7400041e1876e))) (q (q (w 0x7ce3ca800083d7 0x2100c08b0d91 0xfb4000420388e6 0x86e2038000840b) (w 0x2110c8dd0001 0xff40004229882a 0x8b611e80008457 0x2119c08b17a5)) (q (w 0x202c000423d8fe6 0x95e0458cc68497 0x34aa12dc8210001 0x22c06642698116) (w 0x9b66bd8000819b 0x2138c45f0001 0x1074000424d849a 0x9d6243800084e7)))))) (q (q (q (q (q (w 0x2142cc670001 0x2144000428790fe 0xa6e20680008533 0x2150ca130001) (w 0x272400042a3887a 0xaae21f80008553 0x2156c4b50001 0xe0400042af911e)) (q (w 0xace25c80008563 0x215ac2d50001 0x19c00040e181c2 0x9ae135800080cf) (w 0x20dfc1bf0001 0x16f400042b79586 0xaf626d80008573 0x2160c5230001))) (q (q (w 0x91c000406b80d6 0xb0e4838000848f 0x200ec01d0001 0xb1400042d38a52) (w 0x6e60dc8000858b 0x20d5c1ab0001 0xb340004245848a 0xb565298000859b)) (q (w 0x216cc08b1199 0x40c000406d80da 0xb6e20880008207 0x216ec3ff0001) (w 0x7d400042e991e2 0x3a6074800083eb 0x2177c9930001 0x22c2a042f189a2)))) (q (q (q (w 0xbe604585b485ef 0x1f7a000c6390001 0x22c04d42fd8116 0x89604582248137) (w 0x302023c08b008d 0x22c02d40c18116 0xa14181866a80b7 0x35e42c087a1042e)) (q (w 0x26e44a583c3093e 0x221443c82e10d1a 0x21bc3eb87bf108a 0x1b4c341847b1012) (w 0x1b0c349893908c6 0x22e08b80ef0d1e 0x252c1a3849f0509 0x5a42bf89290ace))) (q (q (w 0x1a4c37f84630da6 0x3bc045815902d3 0x502045c117030e 0x35fc3a641178716) (w 0x6bc0d888b68607 0x1ec54785b0861f 0x80203cc09300f2 0x5b2013c027061e)) (q (w 0x88408b420181a6 0x2e401e8221848a 0x31a2187c681152e 0x2004404878d096e) (w 0x8040468505061e 0x17cc47c84630e56 0x80607785f70116 0x2b1c44183470539))))) (q (q (q (q (w 0x1efc37885030e92 0x1c1c10087bd0f6e 0x22c34986ff08c6 0x18a4422420181de) (w 0x9c0b443238f42 0x21c2c540278646 0xf406980270f32 0x1e42f988f901fa)) (q (w 0x1c5c0b680b90e82 0xa443db402781da 0x8040b680d3004e 0x2232013c0ef0116) (w 0x2f4439b408b937a 0xc4c00c8d8d000a 0x5a619a835d0396 0x159a090c0d30241))) (q (q (w 0x5a41a3886f1842 0x48434986ff066a 0x5f4105881b030e 0x50403084c902a6) (w 0x3bc28685f703e6 0x89a090c19d004e 0x1d820a9c5970332 0x11ec40687c30132)) (q (w 0x82c26b41698a0a 0x4840a981688403 0x5a6077850d004e 0x1f4441e809b0d01) (w 0x26e3db886d10d2 0x39e44280e71089 0x159c296839b1085 0xbdc073857f058a)))) (q (q (q (w 0x2e41b383df154a 0x2643408a97086e 0x1cac38386d308f6 0x24e42f988f908c6) (w 0x1e2a073c6930dfe 0x11bc1f7894b08a2 0x1f1c40187fb1012 0x252c2a4878a8627)) (q (w 0x1ef43df8dd107de 0x39c3d387b90f62 0x118c38386d30626 0x39c04d880081cf) (w 0x14140c385f311f2 0x7cc0a0816502a6 0x4840b4850d033a 0xea04dc02701de))) (q (q (w 0x18411040e787ee 0x5a604d81388243 0x1bc408b826d0e99 0x24f208bc80900c2) (w 0x1841148c05010e 0xc3c08b88008453 0x17cc38388f90452 0x7cc046850508c6)) (q (w 0x9c077850d02d2 0xf41e9408d8136 0x29dc07882e2822f 0x3c61fb81a10fb2) (w 0x113418689b90081 0x2e406987c111a2 0x47c073881b01e2 0x26c01380ef0a1a))))))) (q (q (q (q (q (q (w 0x45c1334041811a 0x19bc47c8099152e 0x1ee41f787be81e3 0xfbc40441178f4e) (w 0x45c07887c71006 0x6b415d82110446 0x6dc3c640f18342 0xa4208fc7c71006)) (q (w 0x2e4069811f0d02 0x118c341850501e2 0x20f2078c5f311f2 0x1edc43687d10006) (w 0x141423d80f11002 0x3bc04d808d0082 0xcc00e4003804e 0x84409685b0804f))) (q (q (w 0x221c1b384eb07be 0xdc2019c0ed0e2e 0x224050874113de 0x2e40cc84eb04f2) (w 0xce0de888d0066 0xf0c1f889ef1159 0xad40e081530083 0x9c439850d0066)) (q (w 0x9da019c00301de 0x221c15d80ad1bee 0x3f41dd408d8342 0x17cc47c803d0262) (w 0x30d40f7409b83de 0x23405c809b04f6 0xfc44f1408d837a 0x104436884d1c02)))) (q (q (q (w 0x165c1ef868f0d86 0x23415a81c1039e 0xc2868033004e 0x544033403381de) (w 0x6740fa4041851e 0x3c60018033011b 0xfc420d87e91919 0xa8c0fa81bd09d6)) (q (w 0xcc07880090082 0x9ec188412d8006 0x9ac0d082bb1186 0x6f413d809a82a3) (w 0x3c40a880b90622 0xc019812d04d6 0x5460de841a825b 0x2e431a875903ea))) (q (q (w 0x5443ac4153835a 0x8ac16280b90c6a 0x1a4c39586ff02a6 0x20f443789c308c6) (w 0x104077812d0f6e 0xc01980f10012 0x6f415c81e6825b 0x8f442382d7038a)) (q (w 0x10407882a3025a 0xc077850d0066 0x1e9c3dc81b68007 0x2222019c6810016) (w 0xcc08f40419776 0x258c4af85f311f2 0x2fe429340338be6 0x83440340f180c2))))) (q (q (q (q (w 0x4b60a5888c823f 0x14a0a5c317107d 0x6446f540539646 0x7945fc4151830e) (w 0xc0a0a9c3e508b2 0x35020b4c4f10132 0x1a3c3a086cd175a 0x1f3c35b41b78a0a)) (q (w 0xbfc0f88aa507ce 0x942288a0101e2 0x26454b8377007a 0x18542f988f908c6) (w 0x13b20f2c0ed0e2e 0x186c303896b0eaa 0xa46a080950f8e 0x6dc07d868101fa))) (q (q (w 0x1b4c2f988f90a0a 0x3b438b861508c6 0x252c1d483a08053 0x17cc47c83c31372) (w 0x1a3c35884630da6 0x1c1c0a586930dfe 0x129c0c741b788c6 0xf346bc8268831f)) (q (w 0x3f4278875700ee 0xd1c14e803d1106 0x8345638187005e 0x23e443088630a06) (w 0xb0434986ff0be6 0x22427c402f8a1e 0x2802111c4f100ef 0xb04111803d063a)))) (q (q (q (w 0x197435242238a1e 0x113c11c81b5069a 0x33f456385ab08a2 0x30c4048a8f098a) (w 0xa445983e703ca 0xbc11185050c2a 0x1c5c34986ff0726 0xa628782c101da)) (q (w 0xed42b1888317fd 0x1efc6028305137e 0x118c36987bd1baa 0x143c16086930dfe) (w 0x3502014c0030052 0xf427c829d0bba 0x269447c808901fa 0x64433a85f30e82))) (q (q (w 0x220c15e8584805f 0x341c6ea87af076a 0x64409080b9005e 0x7e458d402f8006) (w 0x4863ad84f9000a 0x118c383820102f1 0x49c26583e082f3 0xbdc0f88aa506da)) (q (w 0xebc07882ff06d2 0x26454b803d1402 0x118c38385f311f2 0xf242bf82ec81e3) (w 0x3c20dac8031012 0x11440da8681018e 0x34d457b84a5076a 0x17cc4bd88f902f2)))))) (q (q (q (q (q (w 0x50409085050cea 0x3c628681f3033a 0xf241e5897b05d9 0x37546028675183a) (w 0x54c07887b91a0e 0x17dc0018029005e 0x1a9432481968053 0x372c2578ae3035e)) (q (w 0x252c016820d0afe 0x217443088630b02 0x1b4c2f988f91076 0x1a3c35884630e0e) (w 0xbe6a78928805b 0x152c33140f18786 0x6c412085c30466 0x21146b588d50a06))) (q (q (w 0x6dc1e488431a9e 0x1c1c28782c10296 0x1a4c46f84630e56 0x54e06384a51a6a) (w 0x186a0bcc425104a 0x30c0638483072a 0x141424a83e7152e 0xcac078812902f2)) (q (w 0xb469a84a5079a 0x23e436986cd01ea 0x17cc231868f00a6 0x30e28783150582) (w 0x252c10b832f10ad 0x20ec3e788610b02 0xb8434988df0da6 0x1c1c0a585f31156)))) (q (q (q (w 0x2e404740c788c6 0x31c69a88250786 0x140423186d301ea 0x1122047c4250582) (w 0x14a063c2f5057a 0x23e0018029011e 0x23c28283390001 0x23e014800300a6)) (q (w 0x3fc05c803d05e1 0x152c10b40f181f6 0x16042bf86c115c6 0x218443189b91296) (w 0x1094369883b0f9e 0x3d623187070296 0x3fe1e48d4f05d9 0x34d4252832b0786))) (q (q (w 0x1b4c0a580f5199e 0x3d6231872b0e0e 0x3fa0bcc8e11075 0x52c0db8d35094a) (w 0x5e4231872b0e0e 0x1a0404c843708a2 0x17cc47c80f50a0a 0x30c18a808f00a6)) (q (w 0x1122014c0030052 0x2243f5825d140e 0x407882b10a0a 0x1a4c45588f911be) (w 0x200416085010be6 0x6014886d0f6e 0xf452f847f01f9 0xd1c1aa829d0182))))) (q (q (q (q (w 0x21a40ac8373030e 0x183c340408f90de 0xb3c16585050266 0x17dc04783ef0242) (w 0x216c3e888690f6e 0x1cac47c886f0a1a 0xb8434986ff08c6 0xc00085f31156)) (q (w 0xfba047c0291002 0xbf44e18deb0182 0x20f464c82e70c3a 0x23e437f82e1011e) (w 0x21bc2f986931156 0x21a43db88010002 0xc014885b0fa2 0xa628782048003))) (q (q (w 0x252a047c0270001 0xb0a060c8451aa6 0x2e40d140c389d6 0x1a9a07ac1870576) (w 0x2bbc18383bd0202 0x218c42288550786 0x17cc47c87d7110a 0x1b3436186b10da6)) (q (w 0x118c383814b0d1e 0x2094571815281ff 0x1c1c2128d4f005e 0x1bfc281841908c6) (w 0x1b4c060802d0d26 0x6dc06440c188c6 0xc5401680c11086 0x35ac07a8c0c8183)))) (q (q (q (w 0x22c46ff802f0422 0xea42fc40c99072 0xb9c4a584e90c3a 0x52c06489b9069e) (w 0x1cac36686ff0e2e 0xb447c86d30e0e 0x1a4c07680c101fe 0xc542f984630d1e)) (q (w 0x143c160808f0006 0xb9c28182fc805b 0x187434986110dfe 0x21bc64c883d0d1e) (w 0xb43db886d10b6 0xc28782c1011e 0x21e01e8086805b 0x12b43da80fd05be))) (q (q (w 0x1b7c36a88ab11f2 0x2e415d89d51296 0xa6c11e80e90016 0x23e0e082b50322) (w 0xaec4ea821314e5 0xa1c11e80e90172 0x14340e783df011a 0xb415a8003011e)) (q (w 0x2f5a047c0010bee 0x1a1431782df010e 0x2c05c82bb095a 0x64414d823d01d2) (w 0x143406140878382 0x23c3db885b010e 0x401681c10006 0xe02e82f08003)))))))) (q (q (q (q (q (q (w 0x10a41088d310349 0x17426381091a52 0x174084402d901a 0x316c2254087814e) (w 0x108c0028497093e 0x2be2047c00101aa 0x14145528dd711b6 0xbbc1ef80890183)) (q (w 0x3bc02e84c706ce 0x406a806d011e 0x9bc2d18778811f 0x406a8423098e) (w 0xbbc1ef85128187 0x20f4183805d06ce 0x200443680c301de 0x1b428280d5011e))) (q (q (w 0x541e2408f8002 0x56031842305e2 0xb1a061c7e90e6d 0x131c6488ddf15ee) (w 0x141400a84630da6 0x326047800100da 0x111c1da89d50e6d 0xd4a031c063057a)) (q (w 0xed44308863032a 0x1b428287371732 0x275442584e3030e 0x18c28684e30332) (w 0x33c05c808f00da 0x3072031c0010192 0x1b44ea8737057e 0x406480cf011e)))) (q (q (q (w 0x27545cc406380c6 0x18c42d806d0a0a 0x23c00a80cf0172 0x6641ab40c98002) (w 0x2e433a884f116e 0x1e6406489d505a2 0x216c0008015019e 0x116a00ac08f00c6)) (q (w 0x24404b832b067a 0xe6437086b10d9a 0x21bc34789c3154a 0x200401483e7139a) (w 0xc1c42d87d110d2 0xfba014c86d107a 0xc0d0886f0576 0xa40a887d110d2))) (q (q (w 0x54000806d0a0a 0xbaa001c08f00c6 0x33c4ea824312be 0x1b3439580030172) (w 0x540a8868f08c6 0x4047806310b6 0x7c402e82708007 0x9ec4618b9b0576)) (q (w 0xa60e283e4802b 0xc218808d0029 0x4b2000c0010bee 0x5b4001c1870322) (w 0x73439681ca802b 0x12ec1fa849680c7 0x307c0308062811b 0x2c6a031c001011a))))) (q (q (q (q (w 0x41fb87d90986 0x25e12885ba811f 0x2ac286808d034a 0xbb2064c0150002) (w 0xdbc1958499093e 0x15fc2b3859d068e 0x1bfc4468bef0996 0x1a4c383872b0d86)) (q (w 0x11540f884630d1e 0xf7c06481810282 0x2ac0ce818706ce 0x54031808f0a0a) (w 0x1efa00ac1ab059a 0x218a031c7bd041a 0x6aa055c861041a 0x8b449240c98006))) (q (q (w 0x184454b8b3881d3 0x179c077c5050d1e 0x36b4240808a81eb 0x49c03f86070d72) (w 0x2a5c17b8aa5004a 0x18442f980990d02 0x1a4c37f868f0d86 0xc742828b390f86)) (q (w 0x40308a0105fe 0x64400a81870192 0x3fe04c82f68117 0x25a074c0e90ffd) (w 0x4409e4097838e 0x41378455054a 0x9cc0d2821101d2 0x61c01d83f3012e)))) (q (q (q (w 0x644286808b06d6 0xd42080c0150192 0x212c10880f50b32 0x6442f9866f0a1a) (w 0x408080e90a0a 0x22c1b581870192 0x34b2074c191002a 0x1efc3d887b5180a)) (q (w 0x2dc08c89c681eb 0x5ec3dd84670146 0x25c13981a502fa 0xee0f8803b07e6) (w 0xb7c5cd827d16c9 0x5e4093860f05c2 0x26434080ff0996 0x7c459c803b0a0a))) (q (q (w 0x184404580f501d2 0x1a3c2f986830e0e 0x32400a800108c6 0x6ac0c8850d030e) (w 0xee08f8808802b 0x22e3af820d0eb9 0x3f2001c0030271 0x43a0880d0cda)) (q (w 0xc34786110172 0x2ce2001c7c3002a 0x1dc28280b90d02 0x184405c80010e82) (w 0x1de00a87c30d1e 0x28e64e8d010e81 0x1a042eb40b78a0a 0x1a0c3dd40c981fa)))))) (q (q (q (w 0x1f0c1e780f10c5a 0xb4c0638b3908ce 0x31e00082ad03e2 0x31c59c80d70f85) (w 0x31e00a80b90002 0x39c28280b90145 0xc03b80c70a1a 0xe3e18001002a)) (q (w 0x2ce41e7811901b1 0x5405c80010e82 0x502001c7c30006 0x1ec200ac19d0402) (w 0x203bc7bd0592 0x61c0d040a38bea 0x17d400140c78576 0x2b043d240038002))) (w 0x118c341810f0db6 0x42fa80030002 0x7 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15436873774),(1,15436529710),(2,14161666199),(3,1288072927291629590),(4,16711803063),(5,1277980),(6,129207717257262),(10,98967523303470),(11,109416420733222023143743518),(13,846825948758500386922409156630),(14,14362992823),(15,100617193570454),(16,12148154512),(17,12215115830),(19,13893034030),(20,103915460050990),(22,1116992773817581614),(23,8634112167667781189674),(24,581898014790398284340425842719),(25,67706561224916572930703386),(28,1049437680767713326),(29,8634112154473641459754),(32,1117021365884313699),(35,130870426294833415283007510),(38,8486511180284925698087),(39,11142315362309238022189),(40,87421510402193),(41,981897980679036982),(42,1058466322848465041),(43,20267261987),(44,15503999127),(45,282280554168840128482819489826),(46,10671480878),(48,13892706350),(49,8634112141279501828126),(50,13724891060027809038388),(51,136901547188390),(52,1058466323385409650),(53,136904835522726),(54,14429708334),(56,481938492549890065),(57,1058470168789909645),(58,71032915316054894205812850),(59,579425459663930109548259336222),(60,916146359717950851494646571027),(62,111225123467178358839050274),(64,1040445319886348313),(65,127558852665390),(67,100615985512494),(69,8634112133582920433680),(70,1013430326977052786),(71,8486488680432623566894),(75,9150602990636640854130),(77,6272640669464568119322),(79,103915258691630),(81,16711991342),(82,1116948789191106607),(85,8634112174264851054634),(87,1040449725315358862),(90,127003324194862),(91,68009973487628028165218330),(93,1121523315238363278),(94,136351656902703),(95,3367548648061371598905736111466753174546931735),(96,38219848680849971659257556514355429398),(97,1008919575893123164),(98,486444838540402722),(99,10335264811),(100,86445796980738657184112666),(101,136354945843246),(102,34457706651298199509360650),(103,10671595675),(104,1950159254032867375),(105,14698127515),(106,14698143899),(109,75264155662188648540119154),(110,1035911484024496183),(112,16711606441),(113,12214599734),(114,1278000),(117,995415378846400626),(118,420),(119,1013427576116600846),(122,8634058124475138129950),(124,34458333912661998065541154),(125,157232243359766),(126,157232243359758),(129,9150625492140089565230),(130,1121523315238363295),(131,69520835506133846121111594),(139,1053929181874192414),(145,100617260679225),(149,136351657107608),(151,1657522581810946093),(152,9731956782),(153,14905419600110310195234),(154,111233499189733038693408785),(159,1441238752646520862),(160,12081004712),(162,1121523315238363289),(163,255045873156951779398740230154),(166,1020097050741959496664846237744),(167,411078048925822023393198867443441444667426),(168,8265123243001819955246),(170,127004935774254),(171,458769),(173,127008761258153),(174,127558852731063),(175,127005875298350),(176,15503515694),(179,34458370824166196080508976),(180,6715263409009400733710),(181,127008761372718),(182,100066967896179),(183,1360166255457517582),(184,450385803542257681),(185,1013396787844857884),(186,127006882013353),(187,16644907145),(191,1058472921126330575),(192,12148170866),(193,12685058205),(194,1950106471165779999),(196,986405979695562867),(198,15772000427),(199,981897978934206552),(200,15771983918),(204,12013887643),(205,1342130966025822218),(206,11611234350),(207,12617924778),(208,12617859226),(210,12617924762),(211,128654404575279),(212,129207784661199),(213,136350851612718),(214,11946770586),(218,63143076334275390718630206413952581686),(220,8523418179786486661166),(221,3763572684186370572322),(222,12282290222),(223,100615649935474),(224,12282388594),(225,1058470170803470504),(227,12685041835),(228,11141234744),(229,14228750536),(230,123709286916303),(233,12349530226),(236,69823103471688896651452438),(240,1022413883913125934),(241,193140409412957761349448032266),(243,792727004046802990),(244,96768433111086),(245,129207784259738),(246,833264898251276334),(247,93469629595694),(249,136904365744242),(250,16711606444),(255,1058472921126355058),(256,11342585902),(257,120409141100703),(260,97318390079534),(261,97318121644078),(268,1008926177124139038),(269,129203757498414),(271,2332742053813524014039424399884310),(272,93468824289326),(274,262474420197709230964178378775),(275,8634062633025789968498),(277,100617327837352),(279,136903762043084),(280,100067639189619),(283,871579307606798969215568437287),(287,8634085119683684270110),(290,12148097178),(291,12282224686),(292,1013430327111262322),(293,101167352037490),(294,136354609946738),(295,436897547668619311),(297,128652524994609),(298,127558852730926),(299,91284894117780385517895718),(301,136903292002418),(311,11812397102),(313,846769099258085422),(314,128654807089199),(322,120960977551517),(324,127008761372879),(326,12282306713),(329,14832836817),(330,67706561197888378164084783),(331,136903627808882),(332,846776797584769139),(335,65894390196743839915696154),(336,120960977617055),(339,247615512838131851835461591067),(340,968375087236636827),(341,1058466322848481437),(343,103366375194738),(345,824257148502597678),(346,12281856078),(347,120409141166239),(348,12282093682),(353,1017933376915955826),(354,14021155919491226230882),(355,981897974974726225),(362,120408470012063),(364,1342132619454013450),(365,8523359626942741372974),(366,16711606453),(368,21475287081),(370,1008919572671488031),(372,129208119345198),(375,120407194779790),(377,4543799555341497610360748660867119),(378,14497276047),(379,130870426222775820641099798),(380,4206249492763375951903),(381,15975330754186642186254),(384,119309226369078),(388,8523382168583600185458),(389,1468229558850879559),(392,101167351906350),(406,118211392749710),(408,7464798344880688735215373943234639),(411,127008157278374),(412,287),(413,127007083249801),(420,13356496664934795034666),(435,1053962723422486682),(444,127558852591662),(445,86446830142529673938944026),(446,12987516754064487088144),(449,166029410222094),(450,1040449725315334286),(452,50583642456090),(454,1058470171944501402),(455,103915862712367),(463,118207567044679),(466,74961001586313289639059536),(468,1630431714076123171),(472,986403230916870298),(488,126454307012669),(492,123159329751184),(493,2028453909628634261218054658916386),(496,247615514129579597174357114890),(497,91268994965550),(498,11812552750),(500,100948589850123809736286222),(503,513469188103700514),(505,118211795902578),(506,120410819158130),(507,120410953375858),(521,986406526230118514),(527,69823546725036846612226079),(529,932332544376094766),(531,1058459725644046478),(533,8080619713538147344415),(534,15503999119),(535,8080367521303252688919),(540,1540278906820018198),(541,1040449723436286066),(555,1117019716348993582),(556,113810863341614),(558,569514684466311547505743290383),(561,413),(562,1121523315909517519),(572,118211460325521),(574,1121523315976249390),(577,1558296054712647754),(580,127005405356078),(582,1058466322848104590),(585,1040450275608231982),(596,579421831557859770564293869599),(597,360331405596942367),(607,127007485935662),(610,1008906378196746294),(613,24696889392),(614,3023201),(617,9664167983),(622,9664135215),(623,202317388120111),(624,127008761053230),(627,30239791308823),(629,118209782366254),(631,193520556802128),(632,2080555022),(633,3579082707306444627982),(634,458799),(635,1771099121151404851214),(637,247724369865023502),(638,30790016876566),(642,1753174),(643,194621209362531),(644,194621209395299),(645,129208120270962),(646,15705358563),(647,15436898419),(648,15705333875),(654,127008090284239),(655,1121523315238363340),(659,113811265994798),(663,127008761307182),(669,8080110801832988893206),(670,1058472920455176306),(678,1117019165250994223),(683,8265123213313194074199),(688,3691372569),(693,109412078534798),(695,127005002817582),(698,819698566112337951),(700,851274341038809102),(709,393245),(710,15906717868),(720,120410952818802),(722,3154452505),(724,7261870192064704909931283600498710),(727,63779392602162),(729,1121523314097201198),(731,124808731189362),(732,134155586912370),(733,134155586650226),(741,14943150779228225789974),(743,981902930159517811),(750,1558357078010716186),(751,963870386419859479),(761,432),(767,218255339962378),(768,14315123789751604543522),(773,202317320814640),(774,3449191),(775,1824007879146070043),(776,3514655),(778,1666451723256750181),(782,50032745373715),(783,8486511197880870289497),(786,1585320400987488281),(790,3383583),(797,1020173817310130576035485679650),(798,129208120172658),(804,3186987),(806,164379270201354),(807,3350827),(808,270242369075757094),(813,3547439),(815,8264961083723387428887),(819,136353266655263),(820,3449143),(823,3547447),(826,416),(828,113810125045910),(829,129207784546474),(832,1288077325875011610),(837,57179973812272),(839,428),(841,424),(842,3318087),(843,1824012830304206920),(844,1837523629186318408),(845,32342455257719094366240786),(849,968389379277144214),(852,1010265470147019751397685649430),(856,3514703),(861,97024377391585950889074710),(862,7600878300365559554063),(865,3514711),(870,3514715),(872,1824012831176761416),(884,927828394320977935),(885,50180385232885341968731617219062284306),(886,3800421135786149535761),(889,1837523630058872904),(892,14942074387581001416719),(893,58830046593071),(894,1058469622188712090),(895,3481963),(898,7181303856),(905,247724370334785558),(907,3449203),(909,1017933926604423282),(913,8265105228602035347534),(914,1013409981984587792),(915,124259109585010),(923,6510313552),(925,8670983144970466771151),(927,175925551816729),(928,2080587798),(933,486442091975933969),(938,15052993577442018517068),(965,30226724577590380878692386),(977,129208187412594),(980,16644177980),(989,1441288232415461424),(994,11807033223588974157872),(1004,990912328974418034),(1006,30226244885683268952932362),(1012,123159127916625),(1014,517972787999858726),(1018,8264961083726608728111),(1020,3689565013364829315086),(1042,968327252305764378),(1047,58829979639850),(1051,106691393146004389497135118),(1056,1044962120432017454),(1061,1017933376915914866),(1074,136354945687598),(1077,2028369720335754596056372753874959),(1083,990912328974811250),(1091,8634062632476034154611),(1093,1058473471284396146),(1096,450385803542257678),(1101,113813011112078),(1103,3383655),(1104,176473696845846),(1105,1117015867520688157),(1107,17614299410440977953203345825040949275),(1109,3547457),(1110,6510280784),(1111,50029859618835),(1115,491568),(1117,3383599),(1118,1585320401054597151),(1120,15975704552955713871886),(1121,491576),(1124,517972787932479526),(1128,1121516718168154226),(1129,12617969311018801094687),(1132,711647912471961630),(1135,3481959),(1146,491567),(1148,3547423),(1149,124806650757288),(1152,11142297321521979711530),(1156,21475295279),(1159,9150593986733705797712),(1168,136351656902704),(1169,43433863667734),(1174,26391433527334),(1176,69518990660566599514447894),(1177,3514721),(1178,69521277926230652866912298),(1179,463901001410535438),(1181,8486322008206566809616),(1183,911156513674562002119505051682),(1189,193520556802127),(1192,255041945181199821217651351566),(1193,3481903),(1198,2028377149487147582856308617043978),(1199,123155772080189),(1200,450403396600741919),(1202,2629943),(1203,522480784801194034),(1207,3449175),(1208,43432789852177),(1210,436899197472727065),(1216,1121496924475826326),(1224,7785504860),(1232,3383631),(1238,981902930159788147),(1241,128653330300989),(1243,3758481425),(1244,6510280783),(1247,8633787858466026315806),(1253,176478126571600),(1256,3481969),(1257,233653200879664),(1258,123159933321309),(1261,3383659),(1262,127007553347726),(1267,8486484158686758821927),(1271,1117015867252736089),(1284,136349642858551),(1305,166029410254886),(1309,247725470450393110),(1316,3416427),(1319,11031603344631304355874),(1329,113810661957786),(1331,12618090908207934595091),(1343,53332153073689),(1346,1288072926217814033),(1348,1914056233065988110),(1351,8634112154473641828406),(1356,8486186851289478258712),(1357,1288055334031769617),(1360,463901001343246358),(1362,47834259308566),(1363,6715263390866586460175),(1372,53332421525578),(1376,21475295261),(1379,199018786078794),(1384,1040449725517127830),(1387,193520556769359),(1388,1842027227269890082),(1389,226505905512496),(1401,176478126571608),(1403,6510305368),(1407,8634085116382599127127),(1421,14497276114),(1426,13960339658),(1429,118211594543306),(1436,15100985398),(1441,129207784538314),(1443,1548336),(1448,21475221533),(1462,127008090284182),(1478,127008761258150),(1479,6979977264),(1484,517964540790104090),(1493,127008090284191),(1496,262473514573395310948597170186),(1497,136354541535248),(1504,119857237205085),(1518,129758144053347),(1526,118761685901393),(1531,129207314809039),(1538,128653464543262),(1550,6510313560),(1552,128657893728352),(1556,1058472916629209118),(1557,47832447049742),(1560,108202698242195238399959087),(1577,10402127894),(1579,1515568),(1582,7859263338288086687922),(1597,85771571142672),(1606,963856092365594704),(1608,12987489696179685089360),(1609,8486430115490425069607),(1612,8265123242997524987979),(1618,69518842685763405895426071),(1623,1117019163639275559),(1626,21475328047),(1628,47832447049754),(1629,8265069173412978876431),(1634,100617260679327),(1636,43433863667738),(1639,193520556793944),(1642,127007553347729),(1644,202317321011248),(1652,58830449360938),(1666,101167352037399),(1667,1008926173902381086),(1673,936862535503691847),(1675,113260167282749),(1676,108202661326189092844003375),(1684,136351656902713),(1689,463901001410535466),(1690,6510305360),(1692,486442092244623407),(1694,981863890114289680),(1695,436899746691874863),(1697,12175256457150223441930),(1698,1468229559589126215),(1703,128656685768782),(1705,1053962166686457949),(1706,936862535504150543),(1707,4026982425),(1710,108203104088588605979025455),(1715,927827291655610446),(1719,8043600154838469697559),(1737,927828391167139870),(1755,1058466322848489614),(1758,391843407506825241),(1762,1396146123604959254),(1765,58830382293040),(1771,8080367511959618904086),(1772,202317320814639),(1781,8634085152673193787434),(1788,86871082672158),(1789,927825091356975152),(1791,981897974974750798),(1794,13577857593819712462896),(1799,8486186877130685997079),(1808,981868287690743863),(1814,1612345298024603689)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2564117 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x35e001800d0001 0x16c2013c0270005 0x13ac1ef82110082 0x23c076871706ce) (w 0x221c12640418006 0x9c020850d0006 0x48c461404181ae 0x2c08d808a811f)) (q (w 0xc4413d8ac102ae 0x17cc4558001015a 0x22e0c3800301ae 0x7041578727012d) (w 0x35c28680030116 0xaec0de808e8117 0x2162047c003034a 0x9ec18880890036))) (q (q (w 0x1b0c28682c31186 0x24d200dc0030d1e 0x4cc307837b0afe 0x1dc00d82cb059e) (w 0x1bfc1d4868f0c22 0x3b438b86150d26 0x35c28680030586 0x23c1158165051a)) (q (w 0x22c16180ab005e 0x9c2868187033a 0x6e020800301ae 0x9e10582090455) (w 0x42fa801b0355 0x1d0404482788003 0x40cc80b9037a 0x35c001818700c6)))) (q (q (q (w 0x35c2868003049a 0x9ec68287408037 0x6c05c81bd0136 0x28c00187c30002) (w 0x404380028003 0x6f40cc8cc48037 0x6e00180010036 0x29c02e801f03cd)) (q (w 0x400181bd0036 0x22dc01e83e28003 0x1d4c41787568007 0x2d43d4401b84a6) (w 0x40d282bb116e 0x1d7c162801a803f 0x144406580008037 0x5d4137402f8322))) (q (q (w 0x21ca020c43b0642 0x18e3f48505074a 0x3dc1a489710ec5 0x2dc34980ef0dfe) (w 0xd9c020806301ea 0x32c00a85010b6e 0xbc0c0827310ca 0x40c38191038e)) (q (w 0x1060b6802f803e 0xa601780290341 0x554031c09f0341 0x7c0c080290282) (w 0x7e01780010082 0x1444000816b110d 0x12a43fd40298322 0x3f401e8018805f))))) (q (q (q (q (w 0x1a3c3a086110112 0x95419081770f86 0x400f80b902c2 0x203465c87c28083) (w 0x7c05c80410a0a 0x14440c88062803f 0x400f815f08ae 0x150c2a3868a8083)) (q (w 0x34008827b0fd2 0x116402082b304ee 0x7a40dc81f1004e 0x57c28881910436) (w 0x36000801f08ae 0x92c13d82b90391 0x400f815f001a 0x5443838e04801b))) (q (q (w 0x7e0c881f108c6 0x2a941f38cd910c5 0x3d4383802f0132 0x7c42a382ff08c6) (w 0x14fc2a280290a0a 0x584297816b09c2 0x64428881870002 0x14140f88032804f)) (q (w 0x1444069816b09c2 0x9c2fa80b90322 0x7a013c00d0002 0x14bc270853f0a8e) (w 0x9c0c8851102c2 0x7e00680010bea 0x1efc3da80710e91 0xa62013cdf90f6e)))) (q (q (q (w 0x16cc1078021038a 0x7bc0f481310022 0x4006801f02c2 0xaec0018168803f) (w 0x16dc0d282bb022e 0x2a1469e40038a0a 0x1cdc30880991bfe 0x9c6f5868f00a6)) (q (w 0xc1b340278fd2 0x8041908505004e 0x11f42d98155063e 0x17d40c3819d0282) (w 0x400f82e9001a 0x16cc0e288fa8007 0x584008842d03d2 0x3400181a10442))) (q (q (w 0x154404140038002 0xca014c001001a 0x14140f8802701a6 0x44100832103c2) (w 0x50423e85b30052 0x342fa8187033a 0x2e4000801f05d2 0x12fc00040278006)) (q (w 0x274c3194029804e 0xbc064823e805f 0x151c2ec82f50a0a 0x4409883790fd2) (w 0x5841f281ef03e2 0xc05c80270052 0x7c174800d0bea 0x540f740038002)))))) (q (q (q (q (q (w 0x9e00081610262 0x1400c806f0041 0xc7c030852713ba 0x2d1c139401982c2) (w 0xbd40b485048053 0x446fc83790bb2 0x7c40f08489007a 0x91413982bb0052)) (q (w 0xc0f98001026e 0xd22014c01f001a 0x23e44ed80fb002e 0xed42cf87110e0e) (w 0x2db401a83910112 0x151c2a785d90396 0x3412a83f301d6 0x424481f106d6))) (q (q (w 0x14c13d8184802f 0x37ac62e80f50be6 0x124a017c50507f2 0x95400b85d90042) (w 0x34c0cf8187005e 0x16340c085f50306 0x2e40f985010276 0x96c17480290032)) (q (w 0x7c000800d0006 0xbe0198504802f 0xc6419d83370689 0xdc1c881cb0a9e) (w 0xbc0f8848907b2 0xfdc1fa8491091e 0x58400c801701b2 0x96c2fa80290172)))) (q (q (q (w 0x34001813b0b1a 0xe000801f05d2 0x7b4008806b1081 0x57c00680670516) (w 0x108a001c0010006 0xb4001400d800a 0x40ce856e8023 0x243c64c40178006)) (q (w 0x223467487c50fd2 0x61c06780d5004e 0x1740f081f10a02 0x219423186830196) (w 0x4408182e90ade 0x4aa008c0030002 0x1740f080210222 0x4008856f0196))) (q (q (w 0x5c16d40118006 0x7e000800300da 0x5042d9805d0ad5 0x67400180010022) (w 0xa62448000804f 0x118c39582070035 0x7c401486930dfe 0x140400682bb116e)) (q (w 0x4dc0f9825b04e6 0xba40088187004e 0x15bc0018001003e 0x542006c0030002) (w 0x5401c80830186 0x17d406a89d5002e 0x1740008011019e 0x323200ac003001a))))) (q (q (q (q (w 0x4440a88389058e 0x96c01083df0032 0x212c02e81e1002a 0x275405c806d0332) (w 0x33c00f85f501aa 0x40088003001a 0x91c00180010ade 0xf5c23c40018006)) (q (w 0x279c11b804c8007 0xaec47a8000801b 0x562a680008023 0x5e00882310349) (w 0x28cc0ed890108b9 0x89407e401983fa 0x293c12b401b89e2 0x293c16c401f8362))) (q (q (w 0xa9c43040218366 0x139c0d48741059e 0x23d449689010032 0x13d413e868305c2) (w 0x118c38381fd0996 0x66349895300ae 0x2212013c6490335 0x35543d8402980fa)) (q (w 0x85413e8260805b 0x1fb428b869a805f 0x24dc00d807903ee 0x1c5c347861109e2) (w 0x4a40768669005e 0x75c0e882fa8037 0x61c28780188067 0xd60008017048a)))) (q (q (q (w 0x28ca013c0270c01 0x23d4484827f003e 0x1ef40a4801f83fa 0x8d401a87a70f72) (w 0x254c2318683002e 0xd62ad80010d26 0xd1c519861d028d 0x9145a182cf030e)) (q (w 0x2a9c24684270ffe 0x224401e80450d7a 0x200c40387ab11ea 0x8d428780350f8e) (w 0x43498953002e 0x25840f1821e806b 0x145c0c981290a96 0x1a4c46f8d5d0652))) (q (q (w 0x9a01bc1491192 0x132c0d88037008a 0x15c13f8a330036 0x1a0c0fe88f51212) (w 0x1a4c4a984630e0e 0x9e11a801b8292 0x7f447a80291211 0x1c1c34180270faa)) (q (w 0x1ec2d8402788c6 0x28cc34d821d04ce 0x26fc0a48d5d0a96 0x9c3dc87bd0f7e) (w 0x1a4c46f8953046a 0x9e07687170cd2 0xed41a38d131191 0xec6ec8ac70066))))))) (q (q (q (q (q (q (w 0x2024448803d0d7a 0x200c40387ab151e 0x1bfc01a80270f8e 0x118c34985f30e0e) (w 0x1a4a00bc0170002 0x19340cd40279512 0x123435e402b8056 0x10e2019c001007a)) (q (w 0xb2c01040358b52 0x23d4062801905c2 0x1a0c2ad87d510ea 0x6a42e7401988c6) (w 0x1a0428287410112 0x8605c868f0c22 0x32d40fe82e10dd5 0x8441f87cb005e))) (q (q (w 0x24c02280190292 0x143c664874101fa 0x1a3c30880170172 0x1a4c4a984630d06) (w 0x6600080ed0cd2 0x1ef40a4802f003d 0x156c00c87a70f72 0x1a4c4a984630d06)) (q (w 0x6600080ed0cd2 0x20043ff85dd1685 0x2a9c59c81a9084e 0x1eac448803d0d7a) (w 0x1b3400c87c71006 0x2e428780010d1e 0xf40134019802e 0x9f412e86ea8043)))) (q (q (q (w 0x242465a81fd05c2 0xe63ea8875006f 0x1ac449987070661 0x118c34180388083) (w 0x1d04000869312a6 0xbc00d40398172 0x1d0403c80390292 0x1c5c33480170172)) (q (w 0x6e000801901da 0xd1c1cd83b50059 0x7f45638dd9126e 0x26fc0a488c905fe) (w 0x1c1c00d87bd0f7e 0x6434986ff08c6 0x8ec375401b8002 0x23d40fe81d71c5a))) (q (q (w 0x118c341803b1212 0x3b430685f30cb6 0x201c40187c7151e 0x1eac3a080fd00f2) (w 0x3b447c87170036 0x5c00c80b90be6 0x20fc01b40178002 0x2240498505070a)) (q (w 0x12c01e87410d02 0x15c47c84630d06 0x4ca00cc5f30cb6 0x183c00dc6f7025e) (w 0xbe0ea8264805b 0x42f9865b0705 0xdc12e8908806f 0x427884630d06))))) (q (q (q (q (w 0xe627381dc806f 0x440187c71121 0x17661585048077 0xfac5338d4511a5) (w 0x132c00d86950df2 0x1b0c32d870700ae 0x17cc231827f04fa 0x7f427a88f50d1e)) (q (w 0x2484337802e80c3 0x2017ca090be6 0x1af401d40639246 0x1b63d580010077) (w 0x16b2037c1fd0ae9 0x77412c818717ba 0x23d42be85e5004e 0x196c06281fd09ea))) (q (q (w 0x9e07687170be6 0x149400080370f4e 0x6bc0154071802e 0x16ba015c1dd03be) (w 0x7c37c825900fe 0x9fc13e85e50266 0x23d4455865b0b12 0x17cc00c80c509ea)) (q (w 0x12c3e5883f0a4a 0x5c000855b00e2 0xb3c31d8cba80ef 0x4fc65a81fd0236) (w 0x1ec43d386e90a4a 0x17cc45587070002 0x1c403b801708c6 0x1f2c6a780c480e3)))) (q (q (q (w 0x5c29280370096 0x31201bc0710002 0x5c03bc525180a 0xdc03887a70002) (w 0x16c412f802a806f 0xa24568850107be 0x26407e80570a0a 0x196c38b80890126)) (q (w 0x17cc07684f10c22 0xae2ad80010d1e 0xac288828900b9 0x2ec057802e8057) (w 0xf400b80370002 0x41c98060805f 0x6407b802f0a0a 0xdc01585250002))) (q (q (w 0x15446c402b802e 0x113457b88ad0f6a 0x5fc18d851d0f6e 0xaac01e889a805f) (w 0x1e9c292813f004e 0x5c00085f31156 0x9e01b83630056 0x179400f825912cd)) (q (w 0x31465a84f50596 0x1ed42f9865b1156 0x401787b3004e 0x1ee43d380370a4a) (w 0x9e2ad802b002e 0x9c00b87a700ed 0x1b4013c0010056 0xcc069878c8057)))))) (q (q (q (q (q (w 0x1f1c3d5889116a2 0x42f988ab1006 0x113c4538482805f 0xf9c19583c91732) (w 0x1ffc69a84a515ee 0xe4c40187ab005e 0x1474282868f0d9a 0x9c18080170056)) (q (w 0xae01380e30ab6 0x7f4484807d11e9 0x118c38385f31156 0x20243e38525005f) (w 0x9c00b80010056 0x12ac044839e802f 0x9e1e189231372 0xae0b1806b02b9))) (q (q (w 0x13d413d816300cd 0xde2fb80170002 0x12c2f988c11245 0x40fe884900ab) (w 0x5c01b85f500bb 0x1ae0fe805480c3 0x364c3d385250375 0x1b60fe87b10f6e)) (q (w 0x1b4038c5f50f85 0x2c6a030c00100c2 0x19ec11783650922 0x7d40e1818d03d6) (w 0x18428780e105ba 0x17400b406d802e 0x1d02036c06d00bb 0x192c05c85ff012a)))) (q (q (q (w 0x61c0d8819b0342 0x22440a18045125a 0x15426580671072 0x23d40fe827b0576) (w 0x118c383855b09ea 0x42f9865b00ae 0x202ac06d002e 0x1e2a02ac0550cce)) (q (w 0x2e3c39b854b065e 0x1e9c6c988f51372 0x1843de87b10f72 0x186000805503fa) (w 0x46c0a186e902dd 0x9ec3e1800100ce 0x17cc27a87870cb6 0x7f403087b70b16))) (q (q (w 0x156000801700aa 0x13d447a870700f9 0x1b6422806188c6 0x2b644c885c30d31) (w 0x18341e58e2d0f16 0x23d4382850315b6 0x211423180ed09ea 0x210c41f87cb107a)) (q (w 0x5c01b81fd00d6 0x1742fa80550002 0x372c08d87b6806f 0x1d2400081fd027e) (w 0x22ac32d8707026a 0x1a3c2f984630d62 0x15401b87b10f7e 0xac00b40378002))))) (q (q (q (q (w 0x5c00480368057 0x145c28c84de80ab 0x3074327875480bb 0x161c2f482d91842) (w 0x215449f814f0236 0x1f416789b30ebe 0x13d447a81fd0476 0x1c1c02e85f30cb6)) (q (w 0x26b2035c00108c6 0x1de287801d0352 0x2b4448803d0659 0x196c02b801d1102) (w 0x5c01b80010be6 0xac3e1405580aa 0x5c01b801d00aa 0x5c01b80770057))) (q (q (w 0x15240c583da80ef 0x1e629885351466 0x1e40a180670f85 0x9ec3dc87a7084a) (w 0x23d411d801d1c5a 0x196c4df839309ea 0x1ef4076860d0be6 0x15403b87bf0056)) (q (w 0x5e00b80370002 0x8c40d282bb09a5 0xb542bc81a48057 0x860c38020806f) (w 0x1560b68187020d 0x2a033c1fd0b15 0x5c0008067021a 0x1de09d81a680cf)))) (q (q (q (w 0x2eac226846d0529 0x1fd203cc0170002 0x1642b881890aae 0x5b40108109013a) (w 0x7f400b80790a0a 0x8603387e90002 0x840b680770055 0x152010c00100ce)) (q (w 0x4010806703fa 0x345c4a5895e8043 0x2754347893311ea 0x15606a802b819e) (w 0x8600b80010042 0x17cc05380d10211 0x1de00b800100cf 0x5c00080550042))) (q (q (w 0x14442b8816c8043 0x298c02f83b30a8a 0x1560108017063e 0x24241408b510ec9) (w 0x137469980dc80f3 0x8c03c810d03fa 0x17cc455816d030e 0x402a8679013a)) (q (w 0x173a02ac021002e 0xb443cb407b8152 0x14144ea8b9911ea 0x33c05c802100f6) (w 0x400b805501aa 0x21ca004c0210012 0x15342928849014a 0x15600080090043)))))))) (q (q (q (q (q (q (q (w 0x2f203dc0210001 0x402a8679013a 0x13ba02ac009002e 0x24cc43987a51146) (w 0xf343b1407f8d1e 0x7f449088730222 0x15406a80cf00fe 0x15600480170002)) (q (w 0x76c15d81870405 0x1fe455865b196a 0xaa203bc07700a9 0x1fa4487408398ae) (w 0x21cc0c789ef0222 0x15400081fd0106 0x5c03b80d5019e 0x26b400e40098012))) (q (q (w 0x15403b80d50012 0x37143b94009802e 0x16a43b6401d9926 0x375c391861f08a6) (w 0x17cc33785050182 0xd202ac0ed0c1a 0x31ec4614035860e 0x17d40044077936e)) (q (w 0x34a408780768107 0x2408a80010106 0x400b8067002e 0x2600480170226) (w 0x33c033c1fd01c9 0x2600b80090002 0x223442481350ec5 0x17cc32d868f0d62)))) (q (q (q (w 0x74a00bc4630e0e 0x2e40df407784f6 0x400380fd0112 0x40258009056a) (w 0x1e19c8009056a 0x12e3b982810ff5 0x2461480631091 0x20e27a800080c7)) (q (w 0x12e025806f0001 0x12c3b382810f55 0x11c2f9404b8106 0xa0401a877e80df) (w 0x18344b786690002 0x21e03b8082806b 0x12e025808b8012 0x16e6ab82cf00b5))) (q (q (w 0x1eaa047c28109f9 0x20a04ac7670ac2 0x2431e40978502 0x35405484128137) (w 0x27e0298800813b 0x6940d6803d0af1 0x3ca051c0010212 0x6341c7812500e6)) (q (w 0x60404281eb00a2 0xa5c35180a30b6e 0x274075800103fa 0x2a401580090096) (w 0x24025809d0002 0x72c0ad814080a3 0x7cc38d8361031a 0x24285838d03d6))))) (q (q (q (q (w 0x12c00882b680e7 0x35402a80008023 0x1de451d880080ab 0x4008821100aa) (w 0x2b5a008c0890096 0x14141e1805507d2 0x7f403f86df0d66 0x36f440040558002)) (q (w 0x28c10880550ef2 0xf4282800103fa 0x12c00880d505de 0x24435d873e8023) (w 0x20f43b987fb0e46 0x406a80730022 0x15602580510a0a 0x6340a085510f45))) (q (q (w 0x142c03a850b03e6 0x22ac01a890880ff 0x14c64885f30dae 0x23a01ac3c30002) (w 0xd43bc8801009a 0x254470740358002 0xf432f83c300a6 0x7f401a80890212)) (q (w 0xbca01ac04b0002 0xd2042c83d0e46 0x1fc042802b8056 0x24028850500aa) (w 0x153201ac0010096 0x14601a80010136 0x424425819900e9 0x142c216805905de)))) (q (q (q (w 0xd402580150012 0x4d41be401580a2 0x26844e88933021a 0x1a246a98bc11176) (w 0x242469f86830d0e 0x35411340358786 0xd469a8e2080a3 0x15843bc40358786)) (q (w 0x15401a8dfa80ab 0x12c0fe802300a2 0xd600480150002 0xa044e8860b1011) (w 0x114c312824f0db2 0x6ea028c3c303fa 0x7f41e180510ed2 0x1f44030886e80a3))) (q (q (w 0x1f2c036405583fa 0x1460fe805500a2 0x14429280110055 0x141400080150096) (w 0x3e44224011806a 0x4441f87cb107a 0x402580090046 0x34a40414011802a)) (q (w 0x134140805a802b 0x1f4443487791002 0xda015c0090002 0x994108893b0086) (w 0x3540008263003a 0x1dfc3768744803b 0x4201ac0910ee6 0x3c17740378bea)))))) (q (q (q (q (q (w 0x72c2858b8d0026 0x2406a808d0dfa 0x1eec4b2801c801f 0x12c69481fd006a) (w 0x27428281150002 0x4401b800f0012 0x7fc2a6400f8096 0x4400480138002)) (q (w 0x12c011800f006e 0x4408a8016801f 0xdc0258001001e 0x4603b84f4801f) (w 0x3e0048087001d 0x3c1c982b50029 0x17417d40178012 0x7623185f30e0e))) (q (q (w 0x1ddc01ac837199d 0x13ec3bc877b0ed2 0x147c18484650002 0x113405d803d0012) (w 0xd440040378a3a 0xdc3e388030ffe 0x11941c982b50002 0xf4004851f0612)) (q (w 0xd628e844d0176 0x341c3db8af30e7d 0x7f401a87670f56 0x147c28e8309089a) (w 0xe4c15a800108ca 0x6a201ac009001e 0x1da403040378a16 0x2bfc0fe80550102)))) (q (q (q (w 0xbe2021c5050a4a 0x12e00080090502 0x10c025853b0ef1 0x400480370a0a) (w 0x376426688bc8087 0x1341da8cd4809b 0x2042bf874b0e9a 0x1db4400880903fa)) (q (w 0xdc1c982b50086 0x177c04a80010012 0x3c1c982b5006a 0x312021c0010012) (w 0x12c3b487810afe 0x17d4021404d8002 0x161c02287dc8087 0x34d4457832b089e))) (q (q (w 0x1ddc57b80c509e2 0x12c3bc877b0ed2 0x25d4400404b8002 0x7fc025876d0ffe) (w 0x177c28285251852 0xe4c15a80350086 0x1aa021c009001e 0x13c454d804d008a)) (q (w 0x196c47c8057012a 0x14142ef80430be6 0xe4c15a8001006a 0xd62928009001e) (w 0x2282021c3f71655 0xaac1d880790172 0x12e1b18bf70002 0x7f427b84fb1531))))) (q (q (q (q (w 0x40258db7007a 0xed453f404b801e 0x2fdc025876d01c6 0xd8c02185df0a0a) (w 0xd40048393056a 0x2a843de404b801e 0x177c02587670f56 0xe4c15a83630086)) (q (w 0xd4000800f0012 0xeb414988768087 0x8bc18e85a106ba 0x12e00483f71636) (w 0x24000806f0099 0x15243688064809b 0x137c09987211002 0xa0c1678ad91672))) (q (q (w 0x13d42d288f50e0e 0x201c404857f08c6 0x1343e388030eda 0x12c28285df012a) (w 0xe4c15a80010086 0x10e01a8009001e 0x42b0806f0efd 0x51c375404b8012)) (q (w 0x196c0228283059e 0x169427a88f5115e 0x201c3ff85f309e2 0x12c3e388030eda) (w 0x2092025c00103fa 0x9fc375404d844a 0x14611d8ca50126 0x1db459c80b30989)))) (q (q (q (w 0x196c02e805700a2 0x13d447a8d6f0e0e 0xad402584630be6 0x7f4004800f0726) (w 0xad400080950002 0xd4004800f0726 0x222a00bc0170086 0x8440a185bb0ba2)) (q (w 0x40fe8a3b0e26 0xd604880090a16 0x161c13f8ad90ea9 0x31427a88f515ee) (w 0x1dec3b487790eee 0x14940008037006a 0x1e0201ac0090a0a 0xd404b8769005e))) (q (q (w 0x408285f50a4a 0xe4c15a80170046 0xad400a8009001e 0xd6004800f0726) (w 0x10e06a805f0919 0x34025c27d003d 0x17402b810d09ba 0x1b4c383865b00f2)) (q (w 0x156c23185f30d06 0x241c982b50046 0x5c02180350002 0x99a011c5f5001e) (w 0x2022021c2811532 0x13d433780431322 0xa842e0849f0be6 0x84404480050b72))))))) (q (q (q (q (q (q (w 0xad406a82750cf2 0x2428680010726 0x3c00b80350046 0x134c063892c800b) (w 0x434087800d03fa 0xe4c15a8079019e 0x118c36986830012 0x40078017000a)) (q (w 0x1bcc0da400d806a 0x2b6401584c50a92 0xfbc6ec8b3909be 0x1ffc40485a50afe) (w 0x15c006876d100e 0x1c1c395865b00ba 0xe4c15a84630be6 0xd400280090002))) (q (q (w 0xad400a8023001e 0x16004800f0726 0x17cc49180471085 0x1a2006c0010012) (w 0x1bc000400f8012 0x227c02040158012 0x234400240178dde 0x1a0c02540238012)) (q (w 0x264006402b92a6 0x2d4400040358a0a 0x2c340862d0d06 0x1cc05c80d30076) (w 0x141400080091852 0xd401d400b8046 0xee00580230002 0x2b6469c82d90ca1)))) (q (q (q (w 0x1b9402486d10c9e 0x25442a4854b0dc6 0x34640fe8c310a12 0x1ec46c98149002e) (w 0x1ee43d587b70f7a 0x1414005803b0f4e 0x11ec2ad80090046 0xc2005c5f70002)) (q (w 0x21b200bc09918a6 0x5e04c8017002a 0xc625b89cb16a1 0x1e3406980330ff1) (w 0x200c40081fd0062 0x428280170f8e 0x2c941da800f006e 0x3e00583630012))) (q (q (w 0x127c01e84f30e91 0xaac142848d07aa 0x524018878701a6 0x3c3d587b70f7a) (w 0x401b8b25076a 0x2e004800b06c6 0x70400280a11301 0x5e2fb800f8012)) (q (w 0x89414f400b8016 0x9c3e58843001a 0x417280530002 0xd404f400d8432) (w 0xce00d8cb48063 0x1a4c27a81490055 0x1ee43d587bd08c6 0x1a5c00d402b8f4e))))) (q (q (q (q (w 0x1144227805d00ae 0x9f43838adb12a6 0x118c34981d904fe 0x14940fe84f511ea) (w 0x30a400080358132 0x2404d807f0a0a 0x53c32782d88077 0xb3c022814d0eaa)) (q (w 0x254c1e583c90476 0x7f427a88f51122 0x118c3498d3515ee 0x1f1c40187ff094a) (w 0x14942ad80010076 0x2404d85051852 0x9f42c4886a8077 0x31444888af04fe))) (q (q (w 0x1f4442d809905f2 0x141401d880110d2 0x42928c290136 0x6a01dc00b0012) (w 0x9740a489e70b96 0x9f402e8057003e 0x1a0c383895304fe 0x1a4c27a88f50c22)) (q (w 0x42ad868f08c6 0x1ffc5f68d34803f 0x11b4006801f1002 0xec005855b000a) (w 0xec0058030801b 0x172c019401f801a 0x9f443a87d510c2 0x1844341870704fe)))) (q (q (q (w 0x1a3c23182f9002a 0xc600080090132 0x1145d883e11571 0xf2c1e4801d089e) (w 0x1ffc69a81fd15ee 0xc43e388031002 0x34282801f0726 0x401d800b0ab6)) (q (w 0x156c000803b0056 0x7e04c8062801b 0x24000853d0041 0xce006807a8057) (w 0x4019803510e5 0x24614802b0a0a 0xae006880d001a 0x21cc433804d0029))) (q (q (w 0xce00088890fb6 0x203401980310a09 0x156c006802b0f86 0x17d4005c0170016) (w 0xdc59c801f001b 0x2c004809b0a0a 0x7e1fa873a802f 0xae00280090491)) (q (w 0x52427b81fb1765 0x46408e86e91262 0x400280b10132 0x7345fb40319672) (w 0xac2828031003e 0x340058009002e 0x2c0048013002f 0x32bc27b4013801a)))))) (q (q (q (q (q (w 0x7e3b1803f03f6 0xc3b1803f0039 0x34009800103fa 0x47400f40038016) (w 0x400185050132 0x5c0ff800d000a 0x2c59c800b0012 0x3616881728007)) (q (w 0x44005800300e1 0x1f62001c0090002 0x2e069800901b6 0x1bea008c42b0001) (w 0x444228d171ace 0x14004814507ee 0xd468b40118002 0x13c417b81d5116e))) (q (q (w 0x141404c89230be6 0x4600080090022 0x4e3e88c210189 0x4629280010022) (w 0x75434a801b116d 0x17402b82f70616 0x3343838953154a 0x113c13f827d004a)) (q (w 0x1a4c2f984f108a2 0x375c17c874108c6 0x149423d80091246 0x15400080d301be) (w 0x34c21785250002 0x4400585050012 0x1a0c1e88cb48017 0x141404c8463002a)))) (q (q (q (w 0x4600580010046 0x543ea802f1109 0x400880d3085e 0x2e001800b0012) (w 0x4640487c7005d 0x1e2a00bc5250002 0xf2c26f814d0a96 0xfbc23187050e0e)) (q (w 0x200c3e381fd0afe 0x400188091002 0x2c00b8009100e 0x1f2c03e400b8006) (w 0x9c47a8707108a 0x5140fe846309ea 0x5e0008525000a 0x1cdc4318d43158d))) (q (q (w 0x1aac35485cb0a0e 0xb3c56c81330dca 0x15c17b81d5116e 0x254c308804500ba) (w 0x2924369870712de 0x248c278827f04fa 0x3b4349868f0be6 0x26417c867508c6)) (q (w 0x149400480170a0a 0x400980030002 0x4e292800b0006 0xa40a480bf0029) (w 0x1c1c4a9805d00ae 0x118c349827f04fa 0x40fe84f511ea 0x42009c0030026))))) (q (q (q (q (w 0x4629280010006 0x59c2a484630299 0x240fe84a50afe 0x201c00087ff1006) (w 0x4c40080111012 0x3e2005c0030016 0x2400087b90f4e 0x2c3df87b70f56)) (q (w 0x107c010400b8006 0x2122004c0090002 0x141404c8923006a 0x2643980010012) (w 0x219c13e802d0031 0x149427a889105c2 0x1c1c02e868311ea 0x1a4c4a9805708c6))) (q (q (w 0x203400580090002 0x13c4ae40098016 0x222413e8045002a 0x15c27a889105c2) (w 0x1c1c341888d00ba 0x4349895308c6 0x203400580090006 0xe00587c30016)) (q (w 0x3c3e14007800e 0x2a6a001c003000e 0x1d8c01f81fb0072 0x1a3c308869312a6) (w 0x17d400140078002 0x1408e80068013 0x1c92003c0030012 0x1c3e3880302e2)))) (q (w 0x1e0018001000a 0x1d240fd800d116d 0x140008007023a 0x19a001c08b0006) (w 0xc00280010216 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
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
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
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
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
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
  intro h31 h32 h55 h56 h59 h60 h61 h62 h67 h80 h95 h96 h123 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2564117 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z4041,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u56 (R u32 Z1197 32) 56),Z2117,Z3323⟩,⟨⟨(R u1 Z426 1),(R Z4149 u60 60),(R u1 Z426 1),(R u1 Z426 1)⟩,(R u32 Z1400 32),Z2294,Z3613⟩,⟨(R Z750 u31 31),Z1751,Z2488,Z3808⟩,⟨(R u82 Z1010 82),(R u98 Z1936 98),(R u56 Z2756 56),Z3935⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4062,(R u1 Z199 1),(R u1 Z199 1)⟩,Z1256,(R u98 Z2163 98),Z3424⟩,⟨(R u67 Z546 67),Z1464,Z2330,Z3651⟩,⟨(R (R u80 Z827 80) u96 96),(R u67 Z1792 67),(R u98 (R u82 Z2586 82) 98),Z3849⟩,⟨Z1058,(R Z1979 u55 55),Z2912,Z3956⟩⟩,⟨⟨⟨Z309,Z4107,Z309,Z309⟩,(R u18 Z1306 18),Z2211,Z3495⟩,⟨Z630,(R u32 Z1503 32),Z2362,Z3721⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u98 Z1839 98),(R Z2644 u123 123),Z3885⟩,⟨(R u82 Z1108 82),Z2018,Z2965,Z3978⟩⟩,⟨⟨⟨(R u67 Z345 67),Z4127,(R u67 Z345 67),(R u67 Z345 67)⟩,(R (R Z1363 u31 31) u59 59),Z2253,Z3560⟩,⟨Z679,(R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64),(R u63 Z2399 63),Z3765⟩,⟨(R u67 Z962 67),Z1886,Z2719,Z3915⟩,⟨Z1156,Z2065,(R Z3121 u123 123),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z4045,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,Z1211,(R u34 Z2128 34),Z3328⟩,⟨⟨Z512,(R Z4156 u60 60),Z512,Z512⟩,Z1423,(R Z2300 u61 61),Z3618⟩,⟨(R (R Z776 u95 95) u111 111),(R Z1768 u3 3),Z2513,Z3827⟩,⟨Z1025,(R u98 Z1943 98),(R u62 (R u56 Z2768 56) 62),Z3941⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4083,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1265,Z2174,Z3456⟩,⟨(R u67 Z556 67),(R Z1472 u61 61),(R u62 Z2335 62),Z3665⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1802 34),Z2598,Z3868⟩,⟨(R (R Z1074 u69 69) u81 81),Z1985,Z2932,Z3963⟩⟩,⟨⟨⟨Z316,(R Z4112 u60 60),Z316,Z316⟩,(R u82 Z1323 82),(R (R Z2221 u111 111) u123 123),Z3517⟩,⟨Z634,(R u32 Z1512 32),(R Z2376 u126 126),Z3733⟩,⟨Z935,Z1854,(R u56 Z2653 56),Z3897⟩,⟨(R u82 Z1119 82),(R u56 Z2025 56),Z2994,Z3985⟩⟩,⟨⟨⟨(R Z378 u16 16),Z4133,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1369,Z2257,Z3575⟩,⟨(R u80 Z700 80),(R u34 (R u1 Z1669 1) 34),Z2446,Z3786⟩,⟨(R u18 Z972 18),(R (R Z1903 u69 69) u97 97),(R (R Z2726 u55 55) u61 61),Z3920⟩,⟨(R (R Z1177 u95 95) u119 119),Z2077,(R u62 Z3197 62),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z4053,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,Z1235,(R u98 Z2145 98),Z3337⟩,⟨Z522,Z1430,Z2320,Z3633⟩,⟨(R u80 Z808 80),Z1778,(R (R Z2539 u81 81) u97 97),Z3832⟩,⟨Z1038,Z1955,(R u56 Z2871 56),Z3947⟩⟩,⟨⟨⟨Z249,Z4091,Z249,Z249⟩,(R (R Z1285 u73 73) u81 81),Z2188,Z3463⟩,⟨Z565,(R (R Z1495 u95 95) u125 125),Z2342,Z3686⟩,⟨(R u18 Z891 18),(R u34 Z1814 34),(R (R Z2616 u55 55) u59 59),Z3877⟩,⟨(R u18 Z1081 18),(R (R Z2009 u111 111) u119 119),(R (R Z2938 u59 59) u61 61),Z3969⟩⟩,⟨⟨⟨(R u67 Z331 67),Z4117,(R u67 Z331 67),(R u67 Z331 67)⟩,(R u82 Z1332 82),Z2228,Z3536⟩,⟨Z648,(R u62 (R u32 Z1516 32) 62),(R Z2381 u126 126),Z3756⟩,⟨Z948,Z1867,Z2682,Z3904⟩,⟨Z1130,Z2041,(R u128 Z3108 128),Z3999⟩⟩,⟨⟨⟨(R u80 Z399 80),Z4138,(R u80 Z399 80),(R u80 Z399 80)⟩,(R (R Z1389 u95 95) u123 123),Z2265,Z3582⟩,⟨(R u80 Z713 80),(R u98 Z1735 98),(R (R Z2460 u16 16) u64 64),Z3792⟩,⟨(R u18 Z984 18),(R u34 Z1910 34),Z2745,Z3926⟩,⟨Z1182,Z2091,(R (R u62 (R Z3201 u61 61) 62) u64 64),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u67 Z139 67),Z4057,(R u67 Z139 67),(R u67 Z139 67)⟩,Z1247,(R u98 Z2154 98),Z3384⟩,⟨Z531,(R Z1446 u96 96),(R (R Z2326 u111 111) u125 125),Z3641⟩,⟨(R u80 Z816 80),(R u67 Z1782 67),(R u34 (R u18 Z2560 18) 34),Z3839⟩,⟨Z1046,Z1969,(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3952⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4103,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u18 Z1297 18),(R Z2196 u59 59),Z3488⟩,⟨Z618,(R (R Z1499 u95 95) u125 125),Z2351,Z3706⟩,⟨(R u82 Z909 82),(R u98 Z1828 98),Z2630,Z3881⟩,⟨(R u18 Z1089 18),(R u56 Z2014 56),(R (R Z2959 u123 123) u125 125),Z3973⟩⟩,⟨⟨⟨Z335,(R Z4122 u60 60),Z335,Z335⟩,Z1343,(R Z2247 u60 60),Z3542⟩,⟨(R (R Z666 u69 69) u73 73),(R u32 Z1617 32),(R u63 Z2392 63),Z3761⟩,⟨Z952,Z1875,(R Z2699 u120 120),Z3909⟩,⟨(R (R Z1151 u31 31) u55 55),(R Z2061 u120 120),(R u128 Z3114 128),Z4011⟩⟩,⟨⟨⟨(R u1 Z420 1),Z4143,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R Z1393 u95 95) u123 123),Z2275,Z3593⟩,⟨(R (R Z745 u16 16) u31 31),(R u98 Z1740 98),(R u128 Z2478 128),Z3800⟩,⟨(R u82 Z1000 82),(R u34 Z1917 34),(R Z2751 u125 125),Z3931⟩,⟨(R u56 Z1189 56),(R (R Z2112 u73 73) u97 97),Z3317,Z4036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4042,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u32 Z1199 32),(R u34 Z2119 34),Z3324⟩,⟨⟨Z498,(R Z4150 u60 60),Z498,Z498⟩,(R u32 Z1406 32),(R Z2297 u61 61),Z3614⟩,⟨(R u80 Z751 80),Z1752,Z2499,Z3809⟩,⟨(R u82 Z1011 82),(R u98 Z1937 98),(R u56 Z2757 56),Z3937⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4063 u60 60),(R u1 Z201 1),(R u1 Z201 1)⟩,Z1259,Z2166,Z3445⟩,⟨(R u67 Z547 67),(R (R Z1469 u31 31) u61 61),Z2331,Z3654⟩,⟨(R (R u80 Z828 80) u96 96),Z1799,(R u98 (R u82 Z2587 82) 98),Z3854⟩,⟨Z1064,(R Z1982 u55 55),Z2920,Z3958⟩⟩,⟨⟨⟨Z310,Z4108,Z310,Z310⟩,(R u82 Z1316 82),(R (R Z2217 u111 111) u123 123),Z3496⟩,⟨Z631,(R u62 (R u32 Z1504 32) 62),Z2364,Z3722⟩,⟨Z917,(R u98 Z1841 98),(R (R Z2645 u119 119) u123 123),Z3886⟩,⟨(R u82 Z1109 82),(R u56 Z2019 56),(R u62 Z2971 62),(R Z3979 u60 60)⟩⟩,⟨⟨⟨Z346,Z4128,Z346,Z346⟩,(R (R Z1364 u31 31) u59 59),Z2254,Z3561⟩,⟨(R Z694 u16 16),(R u34 (R u1 Z1663 1) 34),(R u63 Z2401 63),Z3773⟩,⟨(R u67 Z963 67),Z1892,(R (R Z2721 u55 55) u61 61),(R Z3916 u60 60)⟩,⟨Z1158,Z2067,(R u62 Z3194 62),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z4047,(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,Z1214,(R u34 Z2131 34),Z3331⟩,⟨⟨Z513,Z4159,Z513,Z513⟩,Z1424,(R Z2302 u61 61),Z3619⟩,⟨(R u80 Z804 80),(R Z1769 u3 3),Z2525,Z3829⟩,⟨Z1027,(R u98 Z1948 98),Z2789,Z3943⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4085,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1268,Z2179,Z3458⟩,⟨Z557,(R (R Z1473 u31 31) u61 61),(R u62 Z2337 62),Z3670⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1810 34),Z2604,Z3873⟩,⟨(R (R Z1075 u69 69) u81 81),(R (R Z2005 u111 111) u119 119),(R (R Z2933 u59 59) u61 61),Z3964⟩⟩,⟨⟨⟨Z320,Z4114,Z320,Z320⟩,(R u82 Z1325 82),(R (R Z2222 u111 111) u123 123),Z3521⟩,⟨Z640,(R u62 (R u32 Z1513 32) 62),(R Z2378 u126 126),Z3735⟩,⟨(R Z938 u3 3),Z1855,(R u56 Z2654 56),Z3900⟩,⟨(R u82 Z1120 82),(R u56 Z2028 56),Z2995,Z3993⟩⟩,⟨⟨⟨(R Z379 u16 16),Z4134,(R Z379 u16 16),(R Z379 u16 16)⟩,Z1370,Z2258,Z3577⟩,⟨(R u80 Z701 80),(R u34 Z1719 34),(R Z2456 u64 64),Z3787⟩,⟨(R u18 Z974 18),(R (R Z1904 u69 69) u97 97),Z2732,Z3922⟩,⟨(R (R Z1179 u95 95) u119 119),Z2080,(R (R u62 (R Z3198 u61 61) 62) u64 64),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z4054,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,Z1236,(R u98 Z2148 98),Z3339⟩,⟨Z524,Z1436,(R (R Z2323 u111 111) u125 125),Z3635⟩,⟨(R u80 Z810 80),(R u67 Z1779 67),Z2541,Z3833⟩,⟨Z1039,Z1958,(R u56 Z2872 56),Z3949⟩⟩,⟨⟨⟨Z262,Z4093,Z262,Z262⟩,(R (R Z1286 u73 73) u81 81),(R Z2191 u59 59),Z3464⟩,⟨Z575,(R (R Z1496 u95 95) u125 125),(R u62 Z2343 62),Z3688⟩,⟨(R u18 (R Z900 u2 2) 18),Z1824,(R (R Z2619 u55 55) u59 59),Z3878⟩,⟨(R u18 Z1083 18),(R (R Z2010 u111 111) u119 119),Z2946,Z3970⟩⟩,⟨⟨⟨(R u67 Z332 67),Z4118,(R u67 Z332 67),(R u67 Z332 67)⟩,(R u82 Z1334 82),Z2230,Z3538⟩,⟨Z654,Z1532,(R u63 Z2385 63),Z3758⟩,⟨(R u67 Z949 67),Z1868,(R Z2694 u120 120),Z3906⟩,⟨Z1132,Z2042,(R u128 Z3110 128),Z4002⟩⟩,⟨⟨⟨Z402,(R Z4139 u60 60),Z402,Z402⟩,(R (R Z1390 u95 95) u123 123),Z2266,Z3587⟩,⟨Z722,(R u98 Z1736 98),(R (R Z2461 u16 16) u64 64),Z3793⟩,⟨(R u18 Z985 18),(R u34 Z1911 34),(R (R Z2747 u119 119) u125 125),Z3928⟩,⟨(R u32 Z1184 32),Z2093,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4031⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4058,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,Z1248,(R u98 Z2157 98),Z3385⟩,⟨(R Z536 u3 3),Z1447,(R Z2327 u125 125),Z3642⟩,⟨(R u80 Z818 80),Z1789,(R u34 (R u18 Z2561 18) 34),Z3841⟩,⟨Z1048,Z1971,(R (R u56 (R Z2881 u55 55) 56) u64 64),Z3953⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4104,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u18 Z1299 18),Z2198,Z3489⟩,⟨Z621,Z1500,Z2356,Z3716⟩,⟨(R u82 Z910 82),(R u98 Z1829 98),Z2636,Z3882⟩,⟨(R u18 Z1094 18),Z2015,(R (R Z2960 u123 123) u125 125),Z3974⟩⟩,⟨⟨⟨Z336,Z4124,Z336,Z336⟩,Z1344,(R Z2249 u60 60),Z3543⟩,⟨(R (R Z669 u69 69) u73 73),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R u63 Z2394 63),Z3762⟩,⟨(R u67 Z953 67),Z1877,Z2700,Z3911⟩,⟨(R (R Z1153 u31 31) u55 55),(R Z2062 u120 120),(R u128 Z3115 128),(R Z4013 u60 60)⟩⟩,⟨⟨⟨(R u1 Z421 1),Z4144,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1394,Z2276,Z3594⟩,⟨(R (R Z747 u16 16) u31 31),(R u98 Z1742 98),(R u80 Z2479 80),Z3801⟩,⟨(R u82 Z1007 82),(R u34 Z1918 34),(R (R Z2752 u119 119) u125 125),Z3932⟩,⟨(R u32 Z1190 32),(R (R Z2114 u73 73) u97 97),Z3318,Z4038⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z4043,(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,(R u56 (R u32 Z1200 32) 56),(R u34 Z2122 34),Z3325⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4153,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,(R u32 Z1411 32),Z2298,Z3615⟩,⟨(R u80 Z752 80),Z1754,Z2511,Z3823⟩,⟨(R u82 Z1012 82),(R u98 Z1938 98),(R u62 Z2762 62),(R Z3938 u60 60)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4079,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1260,Z2170,Z3446⟩,⟨Z548,(R (R Z1470 u31 31) u61 61),(R u62 Z2332 62),Z3661⟩,⟨(R (R u80 Z829 80) u96 96),(R u34 Z1800 34),Z2594,Z3861⟩,⟨(R (R Z1070 u69 69) u81 81),(R Z1983 u55 55),Z2921,(R Z3959 u60 60)⟩⟩,⟨⟨⟨Z314,Z4109,Z314,Z314⟩,(R u82 Z1319 82),(R (R Z2219 u111 111) u123 123),Z3498⟩,⟨Z632,(R u62 Z1507 62),Z2368,Z3725⟩,⟨Z922,Z1850,(R (R Z2646 u119 119) u123 123),Z3895⟩,⟨(R u82 Z1113 82),Z2020,(R u62 Z2972 62),Z3981⟩⟩,⟨⟨⟨Z353,Z4130,Z353,Z353⟩,(R (R Z1366 u31 31) u59 59),Z2255,Z3572⟩,⟨(R Z695 u16 16),(R u34 (R u1 Z1666 1) 34),(R u63 Z2402 63),Z3774⟩,⟨Z970,(R (R Z1900 u69 69) u97 97),(R (R Z2722 u55 55) u61 61),Z3918⟩,⟨Z1161,Z2070,(R u62 Z3195 62),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),(R Z4048 u60 60),(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,(R (R Z1230 u96 96) u120 120),(R u34 Z2132 34),Z3333⟩,⟨⟨Z518,(R Z4160 u60 60),Z518,Z518⟩,Z1428,Z2307,Z3620⟩,⟨(R u80 Z805 80),(R Z1770 u3 3),(R (R Z2537 u81 81) u97 97),Z3830⟩,⟨Z1032,(R u98 Z1949 98),(R (R Z2801 u120 120) u126 126),Z3944⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4087,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1274,Z2183,Z3460⟩,⟨(R u67 Z558 67),Z1478,(R u62 Z2339 62),Z3680⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1811 34),Z2610,Z3874⟩,⟨Z1076,(R Z2006 u111 111),(R (R Z2934 u59 59) u61 61),Z3965⟩⟩,⟨⟨⟨(R Z322 u3 3),Z4115,(R Z322 u3 3),(R Z322 u3 3)⟩,(R u82 Z1329 82),Z2223,Z3524⟩,⟨Z643,(R u32 Z1514 32),(R Z2379 u126 126),Z3739⟩,⟨(R Z940 u3 3),Z1860,(R Z2671 u60 60),Z3901⟩,⟨(R u82 Z1121 82),(R u56 Z2031 56),(R Z3016 u126 126),Z3995⟩⟩,⟨⟨⟨(R u80 Z396 80),Z4135,(R u80 Z396 80),(R u80 Z396 80)⟩,Z1381,Z2259,Z3578⟩,⟨Z704,(R u34 Z1720 34),(R (R Z2458 u16 16) u64 64),Z3789⟩,⟨(R u18 Z981 18),Z1905,Z2733,Z3923⟩,⟨(R (R Z1180 u95 95) u119 119),Z2086,(R (R u62 (R Z3199 u61 61) 62) u64 64),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z4055,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,Z1239,(R u98 Z2151 98),Z3341⟩,⟨Z525,Z1440,(R Z2324 u111 111),Z3637⟩,⟨(R u80 Z812 80),Z1780,(R u34 (R u18 Z2551 18) 34),Z3835⟩,⟨Z1043,Z1962,(R u56 Z2875 56),Z3950⟩⟩,⟨⟨⟨Z288,Z4097,Z288,Z288⟩,Z1288,(R Z2193 u59 59),Z3465⟩,⟨(R u80 Z597 80),(R (R Z1497 u95 95) u125 125),Z2344,Z3697⟩,⟨(R u82 Z906 82),(R u98 Z1826 98),(R (R Z2620 u55 55) u59 59),Z3879⟩,⟨(R u18 Z1087 18),Z2011,Z2948,Z3971⟩⟩,⟨⟨⟨(R u67 Z333 67),Z4119,(R u67 Z333 67),(R u67 Z333 67)⟩,Z1337,Z2236,Z3539⟩,⟨Z660,Z1534,(R u63 Z2388 63),Z3759⟩,⟨Z950,Z1872,(R Z2695 u120 120),Z3907⟩,⟨Z1135,Z2044,Z3111,Z4005⟩⟩,⟨⟨⟨(R u1 Z414 1),Z4141,(R u1 Z414 1),(R u1 Z414 1)⟩,(R Z1391 u123 123),Z2268,Z3589⟩,⟨Z724,(R u98 Z1737 98),(R u80 Z2474 80),Z3794⟩,⟨(R u82 Z997 82),(R u34 Z1912 34),(R (R Z2748 u119 119) u125 125),Z3929⟩,⟨(R u56 Z1186 56),Z2096,(R u128 (R u127 Z3296 127) 128),(R Z4032 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u67 Z172 67),Z4059,(R u67 Z172 67),(R u67 Z172 67)⟩,Z1251,(R u98 Z2160 98),Z3395⟩,⟨(R u67 Z543 67),Z1453,(R (R Z2328 u111 111) u125 125),Z3644⟩,⟨(R u80 Z821 80),(R u67 Z1790 67),(R u98 (R u82 Z2577 82) 98),Z3847⟩,⟨Z1051,Z1973,(R (R u56 (R Z2883 u55 55) 56) u64 64),Z3954⟩⟩,⟨⟨⟨Z300,Z4105,Z300,Z300⟩,(R u18 Z1302 18),Z2200,Z3491⟩,⟨Z622,(R u32 Z1501 32),Z2357,Z3718⟩,⟨(R u82 Z912 82),(R u98 Z1836 98),(R (R Z2641 u119 119) u123 123),Z3883⟩,⟨(R u82 Z1103 82),Z2016,(R (R Z2961 u123 123) u125 125),Z3975⟩⟩,⟨⟨⟨(R u67 Z343 67),Z4125,(R u67 Z343 67),(R u67 Z343 67)⟩,Z1349,Z2250,Z3553⟩,⟨(R (R Z670 u69 69) u73 73),(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64),(R u63 Z2396 63),Z3763⟩,⟨(R u67 Z960 67),Z1880,Z2706,Z3912⟩,⟨(R (R Z1154 u31 31) u55 55),(R Z2063 u120 120),(R u128 Z3116 128),Z4017⟩⟩,⟨⟨⟨(R u1 Z423 1),Z4147,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u32 Z1395 32),Z2283,Z3595⟩,⟨(R (R Z748 u16 16) u31 31),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u128 (R u80 Z2480 80) 128),Z3803⟩,⟨(R u82 Z1008 82),(R u34 Z1922 34),Z2753,Z3933⟩,⟨(R u56 (R u32 Z1191 32) 56),(R (R Z2115 u73 73) u97 97),Z3319,Z4039⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z4044,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,(R u56 (R u32 Z1202 32) 56),(R u34 Z2125 34),Z3327⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4155,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,(R Z1418 u60 60),(R Z2299 u61 61),Z3617⟩,⟨(R u80 Z755 80),Z1763,Z2512,Z3826⟩,⟨Z1023,(R u98 Z1942 98),(R u62 (R u56 Z2767 56) 62),Z3940⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4081,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1262,Z2172,Z3449⟩,⟨(R u67 Z555 67),(R (R Z1471 u31 31) u61 61),Z2333,Z3663⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1801 34),Z2597,Z3866⟩,⟨(R (R Z1072 u69 69) u81 81),(R Z1984 u55 55),Z2922,Z3961⟩⟩,⟨⟨⟨Z315,Z4111,Z315,Z315⟩,(R u82 Z1322 82),(R Z2220 u123 123),Z3505⟩,⟨Z633,(R u62 Z1510 62),Z2370,Z3726⟩,⟨Z924,Z1852,Z2647,Z3896⟩,⟨(R u82 Z1115 82),(R u56 Z2021 56),(R Z2989 u60 60),Z3983⟩⟩,⟨⟨⟨(R Z377 u16 16),(R Z4131 u60 60),(R Z377 u16 16),(R Z377 u16 16)⟩,(R (R Z1367 u31 31) u59 59),Z2256,Z3574⟩,⟨(R u80 Z698 80),(R u34 (R u1 Z1668 1) 34),Z2435,Z3784⟩,⟨(R u18 Z971 18),(R (R Z1901 u69 69) u97 97),(R (R Z2724 u55 55) u61 61),Z3919⟩,⟨(R Z1176 u95 95),Z2076,(R u62 Z3196 62),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z4051,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,(R (R Z1234 u96 96) u120 120),(R u34 Z2134 34),Z3335⟩,⟨⟨Z519,(R Z4165 u60 60),Z519,Z519⟩,Z1429,Z2309,Z3632⟩,⟨(R u80 Z807 80),Z1777,(R (R Z2538 u81 81) u97 97),Z3831⟩,⟨Z1037,(R u98 Z1950 98),(R (R Z2805 u120 120) u126 126),Z3945⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4088,(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R Z1282 u73 73) u81 81),Z2185,Z3462⟩,⟨(R Z561 u73 73),Z1490,(R u62 Z2341 62),Z3684⟩,⟨(R u18 Z890 18),(R u34 Z1813 34),(R (R Z2615 u55 55) u59 59),Z3875⟩,⟨(R u18 Z1077 18),(R (R Z2008 u111 111) u119 119),(R (R Z2935 u59 59) u61 61),Z3967⟩⟩,⟨⟨⟨(R Z323 u3 3),Z4116,(R Z323 u3 3),(R Z323 u3 3)⟩,(R u82 Z1331 82),Z2224,Z3525⟩,⟨Z647,(R u62 (R u32 Z1515 32) 62),(R Z2380 u126 126),Z3749⟩,⟨(R Z941 u3 3),Z1866,Z2681,Z3902⟩,⟨Z1129,Z2039,(R Z3017 u126 126),Z3997⟩⟩,⟨⟨⟨Z398,Z4136,Z398,Z398⟩,(R Z1388 u95 95),Z2261,Z3579⟩,⟨(R u80 Z710 80),(R u34 (R Z1729 u2 2) 34),(R (R Z2459 u16 16) u64 64),Z3791⟩,⟨(R u18 Z983 18),(R u34 Z1906 34),Z2736,Z3924⟩,⟨(R (R Z1181 u95 95) u119 119),Z2089,(R (R u62 (R Z3200 u61 61) 62) u64 64),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z4056,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,Z1242,(R u98 Z2152 98),Z3351⟩,⟨Z528,(R Z1441 u96 96),(R (R Z2325 u111 111) u125 125),Z3639⟩,⟨(R u80 Z814 80),(R u67 Z1781 67),(R u34 (R u18 Z2557 18) 34),Z3837⟩,⟨Z1044,Z1965,(R u56 Z2878 56),Z3951⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R Z4099 u60 60),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,(R u18 Z1290 18),(R Z2195 u59 59),Z3467⟩,⟨Z615,(R Z1498 u125 125),(R u62 Z2345 62),Z3703⟩,⟨(R u82 Z907 82),(R u98 Z1827 98),Z2623,Z3880⟩,⟨(R u18 Z1088 18),Z2013,Z2958,Z3972⟩⟩,⟨⟨⟨Z334,Z4121,Z334,Z334⟩,Z1341,Z2241,Z3540⟩,⟨(R (R Z665 u69 69) u73 73),(R (R Z1552 u96 96) u126 126),(R u63 Z2390 63),Z3760⟩,⟨(R u67 Z951 67),Z1874,(R Z2696 u120 120),Z3908⟩,⟨Z1141,Z2046,Z3112,Z4007⟩⟩,⟨⟨⟨(R u1 Z417 1),Z4142,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1392 u95 95) u123 123),Z2269,Z3591⟩,⟨Z735,(R u98 Z1739 98),(R u128 (R u80 Z2477 80) 128),Z3799⟩,⟨(R u82 Z998 82),(R u34 Z1916 34),(R (R Z2750 u119 119) u125 125),Z3930⟩,⟨(R u32 Z1187 32),Z2102,(R u128 (R (R (R Z3316 u96 96) u120 120) u126 126) 128),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u67 Z176 67),Z4060,(R u67 Z176 67),(R u67 Z176 67)⟩,Z1254,(R u98 Z2161 98),Z3397⟩,⟨Z544,Z1455,Z2329,Z3649⟩,⟨(R (R u80 Z826 80) u96 96),(R u67 Z1791 67),(R u98 (R u82 Z2583 82) 98),Z3848⟩,⟨Z1053,Z1976,(R (R u56 (R Z2884 u55 55) 56) u64 64),Z3955⟩⟩,⟨⟨⟨Z308,Z4106,Z308,Z308⟩,(R u18 Z1303 18),Z2205,Z3493⟩,⟨Z628,(R u32 Z1502 32),Z2359,Z3719⟩,⟨(R u82 Z914 82),(R u98 Z1837 98),(R (R Z2642 u119 119) u123 123),Z3884⟩,⟨(R u82 Z1107 82),(R u56 Z2017 56),(R (R Z2964 u123 123) u125 125),Z3976⟩⟩,⟨⟨⟨(R u67 Z344 67),Z4126,(R u67 Z344 67),(R u67 Z344 67)⟩,Z1355,Z2252,Z3559⟩,⟨Z671,(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),(R u63 Z2398 63),Z3764⟩,⟨Z961,Z1881,Z2710,Z3913⟩,⟨(R (R Z1155 u31 31) u55 55),Z2064,Z3117,Z4018⟩⟩,⟨⟨⟨(R u1 Z424 1),Z4148,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u32 Z1399 32),Z2285,Z3596⟩,⟨(R (R Z749 u16 16) u31 31),Z1746,(R u128 (R u80 Z2481 80) 128),Z3806⟩,⟨(R u82 Z1009 82),(R u98 Z1932 98),(R u62 (R u56 Z2755 56) 62),Z3934⟩,⟨(R u56 Z1192 56),(R (R Z2116 u73 73) u97 97),Z3321,Z4040⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
