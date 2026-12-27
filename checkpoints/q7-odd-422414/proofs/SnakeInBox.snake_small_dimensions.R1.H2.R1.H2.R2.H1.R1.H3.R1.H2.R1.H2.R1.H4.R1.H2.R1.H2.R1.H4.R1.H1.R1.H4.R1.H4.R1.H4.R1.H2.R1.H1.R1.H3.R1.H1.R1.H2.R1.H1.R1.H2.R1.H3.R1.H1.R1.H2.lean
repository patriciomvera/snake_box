import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2563619 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 117661569302606) (lf 90119) (lf 90119)) (lf 96218677297294) (lf 133605361377491) (lf 3383707)) (node (lf 12147957909) (lf 31339772698647) (lf 51133398212635) (lf 3162439)) (node (lf 2214780943) (lf 103916332548268) (lf 827491) (lf 3449251)) (node (lf 11342766217) (lf 99740291233316286277107722) (lf 1974385) (lf 16644276252))) (node (node (node (lf 2885804043) (lf 131955757547606) (lf 2885804043) (lf 2885804043)) (lf 132503030849709) (lf 14832836821) (lf 3195173)) (node (lf 14429659287) (lf 3825655849) (lf 53332555817037) (lf 3473751)) (node (lf 6509830173) (lf 11953940565911115726914) (lf 128108608413863) (lf 83572547584016)) (node (lf 58827831861259) (lf 7315628109) (lf 134706483716307) (lf 11677491246))) (node (node (node (lf 3154239499) (lf 133055940280416) (lf 3154239499) (lf 3154239499)) (lf 102816619602099) (lf 118761685926086) (lf 3457327)) (node (lf 7969822190145161576584) (lf 33539064487963) (lf 123709890863261) (lf 3514795)) (node (lf 1482921) (lf 98531217785703672605851654) (lf 8855486620552901755048) (lf 85772107743256)) (node (lf 3288702989) (lf 113813011087502) (lf 16712114361) (lf 119858981978166))) (node (node (node (lf 720655664502898824) (lf 131957099724906) (lf 720655664502898824) (lf 720655664502898824)) (lf 3825639445) (lf 123709622509769) (lf 3473723)) (node (lf 1286173) (lf 846779546229620890) (lf 6510321753) (lf 3539307)) (node (lf 127005338443943) (lf 15638012103) (lf 129758144315562) (lf 16644243480)) (node (lf 26941189349415) (lf 12396644405983100600336) (lf 2040033) (lf 126456320278586)))) (node (node (node (node (lf 1543626759) (lf 15369617486) (lf 1543626759) (lf 1543626759)) (lf 3288719401) (lf 1744981) (lf 3244315)) (node (lf 117108525703317) (lf 1396146674501730326) (lf 12765570287955624935450) (lf 3244363)) (node (lf 1288081172622131214) (lf 4094107697) (lf 1876195) (lf 3391869)) (node (lf 15637815465) (lf 129207314800843) (lf 7584161841) (lf 13825064995))) (node (node (node (lf 5033517067) (lf 14630559834) (lf 5033517067) (lf 5033517067)) (lf 132503030833297) (lf 9003002018649834406036) (lf 3326245)) (node (lf 48932092846103) (lf 11511025036863824265240) (lf 6241869901) (lf 3342681)) (node (lf 123705863938193) (lf 1876173) (lf 127558852591782) (lf 9664225296)) (node (lf 102816082665643) (lf 13758980237) (lf 134156727763122) (lf 123156980039726))) (node (node (node (lf 5301723143) (lf 15704342629) (lf 5301723143) (lf 5301723143)) (lf 133603213615283) (lf 118211594469526) (lf 3162419)) (node (lf 3959660571) (lf 1414163272303001642) (lf 995415378645057692) (lf 3342691)) (node (lf 1876149) (lf 127008023060679) (lf 59930565173291) (lf 102264782405656)) (node (lf 11879686315) (lf 6510207053) (lf 136904835801273) (lf 126456051843126))) (node (node (node (lf 1237141) (lf 16644964464) (lf 1237141) (lf 1237141)) (lf 12416622771) (lf 119311441666201) (lf 3375425)) (node (lf 121508719730843) (lf 4094124077) (lf 15101305049) (lf 3375473)) (node (lf 126455515512999) (lf 15638012041) (lf 62129722712109) (lf 102265050841116)) (node (lf 1360113478899417126) (lf 63227757764691) (lf 3187075) (lf 16644522042)))) (node (node (node (node (lf 4764917767) (lf 133054732320846) (lf 4764917767) (lf 4764917767)) (lf 62125695688721) (lf 6241853525) (lf 3490077)) (node (lf 5838675991) (lf 828762948696850582) (lf 120960977617098) (lf 3457359)) (node (lf 270365) (lf 175925887434800) (lf 1892455) (lf 3539325)) (node (lf 8560118009301034123400) (lf 128657491869899) (lf 1990771) (lf 1876003))) (node (node (node (lf 112710479126669) (lf 131956025983066) (lf 112710479126669) (lf 112710479126669)) (lf 1466419) (lf 48934106488855) (lf 3162411)) (node (lf 119307280507017) (lf 136901614297257) (lf 6510321693) (lf 3490139)) (node (lf 123156108083344) (lf 47834058006599) (lf 62129454243881) (lf 123154966773776)) (node (lf 102266259734699) (lf 1695823) (lf 7852679221) (lf 128654538260526))) (node (node (node (lf 113811198713999) (lf 16241279077) (lf 113811198713999) (lf 113811198713999)) (lf 16308953267) (lf 53332287348761) (lf 3359031)) (node (lf 6107127819) (lf 103916399648939) (lf 794719) (lf 3178857)) (node (lf 56628003282983) (lf 126458200129735) (lf 1630362445917274154) (lf 119856968712216)) (node (lf 12685025453) (lf 7584096335) (lf 7852499005) (lf 16644489270))) (node (node (lf 1269911) (lf 12416622741) (lf 123709622395033) (lf 3522881)) (node (lf 6936696433977169445004) (lf 4094124077) (lf 106993846205060452603936802) (lf 3506545)) (node (lf 3825541159) (lf 58829174317131) (lf 7584194605) (lf 119857237147676)) (node (lf 97318524510375) (lf 12470512451469814947906) (lf 3285391) (lf 15033172035)))) (node (node (node (node (lf 109962438246537) (lf 14362124374) (lf 109962438246537) (lf 109962438246537)) (lf 7583703081) (lf 7852433429) (lf 3473695)) (node (lf 5838921751) (lf 101167352037526) (lf 990912328639266970) (lf 3162451)) (node (lf 6509830169) (lf 581699) (lf 1612345848116068390) (lf 3441023)) (node (lf 58827831877675) (lf 7315497035) (lf 1666395641519816786) (lf 16241279011))) (node (node (node (lf 1140973579) (lf 15369764960) (lf 1140973579) (lf 1140973579)) (lf 63225878470707) (lf 12617996333166656798742) (lf 3457325)) (node (lf 6789122479188201341064) (lf 1116994424628740264) (lf 123709890977949) (lf 3318163)) (node (lf 811043) (lf 47834057990151) (lf 132506789404873) (lf 128652524994576)) (node (lf 3288703019) (lf 12322848423038629232654) (lf 136905641074869) (lf 102266795671606))) (node (node (node (lf 79724190736521) (lf 128658296356966) (lf 79724190736521) (lf 79724190736521)) (lf 3825639475) (lf 12691792317210304249880) (lf 3522871)) (node (lf 14698127515) (lf 846779546229620890) (lf 6376054863) (lf 3359083)) (node (lf 56628540137479) (lf 7047028807) (lf 129207851638955) (lf 126454038577176)) (node (lf 15906349229) (lf 6510190609) (lf 208914994659388) (lf 119859250413626))) (node (node (lf 1728667) (lf 9002857885867424759956) (lf 9150593986187708924056) (lf 3227973)) (node (lf 8117414155484147122316) (lf 499757) (lf 128658297356515) (lf 3277173)) (node (lf 7046832169) (lf 58829174300683) (lf 130307900154029) (lf 126454307012636)) (node (lf 792729753094504590) (lf 14430150867) (lf 3449251) (lf 15704342595))))) (node (node (node (node (node (lf 548875) (lf 119860592590926) (lf 548875) (lf 548875)) (lf 1450033) (lf 14698602707) (lf 3244303)) (node (lf 14295441557) (lf 30239992635415) (lf 50033349713947) (lf 3211591)) (node (lf 1812127759) (lf 103916332548252) (lf 860261) (lf 3187075)) (node (lf 15637749927) (lf 120410416455883) (lf 7584194665) (lf 11677319203))) (node (node (node (lf 5033287691) (lf 133055269191766) (lf 5033287691) (lf 5033287691)) (lf 97318524493969) (lf 16443449557) (lf 3227941)) (node (lf 118209782161559) (lf 3825655833) (lf 6510321755) (lf 3490135)) (node (lf 6509830169) (lf 1679561) (lf 127008828350631) (lf 85771570872336)) (node (lf 90067113590792198824411146) (lf 7315496973) (lf 133605898215603) (lf 113261375242286))) (node (node (node (lf 5301723147) (lf 16644833376) (lf 5301723147) (lf 5301723147)) (lf 12282405043) (lf 972895731106496662) (lf 3506479)) (node (lf 7969822190145161560200) (lf 33539064422427) (lf 1008927827197329612) (lf 3539297)) (node (lf 1876137) (lf 98531217821732469624815622) (lf 9150666052578913616040) (lf 10200834072)) (node (lf 7315267629) (lf 13893189774) (lf 16712016089) (lf 123157516910646))) (node (node (node (lf 792721505079378060) (lf 133056611369066) (lf 792721505079378060) (lf 792721505079378060)) (lf 7852204085) (lf 136904298930391) (lf 3506491)) (node (lf 85837127663781805736280084) (lf 102816283967642) (lf 6510321697) (lf 3244397)) (node (lf 127005875314855) (lf 13490512009) (lf 129207784521898) (lf 10469269532)) (node (lf 26941189349391) (lf 12396716463577138528272) (lf 1974497) (lf 128655343566906)))) (node (node (node (node (lf 2617368583) (lf 126457662455886) (lf 2617368583) (lf 2617368583)) (lf 62125695688745) (lf 5973385299) (lf 3293467)) (node (lf 1237015) (lf 1396146124410372118) (lf 12765570287405265141786) (lf 3342667)) (node (lf 1288081172219478030) (lf 4094107681) (lf 1908965) (lf 3416479)) (node (lf 12416524425) (lf 119860593524939) (lf 1657386792527921200) (lf 14362001443))) (node (node (node (lf 15944059559947) (lf 15369715802) (lf 15944059559947) (lf 15944059559947)) (lf 132503030800529) (lf 1761367) (lf 3162407)) (node (lf 84628054252200188107210772) (lf 101717107974297) (lf 6241869853) (lf 3359067)) (node (lf 123705863905425) (lf 1876181) (lf 127008761233574) (lf 113259361976336)) (node (lf 129204361732267) (lf 15906611405) (lf 133605831098546) (lf 11677769774))) (node (node (node (lf 43433863536647) (lf 15705350250) (lf 43433863536647) (lf 43433863536647)) (lf 16308936883) (lf 1777753) (lf 3277107)) (node (lf 6107144219) (lf 1414163272303001626) (lf 1008927826794610844) (lf 3359079)) (node (lf 125356406571176) (lf 127008023109831) (lf 58830516477995) (lf 10201096216)) (node (lf 12684992683) (lf 7583948877) (lf 1121530463204868280) (lf 128655075131446))) (node (node (node (lf 1269909) (lf 16644980850) (lf 1269909) (lf 1269909)) (lf 12685058227) (lf 136903762043033) (lf 3408193)) (node (lf 121508719763613) (lf 4094124061) (lf 123709823844512) (lf 3408241)) (node (lf 126456052383911) (lf 1044953874296258696) (lf 7315742797) (lf 10469531676)) (node (lf 1360113478899417102) (lf 63228026200147) (lf 3195139) (lf 13825065027)))) (node (node (node (node (lf 4765048839) (lf 16644685902) (lf 4765048839) (lf 4765048839)) (lf 3288702993) (lf 7852466261) (lf 3359007)) (node (lf 47832447000599) (lf 101167352135846) (lf 990912328639266970) (lf 3490127)) (node (lf 6509830173) (lf 175925887434784) (lf 57731273482279) (lf 3359103)) (node (lf 1400875) (lf 1679437) (lf 64329148555315) (lf 15435874339))) (node (node (node (lf 112161729937549) (lf 133055537627226) (lf 112161729937549) (lf 112161729937549)) (lf 32439284441139) (lf 47834326425623) (lf 3244331)) (node (lf 119307280490633) (lf 136901614297241) (lf 105180088500219139439820828) (lf 3539291)) (node (lf 319523) (lf 56630687899719) (lf 13282128667113555558440) (lf 9664503824)) (node (lf 128654538801323) (lf 5302214671) (lf 13724904574675183108148) (lf 131953073193006))) (node (node (node (lf 11678122127) (lf 16242221170) (lf 11678122127) (lf 11678122127)) (lf 16308986035) (lf 53332287332377) (lf 3408183)) (node (lf 6107389979) (lf 103916399648923) (lf 6376087639) (lf 3211625)) (node (lf 30239724199943) (lf 1646665) (lf 1630361895557480490) (lf 123155503644696)) (node (lf 11879686285) (lf 6510206993) (lf 7315628093) (lf 12482797626))) (node (node (lf 1466519) (lf 16443187381) (lf 136904298930329) (lf 3547567)) (node (lf 8117288054694580748428) (lf 4094124061) (lf 106994141352965631956762658) (lf 3391859)) (node (lf 7046766631) (lf 58829979623499) (lf 110016382146554406048989228) (lf 123155772080156)) (node (lf 97318524510351) (lf 12470512453668838203458) (lf 3293443) (lf 827459)))) (node (node (node (node (lf 109962438312073) (lf 15369683030) (lf 109962438312073) (lf 109962438312073)) (lf 7583703057) (lf 14564368595) (lf 3490079)) (node (lf 47832446984199) (lf 100617260679318) (lf 120410617757850) (lf 3342675)) (node (lf 270353) (lf 614467) (lf 1612345298024710182) (lf 3473791)) (node (lf 32438747488267) (lf 761933) (lf 1666395641519816754) (lf 2031651))) (node (node (node (lf 1140973575) (lf 126458870415456) (lf 1140973575) (lf 1140973575)) (lf 11289668611578937106466) (lf 12617996332616565440534) (lf 3359023)) (node (lf 7969714099905612644488) (lf 1116994424494424216) (lf 121510733455517) (lf 3375457)) (node (lf 368681) (lf 56630151012359) (lf 132506789404841) (lf 131951059927056)) (node (lf 4094009387) (lf 113813078204559) (lf 1103514964915290292) (lf 12214362166))) (node (node (node (lf 97316511015053) (lf 131956831289446) (lf 97316511015053) (lf 97316511015053)) (lf 4094074931) (lf 123709622509781) (lf 3211577)) (node (lf 120409073885339) (lf 103366643826858) (lf 778327) (lf 3391851)) (node (lf 88859811084653856798556166) (lf 729161) (lf 129758144512202) (lf 128653061865496)) (node (lf 15906218125) (lf 7584096329) (lf 208914457788476) (lf 123157785346106))) (node (node (lf 1728691) (lf 1499191) (lf 1794139) (lf 3260741)) (node (lf 8117414157133615890572) (lf 499741) (lf 133056343867619) (lf 3309941)) (node (lf 7046897705) (lf 58829979607051) (lf 1080994218402152620) (lf 128653330300956)) (node (lf 96768768688294) (lf 133605361361107) (lf 3482023) (lf 16107044931))))) (node (node (node (node (node (lf 1161964990027087878) (lf 123159127523406) (lf 1161964990027087878) (lf 1161964990027087878)) (lf 3288719405) (lf 16309215443) (lf 3211543)) (node (lf 12147990677) (lf 1396146674501828646) (lf 12765570287955625001034) (lf 3342663)) (node (lf 1288081172622163990) (lf 103916332482716) (lf 893029) (lf 3219847)) (node (lf 12416589993) (lf 129206509478091) (lf 62129722695729) (lf 12214255651))) (node (node (node (lf 2885902347) (lf 16644751446) (lf 2885902347) (lf 2885902347)) (lf 132503030849705) (lf 16443482325) (lf 3260709)) (node (lf 14429905047) (lf 3825639449) (lf 53332555816989) (lf 3539287)) (node (lf 88521223381137) (lf 1745097) (lf 127558852821190) (lf 100065222246416)) (node (lf 90068884478223274941366282) (lf 14832738507) (lf 134156727894226) (lf 117659421818926))) (node (node (node (lf 43433863536651) (lf 15435874405) (lf 43433863536651) (lf 43433863536651)) (lf 133602945179827) (lf 118761685926038) (lf 3522863)) (node (lf 1269787) (lf 32439015923739) (lf 1008927827197329564) (lf 3162467)) (node (lf 1482925) (lf 118211393167559) (lf 1925227) (lf 95667712540696)) (node (lf 7315365933) (lf 13893157006) (lf 16712016057) (lf 12214640694))) (node (node (node (lf 792721505079378056) (lf 16644915306) (lf 792721505079378056) (lf 792721505079378056)) (lf 4094074901) (lf 123709622509721) (lf 3522875)) (node (lf 85837127663781805736280076) (lf 1548349) (lf 6510288929) (lf 3309933)) (node (lf 127005875364007) (lf 15638143177) (lf 1941613) (lf 95667980976156)) (node (lf 26941189316623) (lf 1728595) (lf 16644964576) (lf 131953878499386)))) (node (node (node (node (lf 4764852231) (lf 128656685744206) (lf 4764852231) (lf 4764852231)) (lf 3288719377) (lf 6241820755) (lf 3326235)) (node (lf 1677910023) (lf 101717107957911) (lf 121510733439179) (lf 3359055)) (node (lf 1318945) (lf 4094042145) (lf 1941733) (lf 3473789)) (node (lf 15637881001) (lf 128656686547147) (lf 16175145137) (lf 14630469667))) (node (node (node (lf 24740957921293) (lf 126458467762266) (lf 24740957921293) (lf 24740957921293)) (lf 1080961229026328744) (lf 48934106587207) (lf 3211559)) (node (lf 84628054252200188107210760) (lf 136901614297269) (lf 6510321749) (lf 3391835)) (node (lf 123156108116120) (lf 125358554317000) (lf 1908841) (lf 117657408552976)) (node (lf 129205167038635) (lf 15906480269) (lf 2007157) (lf 15369355310))) (node (node (node (lf 5301985295) (lf 16107044965) (lf 5301985295) (lf 5301985295)) (lf 12550856883) (lf 53332287348821) (lf 3309875)) (node (lf 50031738724379) (lf 1414163272302936090) (lf 6510338139) (lf 3424615)) (node (lf 1368103) (lf 117661570236615) (lf 1630362445917470794) (lf 113259898847256)) (node (lf 11611234445) (lf 6510207049) (lf 7852630109) (lf 131953610063926))) (node (node (lf 1466517) (lf 16443154611) (lf 123709622493337) (lf 3473729)) (node (lf 121506572181645) (lf 499771) (lf 1859683) (lf 3457393)) (node (lf 1384489) (lf 1663051) (lf 7315742765) (lf 113260167282716)) (node (lf 1360113478899384334) (lf 63228026216531) (lf 3227907) (lf 14362001475)))) (node (node (node (node (lf 92919001391241) (lf 119861129461846) (lf 92919001391241) (lf 92919001391241)) (lf 7583703085) (lf 5973385237) (lf 3408159)) (node (lf 3691175943) (lf 101167352135830) (lf 120960977617050) (lf 3539279)) (node (lf 2214797329) (lf 175925887369248) (lf 1612345848116297798) (lf 3383707)) (node (lf 32438747504683) (lf 630859) (lf 64329148424243) (lf 15704342563))) (node (node (node (lf 112161730035853) (lf 16644784218) (lf 112161730035853) (lf 112161730035853)) (lf 63225610018867) (lf 12617996333166656897094) (lf 3309867)) (node (lf 119309428007061) (lf 136901614280857) (lf 123709890978005) (lf 3244381)) (node (lf 352291) (lf 56629748359175) (lf 13282160193960214593576) (lf 15369109520)) (node (lf 128655344107691) (lf 5302181903) (lf 136905641320661) (lf 133052584837166))) (node (node (node (lf 13825605775) (lf 2031717) (lf 13825605775) (lf 13825605775)) (lf 1089973376620331187) (lf 53332287234073) (lf 3424567)) (node (lf 10404369013426366930954) (lf 103916399583387) (lf 6376087631) (lf 3309929)) (node (lf 56628540203047) (lf 598087) (lf 130307900334283) (lf 10201374744)) (node (lf 15906250925) (lf 7583948817) (lf 208914994790492) (lf 113262180548666))) (node (node (lf 1728663) (lf 12685058197) (lf 136903761928345) (lf 3178821)) (node (lf 8117414157133615939732) (lf 499765) (lf 106994141370980030466244642) (lf 3424627)) (node (lf 3825606697) (lf 58829979639883) (lf 132507057873101) (lf 10469810204)) (node (lf 97318524477583) (lf 120410953392339) (lf 3326211) (lf 1876035)))) (node (node (node (node (lf 1006739467) (lf 126458199326806) (lf 1006739467) (lf 1006739467)) (lf 91882494582086001678942224) (lf 14832804051) (lf 3522847)) (node (lf 10256777044238889312262) (lf 1515577) (lf 1810525) (lf 3408215)) (node (lf 6509830161) (lf 680003) (lf 128108608643271) (lf 3506559)) (node (lf 58827831894059) (lf 893005) (lf 1666395641519685682) (lf 100067235512366))) (node (node (node (lf 3154255887) (lf 128657893703776) (lf 3154255887) (lf 3154255887)) (lf 11289920813158069854242) (lf 119311441748167) (lf 3408175)) (node (lf 7969822190145161576596) (lf 1531963) (lf 121510733389981) (lf 3408225)) (node (lf 10773348927599370633250) (lf 56630687883271) (lf 136904835915977) (lf 133050571571216)) (node (lf 7315234859) (lf 13893189830) (lf 1117027413064843444) (lf 113261912113206))) (node (node (node (lf 88520417992841) (lf 133056342933606) (lf 88520417992841) (lf 88520417992841)) (lf 7852171315) (lf 136903762043093) (lf 3359035)) (node (lf 14698373275) (lf 103366643826842) (lf 778319) (lf 3441003)) (node (lf 88859811120682653817520134) (lf 860233) (lf 129758144512170) (lf 131951596797976)) (node (lf 8707709976289488486540) (lf 6510157841) (lf 3129438) (lf 12483076154))) (node (node (lf 945853788618670228) (lf 31339772796967) (lf 51133398278219) (lf 3293509)) (node (lf 2214813719) (lf 103916399665309) (lf 133056612303075) (lf 3342709)) (node (lf 11879653543) (lf 99739700883462732043010058) (lf 1067481769849749676) (lf 131951865233436)) (node (lf 96768768688270) (lf 14698586323) (lf 3514795) (lf 16241279043))))) (node (node (node (node (node (lf 1006706695) (lf 13825253454) (lf 1006706695) (lf 1006706695)) (lf 62125695688749) (lf 16309248211) (lf 3522841)) (node (lf 99516339658901) (lf 1396146674501828630) (lf 12765570287955625000986) (lf 3162443)) (node (lf 1288081172622163982) (lf 103915929829532) (lf 958565) (lf 3375485)) (node (lf 11879653513) (lf 129207314784459) (lf 7584194609) (lf 12482723875))) (node (node (node (lf 5033385995) (lf 123159932829786) (lf 5033385995) (lf 5033385995)) (lf 132503030849681) (lf 14832803989) (lf 3309861)) (node (lf 1253401) (lf 3825541145) (lf 6241869909) (lf 3211609)) (node (lf 123705863938201) (lf 1745101) (lf 127558852821158) (lf 102264245534736)) (node (lf 90068884532266470469812234) (lf 15906480331) (lf 134156727894194) (lf 119858445107246))) (node (node (node (lf 3154239495) (lf 15436914790) (lf 3154239495) (lf 3154239495)) (lf 12550840499) (lf 118761685827734) (lf 3211569)) (node (lf 1946378251) (lf 11584825526706189451290) (lf 1008927827197264028) (lf 3309923)) (node (lf 1876141) (lf 127007486189767) (lf 59930565173323) (lf 100065759117336)) (node (lf 90673421238059478307651596) (lf 113813011087502) (lf 16711884985) (lf 15369420854))) (node (node (node (lf 792721505079361672) (lf 133057014022256) (lf 792721505079361672) (lf 792721505079361672)) (lf 7852236853) (lf 136903762043081) (lf 3350935)) (node (lf 121506572230797) (lf 4094124085) (lf 12986944728738600517664) (lf 3285391)) (node (lf 100067236446375) (lf 14564270217) (lf 7584194667) (lf 100066027552796)) (node (lf 25841409253391) (lf 50033618231379) (lf 3162371) (lf 133053390143546)))) (node (node (node (node (lf 2617434119) (lf 131955220676686) (lf 2617434119) (lf 2617434119)) (lf 7583703087) (lf 7852433491) (lf 3391773)) (node (lf 3691192343) (lf 101717107859607) (lf 121510733373595) (lf 3440975)) (node (lf 2214830105) (lf 3825606689) (lf 2007269) (lf 3506557)) (node (lf 15637749897) (lf 128657491853515) (lf 132506990739632) (lf 15033172003))) (node (node (node (lf 95118293082253) (lf 128657491050586) (lf 95118293082253) (lf 95118293082253)) (lf 1080961228892078224) (lf 48934106587159) (lf 3309863)) (node (lf 101715094462601) (lf 101717107875993) (lf 6510321741) (lf 3473755)) (node (lf 123156108116112) (lf 1630279) (lf 62129454243913) (lf 119856431841296)) (node (lf 129205167055019) (lf 1062970472097464460) (lf 7852679253) (lf 126455514972206))) (node (node (node (lf 81605370723237347941498886) (lf 16108003440) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 133603213631667) (lf 53332287348809) (lf 3326259)) (node (lf 3959644171) (lf 1414162721943142426) (lf 6510338135) (lf 3457383)) (node (lf 30239724216359) (lf 126457663258823) (lf 1630362445917470762) (lf 117657945423896)) (node (lf 15906218155) (lf 7583948873) (lf 7852630077) (lf 133053121708086))) (node (node (lf 1728661) (lf 12685090997) (lf 136903762026649) (lf 3506497)) (node (lf 121508719730829) (lf 4094124085) (lf 63229100089443) (lf 3482023)) (node (lf 3288670247) (lf 50033081294923) (lf 7584194637) (lf 117658213859356)) (node (lf 1360112928808026126) (lf 12470404365078758056002) (lf 3260675) (lf 14630469699)))) (node (node (node (node (lf 110511187435657) (lf 123159664394326) (lf 110511187435657) (lf 110511187435657)) (lf 3288670225) (lf 7852499029) (lf 3440927)) (node (lf 5838659591) (lf 828762948696850582) (lf 120960977551514) (lf 3244369)) (node (lf 270361) (lf 175925618933792) (lf 1612345848116297766) (lf 3408255)) (node (lf 58827026571307) (lf 6241755211) (lf 63228563054643) (lf 16107044899))) (node (node (node (lf 1171471) (lf 15033213024) (lf 1171471) (lf 1171471)) (lf 63225878454323) (lf 12617996333166656897046) (lf 3326251)) (node (lf 119309428007049) (lf 136901614182553) (lf 123709890977997) (lf 3342685)) (node (lf 417827) (lf 56630687948871) (lf 136905372803303) (lf 126453501706256)) (node (lf 1417261) (lf 43435743043599) (lf 136905641320629) (lf 16644423726))) (node (node (node (lf 1187857) (lf 2031845) (lf 1187857) (lf 1187857)) (lf 1482805) (lf 12691760790363645214744) (lf 3506487)) (node (lf 12550643867) (lf 102816351084699) (lf 778331) (lf 3342697)) (node (lf 56628003266567) (lf 5973286983) (lf 130307900137643) (lf 15369175064)) (node (lf 12684992653) (lf 7584096333) (lf 208914994790460) (lf 117660227125306))) (node (node (lf 1466523) (lf 16443220149) (lf 9150562459341049888920) (lf 3195205)) (node (lf 8117414157133615939724) (lf 4094009373) (lf 133606435250403) (lf 3539315)) (node (lf 3288670217) (lf 50033081278475) (lf 132507057873069) (lf 15369207836)) (node (lf 96218744414351) (lf 133605092925651) (lf 3350935) (lf 15435874371)))) (node (node (node (node (lf 1812062219) (lf 128657222615126) (lf 1812062219) (lf 1812062219)) (lf 97318524526737) (lf 16443416787) (lf 3178789)) (node (lf 12282175639) (lf 3825655861) (lf 53332555817045) (lf 3424599)) (node (lf 794657) (lf 811075) (lf 128108608643239) (lf 3539327)) (node (lf 58827026554891) (lf 630797) (lf 1666395090623021106) (lf 102266258800686))) (node (node (node (lf 5301739535) (lf 131956428636256) (lf 5301739535) (lf 5301739535)) (lf 11289920815357093109794) (lf 118211661586583) (lf 3440943)) (node (lf 7969822186296669536392) (lf 33539064487979) (lf 123709890928797) (lf 3490145)) (node (lf 1417385) (lf 98530627489893313900199942) (lf 136904835915945) (lf 16644177936)) (node (lf 4094042157) (lf 113813011087502) (lf 16712114393) (lf 117659958689846))) (node (node (node (lf 97316511015049) (lf 16644882534) (lf 97316511015049) (lf 97316511015049)) (lf 4094107701) (lf 119311441764505) (lf 3391803)) (node (lf 119859250954395) (lf 103366643761306) (lf 1843297) (lf 3457387)) (node (lf 100617059377319) (lf 14564270279) (lf 1062978719843958954) (lf 133051108442136)) (node (lf 1433647) (lf 7584096273) (lf 2040049) (lf 15369453626))) (node (node (lf 10537345173) (lf 31339772796951) (lf 51133398278171) (lf 3342661)) (node (lf 2214813711) (lf 103916399599773) (lf 1876069) (lf 3252619)) (node (lf 12416524455) (lf 99740291179273090748661770) (lf 1080994217999302828) (lf 133051376877596)) (node (lf 96768768655502) (lf 16309199059) (lf 3547567) (lf 2031683))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x204a436c4010881 0x21a4437c84307a2 0x1b2e38a86ca90e3 0x19a4439c7150c25) (w 0x18fa43bc10510eb 0x1c5433448798e02 0x21f6069810490f7 0xf0a43fc07105b9)) (q (w 0x17fc338488180a2 0x1b3438086168ce3 0xc5c2fe866e9107 0x31416e48858c36) (w 0x222606987da910f 0xcb2445c4f70a49 0x1c5431d488d88d2 0x20b406987e0911f))) (q (q (w 0x224e43986ba9123 0x17f444ac71d0bb9 0x226608488978c36 0x226e30087130bb9) (w 0x177435d87150e25 0x197638a865c913b 0x4f433e86b90c4d 0x1b3a450c321113f)) (q (w 0x228e28d86cf8bf6 0x124231dc87b0c75 0xcbc1de48a58712 0x22a614e8294914f) (w 0x150a455c34b0779 0x100424848ad8306 0x22c61ef8738915f 0x22ce04f82510529)))) (q (q (q (w 0x187245ac3850785 0x6bc100461d8bfe 0x22e60aa81e8916f 0xb6a45dc24f0529) (w 0x83c18b48bd849e 0x19043778618917f 0x230e175877c9183 0x1dc2462c32f0789)) (q (w 0x2312463c31305d6 0x22c14a48c9806e 0x23360a6829a9197 0x34c08348cf8a36) (w 0xa4a469c11f11a3 0x23560b18529031a 0x235e26884d7104d 0x1cc246cc19d03d5))) (q (q (w 0x192246dc11f0236 0x8f430f86498e06 0xbb418848dd827a 0x238613985bc91bf) (w 0x422443c2e5110d 0x19a2471c119011e 0x1bfc33c48e58cba 0x12cc19086b511cf)) (q (w 0x23a60b285268d6b 0x23ae18a88750211 0x1af6384870b0d79 0x1afa476c6010e0d) (w 0x23be33786bf8d82 0x1a4a348c6ef0d21 0x17e432a46938d82 0x184e47686128bf3))))) (q (q (q (q (w 0x23b6384870b0cd5 0x1aec478c7150d55 0x23d6385865e91e7 0x3643ec48f78c2a) (w 0x17dc33f48f981ae 0x177247dc6290642 0x117c44648fd8e32 0x23fe2fd8640911b)) (q (w 0x1942336c66d03da 0x240633486518e2a 0x8c416549038512 0x241e2fe8656920b) (w 0x1a7a484c61b0512 0x242e30b869f8e02 0x17e430b490d8872 0x186c483828a921f))) (q (q (w 0x1904377871a920f 0x24460f686418bba 0xa6a322c5ff0c89 0x1c2c384491382ca) (w 0x17f62fe861a922b 0x4f432d87050c41 0x8fc2f8864a8c37 0x206c0a545f18c4a)) (q (w 0x245e33a83209037 0x17de09e85f70c51 0x9861908261113d 0x18a616f807705b5) (w 0x143c2d3489f8352 0x246e47783149233 0x158248ec4030889 0x23d4329491f835e)))) (q (q (q (w 0x248627b855c8ca7 0x1a32491c66d0629 0x1c2c356468d8e2a 0x16aa34ec69d124b) (w 0xd2c1e2492789ee 0x24ae1a283c49253 0x1862496c5970a35 0x14ec294492f8d22)) (q (w 0x21e432a493182c2 0x21e60b282008cab 0x177418a887b0e25 0x1dea499c2fb10f7) (w 0x135c41a493585f6 0x24e626e8812926f 0x42249dc4db1049 0x186c154493d910a))) (q (q (w 0x134440b461b90aa 0x134441d493f89b6 0x250e277883c9283 0x20e24a2c4d11082) (w 0x32c413494789a2 0x143c2d249498ee6 0x2304084494b8a12 0x15e42af494d83da)) (q (w 0x11124a7c3850356 0x1c7222fc45f07f2 0x93414a471d8d82 0x1bb24a9c09f12a3) (w 0x12ac41345fb8bf6 0x7642b046ed8ee6 0x1c5436c49558396 0xbcc0ce82cc92af)))))) (q (q (q (q (q (w 0x256e1f2849a92b3 0xae237ac7010de9 0x1cba4aec13f028a 0x23b4189495f87be) (w 0x258e17d89618bb2 0x25963e081551059 0x15f24b3c9570e0d 0x9bc16e457d8a1a)) (q (w 0x2394165496984d2 0x19540f7496b8626 0x25b638185e68cab 0x25be09e80050c3e) (w 0x1bca4b8c197033e 0x6740f746f38e16 0x25d60a6851a92e7 0xc524bbc3670031))) (q (q (w 0x124bcc1eb0c76 0x153a2f3c5e90bce 0xa2a2f4c6010db2 0x6d2329c2c90ca6) (w 0xa8c3b046d98392 0x239647282cc92f7 0x25f63f4819d0f6d 0xb3a221c32f0885)) (q (w 0x17fc332497f8472 0x19961c4855a8bff 0x13ea4c0c1550a35 0x197438344fb8a12) (w 0x26161c483c29307 0x20124c3c3df101d 0xe244c4c4d109ba 0xbac4b5498b91ae)))) (q (q (q (w 0x263e0d781fc931b 0x1d4a4c6c2391319 0x13443e1499189a2 0x265611c859e9327) (w 0x265e06e84030935 0x12524ccc4d10f51 0x134441e499b81ba 0x1b7e37786de933b)) (q (w 0x6744bf85530cc2 0x7f2330c8410fb6 0x7f24cfc1cb03a2 0x8e416549a182fa) (w 0x1b6e38586da9347 0x7fa4d2c3470789 0x13bc2a949a78446 0x26ae2ff82c89353))) (q (q (w 0x19d434cc7030d31 0x1a1e3818686935b 0x26be190837d0cea 0x6424d8c3890935) (w 0x1cea4d9c36306c2 0x77c10787b3041a 0x26de2b385da936b 0x26e62308345088d)) (q (w 0x126a4ddc2730575 0x1c0436649bd8802 0x5a40bf8294937f 0x270e25b832c9383) (w 0xcb24e2c4b70921 0xd7c22249c78842 0x272e03884949393 0x273622d84610659))))) (q (q (q (q (w 0xcb24e7c13f0575 0x12d44e149d1883a 0x275636f855093a7 0x5a24ebc1670a4d) (w 0x270414d49d982fe 0x180438385da93b7 0x144b686748c03 0x8cc4b746758642)) (q (w 0x277613b85bc92db 0xa4a4efc24f0535 0x93c17149e1853a 0x1e9426987a693c7) (w 0x13e628484f893cb 0x131a48dc91b09cd 0x1112262c4c5064e 0x10942d244c78802))) (q (q (w 0x27a61fd849513cf 0x11224f5c3890779 0x17c409e49c99392 0x224e44984e68be3) (w 0x1244062849d020a 0x12524f6c401137a 0x4124f7c49b074a 0x16aa4f8c4db0122)) (q (w 0x148c27d49f3849e 0x27de121829493eb 0x139a4fcc70b0c29 0x249438b489d913a) (w 0x27f62ee848513f7 0x19d24ffc4cd0946 0x422500c36f06ee 0xc4a487c287121e)))) (q (q (q (w 0x18043554a0385f6 0x15641714601890a 0x28162b3854c8d57 0x1ab2503c3630035) (w 0x239c34b49f993f2 0x19d21f0c3e10642 0x11b419648e787ce 0x32c2444a0988e2)) (q (w 0x9dc16d4a0b86ea 0x3240824a0d84da 0x6e00d8066941f 0x1222508c34b0891) (w 0x26841004a138946 0x121c47984e69343 0x17d4333868a91e7 0xf0a50ac00506fe))) (q (q (w 0x8642c54a178706 0x1ae4313813d0a62 0x99c17c83210cfa 0x1c1c2ea85db0826) (w 0x93c2d34a198dd2 0x162c0bd83169437 0x287637486690432 0x139c09e841311f5)) (q (w 0x1eac3c187a1143a 0x17541ed83d70d76 0x176a47dc4d10e0e 0x23ee38388fb05ea) (w 0xf0250ec2e505bd 0xf443d943c1806e 0x2644868104943f 0x58c29d8526921b))))))) (q (q (q (q (q (q (w 0x19fc1e683209443 0x2896251889c9447 0x1d92513c17d02d1 0x1c7435140f981f2) (w 0x28a621c871d8bba 0x177244bc89710f9 0x12c444e4a2b8e2e 0x1c243858716945b)) (q (w 0x1754517c5dd0e13 0x19fe33f83209463 0x1112519c7070bad 0x47c5124a35814a) (w 0x1cc2224a37899a 0x16d422e85a91473 0x1c6e38d85dc9477 0xef251dca3b0f6d))) (q (q (w 0x28ee51d8a3d86a2 0x1ea250fc5df143d 0x287e50f8a3f8bc2 0x28a2351c6c10d45) (w 0x1c242ed4a298132 0x287c3db47098bba 0x28ee51d87a3143f 0x177416785ff0e3d)) (q (w 0x16942da87b6859f 0x155651d85551483 0x28ee36186711405 0x1962521c3d10f45) (w 0xa1c38f86598ce6 0x4ac2754a458bba 0x292617982ca948f 0x1554520c4f71481)))) (q (q (q (w 0x292e1a784408aab 0x1dc036811301f1 0x1c5438385db05ca 0x3e62ee889d0e26) (w 0x1c4c38a83db1431 0x1e0c3d085dd01f2 0x3e63d787b30f56 0x3e2526ca3d1485)) (q (w 0xa5207cc4a3099a 0x1c2c5154a4f814a 0x294e2d68a3094a3 0xe4c2b280f90b52) (w 0x13342ba83ad0756 0x1eb42aa832d0946 0x295612981b081f3 0x1ea452bc5e10f6d))) (q (q (w 0x5a414940f981f2 0x3e424887a694b3 0x155419683ab074e 0x29542b140f98f5a) (w 0x15e407c84f70b56 0x1eb42aa832d074e 0x3e42028a3c81f3 0x15563d987a91486)) (q (w 0x155452ac5df0f6d 0x296e1ff832c8aab 0x155407c87ad074e 0x297604c81048aab) (w 0x15563db85e10aa9 0x158a52fc0750529 0xcb41d385790362 0x298e20387a694c3))))) (q (q (q (q (w 0xc82532c07b0b4d 0x159452946798cf2 0x3e2529c4a3099a 0xf5c1904a6780f6) (w 0x16cc37c86e70cf6 0x19ee38385d504ce 0x13dc5298a670b4d 0x3e45318a3f0aaa)) (q (w 0x294e1a685248df3 0x22b629288ad0a55 0xb3432fca510cbd 0x298e13b82dc94a3) (w 0x1e403d85a70b7a 0x1eb427b80f914c2 0x3e41ff86f90aaa 0x16a42df844481f3))) (q (q (w 0x22622aac251014a 0x133427283c3006e 0x112c222808b070a 0x290c3d946f9946e) (w 0x1eb419686f914c3 0x27b404787448df3 0x44c225846b0f3a 0x1c44cc84450aaa)) (q (w 0x124425e876509be 0x1be43d389ef070e 0x155651f87ad065a 0x290c37cc3851479) (w 0x1d163d987ad065a 0x15024e2c3871389 0x15543a245418306 0x34c2444555947e)))) (q (q (q (w 0x27b645385148e8b 0x124233ec67d0641 0x13b42d24a3f870e 0x16ac13685bc94cf) (w 0x15543db4a698b4a 0x29ae08984e68aab 0x145428d81730a69 0x1edc2ef855482e7)) (q (w 0x26b64d683208aab 0x1ac2536c45d1471 0x29343d946b18d82 0x2862526c5df0f52) (w 0x10b41eb85150b06 0x1c4c38a889d089e 0x177438c87010d9a 0x29341b68485023e))) (q (q (w 0x177438b870b0d5a 0x1ea42ef87b30946 0x27943d587830f42 0x17843d787a508f6) (w 0x16a42d284ed14da 0x1e7a356c5550b6a 0x64c06282d7059e 0x1b3611885610936)) (q (w 0x16a436683891485 0x29b43d284cf0b6a 0x17842ef87a90f66 0x16a407c86ad0f4e) (w 0xa1a2aac5550b6a 0x22421446ad8132 0x1b3622d8a4a8853 0x139a380c5591479)))))) (q (q (q (q (q (w 0x47c44e47139476 0x1c5e1c5855a8e2b 0x1eda38cc65f0595 0x27ec24345558aaa) (w 0x150c4eb49e58bba 0x94c0d88251027e 0x178c2d585a50b6a 0x178453449fb8f5a)) (q (w 0x248427b87ad13f6 0x11024fdc0f90aaa 0x29042aa4a3b8696 0x29842ef8a689483) (w 0x1ea4520832d070a 0x13dc2ad87ad13f6 0x41a2aac0f90aaa 0xa8c18b49fb807e))) (q (q (w 0x16ee28785ba9483 0x16f2470c50f11c1 0x142c2a145bd8a1e 0x15fe286857e8a87) (w 0x27722bdc50d0af5 0x4d40d249dd884a 0xd0e18c8342834b 0xdfa1c0c31b0701)) (q (w 0xc6c1be437f8636 0x69e09a81a686fb 0x14d2299c5030a65 0x141c2d945358a06) (w 0x8fe09b823e8b67 0x8ea11ec1370479 0x14142b9423b826e 0xfce18e83f28ae7)))) (q (q (q (w 0xfc21f7c31d07dd 0x4d40d143f1863a 0x576099815c8347 0xd020adc13302b5) (w 0xc6419f43418632 0x13ce09c84f2867f 0x13d2278c13909e1 0x134447144f58272)) (q (w 0x117e050845e91c7 0x284a43ec4d710f9 0x13444694a13899a 0x237609b88dc91a7) (w 0x285230dc79b0c35 0x4d44b84a158636 0x280618d8a0092e3 0x239a512c4cd1449))) (q (q (w 0x133447948e7863a 0x17ce2f9800491e7 0x122fac5f50009 0x17b400245eb8bd6) (w 0x162f780048bdb 0x4f22f7c61f0279 0x188c09e461f8c42 0x188e312813c8c43)) (q (w 0x71a09ec6270279 0x19dc19041c78c72 0x177638f85dc8643 0x71a307c70b0c1d) (w 0x1b0430841c78dde 0x181e33986068c23 0x1a02312c7030d89 0x1c0c31546278e06))))) (q (q (q (q (w 0x18c638186308c57 0x187a2f5c7050bd5 0x1c14190461f8e0a 0x17b637f85ec8643) (w 0x19e2310c6ff0c41 0x1b9c00246398dfe 0x188e3738622800b 0x17ca305c6b90c15)) (q (w 0x1ae433e45f38d72 0x1836333860c8ce7 0x193a31bc6670c6d 0x199c2fa464f8cce) (w 0x13ce18f84f28beb 0x13d2278c31f09e1 0x140427944f5863e 0x13c628084f089e7))) (q (q (w 0x13f227ac50109e9 0x143c4ee44fd8a12 0x19de26d8a5c8ccf 0xee233cc4db1451) (w 0x1a44245843b0206 0x23f438d89250d3e 0x334524467d9456 0x1ae617583128d03)) (q (w 0x276a360c35b1141 0x72c0d946c580ea 0x1e4373c2e305ba 0x1bfe44d86688ddf) (w 0x24942ec8887090d 0x1c0e44d8a2b0e0e 0x19da382c5f30c99 0x10744f3470b8196)))) (q (q (q (w 0x169c20f85aa8e3f 0xee4497810693bb 0x279e1c783bc925f 0x1ecc50286df0e35) (w 0x25c2fa4a298f62 0x17da524c1091487 0xdb41e14a4d85f2 0xce4198867494bb)) (q (w 0x299e1f28a6694c3 0x1532536c6ef0b51 0x1bfc18b4a6f89da 0x29ce12985a894e3) (w 0x10c02483cf11cd 0x29de2fa869a94eb 0x228253cc3e50b51 0x159c3844a7b8332))) (q (q (w 0x29f63d887b30e13 0x22a24c1c9830599 0xa41be48a98462 0x2a061f2849494ff) (w 0x1122541c437018a 0x17f40824a85880a 0x19c41894a87912a 0x159c1ba86009513)) (q (w 0x2a2e37f83128c03 0x121a546c6910771 0x1a062ec86810b2a 0x1672547c5950bb1) (w 0x28ac38186f30462 0x2a460e7857e8e07 0x2a562ad8a938ac6 0x232a54bc093086d)))))))) (q (q (q (q (q (q (q (w 0xcc45004a998462 0x15cc33986e49537 0xff424a46e5838a 0x2a7e1c48496953b) (w 0x22824e5c9cb0889 0x166a450c5710ade 0x1a141a04aa18462 0xe2454a4aa38bea)) (q (w 0x2a9e1f28444954b 0x1a0625580cd0d01 0x2aa606584ab090d 0x3da362c07b0d89) (w 0x1122555c0fb00d6 0x26b41f84aad865e 0x26b61ba89fc87e3 0x11024fec5670ba9))) (q (q (w 0x15ca557c44700ea 0x14e429245738dc6 0xd2429246e38692 0x2ace27b86e29563) (w 0xa5255ac2f90279 0x13dc5344ab78556 0x2aee27b855a9573 0x156a55ec27f0475)) (q (w 0x125255fc575070e 0xe5c2a64ac181b2 0x17dc36b43a18742 0x2b161a484409587) (w 0x176435ec6bd09cd 0x23be47784e6958f 0x15fa564c0150321 0x158c07c81cf0646)))) (q (q (q (w 0x149a07cc4f71576 0x16f2565c52b06c2 0x12c45354acd84ee 0x1c5a535c0db0eca) (w 0x2b3e27b8abb074a 0xc5a568c25305c5 0x1e424b4ad38cd2 0x12dc1c389c515ab)) (q (w 0x1c403b8294938b 0x2b6651785d895af 0x21ea56dc0970875 0x25c5004add85da) (w 0x2b8619b843495bf 0x2aba377c07b0ddd 0x22c5534ae38692 0x2b9e1b6849695cb))) (q (q (w 0x30a574c24f0525 0xc4a575c0c100d2 0x12ec1964aed853a 0xeac5484aef897a) (w 0x692548c55b0ac6 0x156a578c6210c66 0x11741964af38aea 0x14f42924af588ce)) (q (w 0x2ac629e8ab095ef 0x294e292835f14a5 0x2be623a846f0659 0xc4a57dcad50921) (w 0xbb418a4afd85da 0x2c062c385da95ff 0x2c0e2f786310345 0x2c1647e86f50b31))))) (q (q (q (q (w 0x16ea583c24d0535 0xdb42454b0984ee 0x2c361f58a009617 0x17262e4851f0531) (w 0x1c7638e83ed15c1 0x412570c4070b55 0xe9c2484b0f811e 0x93c16e4b118756)) (q (w 0x16dc12485a89627 0x299653285a4962b 0x17ba52cc24f14b1 0xe141de46258c4a) (w 0x229a58cc34b162f 0xfb44ff843506da 0x1a0617986809637 0x2c6a58eca9115f5))) (q (q (w 0x149258dc8950d46 0xa44d74b1f8696 0xef41af8a3c9643 0x2c9620d88a49647) (w 0x2bea593c3831155 0x112c38a4b298706 0x73c0d84b2b8f52 0x87430f8646965b)) (q (w 0x245c343837e843b 0x191e2288a9686ff 0xb7254bc34b155d 0x3142228b2f80e6) (w 0xdb4381848907ca 0x156c3cf82e50b9e 0x161c3d88aff062a 0xf5c50c85650ace)))) (q (q (q (w 0x226c492867107b6 0x13ec51585dd144a 0x1eac08f8a970f5e 0x287c3d187830f42) (w 0x177c3d98b2b0f52 0xdfa381c7a70f6a 0x1134243802707ae 0x2c6c4ff8925089e)) (q (w 0x1e8c3d087ab1456 0x1ecc2a283ed143e 0x47c47d4b1b8bbe 0x29f42b3889b05f2) (w 0x1ecc58d88fb8f62 0x1e9c38187a50bbe 0x28ea381c7b50f52 0x19943d84b1b8806))) (q (q (w 0xf5c50c85650ace 0x13ec44d889d07b6 0x1e0c3d087ab0f5e 0x2c6c3d98a1f0f46) (w 0x177c50f87a3023e 0x41c0638a488ccb 0x2bec57787651433 0x113c22683d70cfe)) (q (w 0x1eb42ee889d0c3a 0x1e943c187a10f56 0x287c3d183c3006e 0x2cc61c48b1c9637) (w 0xef408f83471635 0x1ecc50f87a30712 0x1eca332c6650bbe 0x199427d48fb91f6)))))) (q (q (q (q (q (w 0x177c38188fb1662 0x2cac3d48a1f0f46 0x1c0e57784968ccb 0x23ee2d882350b35) (w 0x10dc21a80110681 0x2c962108b249637 0x22aa595c3470779 0xe145794b338712)) (q (w 0xe2456a88a495e7 0xfd40528a1095ab 0xd941c1832d02ce 0x60c3d68a971156) (w 0x20e041807c966b 0x111259bc3210d05 0x19943db4b398142 0x85410c85f68ccb))) (q (q (w 0x2cf604c81089677 0x155259fc25911b9 0x296c2aa4b41868a 0x1ea23d6c7ad068e) (w 0x1bec2d94a5b8e2a 0xdc1e246fb8ce6 0x2d1600683409687 0x3e25a3c3a5138d)) (q (w 0x1ac42444b498712 0xf944ff4b4b912a 0x1eb4445853d0aaa 0x2d241b683850f4e) (w 0x226c33d40f981f2 0x3e43d8856714fa 0x1ecc2c887a10f56 0x2a5c3d2844d089e)))) (q (q (q (w 0x287c3d1844b0f6e 0x99c20986fa81f3 0x176c2ea83d70a7b 0x101451a455587b6) (w 0x1eb62da85a48cf7 0x14f62ed853d0ba9 0x1e942028b410881 0x112c3328a1f0f46)) (q (w 0x27fc3d34a3594b6 0x10b41de836d0712 0x1b1c27a8515065e 0xf5c29e86730b06) (w 0x113c2a287a10f56 0x23f438389bf089a 0x1ebc3d985911136 0x126a53eca1f0f46))) (q (q (w 0x28d25a0c40701ba 0x199452d80f914fa 0x1c1c2aa40f98f52 0x3e43d885671136) (w 0x16443d487a10f56 0x177c52d87b30cca 0x155621e83bc81f3 0x1eda332c3230df1)) (q (w 0xe3c45540f981f2 0x28d604c887c8df3 0x296e191834513cd 0x16a253ec36d078d) (w 0xe944e84b498b5a 0x13b40c9855293a3 0x2c7c59a852a969b 0xf6c5904b358696))))) (q (q (q (q (w 0x28ac51486db0a9e 0x287c3d087ab09de 0x28a63d887b30ace 0x1a7c21c8b451131) (w 0x8c0834b2191fa 0x2d160d080cf0aa2 0x245c3138a431641 0x12b427083db0cfe)) (q (w 0x14dc58f4a43895e 0x11241dd84928a6f 0x1e9c24e8ad49643 0x1e8c3d480f90946) (w 0x2cd43d74b4f943e 0x1e8c5a784fd1452 0x1e9c25784ad143e 0x1ed43d480f90946))) (q (q (w 0x10d45358a808f5f 0x2d1431383410f3e 0xf6c52189170002 0x12743c187a10f56) (w 0x128c3d384af095a 0x159c50f87a901f2 0x1a8c2fe889b0d76 0x138451586db112a)) (q (w 0x1e9456a87b11452 0x287c3d187b30f5e 0x1e9c25784ad093a 0x1ed43d480f90946) (w 0x101c560478394aa 0x12c43b287830f3f 0x12743d484a30f4e 0x1d451d476581f2)))) (q (q (q (w 0x1e40388a108f07 0x14941b288ac8f47 0x1eae1a38af68f4f 0x1d923d7c17d02cd) (w 0x3e63d480f909c6 0x10d23b2c3ed086d 0x101422047a987da 0x94c16e47b1868a)) (q (w 0x3e2456c0d70f67 0x1a7421d40f994ae 0xd142204a1f890a 0x290e11882929453) (w 0x150a487c08f121d 0x19fa52ac3650312 0x5142bf4a6b87ae 0x18c40d34a818b7a))) (q (q (w 0xf7c3924af78bde 0x2d161e887bc966b 0x7041cf841504c1 0x70607280e302ea) (w 0x15942b385610f95 0x1056232844684c3 0x1f0a5a7c5e10fa1 0x17845a8c7cd07a2)) (q (w 0x1f425a9c7d10bbe 0x2d5e3e68b558bbe 0x1f32389c4b10e25 0x1ef45aa8b5987a2) (w 0x2d765a787c296b7 0x246e17d84b11235 0x1f2a5afc2fb0ecd 0xeec24d4b61835e))))))) (q (q (q (q (q (q (w 0x2d625b1c4030892 0x6bc1714b598bbe 0x2d9e27b856296cb 0x2da62c384b10bb5) (w 0x9825b5cb450f99 0x9863ce856716c2 0x2d863e18b350f99 0x17d25b6c57d0b1d)) (q (w 0x98c2ec4b6f819e 0x17ba5b8c2f50626 0x2bfa5b9c2050412 0x3442f948e591ca) (w 0x130425f832c96eb 0xb9c152831296ef 0x814104813c96f3 0x2df61c2888096f7))) (q (q (w 0x2dfe16f826b05c5 0x2cd25c0c5df0f99 0x1eba59ac79d00a2 0xdb41e041f583ea) (w 0x108c20d85a48783 0x2e0e2f187c28f5f 0x1eba5c2c1af05bd 0x5ac1004b8789ee)) (q (w 0x8c50a4b899342 0x2e362c889f49717 0x270a5c7cabf1521 0x1b6410049c38842) (w 0x58429346d983fe 0x122c34e84349723 0x15741d3838a8d3b 0x3d25cac5631727)))) (q (q (q (w 0x61c5034b9781ae 0x2e5a503c06100c6 0x60c0b54085810a 0x2aec27b8a92972f) (w 0x294c1b2832c9527 0x2b82529c4f7170e 0x16dc2d34b9984a6 0x299c5024b9b8492)) (q (w 0x2e760b081fa94cf 0x3cc07a81d70065 0x32c26b81068067 0x2e861a3832c973f) (w 0xcb40c983ab0ac1 0x108c16688a51316 0x16ac2d4865d09f2 0x263418988410cd2))) (q (q (w 0x1e8c03b80c5128e 0x1c42248345088a 0x44449f89890806 0x1f6c06c877305d6) (w 0x1d4a4c6c8d701ba 0x2e8e151884308d6 0x100c0388445131a 0x26364c9893f11ae)) (q (w 0x15842ec81931305 0xc524c1c4f90b5a 0x1c424d4ba585ca 0x2ea62108494974f) (w 0x29449f4bab865a 0xa6c3658974975b 0x2e9c22246cb8e0e 0x2e9e2d685ca92eb))))) (q (q (q (q (w 0x16a25d7c3bd1311 0x11744214bb180e6 0x262449f84d11476 0x2ece57a884288bb) (w 0x1e8c4de8bb58706 0x251c46b84d11476 0xcb25dbc989127e 0x13f42928365164e)) (q (w 0x28ec4f5845d176e 0x262449f89470696 0x2ed45d7445d91ae 0x24fc22088d71312) (w 0x260a5d7c4d1128e 0x1f6c2d585a905e6 0x2bbc3b980dd00ee 0x2c4424880c5093a))) (q (q (w 0x13444a3838313de 0x26245d7834508ba 0x11124c1c8d7127e 0x262c59289bd00e2) (w 0xd144c1832d11ae 0x251c49f8989175e 0x1ebc51c89dc976b 0xcb45da84f90f5f)) (q (w 0xd1422e89471306 0x260e49f8989175e 0x1cc03b8ba90889 0x19845c489989753) (w 0x25144ce87db0192 0xb8c4c984d11282 0xb741018ba48cc3 0x3244bf4ba583fe)))) (q (q (q (w 0x5544cc8ba50fb6 0x17fc4df851b029a 0x154c37086dd0ce2 0xdb41dd86610326) (w 0x2eb4087849b1326 0x12ec222877300e2 0x1344420832f0842 0x25044c18945133a)) (q (w 0x2ea422f899108ba 0x24fc46b8989175e 0x1c45d984448cc3 0x235c4a38661092a) (w 0x198649f832709a2 0x19844c58b2512e9 0x19864c4893f11ae 0x1b761c18b8f1149))) (q (q (w 0x13444bac5df1085 0x20fc36589b692ff 0x26343ed82f312fe 0x1dcc03880dd00ee) (w 0x126c248849d15de 0x1b744a2899d065e 0xd14330832d0706 0x13444a3893f175e)) (q (w 0x260c4c488d709f6 0x7aa22ec45d1282 0x100c22e46618c8a 0xc1a22ec93f11ae) (w 0x1b760e886cb84d6 0x175a46bc903062d 0xd7c1a749038ada 0x100c49fc449088a)))))) (q (q (q (q (q (w 0x25161ea87309283 0x25ba4a3c4010b55 0xd7c5d5497f8376 0x260e224844513de) (w 0xa624c4c9ef1755 0x16fc2de498b82ca 0xa8c46b498d8846 0x14ac0c1816691af)) (q (w 0x1e422249918a4a 0x266603c84489327 0x156a4cecba30f85 0x14aa596c563165a) (w 0xcbc28d4b8f8696 0x2e961a4832c9747 0x25ba5d4c34b1321 0x15820a8c15702a2))) (q (q (w 0x17ba5d5c36d0aca 0x2cdc19f4bad8c62 0x1bcc2ce4b378632 0x2ece32281e8975f) (w 0x211a5dac2390509 0x2ede284850b163e 0xf12520c20f1481 0x18ec0f4443d887a)) (q (w 0xc7c280896e8c77 0x2eee1a585289773 0x2ef633486510509 0x125a5dfc3491321) (w 0x7642bf4bc19522 0x11141a489889787 0x1cc14949898892 0x20ea5e3c299178b)))) (q (q (q (w 0x1d42d44bc982aa 0x8cc17782c89797 0x2f361b0835085df 0x25ba5e7c35f06a1) (w 0x166a015c02b005a 0xe9c2b1402d89de 0x13444c4bd18aba 0x2f265e487c297a7)) (q (w 0x26421b4bd587a2 0x2f6617d877297af 0x1ef25edc3d11011 0xf4442d4b5196a2) (w 0x1f94064877c97bb 0x2f86047893c97bf 0xee25f1c5770ab9 0x2f96407885b066e))) (q (q (w 0xb7a5f3c3d11001 0x2f0e5e8855d1786 0xbb44d5c9ab0bb9 0x68c2f9863497d3) (w 0x169c4ee88e08347 0x2fb6565834c97d7 0xb6a5f7c4f70a55 0x1e42d44bf184de)) (q (w 0x6140bf81fa97e7 0x6a44cf82de97eb 0x2fc61348bf097ef 0x1c8a4c3c3d3130d) (w 0x1f6a5fcc77d07be 0x2fee3f2872707be 0x2ff63f283df0e4d 0x2ffe40183d11061))))) (q (q (q (q (w 0x7fa600c405127d 0xf4439d4c0382fe 0x126c4f7838c980b 0xcbc54686ae871b) (w 0xf4c39f46af890a 0x12c43b84a8d9026 0x13bc3e44c078946 0x302e1ef87209813)) (q (w 0x158a5cac1af1729 0x16b453c4c0d835e 0x20144a2883e94f3 0x303e1e9883e928b) (w 0x25144c38c050e55 0xc8c19284c88e57 0x1bb660386ec928b 0x2f8a5f9cbf30f65))) (q (q (w 0x6d45fa4c058356 0x5c05d4c11827e 0x2af612c8abc9827 0x125260ac3750911) (w 0xd3c5574c1781b6 0x306e0ce854e9833 0x30761b2835f1115 0x275a60fc53f0a4d)) (q (w 0x4fc0d58c218a86 0x3096193838a9847 0xcb2613c5df1785 0x2642614c5750a72) (w 0x5141824c2b83be 0xa8c53843038606 0x228c38d43058246 0xfb450f48a389de)))) (q (q (q (w 0x3360668b4a943f 0x20943b084511085 0x1d34228880094e3 0x20f4228875a9697) (w 0x30be27c85aa985b 0x30c60c4818303fd 0xc8c619c38f0785 0x2c3e0878b0e986b)) (q (w 0x30de24e84950dd9 0x30a61cc3630031 0x1343de4c3b810e 0x2be415a8c3a987b) (w 0x118623089c2987f 0x15024e1c4251611 0x135c3a245418a16 0x21617e80848e8b))) (q (q (w 0x1d925ebc4db17ad 0x1354505476589a6 0x2aa626b8aa89417 0x23424fdc4dd13f5) (w 0x136c59e48d189ae 0x31062688894967b 0x30a25dcc1391771 0x252c5344c298a1a)) (q (w 0xfc618e83f094d3 0xdfa37dc5070df5 0x135438e437f8636 0x68e09a81a28e3b) (w 0x30fa48dc1211235 0x14144504c3f8292 0x1a76269869c9143 0x29220a8c13302a1))))))))) (q (q (q (q (q (q (q (q (w 0x137433e4a4989b6 0x133e26786468cfb 0x2fca323c4d30f51 0x13544d647a984a6) (w 0x134e2698a1e935b 0x287e2f68603009d 0x169a5f9c48f071d 0x264a621c9dd0b7a)) (q (w 0xe244404c4580e2 0x31262f087e8988f 0x222a625c49d0929 0x13bc28b4c4d869a) (w 0x31462908b96989f 0xd42629c26b0529 0x2b2c2a14c55986a 0xf5439f4c578a4e))) (q (q (w 0x316e02883c498b3 0x14ca62ec1b10ab9 0x2f442bf4ac39586 0x215c0a54c5f8aba) (w 0x2fb65f6852a98c3 0x21044138765102d 0x31961ba855298c7 0xa52633c3a70af9)) (q (w 0x93c5f54c698146 0x31b61f6859898d7 0x52a637c4c11399 0x9040a54c718a12) (w 0x107e20f85ba98e7 0x31d63c084ab1069 0xa463bc1bb1605 0x31ee0d7862898f3)))) (q (q (q (w 0x17d263ec4010b49 0x2342fa4c7f818e 0x320e06d84969903 0xb8c16f82ff18e5) (w 0x321e06b82d8990b 0x271a644c07105c5 0x322e222844906be 0xa6a646c3cb0cfd)) (q (w 0xb6a647c16500e2 0x7542ae4c91849a 0x93416e4c9398be 0x325e0b28292992b) (w 0x1762625c3e51895 0x1c1c53cc48714f2 0x326644a889b0d62 0xa1a64dcc4b0b39))) (q (q (w 0x2fd46384c9d8472 0xac46384c9f97e2 0x298c50d4ca1855a 0x159c17d85da94c7) (w 0x110424683bc9947 0x329e425814a994b 0x1ef2654c8090295 0xa4a655c80b02aa)) (q (w 0x3243b84cad8486 0x20141ba8826995f 0x32be0698cae9963 0x32ce04c808f0e9d) (w 0x32d63a480910fad 0x32cc3a380910f7d 0x55404787589967 0x32e636d8550996f))))) (q (q (q (q (w 0x52a65dc8390295 0xdb42a84847908e 0x2ece5d985dc997b 0x32fe3e8815510bd) (w 0x24ba4c1c4011305 0x1341dc492f89ba 0x2641444cc1866e 0x7a4010897e9987)) (q (w 0x3245874cc583da 0x241e04c8906998f 0x101c171855913e5 0x286a664c0dd1682) (w 0x16a250dcc6b0b82 0x64c0f44ccb8b82 0x333e101858e999b 0x1582668c20f0629))) (q (q (w 0x45c1894cd3870e 0x940d24cd58546 0xa5266bc2c90596 0x2f2a66cc2511796) (w 0xeb42bf4bcb80e6 0x5c4131813c875b 0x1344024cdb8a0e 0x337e026894c99bb)) (q (w 0x8f42d9864f0df9 0x55442c464f84ba 0x33860f688d90f96 0x8b2671c1850459) (w 0x61e0318061030e 0x28e2672c24f0b51 0x5144e74a3980f6 0x339e22e889a939f)))) (q (q (q (w 0x8c41278be90fad 0x151c2ad881e99d3 0x151e1b684ed0aca 0x16ac2d385c114bd) (w 0x178422e84ed19d2 0x152c2b1881e99d3 0x33ae1b684ed0326 0x33b640086651549)) (q (w 0x33a43df81551765 0x83c2f0845d19d6 0x33b2674c5df1042 0x2054676c82107a2) (w 0x20841078bb299df 0x5542f085df08ba 0x31ec3eb4cf18f7e 0x19ca679c2e505da))) (q (q (w 0xe2440a4cf5895a 0x293617a8a4c99ef 0x33ba67cc9530e9d 0x7643144cef8946) (w 0x33ee0d7855d18be 0x154267ec07513e5 0x64c65e4cff8326 0x340602881fd0786)) (q (w 0x2002681cb3b0df9 0xc5a680c3d11a02 0x840d34d05823e 0x1bfe22e86fe9a0f) (w 0x2bfa684c8250bc2 0xfac4504d0b823e 0x1d3c4ff82a7054a 0x33b41ed8953102a)))))) (q (q (q (q (q (w 0x1e2c3f6858b0a8e 0x13b414e88170a22 0x208444d86e91046 0x20942f0845d0bbe) (w 0x1d3e5098cf68a8f 0x309c1e880c51002 0x7a40c98ceb0ac6 0x20842f088170a26)) (q (w 0x20942ef8cfb0f4a 0x64c678451389da 0x162c2a385650aba 0x225432286b10a26) (w 0x117444d86e90bba 0x33ec3d288210bc2 0x151e27688250bbe 0xf940c989f319e1))) (q (q (w 0x20542b289ff0aba 0x1ac42898ced0b16 0x177444a86e90c8a 0x33a441085111136) (w 0x1f5c2a38cfb0f4a 0x13b42ef845d1a16 0x178440b8d091a0a 0x2c02289c81f104a)) (q (w 0x33bc2a3c89b0e0e 0x178440b845d0a22 0x144c10787a519e6 0x207c41285df1042) (w 0x138c4db451389da 0x1c1c33482ed15fe 0x14f41858a2489c7 0x2c062b384a3136e)))) (q (q (q (w 0x1f5c5808b991029 0x34141ed83d709c6 0x1fb444d86690e0e 0x205c22e84ed1032) (w 0x20942ef88210bc2 0x2c0628984ef1046 0x12bc25682630df5 0x159c4db85d70626)) (q (w 0x12bc256867e99d3 0xf5c20986fa99d7 0x2cec6758a31113a 0x1c1c1ed8ce905ea) (w 0x33a62b3889b0cd2 0x33b61318d030b65 0x13bc580811f19d1 0x1e2c40c87ed0a26))) (q (q (w 0x20842f0881708ba 0x317a289c8250bbe 0x262a580c1b70326 0x33a60b28bc5978a) (w 0x33be0f48d0703d9 0x33d2678c5e11049 0x1bfc6854cf5895e 0x1f5c37fccf1102e)) (q (w 0x340e6788ce699ef 0xa841538cf90f7d 0xc5417a82f90bee 0x1e2c40c8d05053a) (w 0x33dc6848cf9823e 0x13c43648cf1102e 0x83c3d24cf78a26 0x335a683c82119f6))))) (q (q (q (q (w 0x47c18982590cbe 0x208410782151676 0x17842ef845d102e 0xbb431b878b1032) (w 0x144c27886c9104a 0x209232fcd0919ee 0x1f5c6838d0b8bbe 0x33dc40f84ed0cbe)) (q (w 0x339e2f08ce68cbf 0x2cec67bc3db19d5 0x26dc2eb831304c6 0x339c40b8707023e) (w 0x1e2c40c87ed0bc2 0x47c18a8d078ace 0x17842ef88171042 0x342432f88251a1b))) (q (q (w 0xf6c0bd8ac29a1f 0x1e2c40c8d050b16 0x34043964d118ace 0x80c107821b0f4a) (w 0x159c38d86df1a22 0x117440b88210dd2 0x34062f085df19ce 0x7a40f5800b02b9)) (q (w 0x344e24e84ea9a23 0xb7268ac53b1721 0x209268bc0d7048e 0x343c17a82f91a02) (w 0x144e32f85131a12 0x315a32fc00f02b5 0x33ba680c5271862 0x2f1a580c1e91602)))) (q (q (q (w 0x34262938c57031a 0x23a40b285c5178d 0x1174679887a9a1f 0x33ce2f08817023e) (w 0x12bc25683d1135d 0x26dc1ed80290946 0x255c48a8a050a9e 0xbb457f84e30cd6)) (q (w 0x2c0a4d7c56709c7 0xbd417c85310052 0xc542c58a050a9e 0x1c6c33486e90dbe) (w 0x20744d785671136 0x47c679881f1a1e 0x1fb42f0845d102e 0x77c289878b1032))) (q (q (w 0x315c0c68bc48053 0x20924d7c8e902ca 0x2b743eb40298052 0x47c22e858119f6) (w 0x138a5e2c5e1102e 0x205c28988190fda 0x31e2271c5670bc2 0x28142a782a1053e)) (q (w 0x19a436f8d05062a 0x1e2c40c889b0e36 0x207c27185670a26 0x117440b811f178a) (w 0x20943df81df0bc2 0x166c41140298052 0xa4c574823109c7 0xc540a6829d0b9e))))))) (q (q (q (q (q (q (w 0x1bcc33481e91a0a 0x1c6c515889b11fe 0x117456e87d70a26 0x15740c98817023e) (w 0x2f162f087a50aca 0x19cc15484531139 0x187c09e865b19ea 0xf5c0bd82f505f2)) (q (w 0x162c682831506ba 0x1c6c44d85fb0cd2 0x11743c588190fda 0xaa62f08817023e) (w 0x205232dc27b178a 0xdb406280db1426 0x178440b8563184e 0x309e0a68bc6978b))) (q (q (w 0x196e014865b1049 0x226c334811f0629 0x317a679c81708ba 0x149c09f814d199a) (w 0x17846794ccd93ae 0x173c5cd84e299e7 0x14b429f858b1036 0x9f40d6881d199a)) (q (w 0x1bcc5808bc502aa 0x17745158645124a 0x178422e87bf0a26 0x207c3eb8ce70dd2) (w 0x17bc31885810f4a 0x339c3348d050542 0x205c3df878b1032 0xbb417c82f50bc2)))) (q (q (q (w 0x138e67982fb0ede 0x209254fc0db153d 0xa440f865b09c6 0x159c15488248053) (w 0x2272271c27b0052 0x33d43398a310826 0xbe41eb83db027a 0x341468682a1053e)) (q (w 0x117440b8669023e 0x20643f685e119ce 0x209432dc5670f16 0xa627187bf0052) (w 0x3442271c0371309 0x1dba3dfc5ef0c56 0x128c2588815153e 0x311c3964a9f893a))) (q (q (w 0x20541e883df1002 0xb7c062874e9603 0x266a3a7c36d0ab2 0x14436c4bc5880e) (w 0xdc52e4ccd82ca 0x22742058b0499e7 0xf6c33f8ceb0b5e 0x205c08f8cf907ae)) (q (w 0x144c40c87ed08ba 0xa427b882319e2 0x1bfc3eb8d030cd2 0x1d3c4f64823903e) (w 0x14f436789250b06 0x20643f6871b1456 0x2a7c1ed83d70a26 0x2a7c27383d11002))))) (q (q (q (q (w 0xc5417283d11002 0x178422e8817023e 0x207427d8591104a 0xa437f87d71046) (w 0x340c38386bb0cd2 0x196c1544029903e 0xa601488250ace 0xbb42a384a31601)) (q (w 0x1e942f0881708ba 0xaa640f8029041e 0x6bc0fe805117cd 0x178440b82a90fae) (w 0x1cb410787a50406 0x209440f80290436 0xbd41768c788553 0x1b7c6838a050a9e))) (q (q (w 0x159c673871b0cd2 0x1e2c40c85e108ba 0xa410c820f0a26 0x2cec53540298552) (w 0xa601488248553 0xf12289c6df0a9d 0xa7452145478a46 0x342c410458382ca)) (q (w 0x93417140298052 0x1bfe06785e68cb7 0x13dc396c161183d 0x15ce31085728e9f) (w 0x18862b385130e35 0x1e2e268811f1515 0x29e22bac57519a5 0x7fa3d2c915124a)))) (q (q (q (w 0x12dc5944817806e 0x7e60a681f8903b 0x5343294823806e 0x194e0fe81ff0326) (w 0x179a4f6c0950bcd 0x19d2521c0cf0092 0x7420c800906b6 0x41427385d9073e)) (q (w 0x1c1c07280e3020e 0x197430885fd0d7e 0x32425882cb0cc6 0x17ba00ec4d105e6) (w 0x1b2427840e38c56 0x10661c48b2c873f 0x145c28d83590a69 0x29e637f85ee94d7))) (q (q (w 0x14624d5c19d1355 0x19a41884a9f8b12 0x11c02085f29603 0x307e0ca81e897cf) (w 0x7142c5835d0a65 0x2f9c09e4533837e 0x334e46081ea98f3 0x339e25180d30f49)) (q (w 0x2fb2678cbeb0529 0x24146734cf989ee 0x6ac2b0490581a6 0xc84353845699cf) (w 0x7240ea85608643 0x1a9e0ce82c888af 0x21f2681cb3f0591 0x64c43c4d058116)))))) (q (q (q (q (q (w 0x2cec11b8cd69a0f 0xbc0314cd78c6e 0x3436277859e9a17 0xa5a687c017017d) (w 0x1b6c2a94d11829a 0x1bfa68cc4ef1456 0x7bc0838899001e 0x23fc44a85fd009a)) (q (w 0x1b5c5354d1b8e36 0xa4a68fc5f71a3b 0x2b72690c26b04de 0x1344684d23841e) (w 0x349e5f38b7a9a4b 0x2f1a570c25115c1 0x33cc2a84d2982be 0x8fe382823e99e7))) (q (q (w 0xc1a382c4a31069 0x34ae16e82e30396 0x18262f6860901a9 0x2dec339839d0bb5) (w 0x23040f74d2d853e 0x183434d48c18212 0x10ea306c3f301aa 0x3e2697c319063a)) (q (w 0xdc0a681e503fe 0x4dc11f4d318406 0x198633085dc847f 0x34ce1508217062d) (w 0x158269ac4a30bb1 0xbec3b645798af2 0x34e61e888609a6f 0xcdc4c04d3b901a)))) (q (q (q (w 0x34fe14f85ee9a7b 0x19d26a0c1ad0af1 0x350e1e683c9089a 0x20ea6a2c0371679) (w 0x14fc2944d47924e 0x352e0238b749a93 0x7f256cc4a315b1 0x353e0d48d4d843e)) (q (w 0x18226a8c97b0fa1 0x1340844d538f1a 0x7fa6abc0911aab 0x21ea6acc22302be) (w 0x12944494d5b841e 0x10bc24348938e16 0x5544884d5d8d62 0x22546ae8a869223))) (q (q (w 0x11fc21b4d5d913a 0x225444e8a870d46 0x55419b88a29abf 0x358e1d98a129ac3) (w 0x20c26b2c2fb0ef9 0x179a6b3c77d0196 0x3572025c04b008a 0x8c438c4d5d81a6)) (q (w 0x35ae0b18bc69ad3 0x29442fe81e311a1 0x34c176889515ba 0x35be2fe8c409adb) (w 0x35bc08382c30cc1 0x53414e82988cc3 0x35c60f683171adf 0x205640a80990f81))))) (q (q (q (q (w 0x1b926b9c5fd173d 0x17562ea85d9073a 0x1222372c2291a15 0x12845158925072a) (w 0xc4c45f8d649a17 0x35de5268cea9aeb 0x1ee26bcc2e503b9 0xc40794d7b81a6)) (q (w 0x20d42518d5c9afb 0x25f64be88649aff 0x272330c11f0cc1 0xb0c68d409d8c0a) (w 0x19842fe8b73020e 0xb9c026811f1882 0x19861e68cea8c0b 0xa2a68dc35d0df5))) (q (q (w 0x15dc0ee46558caa 0x1c620eec02f035a 0xf443f24d818472 0x3616276851a9b07) (w 0x2c362448b0d090d 0x17ca6c3c3370a35 0x159c4074d898042 0x360c3ea4d8b901a)) (q (w 0x11bc04480bc9b1b 0x5a60c081688113 0x3ca6c7c4a3105d 0x12626c8c30103ae) (w 0xfa433a4499893a 0x282e2528a0a9b27 0x3656068837b0915 0x313a6cbc1c90295)))) (q (q (q (w 0x3244ac4d9982aa 0x366e3f4878112b3 0x36763f2819d10c1 0x283a6cfc04d0fa9) (w 0x44c4494da18226 0x368e091875c9127 0x357e22880911abd 0x369608c81130e81)) (q (w 0x216a6d3c84f0295 0x34c3f44da9866e 0x52a6d6c8351b57 0x1cd40a54daf9056) (w 0x36c625887808e6b 0x1df26d9c4b10ed9 0x362c2ed4db58962 0x2a1c34f8a829b6f))) (q (q (w 0x202a541c09111fa 0x12745414bdd97ba 0x2a0e2288119113a 0x11226dccd6b09f5) (w 0x1e9c2234dbb8a46 0x36fe19384789b7b 0x1e026e0cd9b10c9 0x1ffc3cd8855003a)) (q (w 0x2edc6de401d8fd2 0x1e9c3c14dbd8696 0x1e0e288834b176e 0x14925dbc5111b79) (w 0xd2c2234dbd8a16 0x27de04f89f69b87 0x28c634806d0179 0x1e04089801c98d3)))))))) (q (q (q (q (q (q (q (w 0x37161e8880a803b 0x28c26e3c3d11019 0x1ddc0a54dc98ace 0x1d7422888209b97) (w 0x373e4db88309b9b 0x1f5a6e8cc2d103d 0x1dba3ebc74908a2 0x20d26e9c74108a2)) (q (w 0x1fa43c0886b0d02 0x2fce1d28bf28d03 0x336a0edc1db0759 0xbf468b43ad8266) (w 0x13462688da099b7 0x21fa26bc4d71b29 0x1364660487f80e6 0x337e26e8cde9983))) (q (q (w 0x3322531c24114c5 0x8a40ee4cc984a6 0x8a61378c5283bb 0x2c0a561c5031585) (w 0x4d463b4b03826a 0x29b61298a6c98a7 0x355a2b9c5050ae5 0x136c4864c7789b2)) (q (w 0x345e3f78d52921b 0x14ca449c4cd1125 0x4dc4b6413b8276 0x137626e8bd28a67) (w 0x286226cc4d91ac1 0x133448244db89b6 0x25b627b85a4920b 0x30520eec2ff03b9)))) (q (q (q (w 0x133456c4a1989aa 0x4860908712899b 0x6ca26ac4d51619 0x159c41e47138392) (w 0x2c3669787ec95b3 0x21a25e9c1d918bd 0x4c59b4c1598b2 0x43c3b94b378a2e)) (q (w 0x1e0e3c18bb6821f 0x2ede17980c90595 0x2a9a562cac50659 0x25644314c598896) (w 0xb224acc77f0fce 0x53436c4d538326 0x35861268a4e9aaf 0x293a6cac1a90295))) (q (q (w 0x29448e4da184a2 0x375e10781e89bab 0x277a531ca631885 0xf126ecc24f1382) (w 0x2944ed4ddb98aa 0x2c1a6efc24d1bbb 0x276604f895313b2 0x37863ca87f91141)) (q (w 0x1af625186bd1a69 0x17926f1c07b0535 0x27045834de589be 0x18ec18a49c1849a) (w 0x1fc09280b88c77 0x37a60528b069bcf 0x2e26f5c1af0cb5 0x1824bbc0bd12ee))))) (q (q (q (q (w 0xe41f14ded802e 0x4f40048d8887c7 0x9c405a82ba9b13 0x19ec14d807d02be) (w 0x29412884051b42 0x4dc09c859e84e3 0x34361f68d0c8577 0xb8c0d784f914c5)) (q (w 0x2bb466c4a63849e 0x1af436185ad0ce2 0x2bb625182ed09ce 0x37be112815f03f5) (w 0x297a6f8c04d11b1 0xd8c05f4a5f80f6 0x16aa6f9c35106be 0x31926fac07700f2))) (q (q (w 0x1c7c2614df789de 0x232646488129bf3 0x1a8c26e88990876 0xfa42ce4dfb912a) (w 0xe5433f8263046e 0x33041e68a490c36 0x21543ff879b0122 0x13447e86f50d26)) (q (w 0x167644a85fd1aaa 0x37f647a82ed1209 0x20941e183ed1615 0x37ec04589c09617) (w 0x47c6ef882507da 0x1fa26fdc7b710d6 0x47c41a8dfb1ada 0x27643b04dfb8f6e)))) (q (q (q (w 0x37ec6ef88251506 0x2f3466781ea9507 0x15941e183bd006e 0x13bc68c8c1b06da) (w 0x217c3db886512fa 0x366a5e6c7e910d6 0xdb41a2849315de 0x29420185530892)) (q (w 0x21944be8bcd09de 0x21ac27d88570832 0x1b6c2ee85ff0c8a 0x2f3642f87b71456) (w 0x8142ce89410051 0x21ec04580cf02ea 0x181426e81070f16 0x1fa45e68813009a))) (q (q (w 0x9ec44a85fd1506 0x21543ff879b1bca 0x21ac42f87b7023e 0x357c3b0459d9bf6) (w 0x18166ef89d9104a 0x377408f8d7f1049 0x20d430287e904a2 0x3302302c11f0b3a)) (q (w 0x217c41288950d26 0x2a0e052898293b3 0xdb41c4881313b2 0x101c2d5849b09f2) (w 0x1edc2ce82510c0a 0xcf456d459d90ae 0x97411d864b000a 0x1ac437a84d70b3e)))))) (q (q (q (q (q (w 0x225447e8b050d46 0xaf46f5886509de 0xfb43ff879b04f6 0x234c01b8b0a800b) (w 0x181606985fd0d62 0x70c0ba84510c35 0x2dc42ed831311e6 0x47c17684a315fe)) (q (w 0x1814337870f01a6 0x20941f680050fd2 0x21ac2ce885f04f6 0x7dc21e4005906a) (w 0xcbc16c8449088e 0x5343c588a305ca 0x35845838865053a 0xb66052824d1bd6))) (q (q (w 0x198c18988a90595 0x3164273443d8cde 0x10f435886bf090e 0x1fa406982ed0946) (w 0x217c00280a505b2 0x20d4435859d023e 0x19f456f843a800b 0x1c741e68337089a)) (q (w 0xb6644a86a307da 0xb9464a82ed0fd1 0x24fc52f829d0f16 0x204c16c8825014a) (w 0x21543cd886b000a 0x22ca002c83510be 0x19ac5388313053a 0x1fa41768dfd15da)))) (q (q (q (w 0x20d40028a6304e2 0x162ce811f09be 0x13aa138c1170e99 0x6146ca42d9821a) (w 0x1a9a21ec1ff0402 0x178449d44df85da 0xe9e1d38afa8b3b 0x2502302ca3913b5)) (q (w 0x83c33647b7814a 0x83c0f6466d917e 0x1e9e6de87a69153 0x266a479c0a51509) (w 0x83c2c549418806 0x11742f0893893b3 0x298e1c189cc9273 0x1242542c45d10ae))) (q (q (w 0x11742f08a850aaa 0x100c4e544919272 0x24dc22e859d0922 0x29a2248c45d0bc2) (w 0x215c1964555880a 0x17842748ca5068a 0x24e422e84b5096e 0x11742f0893b0922)) (q (w 0x1c7c2aa4491926e 0x2744548455589f2 0x12422cec71f14d2 0x378222ec45d0bc2) (w 0x101452544918ace 0x24e60e98034926f 0x258249dcba510d9 0x159c2a849618b5a))))) (q (q (q (q (w 0x1f8c65187e4950b 0x328c3e64adb8ed2 0x2bb61c783c695bf 0x121c585cdcf105d) (w 0x2e9622e8915124a 0x2f3608d81110e45 0x316622e80d3090d 0x20f2652c11f1009)) (q (w 0x45c3a94d7f823e 0x22c5538ba49b37 0x2e962ef87e8954f 0x1d026dec1110ee1) (w 0xf446d14dcf822e 0x37861e887da9bbb 0x35a622e8d691931 0x13dc1d5871f0991))) (q (q (w 0x23c43b4dfb959e 0x2b7243bc45d19aa 0xc942614add88ba 0x19040f74dfd8646) (w 0x209a6ffc45d02aa 0xeac6fc4e01823e 0x3492567cacf09ee 0x35a2692c66910e6)) (q (w 0x35a624e82ed01a6 0x380e2ef8df9906a 0x18024a5c94b1589 0xf44413460188ba) (w 0x25146fd8936958b 0x5242848c429c0b 0x37e62f08df89c0f 0x102c1e483cd07e1)))) (q (q (q (w 0x241647a890487e3 0x37e45624e098c2a 0x380c6b488311006 0x37e61e888029ad3) (w 0x20fa6e7c1111b9d 0x377444e4ad995b2 0xdd45024e0388ba 0x50c28589d69c17)) (q (w 0x4443b949d78a12 0x89c0ff4e0d823e 0x1fc05080ba9c1f 0x384e10783109c23) (w 0x13125dfc4f7177d 0x13b47054e158bc6 0x1c1c1f2895714d2 0x1f9417d8adb0c02))) (q (q (w 0x18063ea87e30ed2 0x2a2e22e8d511515 0xdd42b38cb91455 0x64c69b82fb0ef6) (w 0x2a2c6b282e50c52 0x3854300867b08ba 0x1314274849d1ad2 0x28bc6db46019b9e)) (q (w 0x2a9c5434a8b88ba 0x1dea553c45d1456 0x2a9c6b380cb0e12 0xbec3c0470988ba) (w 0x1314232849d0e12 0x299a300ce150c02 0x37244d686db0b5a 0x1df4384c3751456))))))) (q (q (q (q (q (q (w 0x1174088876d0ef6 0x180670a849d0c02 0x10742128bb11915 0xcae300832b064e) (w 0xcaa300c41d0d99 0xcae26284e91c0a 0x3854366ca2f1615 0xcac3b882fb093a)) (q (w 0x4446ad4a2f88ba 0xeac1d2891f14ae 0x178c30088310992 0x1dc417d8a2f1bf6) (w 0x25146b4832b0fb2 0x1c22195c45d098a 0x32c587460188ba 0x11743b087810fa2))) (q (q (w 0x1d7415187cc8e13 0x23b64768cd0945f 0xcaa52bc04d1bfd 0x3652195c4c50bc2) (w 0x117432042498492 0x19066b48ba4898b 0xb72533ca8d1085 0x299a124c2df0492)) (q (w 0x29414d4a678bc6 0x299e2ef8a66954f 0x2e7416884050b51 0xbfc17e866718c2) (w 0x89c2ef80d70f66 0x1906195864114ce 0x1b9a533cd690fd1 0xf942214adb84a6)))) (q (q (q (w 0xdd44d683b90887 0x1a44045886508ba 0x227438d84dd0896 0x6ca585c45d009a) (w 0xfc42734b0f805e 0x21cc49286bb090a 0x1aba1f8c45d0c2a 0x1174222844707ca)) (q (w 0x210c58588128d5f 0x127432085e301f2 0x112c357464188ba 0x2c2e06b8b128d5f) (w 0x20d2320c5df0c81 0x1f6a320c6410bbe 0x178c4214ba5823e 0x190465cc11f1763))) (q (q (w 0x20f22aac5550bbe 0x177c2aa4641935a 0x1304637894a8aab 0x26b443244bf897e) (w 0x13a45718b769297 0xcac2aa85e510ae 0x1f546f087e495c7 0x8540688b029b2b)) (q (w 0xc54082854f053e 0x19c430e89570626 0x31c4388870702da 0x22b417282ff1b6e) (w 0x77c58a84450116 0x362c406880709da 0x17a26f0c45d101e 0x36dc17187070326))))) (q (q (q (q (w 0x168c45682e501d2 0x362c3de8ca51bc2 0x17846ca84ed101a 0x259c4db45e9893a) (w 0x259e41e883f1c16 0x7fc01b83f10211 0x21341e9873b0446 0x164421583d108ba)) (q (w 0x37861ba8d3887e3 0x31c44b3811f07e2 0x22b429182e505fe 0x2c5422284410116) (w 0x17a427685e1093a 0xfc62f08d95080a 0x10141f885bf14e5 0x2ba21f8c5e11b2a))) (q (q (w 0xfc467281650b82 0xfc62f08d95080a 0x52a2f4c1611a91 0xca445682ff0e5a) (w 0xfc438f8b9b0986 0x17842aa8d691b2a 0x29021f8c32b15c6 0x1ef43a6812311de)) (q (w 0x23be22e8805101e 0x259e22e8de10771 0x3652476c8ed136d 0x2b6a539c5e1115a) (w 0x17846ca8a7301d2 0x83c0268be094e7 0x1f0c41f899d0ea6 0x2f863a9811708ba)))) (q (q (q (w 0x35a457183f114e5 0x12fa1f8c5550656 0x20c4562882b080a 0x155419583f11006) (w 0xcac45687e887e3 0x252c54544bf9ad2 0x29a41f2849d05ca 0xfc425f84f90e3e)) (q (w 0xb9436644bf8aaa 0x1f64456845d093a 0x15541958d69097e 0x2272366c5e1097f) (w 0x24541ed853d194a 0x1fac6c5880f1456 0x252e22e8805100e 0x1afc41f8da309cd))) (q (q (w 0x112c22e88950c02 0x1804701883c8c03 0x34e2300c44b08d6 0x292c1f28641135a) (w 0xe4c4a58dfd0c02 0x1b3427c871f0986 0x16442aa83f1097e 0x1b3456243f1893a)) (q (w 0xfc42aa88311006 0x10742108a4a87e3 0xc4c1728628897f 0x22b40748ad08aab) (w 0x3a61f881af0656 0x18061d583a5123d 0x1672074c0e914cd 0x167627b89d7177e)))))) (q (q (q (q (q (w 0x32fc320c04d1151 0x23fc07c881310d2 0x3a42f1859d0e36 0x19ea074c45d07e2) (w 0x3a41278e0718de 0x210a074ca670656 0x127449b844b0e2a 0x3a45678dfd08ba)) (q (w 0x46c4fd40e987e2 0x16762f080e88657 0x1f543ed85df1b05 0x1b362ce80e91ad2) (w 0x1c5642d81550f99 0x1c7e42d8a570f99 0x23bc38f83d117c1 0x127449b844b08d6))) (q (q (w 0x158422e819301f2 0x3a436686010bbe 0x12fc26183a50756 0x16746fe83f1159e) (w 0x328405288ba8c03 0xe942ad86cd1a82 0x3a425f84c30756 0xfc42ce8acf1bfa)) (q (w 0x24246aa40e98c02 0x47c42143f188ba 0x130e08f87c2897f 0x208a2cec45d13c9) (w 0xc5c08482890406 0x1174338861d0cb2 0xa74118896a8c03 0x1b360b2898b0536)))) (q (q (q (w 0x422082c45d0209 0x117421a410988ba 0x139e22e84e6886b 0x42a083c45d020d) (w 0x1174244410b88ba 0x121e22e84868913 0x10e2242c45d0909 0x117421d443988ba)) (q (w 0x10de22e84368877 0xee2245c45d0915 0x117447543b988ba 0x226622e88989047) (w 0x24f245dc45d1299 0x117449948eb88ba 0x227622e889c91df 0x2912484c45d141d))) (q (q (w 0x117444d493388ba 0x177622e85dc9137 0x28aa47ec45d11f9 0x117444a493788ba) (w 0x1c6e22e871a912b 0x2a1a167c45d059d 0x117407c493d88ba 0x252e22e8b1a81f3)) (q (w 0x2fa24a6c45d17c9 0x117448d496b88ba 0x33622e80cc9237 0x2c12451c45d1145) (w 0x117418249d788ba 0x279622e8a30860b 0x326238cc45d0e31 0x117466349fb88ba))))) (q (q (q (q (w 0x188622e8620941f 0x348a4d5c45d1355 0x117443d4a2b88ba 0x1e9622e87a490f7) (w 0x2eca518c45d1a31 0x11746ae4a4588ba 0x244622e89109497 0x34c2090c45d0241)) (q (w 0x11746854a5788ba 0x294622e8a5094cf 0x35b2534c45d1a5d 0x11746af4a7388ba) (w 0x243e22e890e950f 0x3602545c45d1ab5 0x11746e44ac588ba 0x230622e88c0959f))) (q (q (w 0x28b2340c45d0d01 0x11745864a2d88ba 0x1af622e86bc95c7 0x225a563c45d158d) (w 0x11746aa489788ba 0x1622e8004960b 0x225222ecd731129 0x17844204b0d8d62)) (q (w 0x2ece0fe80f89637 0x52a5dfc6a30871 0x10ea5f0ca650b6e 0x242c21d4be587ca) (w 0x2fa619b843a9217 0x7ea637c19d105d 0x5345354b97972e 0x328601f81089933)))) (q (q (q (w 0x115622984550cfd 0xa74663cce901f1 0x346666883131a17 0x7ec5f681ab09f9) (w 0x90c5274bed843e 0x1114136841e9a47 0x12744db426d852a 0x34be0648106883f)) (q (w 0x422698c0db1909 0x103433a4cd399a6 0x35060b881e89a73 0x25fa6a4c5df10d5) (w 0x7ac012800f02e2 0x1914084810703da 0x28424bfc25f0c3a 0x942fa4d558806))) (q (q (w 0x41c0f681eb001e 0x134439888f160a 0x14ec1578ac89ab7 0x1b1449f4ac982c6) (w 0x357e14e81209abb 0x1efa561c17b1585 0x25fc18a47bf9a82 0x35c24bfc671062e)) (q (w 0x172a6a0c6710c8a 0x150414c426d84da 0xacc223826d06c2 0xb9c188436188d6) (w 0x66c2f9813d053e 0x7ac0a78153032a 0x1506338864503da 0x42c6b4c5fd1129)))))))))) (q (q (q (q (q (q (w 0x35c62f0886a9adb 0x360608f8d739082 0x2c026c1c915126d 0x1adc2594b019136) (w 0x3726101887a9b47 0x378607d806305ca 0x33426fdc19d059d 0x27d41e24dfd85f6)) (q (w 0x6bc02882010aba 0x185c2fc8cc29c07 0x38561af89ea9c0b 0x10e270bc4a30909) (w 0x9346444e19918a 0x386e492848a9913 0x387606e80750719 0x107a70fc1f70789))) (q (q (w 0x6bc5c4441f85ca 0x388e15882949c43 0x2f0a712c1650a55 0x1672713c55d0aee) (w 0xfb42454e2987da 0x38b627788649c57 0x52a717c9f90915 0x31da718c2b7056a)) (q (w 0x38bc4684e33822e 0x226c5694e2f81a6 0x1f8448887b895a7 0xfb42434ce199c2) (w 0x1f9c26987d89c6b 0x38e61f6843a9c6f 0x38ee3ed86b90ee5 0x1f0c3a9894910ed)))) (q (q (q (w 0x38fe37a88fc9c7b 0x235e047811711ad 0x21da720c2310d59 0x24046614877822e) (w 0x15560d785549c87 0x3532722c4ab0f49 0x45c4f84d4d8356 0x3926351843a9c8f)) (q (w 0xee2725c0991279 0x3936349810b0866 0x19d25d7cbaf126d 0x249425484a709ae) (w 0x24dc4d683390662 0x275a727c3750cfa 0x154a728c5070a02 0x393a729c1350272))) (q (q (w 0xfb433e8e510632 0xdd449b86db1ca6 0x3946026810a9c9f 0x1c6a544ca890bb9) (w 0x13046be49d593aa 0x395e25184e69cab 0x19a442c885020d 0x2c3c16f4e59830a)) (q (w 0x396e03c8b14961f 0x39760a081450459 0x28ca72fc6df0e35 0x7ea519c5671136) (w 0x83c46b416b82d6 0x398e4c284f89cc3 0x2e82063c0c713d9 0x2e861e183c50706))))) (q (q (q (q (w 0x17c2732c34713d5 0xdd44ea4e6784b6 0x42404a8c7e9cd3 0xbf40a54c7f820e) (w 0xdd42454e6b85fe 0x1ef43e583ed1cdb 0x19146704e6f8f82 0x39c66c185da99c3)) (q (w 0x1b021bec39506f9 0x22742d7856d0ad6 0x226c38385d90bb6 0x240cc896e8d83) (w 0x24f408382cd0042 0x24dc47a88950bfa 0x1134227867e9ce7 0xf3e1e78c8c9ceb))) (q (q (w 0xcdc5dfcbbf1129 0x6fc132896e991b 0xc5c0558177000e 0x39c2003c109015a) (w 0xf7448b40ab85da 0xd7c5a340ad87b2 0x216a0bbc3c3078a 0x44435c426589de)) (q (w 0x1ae66f2883e87bb 0x31cc6d3826f0529 0x267a738c15f109e 0x19a44398107006e) (w 0x44414a829d1406 0xbfc3be80c505a6 0x30dc3604e779ce2 0x17841f285b1107e)))) (q (q (q (w 0x8c4434859f0b36 0xc4c0bc829d052a 0x26fc37a86710a2e 0x13bc47e85dd11de) (w 0x21343cb87fb10c2 0x1df4172885b029a 0x4443be46c190ce 0x13ec2ae86c11cf3)) (q (w 0x72c17f8e7713c6 0x1b060b28e7103b2 0x6a416d8077192a 0xab443446c18d82) (w 0x57c3608da712a2 0x2fd40e88da68d83 0x2c1a738c26f03f6 0x1c18946c18d82))) (q (q (w 0xab41588da6800f 0x39c416d4e7790d2 0xa3c1468e770352 0x13e44f9428d8d82) (w 0x6bc574816500ea 0x39ac516877c9ce3 0xa4c04f815f1b9a 0x1b044278073165e)) (q (w 0x47c49e80c5051a 0x22c21585e1107e 0x29441088690d82 0x444477428d8d82) (w 0x360426988348d83 0xa404582731796 0x5c1a280bb1876 0x13ac24e8b770972)))))) (q (q (q (q (w 0x52c0438e551412 0xcbc440836d0bc2 0x182269c051078a 0x2cbe1d28017006a) (w 0x39de05e826900f9 0x39dc057807304f1 0xd444b68e030606 0x1441e2838f08be)) (q (w 0x52c01a8e0380c2 0x27441968425084e 0x5dc597857f13a6 0x134c0288881074a) (w 0x39ee35188949cef 0x92c6c04e7d886a 0x39f41f283ed00fa 0x36f403080b30162))) (q (q (w 0xa450b83a90296 0x13ac22584651412 0xcbc44084d31cee 0x1dea058c051078a) (w 0x397c2a944d38956 0x28245f880bc9cbf 0x283273bcb7d035e 0x134c2d485ab169a)) (q (w 0x1b7c1f684891b02 0x225438d869d0d62 0x13ac22584650052 0x1ac03c8e7717e6) (w 0x37c038814b00ee 0xcbc440836d1b7a 0x134e0628051078a 0xe0c34eca0909d5)))) (q (q (q (w 0x205421c4b4d891e 0x360473d8e7d8c8e 0x9dc4fb80790b52 0x18407d80b704d6) (w 0x119450480290062 0xf14197844b09d2 0x21c4408b4d00a2 0x39c6f68b769cff)) (q (w 0x52c73f84eb01cf 0x22040588b4d09a6 0x1ac73b40b180a2 0x52c07380df00e2) (w 0x14444084eb17e6 0x21ec6f08b5e81cf 0x2cc0a589f7121a 0xea40308029016e))) (q (q (w 0x112c2328a0902ee 0xcbc44080c501ce 0x39e0588051078a 0x134e33c88ef0ecd) (w 0x2cc0a589f71caa 0xea40308029016e 0x220422584651412 0x2c402883c5065e)) (w 0x90d81ce 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,9150621008333282426977),(3,3568508561317665567577733999289327619024273418),(13,60452784991338113027678348),(14,1116994972639043634),(20,1753174),(21,2028404384167864260245419238465542),(22,13651113095330943262770),(25,66498447071048940483936400),(37,14351922710003631538191),(65,7859258829188887683222),(66,990894734506721437),(68,75263491412736369298186390),(78,14462634693044667080710),(85,7248511035),(86,14315123814493300736017),(88,326708959806035515921958419251746326061089),(99,117570471175457090050416663),(102,414381198463688733),(113,10884029392041627942946),(115,21925067151206532154715282596855833591314130280496),(116,1094496220117393614),(124,1425454),(130,157232310468630),(131,157232310468622),(132,157232310435854),(133,157231907782670),(135,1008892084880678937),(144,53332219985949),(157,13578424996245335941165),(158,14905419600110310195234),(168,255045873673483133110347685898),(173,10847144907794660253702),(174,10847144912192706764806),(180,126455515504777),(181,8486322025807343861928),(185,891425031278863905493223014470),(187,1026942225639661710),(195,72541969418522507976229004),(209,19949416053143706691256326),(210,10994736874783114616842),(211,10994736881380184383498),(224,25942769225122153478127861994331950864809295323162),(227,128452353101016640017219596),(237,16108069005),(238,8892389092256384262289),(250,100067437764751),(252,792729753094307879),(270,2271877479334687806636249575604240),(276,103916131229846),(285,1378133375436881971),(286,1378164161762459699),(287,34456821090472030252384262),(292,73450656103665879947215002),(304,61057653792539602598674478),(306,8855473046524315656291),(310,616567288136468207895427080342),(312,113259898847265),(326,1080966727188471920),(340,2292159902540046336915620455915554),(349,203417369329699),(359,32438948806682),(364,123709823844385),(375,1414162722278776874),(385,12685099164),(386,53330005327897),(400,247614909629780805311978291224),(405,157235464585233),(415,12027664488512367419398),(416,12027736546106405347334),(417,12027736550504451858438),(432,616567288431679163469495738518),(446,1486237360290619402),(447,262473514573395310948597170186),(448,12175328519691929477130),(454,1053962723422486682),(463,224307486441571),(464,1630361895557636173),(467,130306893635789),(470,1819518574713471015),(476,1504245711217672206),(480,113812741644303),(487,15053052125886106165314),(494,175925820325917),(496,247617025176151133020431597584),(497,101553901269623918823596043),(503,1522266157846528083),(504,23878351220449002249256982),(505,1522279352254496851),(522,1013428126947156118),(524,8670987648569691291822),(527,1711489367120158827),(532,73752592536779443454320793),(538,1540279456911474758),(539,1540279456911474710),(540,1540279456911376406),(541,1540278906820018198),(542,68915671633582329186009230),(545,972895727079022663),(554,123314123386405014953541657),(555,129206173704365),(558,50029926785038),(559,14430150809),(560,8412728729038447386839),(578,1558296054712647754),(579,1558296054712647706),(580,1558296054712582170),(581,1558295504352788506),(584,70726329902555008782991400),(588,986403780672307293),(607,16644833313),(609,123157516566561),(610,303),(611,1094495120471548054),(614,63778184716348),(615,12618009843415447429145),(616,1288082823701569558),(617,55011880572981225491660832),(618,57491443542417847953778846112267059206),(619,1558304301049856011),(620,34760565381070958293868591),(621,1012721393541574235948188934158),(622,43433863675926),(623,1414189110826254383),(625,129207314800655),(627,1585320401323098144),(632,194620672491619),(633,194621209362531),(634,194621209395299),(636,15705358563),(637,16242229475),(638,16242262243),(649,1914089222441812010),(665,2028404386284037923462673126735878),(666,1621357445551554600),(667,9187564043226314367183),(670,7707597932361278720592461202784322),(672,8782530966338483356790589680271374),(673,1117024664621220008),(675,1040456322385240206),(682,11806974655902626807840),(697,277331515939561726010775109666),(698,1085496717511073962),(700,1058458625931321514),(701,131957302050988),(702,130307833036972),(703,131957301805228),(705,1040432130981044275),(718,50583642456090),(729,1675403390463148084),(733,134706416484532),(734,136355885252788),(740,75264229494205337832972438),(746,7707602885330583078687521311883330),(750,432),(755,1751936541212622854),(756,1121523314097250473),(757,1769950939722104838),(758,1787965338231586822),(759,14315123789751604543522),(760,282280554242613596177798856738),(761,1823994135250550790),(762,1842008533760032774),(763,15089887040847405711394),(764,3449143),(765,3481969),(766,3514655),(767,3547451),(768,130872677099352133174820886),(770,8486475169635688104086),(771,3547417),(772,222849156487367541195838406662),(773,3318043),(774,282277532887434866873424109578),(775,3416349),(776,3514653),(777,3121439),(781,74955503988154381854113816),(782,3547423),(783,14499591230488700059682),(784,62129588420650),(785,14794739135668052885538),(786,13097638680886774136866),(787,3187015),(788,12617998506),(789,3186983),(792,3186987),(795,3350827),(796,14647165200672710262850),(797,2213825487468602114080),(800,1360149215174844454),(802,3547439),(803,12618090910408166268998),(804,3186995),(807,526983834202718259),(808,3383607),(809,435807789572207562141324427286),(810,16624574905800796888285198),(812,3547447),(813,102816619511962),(814,3383611),(815,10847144907794660253719),(816,15052993577442286886978),(818,1058472370632253645),(819,136355885326525),(822,4169216388078565064718),(824,3547457),(825,14942313105852063088706),(826,247613398103517356855681695750),(827,1288077325875019802),(828,48384350666807),(829,133605160050871),(830,3357699279667998572614),(831,15052993570294320398402),(832,940939013525957978399671009436),(835,3187019),(838,3383631),(840,3481935),(841,3514703),(844,3187027),(846,8412728728487684472985),(847,3449175),(849,3514711),(851,11585037196439035723823),(853,8670992143371883397274),(854,1396163716999209010),(855,532359555005559852862892752910),(856,3514715),(858,2028478672963555933725056765018140),(860,136355549806704),(862,4280081524298156048416),(863,3514721),(864,393245),(866,126457998663854),(869,103915862720668),(870,571983612963129055019895357466),(871,3481959),(876,1053944579131490446),(877,3416427),(878,103915862761628),(879,3481963),(881,1085494518957662409),(882,8892109854235006476430),(883,1053945129088696474),(886,123159933321309),(887,128657021952174),(889,3416435),(890,3449203),(892,8634116677871190270156),(893,35365286459720864111280180),(895,14351864159359312551942),(896,71032878427068147458179243),(897,8412701696994047139994),(898,136354072371293),(900,10552654602935479763035),(901,10551947485560401297437),(905,128654740144299),(906,8855473083357954695207),(907,8707921672962785788108),(908,32989308665882),(909,424),(910,4243215057748501389391),(911,72544035498868367010684970),(917,131956429406352),(918,1121523315976298665),(922,810742502202146832),(930,1558296054712582203),(935,9187573052624927580329),(946,12618090910408166268950),(961,9150666051479267893455),(965,6510051384),(975,133605428519069),(977,127008023109787),(978,126039482614136231619428378),(979,9150666051479267909830),(980,134156727582907),(981,1121523315976560841),(982,1121529913046376658),(983,1094498968695120082),(984,1094493471136932041),(985,133603280773274),(987,1035948325248549047),(991,411078048925822023393198867443441444667426),(1003,7896044216647773003834),(1034,981902378725490711),(1035,96768768655375),(1037,963869287847886934),(1038,123709756661965),(1041,270242368068960270),(1059,1035926881885814886),(1078,1094495120471548102),(1079,136354475917425),(1080,136355549806798),(1081,3383583),(1082,2629919),(1083,32989040033817),(1084,1040432130981970062),(1085,4026925088),(1086,1288079525166710806),(1087,12617998487),(1088,113813010899089),(1089,2941215),(1090,252227969559511054),(1091,102816283074587),(1092,1008908577555570715),(1093,1094503917638443206),(1094,1026940026482163865),(1095,3383599),(1096,1035947773545725979),(1097,3579078226250094272541),(1098,428),(1099,50031738748950),(1100,2147663886),(1101,413),(1102,53332488683552),(1103,103366643802285),(1104,279807395206457740615961870370),(1105,517972787932479526),(1106,1058466873409683663),(1107,13893189703),(1108,1360149213027287054),(1109,127008023109834),(1110,133603280773277),(1111,1094495670428688586),(1112,1053921485226066017),(1113,133603012305049),(1114,129206509478030),(1115,1058448728514674830),(1116,11142297321521979711530),(1117,1771099121151471960078),(1118,1094478076094898346),(1119,1441214006924009504),(1120,1734183115005916004366),(1121,1080949679992578107),(1122,13892698183),(1123,96722109052197495193927712),(1124,136344676917263),(1125,101167352135703),(1126,100617260548135),(1127,108205613165563492789141574),(1128,1288079525166710798),(1129,1288082825849298958),(1130,1040440377856114857),(1131,30239791300633),(1132,11142315338119512449038),(1133,15033565217),(1134,34458075451054643992690728),(1135,175925820325936),(1136,136355885252793),(1137,1288082823433101326),(1138,2213875027614258954266),(1139,2028466291749516060052333485178886),(1140,1044962122311065775),(1141,252227969559478286),(1142,4169446096400049102880),(1143,3221487645),(1144,3383643),(1145,133605092802743),(1146,3416379),(1147,2580767),(1148,86322065391674),(1149,1666395090622799925),(1150,420),(1151,3481903),(1152,2629943),(1153,1711431637256339501),(1154,15385678985515638423611),(1155,1292580925502537766),(1156,1288061931168702486),(1157,1292580927314640918),(1158,21925067151206532357618607702728776863487542566960),(1159,2066283061724913541134),(1160,463901001410535438),(1161,1040432131183337622),(1162,3416445),(1163,14315123807345938333762),(1164,133606032556210),(1165,53332219920413),(1166,120411020517526),(1167,1062978718233223343),(1168,1094504467595583658),(1169,2213825487468333629454),(1170,3416411),(1171,1094503917571162290),(1172,127008023109774),(1173,118211393167502),(1174,108203104070562660382826534),(1175,2914918868503589240846),(1176,1085494517078286505),(1177,30790016974870),(1178,128653330300989),(1179,416),(1180,112162065580173),(1181,601708682971479263127449272524),(1182,2147696662),(1183,1035946125889749142),(1184,120960977658043),(1185,8634085096041432768608),(1186,121510666248348),(1187,1094498968963571890),(1188,1008926173768187931),(1189,846849518089030855946956030024),(1190,827016490278240978391219650574),(1191,8670987641972487217325),(1192,102816686727318),(1193,102816686727321),(1194,129206173802669),(1195,3383659),(1196,94909606117824643493412911),(1197,120410080493651),(1198,136351858475181),(1199,981863891188064346),(1200,1103432490267639840),(1201,522468138068213789),(1202,8486484158686758821927),(1203,827016490425324027076103684110),(1204,102816753819802),(1205,3959832618),(1206,1099011915513651410),(1207,247607957051759260403119505414),(1208,264949393987766175309473579014),(1209,11142315338119445266446),(1210,16175071328),(1211,55616786528941771532173456),(1212,2213825487468602064910),(1213,136349642858551),(1214,1117021362932006955),(1215,1072086299601816100144589045774),(1216,13208332681418425950255),(1217,8966144560948835467414),(1218,129207314800782),(1219,131955220553745),(1220,69823878784448976383066262),(1221,1040432681274695830),(1222,16443449524),(1223,1058448728581857422),(1224,1040455772025569454),(1225,118761685475478),(1226,13651108582383788974135),(1227,120410953302203),(1228,118210788810902),(1229,120960977617083),(1230,8265118744350733107257),(1231,103915594293390),(1232,96218677321870),(1233,11585073225236054728730),(1234,127007486189710),(1235,788222854663643278),(1236,13355960682153647882282),(1237,481918149437308975),(1238,481935743771099215),(1239,9150666051479267631279),(1240,1058466323049865370),(1241,7416487435123968778406),(1242,131951059410991),(1243,1711429987989159996),(1244,1013428127551529110),(1245,1117027410178801816),(1246,1094495120404332698),(1247,3449191),(1248,1035930730914758806),(1249,134706416558269),(1250,129207717552333),(1251,1026942225639637192),(1252,118211594494102),(1253,990912329042026706),(1254,1026944424662982860),(1255,136351858401432),(1256,1026942225236975816),(1257,1026944424931451080),(1258,59380809154602),(1259,63779392733266),(1260,1657386792527921199),(1261,1035928531555958934),(1262,133605831123122),(1263,1094477526070509718),(1264,100617260679225),(1265,1094477526070542490),(1266,7785513052),(1267,1053962173465329862),(1268,1094498968963555482),(1269,129207314800838),(1270,14351864157160289263626),(1271,120410617782426),(1272,1288077324331466777),(1273,1094498968359362743),(1274,133056142303399),(1275,101167352160409),(1276,2842911),(1277,8965919311140156309530),(1278,1711431637659377756),(1279,53332421525578),(1280,247615514018881117783834509318),(1281,175925618802717),(1282,1630365194696540234),(1283,7342524800849396482188),(1284,1026944424662892697),(1285,12765628837499559862301),(1286,134702725243050),(1287,1288061932712206361),(1288,1040449725517127830),(1289,1558298803491651610),(1290,32039412254177977467748358),(1291,120410416455822),(1292,12765628834750780792858),(1293,1094498966815842487),(1294,102815746965565),(1295,193138595101796550231355113478),(1296,1085494518957400233),(1297,123314123386402266375880770),(1298,53332421574688),(1299,126455716888743),(1300,972895731106570441),(1301,62126366777376),(1302,53332219789341),(1303,1080963976328511545),(1304,517972787932512298),(1305,63779258589244),(1306,10551947485560669921312),(1307,6510305368),(1308,14497276083),(1309,1040450275608510671),(1310,1035945575932575944),(1311,1058466873409683661),(1312,11806425144171730042905),(1313,117570950840356346630725647),(1314,26391433527334),(1315,1013430876934185105),(1316,1012721393541574235948188811274),(1317,3579082731498989117472),(1318,1842027227269890082),(1319,118209849516210),(1320,32989308600346),(1321,601709892008019875145216278732),(1322,1117024664621359281),(1323,3288653839),(1324,73450729886136926427529384),(1325,1053962174002225353),(1326,13892698187),(1327,14161477815),(1328,2028456387322359838346025126608906),(1329,68917073739274662092333259),(1330,16376553698),(1331,53332421484570),(1332,188022327369750),(1333,108816532138533191453835302),(1334,1099011915446182062),(1335,1630427866926506058),(1336,1117015867252736089),(1337,50031738871840),(1338,2292159900726768337504863288311823),(1339,1526756559844098054),(1340,2028404386283927211470834052063238),(1341,145657470096019569166547312004427082432546),(1342,113812742193227),(1343,12175256455500821782571),(1344,9150688574425945243852),(1345,8966144560948835704986),(1346,1630365194696343594),(1347,436899197472735257),(1348,4026990624),(1349,62126433886240),(1350,136353267449953),(1351,14020043460559512240179),(1352,1080993118353596618),(1353,8966198612941531087050),(1354,1080993118353457354),(1355,127008090284239),(1356,101167351095319),(1357,2028466291749552967052931537059846),(1358,120960977641626),(1359,13208377720163478675494),(1360,1666430276203339874),(1361,252563344724350999822212349958),(1362,8855495625552529318092),(1363,118209782366374),(1364,190221619183645),(1365,990895282853224588),(1366,118211594076231),(1367,14497276102),(1368,1121523315976626377),(1369,8966203116541158547657),(1370,14905419605058649391138),(1371,824258249557745814),(1372,74962366992199753001500882),(1373,1094504467595583690),(1374,1378133375638200343),(1375,1085496717980950733),(1376,120960977617053),(1377,31738066224965565326655522),(1378,517946946456313882),(1379,4280081524847911862304),(1380,72846303851798961763590289),(1381,127008761258150),(1382,136355885252797),(1383,63779258589276),(1384,133603213525146),(1385,3758489632),(1386,129207382008015),(1387,12349530267),(1388,1080992568462647392),(1389,1094503364862263450),(1390,3959816224),(1391,114856808120259114409836573),(1392,133605831172279),(1393,188030850195478),(1394,118761684885527),(1395,120960977158219),(1396,1094477526137757862),(1397,972878685320454280),(1398,8634058125027982229646),(1399,1026942225773822109),(1400,2150183021712667094620374800023562),(1401,1085496717980852429),(1402,1121521666105204940),(1403,2150183023526277184971203076702218),(1404,1121521666105114777),(1405,14765744330),(1406,175925820325920),(1407,175925820260384),(1408,4026990640),(1409,247605539200129040543652315146),(1410,1288072927291637782),(1411,102816619479190),(1412,134706416484541),(1413,1094478076094898333),(1414,347),(1415,579412764798945852448534831245),(1416,130306826453197),(1417,1094478076094898330),(1418,1121529911972421813),(1419,129206509478086),(1420,1058472920455176397),(1421,136905438937184),(1422,1080993118353580234),(1423,1044962122311327951),(1424,544759813907237043329574289551),(1425,1035947225669820618),(1426,1058466323519676623),(1427,1040451924875927757),(1428,120960977592525),(1429,127007486197961),(1430,1058470170803519662),(1431,4482915186817837864342136248475790),(1432,1080993118353580239),(1433,1058472920723677391),(1434,62568626423976765698785326),(1435,487301631484064890391735115939970007236679),(1436,118761685926041),(1437,15089945614031377539106),(1438,1288077325875019790),(1439,34458075464566542386429992),(1440,133605361270971),(1441,13893156879),(1442,927841586380546102),(1443,1026942225639629000),(1444,133604757094517),(1445,7896134288640320413774),(1447,15100985398),(1448,1080987069697146934),(1449,12214460470),(1450,16174727222),(1451,12214730806),(1452,1121496369283588150),(1453,113261912268854),(1454,12214599734),(1456,1080987068086222902),(1457,8080642292014457733263),(1458,1058448728716075162),(1459,1094503917571096746),(1460,14020034456107492974621),(1461,1080977172481187894),(1462,8892384613397849047212),(1463,15089733922307694616582),(1464,1711543786435682336),(1465,14315123789751940145186),(1466,14942272563556993163270),(1467,1026944424931295389),(1468,1441184319908610073),(1469,14905419600110645796898),(1470,1058459725644292241),(1471,102816485294234),(1472,136901412388918),(1473,132503365746742),(1474,1058449279075868826),(1475,1094503917571219669),(1476,1035927981598785678),(1477,32039412254177977467789318),(1478,124807925784691),(1479,1040455773166624934),(1480,1044962122311000233),(1481,8670987648019868508330),(1482,8670987648019868377263),(1483,8597218666330316988586),(1484,133605831172283),(1485,1121529913046163637),(1486,1040428282691272873),(1487,1288079523354746894),(1488,8523422703179605336206),(1489,1612398074918617126),(1490,123157785034785),(1491,1121523865061097589),(1492,8523413693780991590574),(1493,129204025663563),(1494,11031603344631304355874),(1495,63779392602162),(1496,16644972640),(1497,96768432914478),(1498,11437499272096421175334),(1499,172627285393437),(1500,3652689537967054733318),(1501,1044962121573064870),(1502,1445686270402904102),(1503,48384350666774),(1504,8855495625552529277082),(1505,8855495625550381531290),(1506,133605428519099),(1507,12349530278),(1508,8486511180284925698087),(1509,16376553623),(1510,10470162465),(1511,126458401571015),(1512,129207784546474),(1513,8855504637700055998634),(1514,69521499588903459315114023),(1515,1540279456911474743),(1516,123155772080189),(1517,125907906732129),(1518,1080990368231374945),(1519,1080966175620202523),(1520,9187573048776301314216),(1521,1085496717980573866),(1522,1540347076876484630),(1523,1823994136123162639),(1524,12618036865013211848726),(1525,1117026313418776754),(1526,599232802376341099175820443793),(1527,1094503917571063974),(1528,102816753819818),(1530,101716571013289),(1531,842269349196808334),(1532,1080949682140356636),(1533,1080987068354658362),(1534,1080966174814773306),(1535,1080983771161567322),(1536,1094501167718318230),(1537,833262699832221838),(1538,1085496717980590253),(1539,119857237205085),(1540,8486321992267675230262),(1541,684626315781611544),(1542,1058470170803527855),(1543,1080987063388069905),(1544,1053944579802652841),(1545,65289410570967669760229521),(1546,136355549151311),(1547,990912328639144093),(1548,1035946675981107400),(1549,13355929156955920621615),(1550,1094503917571219657),(1551,11142099159290017587238),(1552,614090803558139179633424580776),(1553,5030631863957386563715866889134251),(1554,119861063303371),(1555,12349530151),(1556,8892398125847945208020),(1557,1040455772025569327),(1558,8634085116382599127127),(1559,1094503367748239538),(1560,128104850071694),(1561,1053962173465329806),(1562,1053962173465305230),(1563,1008921775722152029),(1564,109412682432649),(1565,65288783476248604570755208),(1566,927841582420713487),(1567,75263159357832243644145800),(1568,3506273),(1569,1117026313418735794),(1570,14497276059),(1571,1058466322848276625),(1572,15101018170),(1573,120406858768467),(1574,73450914556265487358607560),(1575,13208386729564038815782),(1576,128106460790951),(1577,247606446115881703097323814922),(1578,70730646931632093518160014),(1579,9150666051479267508390),(1580,1558296054712647739),(1581,113812742463633),(1582,8707921672960638042284),(1583,1080993118353195178),(1584,136351522848936),(1585,846824135148410040490903928854),(1586,13355924648408021327914),(1587,130307833028780),(1588,7969961814929762943129),(1589,9150679559526753444023),(1590,13651113095330339184727),(1591,8634058060696819982379),(1592,124806650757288),(1593,8412557571359201657000),(1594,136354072854621),(1595,10551929466763308433433),(1596,247607957051772773401427722255),(1597,129205234262191),(1598,1099011914909573335),(1599,1012721392766761445256486690830),(1600,15089733908563195256842),(1601,990912328102273181),(1602,68915671624569631903293594),(1603,846779546229620893),(1604,102816619511959),(1605,8412710711340798935190),(1606,463919145969901590),(1607,1040432131183337627),(1608,103366643867818),(1609,1080993118353236138),(1610,103366643867802),(1611,1040432681274720431),(1612,108816532386236119097557032),(1613,111833718681875605451677746),(1614,11437499272096421175318),(1615,8375664084311025746090),(1616,1288072926284922897),(1617,1711429987989159965),(1618,123159127375905),(1619,1053941280395296874),(1620,927840490828922958),(1621,8486430115490425069607),(1622,101167352160422),(1623,119857236893723),(1624,8265123242997524987979),(1625,117659959230487),(1626,963872585039691799),(1627,8486186851289478258711),(1628,16644972577),(1629,1008905284121591904),(1630,1630414672786972714),(1631,1117019163639275559),(1632,12322888959833657655343),(1633,1396163716999208998),(1634,411077715929231053555777641852316439298054),(1635,127005942538286),(1636,1094503916765667511),(1637,1121529911972405426),(1638,70730683775565250262589585),(1639,132506990739505),(1640,1441214007192444960),(1641,1771099123350495215630),(1642,175925887426585),(1643,4560929806862309745321056384879668932037148706),(1644,134156727550135),(1645,12550840477),(1646,1008919572671488015),(1647,2914801762269296590870),(1648,1072126804667926817365226283022),(1649,1080965627274182828),(1650,1099011913835569335),(1651,1062978718233125037),(1652,127005942538415),(1653,15052993577442286829634),(1654,289712427748052568062283882530),(1655,747805852612901954708832616486),(1656,9150679559526484951190),(1657,13356375013869389955087),(1658,14942313113000029519938),(1659,15053052125886978695234),(1660,8966176092743230144678),(1661,1080993118353318063),(1662,1094498966815826071),(1663,1630397080600928330),(1664,74962256293718159898493070),(1665,52174511276858908223245567086349860904),(1666,1288112512663248928),(1667,1040432130981740587),(1668,9150666051479267631270),(1669,127005874397230),(1670,111829881547431942942285874),(1671,65289410679054060817121425),(1672,828762948696719399),(1673,123709554950237),(1674,1085494518957334697),(1675,65889777844154731103076358),(1676,11806956639300933353504),(1677,35365286554300854601007156),(1678,123323641973908741550309414),(1679,59485224696296469153607600217912557602),(1680,103916131229862),(1681,118209849516213),(1682,11843219566322291957792),(1683,30225580694797580841009167),(1684,101167352111273),(1685,842272098311438490),(1686,4237277715955412624493726247339979386374184994),(1687,1288061931168702478),(1688,68916852234211894783967389),(1689,1441182120080048145),(1690,1711431636585504828),(1691,113260167282749),(1692,2028471242300489109524074928881670),(1693,1080992567254663265),(1694,108202661326189092844003375),(1695,117269494108169190139822114),(1696,130872972157180921396854798),(1697,2028481147634597981883036885663750),(1698,1288108114348269600),(1699,73450914520225143050780768),(1700,16242319474),(1701,122407096840666035289022479),(1702,1058442131310518414),(1703,842269349196734606),(1704,136351656902713),(1705,1414224295265525810),(1706,1040451924875927702),(1707,1053944579131293735),(1708,824254950418817166),(1709,1022662088029662530512739385376),(1710,8486470661088258408598),(1711,101711335850013),(1712,118210050850999),(1713,12765583798203945533455),(1714,131951865233469),(1715,1080983767806246939),(1716,287),(1717,127005942538409),(1718,1745010702),(1719,100615380738087),(1720,16242188402),(1721,16241279072),(1722,11806997156850347401248),(1723,247617327739620402908436430882),(1724,8707655931444491026493),(1725,837769592356388891),(1726,66498483964537087903039633),(1727,128657893703713),(1728,16241279009),(1729,381),(1730,1612413468081176614),(1731,13208332681419566997542),(1732,2028404384168011874736454016098319),(1733,1080992567254687822),(1734,1080977172749623354),(1735,1053962166686457949),(1736,544750745893543643508466991252),(1737,19109680895795185690677187267669344262),(1738,1080987069697179706),(1739,1026919682966642856),(1740,108203104088588605979025455),(1741,123155503644705),(1742,8855491099955487432747),(1743,927843781712404495),(1744,133605092688055),(1745,123313975794438577060413468),(1746,85772108308513),(1747,1080962878159519856),(1748,8855473044873370263623),(1749,136351924838427),(1750,136354073100315),(1751,981883686357368922),(1752,136349911621725),(1753,927827291655610446),(1754,1080949679992873053),(1755,114856808354500720858873916),(1756,1089995916742942889),(1757,8523418197380820164758),(1758,119857237147681),(1759,9150593986187239162008),(1760,11585672299652530274351),(1761,1040450275608486038),(1762,1035941171577012321),(1763,1053955570086527073),(1764,11878760480),(1765,810742502202245148),(1766,8855401009271242760281),(1767,10470228001),(1768,8634085150470546735193),(1769,7895909108658951888924),(1770,120411020517559),(1771,1360149213027319846),(1772,8966153550553756844182),(1773,8634112174271495790734),(1774,1080947479962837025),(1775,1035946124346056878),(1777,116010759012502),(1778,16644964449),(1779,6789108968389319205000),(1780,118210050842790),(1781,1058448729051619482),(1783,1085468127255675049),(1784,11142315349115366932527),(1785,69521130730622216419066004),(1786,16309305499),(1787,109412029908202684592807978),(1788,981897976048525402),(1789,481917599077490714),(1790,1441214006319906845),(1791,463901001343385614),(1792,123159932780577),(1793,55188683510457284297179973751346658824977829181292577341394179213589281357964),(1794,1292580925569687590),(1795,136355751174322),(1796,10589525526351155003451),(1797,13355951674954057736271),(1798,15033663521),(1799,1085463728604979342),(1800,7969961801733878521992),(1801,1441214007192518703),(1802,1058466323519627465),(1803,1558298803491717194),(1804,12618505269611430862870),(1805,1878051077896093722),(1806,1053962723153895575),(1807,932353986262294695),(1808,8671005645374336917646),(1809,1121496924475957398),(1810,1040455772025577647),(1811,8670987630975223414938),(1812,517964540790104090),(1813,12765664862997775466522),(1814,1117021358166696035),(1815,3357676757270472687630),(1816,1121521663957368985),(1817,1288077327485755417),(1818,12765664863547799822362),(1819,4908882922159277873238764220268566),(1820,12618090910408099020822),(1821,96722330548270654896406560),(1822,554663030772336848386302378016),(1823,371),(1824,1396214296614469687),(1825,1445703312900284454),(1826,126039482614135679782985754),(1827,157236001456153),(1828,1932092074401251350),(1829,47832447057946),(1830,1062238995113066032879649374222),(1831,517972787127312463),(1832,1288072927291588630),(1833,199018785882147),(1834,68009641239055374371422353),(1835,1585320401255989280),(1836,6826056503580221866120),(1837,1121529910428868763),(1838,131953543487662),(1839,58830449360938),(1840,508936997617057817),(1841,1035952723563503758),(1842,1058472920723611849),(1843,282280554353321082217820389410),(1844,486447589735653418),(1845,1026924631440031901),(1846,12765628834200420999194),(1847,7018293144695921571928420030791706),(1848,73449143452635238231269527),(1849,17780452848009836217045239751548076058),(1850,123314123386405015691821122),(1852,131951865233441),(1853,343),(1854,846816881224395287228716867654)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2563619,get4 s2563619 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2563619 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x274421284271c05 0x14459784c9006a 0xa745694b4d874a 0x2ddc00b8c3b16bf) (w 0xe940a5857f169a 0x2204073890d09d6 0x88c10f82270162 0x2cbc4e940b18406)) (q (w 0xe0c50484eb0972 0x2204028821f0162 0x39e22584d28163 0x19e407381110ecd) (w 0x191c3b844d38896 0x1a8c2ff89590d82 0x134c66c88950bba 0x2dc05980fb0c52))) (q (q (w 0x18419781c903a2 0x112c10183c5030e 0x39742de84650052 0x2ce07c847308da) (w 0x7d42948ce10bb9 0x2de01b8203013e 0x1ac438385ff0d01 0x3ee44a889b0bba)) (q (w 0xa6c0a684c503d9 0xae407d8251098b 0x80c05b80b9030a 0x3ee01b847314aa) (w 0x13f42ee852b19c1 0x1bc14a85a903ea 0x2dc07d806d016a 0x29541018aab0c52)))) (q (q (q (w 0xdc239846d0b7a 0x1fc06b8e54816b 0x2d40e88301060e 0xeec389805f1412) (w 0xea472e80f90166 0x28245a385e3070a 0xc42059c0b108e2 0x1da205ace3705d6)) (q (w 0x20ca05bc7710e8a 0x231a07dc59f090a 0x1f9a0fac7d91b7a 0x10bc0fa8647019a) (w 0x1f411880b501f6 0x1a8c06f829d015e 0x226c33488fd0dea 0x2be44a86b1016e))) (q (q (w 0xbac0668dbd10f5 0x2bc05e808b1c6e 0x13b444a86b1016e 0x7240e8855d0c52) (w 0x24e40c3806103aa 0x117c014835112da 0x27441968425084e 0x12741b6820316ee)) (q (w 0xcbc27583a5071e 0x30c0e98ce2815f 0x251400b807f00c2 0x178c05883bb015e) (w 0x2572057c0b309d6 0x30c05d8ce3013e 0x109c03f84c8816b 0x2bc1e2805f016a))))) (q (q (q (q (w 0x178c27585e1074a 0x1312057c0b10166 0x3e404f80b500da 0x2bac01b8ce312ba) (w 0x274c49c801700c2 0x178c27585e10972 0x80c05783831412 0x1dc24d40af8162)) (q (w 0x289c04f86c50536 0x2bac1a38ce312ba 0x178c2f084e913a6 0xf0c1de805f15f6) (w 0x3952059c0af0162 0x338c6f3807f00e2 0x13ac50483af03aa 0x13a403f80b4816f))) (q (q (w 0xf0c02f805b016e 0x2bc05885e10bc6 0x338c262895c816f 0x2d4034806d0182) (w 0x178c2f0820309d2 0x39f46c040b581f2 0x112c44a80e70d46 0x149c27b8db908ca)) (q (w 0x8b4671857b02fa 0xa45e783af03aa 0x13ac2328a0914aa 0x17c02d832f016a) (w 0x17841e183bd006e 0x2bc05882030bc6 0x1e0202dc0b70166 0x34c3f2405f8222)))) (q (q (q (w 0x2d2442040af9062 0x3241798ac50bb2 0x2ce5b280f88163 0x38346518dfd107a) (w 0x2c42ef87db107e 0x24dc33889151086 0x1cc0708c370bba 0x3e2058c07500e2)) (q (w 0xb745b282e51516 0x8e452b828a816b 0x226405a87db15ba 0x177c41f85dd0cb2) (w 0x15c424e80aa816b 0x209c2a08af1092a 0x33c18782a1053e 0x3274069896b01fe))) (q (q (w 0x1fc41768239158a 0x20fc32c88370f1e 0x27bc63140b78bbe 0x54061844b15f2) (w 0x336c17f814b1c62 0x28405b87db05ba 0x43446d81170ea6 0x22c41c8545016a)) (q (w 0x1d4034807100e6 0x1a8c2ee80b10ee6 0x20ea058c841112a 0x21040a584ef0e5a) (w 0x30dc2768bcb010a 0x26dc2a785ad093a 0xb940e581931466 0x20e416e82e30dce)))))) (q (q (q (q (q (w 0x20fc03a807100e6 0x24dc48a871b0dbe 0x2162ef8ad9107a 0x209c42080d31589) (w 0x12742d684951796 0x1c417680ab1466 0x2b6441e883f00ea 0x4943a940b58bbe)) (q (w 0x86c61b82a30e62 0x43418a89b70626 0x1f6c16e808505ca 0x1c4039883d016a) (w 0x19c42ef883f00ea 0x2d649b89150bba 0x130c05888b91a8d 0xc440a6829d0526))) (q (q (w 0x2a2c3388645148a 0x64c07c85dd041e 0xb741718b6505ca 0x20fc03a807100e6) (w 0x8457840b78bbe 0x34c08582cd17ce 0x15c424a813d104e 0x16b42ec85d7093a)) (q (w 0xa8414f80b10b52 0x22c41b878f0fe2 0x20fc03a807100e6 0x187417685450bbe) (w 0x24dc48a85dd0bfe 0x3d2058c0b70fb6 0x38340d5849d0602 0x16b42db81fb0bb2)))) (q (q (q (w 0x80c10785a901f2 0x237c086814d1082 0x2c41898289193a 0x1a403880730116) (w 0xbb42ef883f00ea 0x24542ee86590ce2 0x2c605b87db126e 0x4f440280490be5)) (q (w 0x209c10a82191362 0x33c18a889916f2 0xa4723811701a6 0x1f0c04f80a50ea6) (w 0x1774338861d0162 0x1fc405b87db05da 0x1c404588370f1e 0x2c62ef883f00ea))) (q (q (w 0x21f424e8495104d 0x336c0a540b78156 0x72c098812d1ab2 0xb7417186e7010a) (w 0x187401b80b70fb6 0x1d4c08b85dd1132 0x2b6405a87c3013e 0x22c41c85df0162)) (q (w 0x210c03a807100e6 0x2c60c9896a810b 0x2eda05ac239059d 0x8e450780b791ee) (w 0x37e1128b9c819b 0x39e64e890115f9 0xc6c18f854d0ff1 0x4c61f2848a81f7))))) (q (q (q (q (w 0x10e421d840b07e5 0x175c20b85b28393 0x226c38382ed0156 0x218c0ce8a4483ab) (w 0x29e408341f58fce 0x25414f82a105d2 0x2264569887b0c3a 0xb9c2f742cd8bba)) (q (w 0xc4608189ed0596 0x24f449986ff1a7d 0x17742ff85330622 0xa8402180490623) (w 0xc5418b82cd05d2 0xc4a166c89b0cd2 0x5bc0ba8285057e 0xebe2b38cbc871f))) (q (q (w 0x10be06e86ef0719 0x23aa236c1251825 0x22da239c2a3011e 0x5f60d781fd02fa) (w 0x1445ce84fb1729 0x13160be81af0446 0x134e1518117121d 0x2e405e8367138d)) (q (w 0x13a606b80f086cf 0x15ee15782ab1b5d 0xa52340c04d0771 0x2cf2389c2ab0482) (w 0x21ea3a2c0991216 0x8840a548c785ca 0x9046f781fb1203 0x202c6868800921b)))) (q (q (q (w 0x243e4018811101a 0x20ea49cc11f1b35 0x114439049439286 0x2274625843692b3) (w 0x38e24aec8fd0d3e 0xea401a49c7866e 0xb6016882e806b 0xea641f8ad913b1)) (q (w 0x2c0a4e8cdcd107d 0xf444a44a0f8ad2 0x359418a49499ace 0x2956107880e944f) (w 0x26da575c11f1071 0xd2c0144b2f9b06 0x2d360d7855c9693 0x292a5e7cd6911a1))) (q (q (w 0xd745614bf38946 0x25a40a54ac38b16 0x33a45c04c1382fe 0x2e0467487d09703) (w 0x2e0610a820501f2 0x4f461dcbe71131 0x3e410785df109a 0x24412c8175026e)) (q (w 0x2264521893c98c7 0x1f0c2288e189487 0x290c3de80510bc2 0x1f3411d821b0e4a) (w 0x188c2f785df0c96 0x4dc6318ce90f8a 0x29a412c8175053a 0x3e2311c0910546))))))) (q (q (q (q (q (q (w 0x2154674813d1876 0xa7409b86230fa2 0x244534825902ea 0xa741518b810546) (w 0x192e0b18b068c47 0x3ca534c0b71211 0x165469a4b81818a 0x24541658c3b98b2)) (q (w 0x34c30a88f5124a 0x1c6262cc4a311a2 0x204a54cc93d1532 0x1e943354c638bbe) (w 0x47c41a8db10626 0x332417f82e5018a 0x13e4638889f1bd6 0x286c15582af1bb2))) (q (q (w 0x93c459809f053a 0x36c44b18780997b 0x29b406b811f0b5a 0x286c48984f70dce) (w 0x93c459809f053a 0x338e052844899c3 0x1d82479c34b11e5 0x1d82670c5df19c2)) (q (w 0x32f62ef8ce1197a 0x1bb4706896119c9 0xbfc17280dd00f2 0x52c14e889f16ca) (w 0x376438984f902fe 0x381c678829b052a 0x1d4c04f85df049e 0x1bb44b14961997a)))) (q (q (q (w 0x3742d687731c1a 0xa743738a6d01ae 0x244c678829509ee 0x32f43a98961013e) (w 0xa6a4b0c5df049e 0x93c5e58cd91826 0x258e58989e30396 0x199c35e8bc51069)) (q (w 0x258a35ec2e50b5a 0xa524b1cce500f2 0x2c2c43f87811abe 0x29c235ec24f0d7a) (w 0x258c35e844b0cf6 0x25d4091824f1c0e 0x178c2ef8961014e 0x204c2e089628d7b))) (q (q (w 0x72c43f48099012 0x22cc13849619912 0x39c407c820f0c76 0x203c1728c890326) (w 0x93c4048295029a 0x202414a887f0d7a 0xac4409463b849e 0x9bc64481cb1952)) (q (w 0x18ec4ef8ae910fe 0x202663889188c77 0x93c4f181cb1826 0x2bb248cc26f02fe) (w 0x267c6ec89270a46 0x5fc1398c710b42 0xc9c14d891901ba 0x14244b185c111c2))))) (q (q (q (q (w 0x279a4efc24f052a 0x21cc08349e7924e 0xdc16c83130cd2 0x1794470842313be) (w 0xb9448c8667018a 0x14244b185c1053a 0xb66127829b052a 0x1704470832713cd)) (q (w 0x227c06e8dd90a46 0x168463882d91626 0x5fc284896304e6 0x286c127829b052a) (w 0x42216cc24f052a 0xc942de85e11272 0x7bc32185fd147a 0x6cc2ac83c3006e))) (q (q (w 0x39c40a6816301f2 0x27c052808b15d2 0x25846388c890326 0x33f4284896304ee) (w 0x1c024efc2d910fe 0x22620d9c1b309ee 0x14401b8033021a 0xc9419381b3087a)) (q (w 0xa3c2e086670b7a 0x258413b8d2b13be 0x258c644807100d2 0x21fc67e8509014a) (w 0x93c31d82d90116 0x246458940338d7a 0x6ce12782950536 0x52a147c24d0525)))) (q (q (q (w 0x36ec27c42d99012 0x367231dc9470802 0x6b45f146bd841e 0x202615589f68e03) (w 0x3952115c22b1591 0xeac1d349198252 0x16e095805a874f 0x2bc2239c11708e5)) (q (w 0x4645434961826a 0x277e18e8d3892c7 0x364a4f3c42b1cf9 0xc2469649f7863a) (w 0x2a1e0528d5c94db 0x389a1b0c0a306c1 0xf7c0274ac9835e 0xcbc21d404f87a2))) (q (q (w 0x7642be4aed878a 0x2bc60c685288afb 0x2fa2585c12f0185 0x295c6614be38132) (w 0x205e101881694af 0x240a5f4c0371251 0x2443a842f185e2 0x125c47c87689207)) (q (w 0x322623d849d0962 0x43e6d2810f0ea5 0x121e24389f9020d 0x234e1768e0911a5) (w 0x1f024fcc57f0e2d 0x3d265ec751011e 0x645854cd99b22 0x2e440c48b9c9617)))))) (q (q (q (q (q (w 0x200c06987d48313 0x33f60698e6c99c3 0x16aa696c1ab02d5 0x24f269cc40504a6) (w 0x2b647344d47811e 0x35764138805107a 0x38326afc259047d 0x16f26c8c10d01ee)) (q (w 0xa7c59d4d938846 0x36960508de69b37 0x203a6dcc88d1c21 0xdc4714dbb809a) (w 0x3766050807c91c7 0x378617682fb0ed1 0x24026f6c4a31005 0xcdc21a4901844a))) (q (q (w 0x381e01880f69c07 0x4f459d82a7062d 0x382619086730cfe 0x1b42713c39506fd) (w 0x8c44894e378c4e 0x164427684fb0b3e 0x36a66d4880e9c73 0x139a72ac0990f91)) (q (w 0x10044e54ddd9bba 0x198633084e69397 0x176c5b881c30bdd 0x397618a831302ea) (w 0xb2401281b912c1 0xd6c0e04e6d8596 0xb445fa80b88383 0x13a2738c07300da)))) (q (q (q (w 0x23cc61744e980fe 0xa62479c251080a 0x28c15984470a42 0x39de453843a985f) (w 0x286273ec25316c9 0x34c3b44e7f961a 0x32be65787d90196 0x3932740c19d1019)) (q (w 0x6745284e4d8bfa 0x10c02488e69d07 0x3a1e1cd84849d0b 0x1f02744c11b0e5d) (w 0x46c4bf4d7b9af6 0x21343fd89b50e76 0x2bc45744e8b8f2e 0x393470d4af182c6))) (q (q (w 0x1341ba8937112a 0x3a3608f8a729c37 0x22f259bcb370a29 0x3a20e6c1d7039a) (w 0x307c2f741d7937a 0x307e14f82a116e6 0x1160cd80451bfd 0x3a3e1ca839d0a99)) (q (w 0x3a460bd81710a2d 0x323a749c5e311b5 0x13dc6fa4c8f84a2 0x1ebe1fb87ae9d2b) (w 0x3a5e3f184ef0fc1 0xcb2604cc090f95 0x14d270acb251c2a 0x1a4c1dc45358dae))))) (q (q (q (q (w 0x3a66348871a8daf 0x23f42a589bf1a79 0xcdc74c83b91bfe 0x3a6e31a81a68a97) (w 0x19d274ecd69020d 0xfac63280250676 0x28641dc8e8f06aa 0x1a441ba89ad09de)) (q (w 0x2254358871b0dbe 0x286608d873a8ceb 0x1e9a238c47109d5 0xcb274fc5250b86) (w 0x2b025c3cb87183a 0x122a60ec3fd15de 0x3a8e1f68ea181a6 0x25fa752ce3f0b3d))) (q (q (w 0x2812753c20d007a 0x3aa641f883d1286 0x2062755c2fb0ef1 0x1404414885118da) (w 0x63463948198a0e 0x31b628582990536 0x2cb2756c1170ec1 0x3a9c2ee4b2d870a)) (q (w 0x1f6c515883e9d4f 0x2bc723875c9d5f 0x2bf443a887c9d63 0xc4c1018d7890eb) (w 0x1d40d94d79862e 0x196a4f9c9f300f2 0x192c27d465b81ba 0x3ace03889b08c97)))) (q (q (q (w 0x4443bb4eb580ea 0x34ac657859c9d6f 0xf9424e807900f6 0x36f42228c690556) (w 0x3adc27580a313a6 0x38340868dcf08ca 0x25141a487b698d3 0x11942758c69068a)) (q (w 0x383408680a3082a 0x171c33d4c699b9e 0x227c07c4da19b42 0x35d41728de11d6f) (w 0x374c44e4eb98626 0x35840388c371c1a 0x93414a807512a6 0x2aa75dc5e10ee6))) (q (q (w 0x1df475ecadd0b0e 0x383475d87690bbe 0x2b5c52f85e1186e 0x17845fc877295af) (w 0x241449b4ebb8bbe 0x1dc46578ac50efe 0x2b5c3b385e10ee6 0x131a657c2ed057a)) (q (w 0x1dba75fc0a108d6 0x21dc3a08ebf1c96 0x32bc1768ad70ece 0x31461b8ebc90ef) (w 0x1df42f0840710ee 0x194a43bccaf0bbe 0x17bc521876d00a2 0x1d8c3ba80e7053e)))))))) (q (q (q (q (q (q (q (w 0x1dfc11c82ed0ed6 0x2472329cad70ece 0x2643a0802908d6 0x21dc329808b011e) (w 0x8641018ad70ece 0x1c8c10780f9042a 0x32bc2ef877d0436 0x314528465395ba)) (q (w 0x178470686528e47 0x2d943658b848ca7 0x21de1728b2e8d97 0x275248ec5df0efa) (w 0x159c48e86290326 0xf0c1b686cb0ef6 0x177c3be805117ee 0xa8463c46cb9d76))) (q (q (w 0x2b4c17c82f512fe 0x24761078a8b0bba 0xcbc4a086790edd 0xf1424e8c0709c2) (w 0x247407c80510d96 0x1d9c3b587630eea 0x1db475d8e0d15ae 0x1dcc2ef877d07a2)) (q (w 0x1b2e32987690bc2 0xdb444a86b10911 0x2fe43b680510786 0x1dd448e80f907a2) (w 0x17843b9876b0ec6 0x2b5c3b385df0efa 0x31406e87710dda 0x1da42f08e0d0d96)))) (q (q (q (w 0x83c5d946538ca6 0x351c3a046cb8406 0xab415a80c50ece 0x1dea3b1c65312d2) (w 0x255448a876f936e 0x3ae444f866b05ca 0x194c14e85df0efa 0x22623bac5e11c1a)) (q (w 0x10f4047891d806e 0xadc0bf87670e82 0x1d8c3ba8dcb0562 0x194c2f087771c1a) (w 0xc1c4aa876e887b 0x7ac0c9862905ca 0x223c48a83c3006e 0x22fc3b686690cd6))) (q (q (w 0xa742f0877307a2 0x10f407c820f0ca6 0x178470685df0efa 0x1de45dd8dd28ec7) (w 0x375c45c84e7029a 0x19bc3b6888f0d7e 0x48c52083d10cd2 0xad40c987670e82)) (q (w 0x83c3b18bf1055a 0x17843b9843d01f2 0x194c2e285df0efa 0x1440f580f8887b) (w 0x15841e18193006e 0x15943b68bf90b0e 0x26dc2ed83d10ef6 0x19a4335888f122a))))) (q (q (q (q (w 0x1df42f087730626 0x3784329829d0bbe 0x10f62f08e0d087a 0x17843b98afb180d) (w 0x284a21ec43d093a 0x1dcc06e8771161a 0x1d0621e836d0bc2 0x3e46e580371805)) (q (w 0x35d475c81070406 0x177c338861d062e 0x25a42ee8653053a 0x38323a0c6530e82) (w 0x83c56947638bc2 0x25a41268d2a8edf 0x194c3b18741018a 0x1ab451c80288eeb))) (q (q (w 0x171c14e86690ca2 0x3144b48d2b0462 0x1d9c32987630e82 0x159c4ea47418eea) (w 0x31ec314877b0326 0x35d418980f905ca 0x177c3be87630e82 0x10f41b68653053a)) (q (w 0x1d0614e8a88887b 0x383421e8de10ca6 0x15dc2b0443d8bc2 0xcbc01b87448ca7) (w 0x16362c685268eeb 0x315a21ec43d0f01 0x150a0c6c527031a 0x2cf20c7c369031e)))) (q (q (q (w 0x187432c831714ae 0x25a405e43698ce2 0x1de603c806f1a56 0x1de403e80811a55) (w 0x1de65a483c48103 0x25b24eacbd30ab9 0x178c23c496d8b7e 0x16bc27889d69487)) (q (w 0xdd42f98a010d8e 0xdc4c74a0186ee 0x4e46328794931f 0x39fc4024a57826a) (w 0x1bf40ea4ad7907a 0x25ac59d859303ab 0x1b7c2b382ef0a9e 0x28cc2ee85ff0e36))) (q (q (w 0x2cec0ea4b4985da 0x1c6407e828683ab 0x19c414f823315fa 0x2f4e17685dd0cb2) (w 0xf6c5db80d30965 0x1adc33f82391346 0x17742ff8b3b03aa 0x2f4c055839b05da)) (q (w 0x164c68d858a8967 0xbbc2a7896b1692 0x17fc38d86df0bf6 0xbb451984170bba) (w 0xbbe2b380ab0736 0xe6c177835d14f5 0x17ec46f858b0542 0x105c2ee86710e36)))))) (q (q (q (q (q (w 0x159c05582ed1466 0x1ffc3cd84b305df 0xbb4519841710aa 0x1fa443285670156) (w 0x210a259c7e917a6 0xec37f46b787a6 0x26b253dc109020a 0x29e25a4c4a707ce)) (q (w 0x23c5824a7996f2 0x29140c98c9096f3 0xb94107828f029a 0x28ac3f34bd38f6a) (w 0xc1414e87cf17a6 0x219c107876f1516 0x1d7c09187b51a92 0x227424f8a228247))) (q (q (w 0x2b4a3afc3c908aa 0x2c6a511c209054e 0x3da091c86b0246 0x3de09280db161e) (w 0x112c03080ed0185 0x1274577889d002e 0x3de092898501ee 0x1dfa587c2a112dd)) (q (w 0x48c42980f705f6 0x2a2c172829d1082 0x13440880370ede 0x83c3fe85dd12fe) (w 0x21443cc8d711b02 0x5c44b740f78f6a 0x1f9c174898503ea 0x1dbc545825f01ee)))) (q (q (q (w 0x20440238041006e 0x1ff42ee897f009a 0x21443cc8d81041e 0x1fc06140f78f6a) (w 0x227400b844b03eb 0xc4204849f065a 0x4941ed81870cfe 0x1ff40db82f70efe)) (q (w 0x1604091885310a2 0xa7442083d71516 0x35c46c087b50ede 0x382420989fc8247) (w 0x128c677835b1cea 0x4f40b88e571d1a 0x23fc44a86bf0246 0x19a449b89150e36))) (q (q (w 0x97c420889b07ae 0x17d4419876f1516 0x2f9c31a80470082 0x17744bf803701ee) (w 0x35c46c0820f0ffa 0x3de3cc87b510a2 0x3de07b8d4910cd 0x11b402c8aef01e5)) (q (w 0x48e092807f0176 0x21443fe87991d4d 0x3dc39e8d810f6a 0x61e1b68a1281ef) (w 0x28b454486110381 0x2a2217bc4b1112a 0x23dc69747b58546 0xad413c4841976e))))) (q (q (q (q (w 0x80c4c78106856b 0x214e2ee887b0c3a 0xa5215ac0870569 0x9a448948f78566) (w 0x263e2fa845492df 0x293451982631511 0x2bf43f34b1b9676 0x2cee6c080f70aaa)) (q (w 0x14f42b38c7b10c5 0x21443fe886707ae 0x21ec172870701ee 0x226c3348aff0fce) (w 0x177c270835b1b02 0x33fc43144e190d6 0x36c1b68b8505be 0x20cc24e85d31906))) (q (q (w 0x1f9c2708a25113a 0x3dc17d8aff0efe 0x1c6c36f889b0cd2 0x13866c0887b05ca) (w 0xf7c4088c5b0e79 0x2c1a3bfc0f707a2 0x7543f347fd82ca 0x2cec67d87cf053e)) (q (w 0x154442e886302ca 0x5344fa81930a32 0xf0c0ff81fd06da 0x204439e832f00a2) (w 0xf7c2c385890efe 0x80c6a4886707a2 0x3dc428879909c2 0x226c33488fd137e)))) (q (q (q (w 0xf1207bc71b0dbe 0x3862270c1ff18a2 0x35ca2c4c6170d3e 0x2e7473540f781ee) (w 0x1dfe0e88c9e8e7b 0x24f454482c11265 0x1f3e34d81c88f33 0x7ec64b877f05b5)) (q (w 0x27c4e7477f82ca 0x17044dd41b5836a 0x107c16f45c18b52 0x153c1b68193092e) (w 0x16a220fc567140a 0x1d8220ec425083a 0x46c56e47e78bc2 0xa7467448118436))) (q (q (w 0x21462778e0a9067 0x1c6233dc67b01ed 0x2fbc07b485d85e6 0x29441868a4490c7) (w 0x127c2508916861b 0xf140188a068943 0x2ed40f082c890cf 0x2bd449d486b8472)) (q (w 0x3da4ddc4bd0976 0x2e1c4e54947928e 0x241648280f69397 0x273e39f803f1025) (w 0x47639f811d1085 0x27d64e884511815 0x24e3ae80930f99 0x53c661817503d9))))))) (q (q (q (q (q (q (w 0x186447f86170bf2 0x281e04787e68c2f 0x3da53ec32f14f9 0x14cc1644b3b8b56) (w 0x13b42cb8b3a97a7 0x1e4556459787ca 0x2ab60d788651146 0x35c14e8c6915a5)) (q (w 0x2ab40fe82031ac2 0xcc07b8de9029a 0x2ab63d1885f0762 0x210c08e84a51139) (w 0x111422584651102 0x17f472f870906da 0x34e407b889509de 0x64c0d7886509f2))) (q (q (w 0x1e04038807910be 0x1e8c06e883501ae 0x18a41728852823b 0x30d455683508e13) (w 0x41c01b8b89078a 0x31438488950bfa 0x17c28880dd00e2 0x392c3e8435181ae)) (q (w 0x1e8c4898709904a 0x35c02f835110be 0xd46062807100ee 0x7f2429c0370211) (w 0xb7c172891d1b92 0x231c3144aad86a2 0x1cfc0fd811b0406 0x22725f7c9a100a2)))) (q (q (q (w 0x11944f788430e0a 0x2fc086844b111a 0x23c41287611ce2 0x1b403d88570132) (w 0x45405c876097e3 0x195c2fe8853021a 0x1cc0368bf10516 0x2fd431482e30462)) (q (w 0x6040a680510e7e 0x57c3e889a106a2 0x264412411597de 0x5ac02f8a11155a) (w 0x31843e881d105fe 0x2dfc126807300f6 0x4541a8862905c6 0xd462118acc822b))) (q (q (w 0x2e7406f82231829 0x209408a893e8caf 0x217c03d80731a1a 0x23f437a8ad101ee) (w 0xe3441a48538462 0x45403d886510a6 0x250424e85da90a7 0xdc1dc8337104a)) (q (w 0x15940ec8c6102fa 0x30345ca8b4d06da 0x226c349870710a6 0x45442f8813112a) (w 0xb941238ad109f6 0x1762429c2e30c52 0x318417282ff18ea 0x19ca556cb7f05be))))) (q (q (q (q (w 0x16bc1dc839306aa 0x255407b836d0716 0xd0a0ecc1d91242 0xee421983550022) (w 0x7644328375135a 0xa842f7813d0c4e 0xa2c1428aad04c6 0x226c34986590e0e)) (q (w 0x21543ff88950bba 0x144408a88130f36 0xb8c1188835036e 0xbfc63a8bf7006e) (w 0x7ec0b287d1029a 0x31820ecc2df03a2 0x6bc5bf817d17ee 0x20944838b3c8727))) (q (q (w 0x1f4403d898900be 0x7ec0a6816500e6 0x31840e882ff03b2 0x2dfc16f885310ae) (w 0xdc0d782e30462 0x195c42941d98726 0x6bc08a881303b2 0x17f402f810683b3)) (q (w 0x31401b80d7112a 0x178c35b439383b2 0xf5640983d510d2 0x2cf414e82910fa1) (w 0x282409146578626 0x17c75684bf1232 0x7dc33485fd0cae 0xb8c44d889505ca)))) (q (q (q (w 0x1ec037882505ba 0x1541c68e1d0806 0xe4c42b803701ba 0x195e08d873e8247) (w 0x3da35bc0c51d39 0x1cf43144aad95a2 0x159c734819310a6 0x1cf642b805f01ae)) (q (w 0x17c12382fd190d 0x7cc10f822318c2 0x32e439e886895a3 0x48c41a881310ca) (w 0xf5439f8ad10726 0x1cf660080f687ab 0x20941a185110cea 0x21543ff89ad0866))) (q (q (w 0xee4008808b0f36 0x204c1ba871b0d22 0xe6c25389168687 0x179c2fa86850686) (w 0x41c1aa801101a2 0x226434885fd0772 0x21543ff871b112a 0x219441a83750f36)) (q (w 0xdc09183d51026 0xd4443f41238726 0x101422084490b52 0x2db4434434384a6) (w 0x14745668a33064e 0xb9443285ab09f2 0x2b343d943d58b5a 0x94c6fa85a713ba)))))) (q (q (q (q (q (w 0xf562d083d48867 0x16a41f2811b0e89 0xcbc08a81a907aa 0x20941d880330fa2) (w 0x31402f893c87ab 0x10cc1ea87b3115a 0x94c39f88250132 0xf561d880330fa2)) (q (w 0xf541a584f91a71 0x7cc0288393006e 0x22621eac123022a 0xcc3e880990236) (w 0xf541a188250762 0x48c028873f006e 0xabc155814a8687 0x1f443b0824d0522))) (q (q (w 0x22c42b80990122 0x1e0402f8c7e87ab 0x1f4297807f0cfe 0x163c1f2840f10d2) (w 0xa0c296859f0b36 0xdc197851b0a2a 0x22c3cd88550ffe 0x7cc1de808f0ec2)) (q (w 0x26fc6f487d1023a 0x22542fe88fd0dea 0x153c1cc856506da 0x13bc72f871b0dbe) (w 0x20945c7885f01ee 0x13f40fb81a907aa 0x64c1c988650686 0x41a1ccc123022a)))) (q (q (q (w 0x126c41a84830236 0xe64118807b0b3e 0x397c37a85fd06da 0x217c27788fd112a) (w 0x20946f4811d171e 0x64c432803707aa 0x1cfc08a81f70352 0x13f407b812300a2)) (q (w 0x226208ec3930686 0x48c028811d0cae 0x39e443d411d806e 0x2a3a091c7e51186) (w 0x226c38c859d0e0e 0xe4e088843c8687 0x1f521ccc04d1d39 0xf561cc880314e6))) (q (q (w 0x1db22d0c11b0e6d 0x1d343de87d5019a 0x21847278830819b 0x19d60e185728b57) (w 0x1c8608d81170e41 0x4d409b81330ca9 0x34c17682ca8cab 0x3441bb848a8e6f)) (q (w 0x2a3e17e8c7086ef 0x5d411c829f1cd9 0x248649080f695a3 0x3da5f7c3d119b9) (w 0x91407b44018802 0x92e12580f6848b 0x3da2dbc5b701ed 0x169407b45a78b4e))))) (q (q (q (q (w 0x16a62d480f68b4b 0x16ea27bc4f701ed 0x94c07b45bb8b22 0x13f62c884fc84a7) (w 0x3da2d1c5a301ed 0xfec07b43f787ee 0xffe1ff80f687f7 0x3da203c40701ed)) (q (w 0x93c07b4405880a 0x9562c88254849f 0x3da2dac5b501ed 0x26f407b425184a2) (w 0x13ee2c884fa937b 0x3da4f4c9e901ed 0x2acc07b4ab99572 0x222e44580f69567))) (q (q (w 0x3da4eec9dd01ed 0x21b407b4abb9576 0x299653280f690db 0x3da52cca5901ed) (w 0x1ec407b4b419682 0x1e7e3cf80f68f63 0x3da549ca9301ed 0x16445844b9b9736)) (q (w 0x2e665cc80f69613 0x3da4e1c5911385 0x1ecc07b4a5394a6 0x1ea63d480f68f67) (w 0x3da5f5cbeb01ed 0x310c07b4bf198d6 0x300662680f697f3 0x3da601cc7d01ed)))) (q (q (q (w 0x2ba407b48bd917a 0x301e67280f695d3 0x3da58acb1501ed 0x131c07b49fb93f6) (w 0x260e4c180f6898f 0x3da50dca1b01ed 0x2f2c07b4c159992 0x1e963d280f69797)) (q (w 0x3da5b3cb6701ed 0x2f1407b4c3599e2 0x22ce45980f6978b 0x3da3a7c74f01ed) (w 0x2a0c07b4ae195c2 0x310e6fa80f69507 0x3da074c0e901ed 0x22bc07b48ad915a))) (q (q (w 0x92612480f6915f 0x3da49dc93b01ed 0x278c07b4adb95b6 0x9b62c8826c93c7) (w 0x3da1b0c59106c1 0x2f8407b4c4d9996 0x2fb62c88bec97c3 0x1312628ce5b01ed)) (q (w 0x249c07b44c58b22 0x2c4e58980f6924f 0x243a019c03301ed 0x391407b490f8b22) (w 0xb6616c80f698b7 0x3da0d9c1b301ed 0x1eb407b463b8c76 0x2bc657880f68f5b))))))))) (q (q (q (q (q (q (q (q (w 0x3da0ebc1d701ed 0x34e407b48f391e6 0x7360e680f698d3 0x3da469c8d301ed) (w 0x2e1c07b4c6b9d2a 0x20662c88818970f 0x3da2c8c5910c95 0x1ebc07b464b9cfa)) (q (w 0x31d664780f68f5f 0x3da63ccda101ed 0x25b407b49f393e6 0x31ee67c80f692db) (w 0x3da2e0c5c101ed 0x26ec07b441d883a 0x272e4e580f69377 0xc5207bc43301ed))) (q (q (w 0x17bc17482c70372 0x19c4150829f04fe 0x230c3f242c78bfe 0x11d623a8d0e8867) (w 0xe3263ec4ab1cfd 0x11944c94c7f8802 0x1c6c2778512990f 0x323e405880d0a27)) (q (w 0x32463e58e690f79 0x32be04589131029 0x8dc3538267175d 0xaa2353c5dd0bfe) (w 0x8e449942a987b6 0x1d743e682a31993 0x339611c8dfa9997 0x2272678c0490215)))) (q (q (q (w 0x64c72f4cf9893a 0x343e1918dbe99ff 0x112c3e181131459 0x44e3e885e10ece) (w 0x38aa68dce7b0ec9 0x3b42754d398046 0x130e5a784c281db 0x16a215cc26f0571)) (q (w 0xc434e4d4780f2 0x2ea34ec01716ee 0x3b60188a0901da 0x1a6a4c2310b51) (w 0x354457e40079aa2 0xbb45444d718986 0x32ca6b9c7b90986 0x2b9a6c0c08b1b86))) (q (q (w 0x12e43cf4ae78972 0x36fe1c38c829b43 0x35da6e1c4f719f5 0x319c2c74dc982f6) (w 0x319e02883c309c2 0x24426e5c27d0b35 0xf44884dd3806e 0x38661048d1e9beb)) (q (w 0x391609f81a902d5 0xa1e143865f0509 0x251c62180731305 0x1e7272dc7c70cbf) (w 0x24bc01b8c3d0db2 0xe0c1c387bd0c76 0xcbc1af8423065a 0x1dc22484c70b52))))) (q (q (q (q (w 0xdb40628bc500e2 0x1f1c26188af092a 0x16b46a4435f8802 0x1ee41798ac70596) (w 0x322c25e87670986 0x100406281050116 0x139c36185ff0c3a 0x130c3e384610f86)) (q (w 0x18ee1af849d0896 0x27bc57a888d1ae1 0x19c420087b90c76 0x11843e184e70d86) (w 0x127422584c30f8e 0x7c003463b86be 0x22c3a381050212 0xe944c18af5111a))) (q (q (w 0x1eec3c287c5091e 0x1b0c303861d0ce2 0x1f1c23087c309ce 0xd7c24e844b0986) (w 0x13e2003c63b1682 0x396c2008a3b1d66 0x1752247c007098e 0x1c1c27383d108a6)) (q (w 0x1f1444d84538d76 0xd7c24e84c30f76 0xd3c1a987bd0a8a 0x1d1c247886d09ee) (w 0x16a42d68e5b0142 0x100400384c700e6 0x123c5ad45d596ba 0x13e41a489d30f86)))) (q (q (q (w 0x1f1c003886d1cb6 0x2bea003c5d506be 0xd7e1c18113097a 0x1f1c196841b1581) (w 0x1f0c44e849d0226 0x44e261844b169e 0x30242898a7f0a99 0x1a1c2b387cb0f92)) (q (w 0x1eac2ef89170f9a 0x1ef43dd87c506a6 0x385408984fd0f96 0x24dc36d839b0f7a) (w 0x1f0444e84ad0f8e 0x112c5a787c3144a 0x2d3c3e18b590986 0xfa420b89d68227))) (q (q (w 0x123e1f6894a8837 0x2d12089c1130fa1 0x28943e0811306be 0x2d3c3e1844b0986) (w 0x30c40a5411396ae 0x1756135825486bf 0x1cc2303cb4b1009 0x22c6a0463b92b2)) (q (w 0x1e7638288428d0f 0x20d23e3ce491129 0x17445d7486d86ea 0x8e41f68ac51c52) (w 0x24be2b385128ba3 0x69a4a5c5e110ad 0x12e460b4959837a 0x29fe25c84ea9477)))))) (q (q (q (q (q (w 0x3182552caa517b5 0x50c0a481470bbe 0x2d164a58aea958f 0x1e4427f8b1b19ed) (w 0x8644a588390fea 0x212a5a5cac7109e 0x128c4158b4b154a 0xca42848ebd15fe)) (q (w 0x213c3ef894b1072 0x226c3348aeb158e 0x11ac13643299296 0x29323efc0a30566) (w 0x21ec569858b02f6 0x1e4427f8b4b19d6 0x226c37483db0fea 0x20e4563884f0ace))) (q (q (w 0xf5c704417b9296 0x22745b882f90826 0xf6c0bd8b2f159e 0x10ac3fa879109fe) (w 0x19a44a58839168a 0x2d34425889b0e0e 0x213c194850d0a12 0x172c42b417b958e)) (q (w 0x142c287889d0896 0x1dbc14e894b1072 0x213c0bd80f9168a 0xf6c6e44857958e) (w 0x1e4427f85d30b16 0x83c4a588390fea 0x1ba45a2876f1516 0x213c0bd80f91136)))) (q (q (q (w 0xaa20bdc857158e 0x13fc544887b04c6 0x12b442787f50f22 0x2d14563894b1072) (w 0x14245a6884b1466 0xca4563884f0a1a 0x3e45758a8a84c7 0x252c563884f04c6)) (q (w 0x1144048895c84c7 0x2d1406d817b1036 0x128c41584b10eee 0x50c194894b1072) (w 0x3d2284c149028e 0x14243ab812500fe 0x98c17283df0e6a 0x12c4415877701b6))) (q (q (w 0x252c41c849d0946 0x51c1948ac7109e 0x2d7a131c1430292 0x11345b885cb0552) (w 0x19a4383844b18c2 0x13fc287889b113a 0x20e43fa87910a16 0x206c563884f1296)) (q (w 0x50c0a4814702f6 0x50e4a58aeb04c6 0x2bb20a3c2111be9 0x1f920a4c8fd0d3e) (w 0x2d0c44c417b8ede 0x98e2ef8d508423 0x16a2194c0751451 0x50c19644ff959a))))) (q (q (q (q (w 0x14260a1888c865b 0x2822285c1431399 0x50c55c450d8286 0x52e0a1814a8a1f) (w 0x2bba39ac14315e9 0x50c57c47578286 0x1e460a189888eef 0x2d1a3fac14314a5)) (q (w 0x50c639481b8286 0x20e60a18c849057 0x260a425c1431915 0x50c381484f8286) (w 0x215e0a18a828e07 0x922446c14314c5 0x50c49d42498286 0x252e0a189d29277))) (q (q (w 0x38c24c1c14316ed 0x50c5f049898286 0x274e0a18d30939b 0x5da504c1431cd5) (w 0x50c02d41778286 0x294e0a18d9680b7 0x24321b3c14306cd 0x50c609490d8286)) (q (w 0x24060a1890094c7 0x2e1a541c1431741 0x50c60e4aa58286 0x272e0a189ca9573) (w 0x1a724ddc1431375 0x50c076469d8286 0x2b1e0a18db881db 0x118232fc1430cbd)))) (q (q (q (w 0x50c1af44618286 0x102c53b83f28287 0x12419b8c8d0f8e 0xd7e44c893d003e) (w 0xb941858e4105b9 0x21ec20b8cec87e7 0x105e5198b2f1512 0x334253bc28115a5)) (q (w 0x64c0ce87d3143a 0x19a408380c50aa6 0x190c44786db0bfa 0x154e18f831b0c7a) (w 0x1adc16f82e51515 0x7ac0c988d90fa6 0x26457145538aa6 0x177c3ff463d8fda))) (q (q (w 0x1ade39a8a968c87 0x3d2447c6670b51 0x1f4a50ec75701b2 0x2a92571c55515fa) (w 0x2652575c4f715e6 0x1a024cac31d063e 0xc6c7504aed9d32 0x10944e54aef863a)) (q (w 0x2acc55f8c03065a 0xc6457649cb89ee 0x2bb63f58ab38636 0x385a57ac9ff0fdd) (w 0x1fba57cc31d0636 0x22dc4c287d3146a 0xc7418c8745006e 0xc7c18c8980968b))))))) (q (q (q (q (q (q (w 0x1c6c36f8a04968f 0x2d362f087f09697 0x24e45204b57823e 0x2a5c23584630e96) (w 0x1fac31e8b470fee 0x23f4559869f137e 0x1fec3d0889b0cd2 0x2bda520c7ff0c86)) (q (w 0x38fc4ca4af78376 0x2d1e2318a96932b 0x131a5acc4f71751 0x2c345774b5b9d6a) (w 0x2d6c5bbc7ef16bf 0x31143254b5b8fa6 0x31a25adca4116b6 0x197c5bb4b8789f2))) (q (q (w 0x2dde27c8b870fa6 0x28344c64b5b96b6 0x192c12980790b52 0x1fc24c6ca41035e) (w 0x1ffc394846307be 0x11241a2832d16fa 0x190c3fd8a4100e2 0x26c42028b5b16ee)) (q (w 0x2d7c3f78b25080a 0x2d6c5bb898d0fa6 0x2d1450287f8868b 0x1fec18f831b16ae) (w 0x1ffc0a68a410c86 0x187436786df0a36 0x1fb431e86a50d42 0x1fdc18f8319068a)))) (q (q (q (w 0x3ec5078e5e868b 0x14c411a8cfb0ff2 0x1bd436f85150b3e 0xaf447e871b137e) (w 0x1fcc18f831b0632 0x29040ef831d0006 0x1f4a001c6430ff6 0xd1427d8003132a)) (q (w 0x2d343ff40038fee 0xd163f580fb87a2 0xe32187fb0006 0x1a8663584071361) (w 0x1fce44a86a30c79 0x142a4c6c0031252 0x1ca41ef87f1162e 0x190c3fd898d00a2))) (q (q (w 0x1fcc54b834b1482 0x238c3a547298006 0x118c23583c50fe2 0xd2c39484fd0f4e) (w 0xc32187f3152e 0x1ffa394c8950bfa 0x1ca41a247a78bc2 0x18f21a2c6430ff6)) (q (w 0x1a8c57787ef0cbe 0x1f4c27b88950d62 0x290400183451b86 0x2d2c3fc40038c86) (w 0x1fec18f831b0006 0x285c39a40038c86 0x18f627b8ae0868b 0x1d2c321c25111ed))))) (q (q (q (q (w 0x22c21a84510ffe 0xc6447e87c70d3e 0x1eec3d387f1063a 0x1fea21ac7ed0006) (w 0x1aec27340fb81f6 0x41c33d88730896 0x31408f8985006e 0x1eec45289b1093a)) (q (w 0x10043d387f10006 0x23cc07d87eb086a 0x1eec21a80fb0fd6 0x339a07dc5df0006) (w 0x37bc63844358aee 0x1ffa21ac4350ac6 0x8940ff40fb81f6 0x19ee27b89ae8ac7))) (q (q (w 0x24942f08af90fe1 0x1ffc07d87ef126e 0xc7418f8ea481f7 0xa3c3e9472981f6) (w 0x21ec56982c1053a 0x53439487f1023e 0x1eec47e89bf0a36 0x1fdc18c831f0006)) (q (w 0x7940ff87a0851f 0x146c0a6828f0406 0x226449e89bf006e 0x47c18f831911fa) (w 0xa3e04587f70fe2 0x23f411889bf119d 0xc643fb828f0e52 0xa3e00187bb063e)))) (q (q (q (w 0x314160cb2b0e05 0x138c69781070ed6 0x1fc408f8c410bfa 0x2d7c3f78389051e) (w 0x41406289b08ed7 0x1f4a3f7c08b00ea 0x298a3b5caed0ed6 0x32545838a5f12aa)) (q (w 0xe2400187bb1362 0x1dac55987eb01ba 0x1fc418e831b15ea 0xc05287ba8ed7) (w 0x1f4c3e387ec8fa7 0x1f4e045831d0632 0xc643e3476b8ed6 0x83c2a94319863a))) (q (q (w 0x1ffa18ec7f1023e 0xdc18e87fb0a6e 0x13f414787f91252 0x23dc3ff40fb81f6) (w 0x1ca404882310e96 0x1f4c07d87ed0632 0x2bb43b580030f76 0x21e4045891c81f7)) (q (w 0x397c11881931226 0x47c18f831b0e52 0xa3c3f880030f76 0x1eea18cc0fb0f42) (w 0xe147800319d2 0x47c001829d15c5 0x1fe407d87a10fe2 0x205c08440038632)))))) (q (q (q (q (q (w 0x3ee338861d062e 0x1e9c2ee86710005 0xa3e06e8dea8007 0xe2c5408e1f0ab9) (w 0xc8c1928a9314ca 0x60c2f185e10a86 0x13dc4c888631116 0x9440a28bf88307)) (q (w 0x59427b89f30362 0xc662f088630306 0x299218dc25113b9 0x24845e88c291502) (w 0x60c18d85e10632 0xe2a0c1c4f71116 0x2f445b3832d068e 0x308218cc18309ee))) (q (q (w 0x15fc64981fd027e 0x9441c583bb0bc6 0x60c5e88b671242 0x13dc18c89dd064a) (w 0xe1419643198bc2 0x10141a6431b868e 0xc8c18ec5e10a1e 0x60c27b831b0e2e)) (q (w 0x50c5c8431b9576 0x92c61181b10296 0xeec12985e104a2 0xc9c4ee87170bc6) (w 0x13dc55d831b064a 0x2a4a0a1c3190306 0x155c193831b8bc6 0x60a18fc3190286)))) (q (q (q (w 0xc6a0c1c31f063a 0xc640a185570646 0x5042f085bc8637 0x7dc59689f302ce) (w 0xf0c27b8a65065a 0x50c2ab831b0306 0x16f20b3c31f0632 0x315a18ec1410a7e)) (q (w 0x2994293831d139a 0xcb40c18af302ce 0x50c0e7831f0636 0x41a0a1c4f70632) (w 0x32020b3c04301a2 0x5842b141838006 0xc665478248839f 0x6e00d81d10459))) (q (q (w 0x8b63a68e471001 0xc6e10d811b15a5 0xc7628a84430b3d 0x1e4218fc28d0fc9) (w 0xe2e5438403014a 0x52a221c04d1955 0x6bc0be8bf716fe 0x150e1c489bc8a6f)) (q (w 0x209a041c3f90105 0xfe644e87db112e 0x10da2a9c13f1a59 0x7c6af455793be) (w 0x19dc59e828b1986 0x158e001861d0cb2 0x16f617288ad17b1 0x1cc441f88110fb5))))) (q (q (q (q (w 0x1ca61da84388e2f 0x1f0a3a5c9f51449 0xc154476b944a 0xd2c33c80288553) (w 0xd9458f47a1865e 0x2946aa4365952e 0x1eee5e8832c8f4f 0x2ffa3e9c4050889)) (q (w 0x143a3f5c89d094a 0x1ebe27b84050f5e 0x1ebc3e9840512d9 0x19a466888688f5f) (w 0x1f144bf47ed9136 0x1340f6813314ee 0x1c6c47f85dd09ba 0x1fce10787f18006))) (q (q (w 0xc02547f79026 0xe6401289ec8097 0x1fdc43447f98006 0x1fee08b875c8fef) (w 0x2b4c02381e50ac5 0x1ffe04c88990bba 0xc0848d4b0209 0x7c0068aa2902f)) (q (w 0x226449e87c7089e 0x218e00183ed1a36 0x4cc09c8d870f25 0x24760018a609117) (w 0x255609f822516d9 0x1ecc31484ef19fd 0x179c0ac8a6a92db 0x175c0128549131b)))) (q (q (q (w 0x16b438c82c90da6 0x1694118861f0bde 0x101c3e68b3b053e 0x17fc44d870715c2) (w 0x1e5c47e89bf0bba 0x26322a4c003109a 0xa7c30f85ef0da6 0xc42687970f9a)) (q (w 0xcf467180288b4b 0x1b4c535433d865e 0x53428d833d0bd6 0x16940018a5f178e) (w 0x15242778e5f0342 0x84c47e89bf0fca 0x1e5c544829d042e 0x14da10bc87b0436))) (q (q (w 0x2cf433b8037018a 0x15262058484867b 0x169654b846b0f05 0x49c708818b0179) (w 0x18a20c5c07f08ca 0x1524c6c2ff035a 0x176a0bec17d098a 0x39e46b281070c26)) (q (w 0x2dc41d18572898b 0x35943cb84c501ca 0x5d430a89150c1e 0x19a4513877d1406) (w 0x13140e1810710e6 0x41c4398669144e 0xe8e2198a8881cb 0x29442fe81e31a5d)))))))) (q (q (q (q (q (q (w 0x1df43f288950246 0x3740628e790866 0x276a262c0f901b2 0x1dc038860f83be) (w 0xe24195880e8c27 0x7f46a684570e76 0x19a44398d2f006e 0x5fc0a583dd0356)) (q (w 0xa5414d829d04e6 0x9cc30980f884e7 0x31457084f90b52 0x1f9403c807700e2) (w 0x36473c877d01ba 0x5d46c48d2e84e7 0x48c2fe82370372 0x24f438c8a510746))) (q (q (w 0x1f944268797112a 0xc73c84330efa 0x37406282730247 0x8e442e427381b2) (w 0x1df406e87e5018a 0xcae13987cd01b2 0x1c44a38e630e79 0x392c410445780ee)) (q (w 0x1f34062803708ae 0x31474e832b04e6 0x1c62139c0d90726 0x1f9449e83a304fe) (w 0x131448987cd0866 0x37403b8071018a 0x9ce06c8e7904e6 0xc5418981751a05)))) (q (q (q (w 0x1b9a195c6710bfe 0x119c43443a3851a 0x119e25c883e88af 0x119a08cce790232) (w 0x24f444d8bdf08a6 0x203c1c685450232 0xcb41a984570f62 0x1d742d485ad084a)) (q (w 0x213c04580a100e6 0x125424e89ef109a 0x466001840704e6 0x9cc0498dcd12b9) (w 0x2b2229c1191042 0x369a056c00314f6 0x30fc061818503a6 0x49400b806500c2))) (q (q (w 0x1d5c03f80ad0e76 0x17f4226803717be 0x225444e8899127a 0x1f9424e884d0f2e) (w 0x20fc22980990eee 0x101c139849513de 0x17843e681191042 0x2b608f883e80c3)) (q (w 0x12540308e790972 0x1762030c40704e6 0x16a417685ad1b06 0x21a208cc40704a2) (w 0x4643f2406180c2 0x1841398495093a 0x1aac59d4061880e 0x101c24d806104a6))))) (q (q (q (q (w 0x6a416c411984e6 0x2c543738aad0bd2 0x16a4212832d068e 0x13e41c689ef092a) (w 0x94c2038b3b0232 0x22b208cc27300c2 0x16a424a81190cce 0x101c030825304e6)) (q (w 0x16a421289ef0996 0x9cc24a806104a6 0x17844344061880e 0x2efa030c0610233) (w 0x22644e881d3876a 0x47c410875d0122 0x2f7c38c42d9907e 0x1ae2219c7e50866))) (q (q (w 0x12f41b384b90566 0x1b4229c12519b2 0x115e139824300e6 0xa744bb81270e55) (w 0x1cc036813f1512 0x57c058820088cf 0x286402a84671b4e 0x8c421982ed08ae)) (q (w 0x1df2058c2430fca 0x23d47458bb708a6 0x3e46dd89370bba 0x1b411882730162) (w 0x2c612187e500e6 0x1f943be803f1081 0xfe086873b101e 0x25dc01f8127181d)))) (q (q (q (w 0x1df201fc80f0e76 0x49e086812514d2 0x10ce3be8e7914d1 0x49c05c8017143a) (w 0x264039806d0462 0x1cc0368231007e 0x5042ea87cd0fca 0x2c4030825504d2)) (q (w 0x27446ee403f9042 0x125424e8119107e 0x1ec139889b0d76 0x1eda01fc03f101e) (w 0x1e4449f40b18f22 0x1ec0398273007e 0x27bc4258494807f 0x49e03d827300e6))) (q (q (w 0xa2c1d681590be5 0x95600180990d5a 0x2bfc10b8e910439 0x47c2d885cf15fa) (w 0x21343cb85e1107e 0x1b3c3f2889b0cd2 0x13bc38d86df0a9a 0x166c434821780c2)) (q (w 0x24dc6ce81990de6 0x8c442d8a3109de 0x26c427e88610fca 0x1ec24d836d00c2) (w 0x17140c6426984e6 0xeb64c588e902ca 0xeb407c8d9d12d5 0x26aa229c9b10fca)))))) (q (q (q (q (q (w 0x1eac434445785da 0x1f94219875708cf 0x114c3e68099092a 0x1cc11882691042) (w 0x9cc01f89b109fa 0xfe093806100f6 0xc1a134c96d10b5 0x134c3ae836701d6)) (q (w 0x18a44d08bf5006e 0x20fa219cda70f9a 0x114e73c811f1476 0xb44434872d04d1) (w 0x1b41188da70866 0x91c24d836d1336 0x9344d884fd10c2 0x1cc139806113de))) (q (q (w 0x2fa134c07b007e 0x149440d80190b8a 0x21a426987ab0eba 0xdc02883bb02d6) (w 0x227c0d48bf703a2 0x1b41188269027e 0x1f3424d899b00e6 0x26c427e803f049a)) (q (w 0x2fe030807b04e6 0x41c44c80c70ef9 0x2dec1b38be701d6 0x21ec72e829d0eba) (w 0x1e5c1728a8919aa 0x19a43838b71109a 0x31e001849d1136 0xa7c58781c510f5)))) (q (q (q (w 0x1040f381e50aa2 0x1ab459e828b008e 0x17e438d86df0132 0x21343cb800311fa) (w 0x20820b5c8950bfa 0x3e4229816b1096 0x8c44d88861017e 0x1f344f7899b00e6)) (q (w 0xfc24d836d049a 0x226205fc27300f6 0x2ef4189416b8132 0x132c21085cb053a) (w 0x21a40a6851f0bc2 0x1f3411886dd03f6 0xb620e2c4fb05ca 0x26340758c9f06ce))) (q (q (w 0x2e1467d81c51476 0x18a20e2c45313de 0x31e07c87cd018e 0x31a0e8cdbb02d5) (w 0x1840e288950bfa 0x9344f7899b00da 0x49c229838d101e 0x1cc03d803f017e)) (q (w 0x74407c40c784e6 0x1f3422980c7035e 0x1ec05f838d049a 0x49c410803f04e6) (w 0x14450c8b3c818f 0x17f41b683c3006e 0x1b9c44a8a310f9a 0x13ec59888610746))))) (q (q (q (w 0xb8c0c9806110b6 0x39da093c82104e6 0x1a8c139849b07ca 0x7dc56541c58132) (w 0x10ec196832f078a 0x208404c83e507fa 0x35141e242698706 0x131651d8e790867)) (q (w 0x131441f811f0865 0x165414544338bfa 0x194448a800b0bb2 0x15c334866b143e) (w 0x1384101822f062a 0x19dc59e85cb003e 0x274473c872d1312 0x1d5c4a5881b10d2))) (q (q (w 0xd1c1dd843b0872 0x266c24e8433065e 0xb9404c81c504d2 0xb8c16e84fd0352) (w 0x9cc3cb81df16ca 0x1f341d8882100c2 0xc06386a30bfa 0xcb421280c70dce)) (q (w 0x266c1c4838304e6 0x1841c484fd08ce 0xff4233832c845f 0xe0c1c484fd045e) (w 0x1f3441081c500c2 0x38b 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,67),(2,9150621008333282426977),(3,986406528108871734),(13,4868273538020280254278887917363340),(14,1116994972639043634),(20,1753174),(21,2028404384167864260245419238465542),(22,916146359274931756155043266610),(25,102816619053134),(26,111611974221965),(31,1080984319575875696),(34,3800385095994014294027),(37,1751943688910815247),(39,81606662225022581280423942),(45,1013423727491358865),(47,16644276257),(48,131956093108336),(64,534846620821112814623561818262),(65,7933059316282608001174),(66,15033622624),(68,75263491412736369298186390),(73,8855256894083166822423),(78,14462634693044667080710),(85,7248511035),(86,131956428636193),(87,1080983769819512859),(88,66196621669721826150006934),(89,1058448728715903022),(90,517946396431958042),(91,157783878418461),(95,1080984320985161840),(99,1099010265172041840),(102,62266542718689726740455502),(111,1085494515534741673),(113,10884029392041627942946),(114,594258371096495607140516577294),(115,4243016880121228558358),(116,995415378846400626),(118,557121380504172481232485064840),(123,136354609979506),(124,1425454),(125,15975668589030485000214),(130,157232310468630),(131,157232310468622),(132,157232310435854),(133,157231907782670),(135,123155772538913),(137,119309226369078),(138,1117006519592149162),(140,16107970672),(142,136351992635535),(144,53332219985949),(145,8855274910680901091354),(147,594280740172248161546170417264),(152,1558361475654434842),(157,13578424996245335941165),(158,14905419600110310195234),(161,1058472921126355058),(163,508963386433069073),(164,932323194030407702),(165,12081004712),(168,255045873673483133110347685898),(173,10847144907794660253702),(174,10847144912192706764806),(179,1288079526508888075),(180,126455515504777),(181,47832447057934),(185,891425031278863905493223014470),(187,121510599188622),(189,8855274856800871374880),(190,71032435610619940699447411),(193,1841990940970115082),(195,1558357078010716186),(196,1040455770481967273),(197,8302003200008452776086),(198,9150666051479267647654),(199,136355549880457),(209,19949416053143706691256326),(210,10994736874783114616842),(211,10994736881380184383498),(217,842273745968218226),(218,74962034730104752700743831),(224,3166841946426044110890936057734487742502641690),(226,8701748001008970314938574265827440),(227,128452353101016640017219596),(228,103375628089504463476801558),(230,842273747243212914),(231,1085494515534733454),(232,72543149739887109530312736),(233,396364601266192399),(234,282284485096417928274269052962),(235,8154429267762761384050),(236,1117021912754938010),(237,16108069005),(238,8892389092256384262289),(250,7969822190145430036616),(252,792729753094307879),(264,113812741292054),(267,2776769485844439871222254716861053872646766636),(270,2271877479334687806636249575604240),(276,103916131229846),(277,8892371075658583056529),(278,10552501493742019657754),(285,1378133375436881971),(286,1378164161762459699),(287,34456821090472030252384262),(290,100617462112370),(292,6936818041063652671602),(293,12148170866),(295,102816619585650),(296,12282388594),(297,12550824050),(298,6287836686234260446678971253538826),(304,61057653792539602598674478),(305,132503366205497),(306,8855473046524315656291),(310,616564265231618840321659682931),(312,113259898847265),(313,131956093444208),(323,767611684168065468537604784168),(326,1080966727188471920),(327,1058466321506164911),(340,34155844189823362929139746),(346,75264635128894884081279129),(348,1116996623853338792),(349,203417369329699),(352,8523382164185217736858),(355,71952335094390630085134960507564015639),(358,247611886577249404253492232224),(359,32438948806682),(364,8855446079355061403727),(375,2292177234606626555610944911048738),(376,1711431637256331309),(379,2028481140682278259793357674094618),(385,12685099164),(386,53330005327897),(390,2176927492972508094490),(392,136123914096138964260731154650879536218118),(396,562081301574764766021884788850),(397,7583760401),(398,61484056442545548688442607980019204146),(399,1080964527627829306),(400,247614909629780805311978291224),(404,972895730905194647),(405,8782565638935489725668479102959648),(406,14228750536),(414,86446866914429972905386016),(415,12027664488512367419398),(416,12027736546106405347334),(417,4243165518150721036314),(418,9187464956337192558734),(424,136355885293757),(431,2312449737668424247285254487015446),(432,75264487744112170787610739),(434,1040455773166624969),(435,66800678634040638034854036),(436,1950106471165780000),(443,1558295504352829451),(446,1486237360290619402),(447,262473514573395310948597170186),(448,12175328519691929477130),(453,8080642291466648273050),(454,1053962723422486682),(455,792375319070627035314632597536),(457,1277985),(460,43433863675930),(463,224307486441571),(464,1630361895557636173),(465,72544183095377994131390576),(467,15906595021),(468,111230030895666729744859183),(470,8855477611151603654806),(471,1630414673122517034),(476,1504245711217672206),(480,113812741644303),(487,15053052125886106165314),(490,8043708259918338588698),(494,175925820325917),(496,247617025176151133020431597584),(497,101553901269623918823596043),(503,1522266157846528083),(504,23878351220449002249256982),(505,93698650796019503876988961),(507,118211795902578),(508,67707889516555485279682582),(509,120410819158130),(511,14295916658),(512,120410953375858),(514,14430134386),(515,14698569842),(522,1013428126947156118),(523,34458555305117729574633504),(524,8670987648569691291822),(525,517967839459205205),(526,121510330515570),(527,940943845724080294948726726754),(532,73752592536779443454320793),(535,1053962723153895598),(538,72846451511323793389117610),(539,1540279456911474710),(540,1540279456911376406),(541,1540278906820018198),(542,1277980),(545,8486430115488344629263),(553,8855423559160250105889),(554,123314123386405014953541657),(555,58827831918639),(558,50029926785038),(559,14430150809),(560,1013431426891849943),(566,65289410557456870878118033),(568,1013430875927609497),(569,30239791194126),(570,75263048690874751508447377),(578,1558296054712647754),(579,3394610782210772647950),(580,1558296054712582170),(581,1558295504352788506),(583,6937391256114866212516770131591240),(584,70726329902555008782991400),(588,986403780672307293),(592,117269494288334069109948482),(601,1117021362931507255),(607,16644833313),(609,12214255649),(611,986407080079573106),(614,63778184716348),(615,12618009843415447429145),(616,1288082823701569558),(618,57491443542417847953778846112267059206),(619,1558304301049856011),(620,34760565381070958293868591),(621,1012721393541574235948188934158),(622,43433863675926),(623,1414189110826254383),(625,129207314800655),(627,1585320401323098144),(628,6936818032816577257612),(632,194620672491619),(633,194621209362531),(634,194621209395299),(635,129208120270962),(636,15705358563),(637,15436898419),(638,15705333875),(639,9150539939142346096754),(644,119311441690777),(645,123709622509772),(646,123709622419609),(647,9150643533480191475826),(649,517973337956999210),(665,2028404386284037923462673126735878),(666,1837530227665338408),(667,1058448728514576526),(670,7707597932361278720592461202784322),(672,8782530966338483356790589680271374),(673,8670956121173276180594),(675,1040456322385240206),(676,12765561280206480253002),(677,32342566095827116572925966),(681,8671005642625155195053),(682,11806974655902626807840),(683,465522895184273126349768142905643779571718),(689,8782565635006407006921444038983686),(697,277331515939561726010775109666),(698,1085496717511073962),(700,1058458625931321514),(701,8043613682685285965914),(702,130307833036989),(703,131957301805228),(705,1040432130981044275),(708,10589363421503380185110),(710,1085494518957351078),(712,8375664083211111284851),(715,97863179329587),(718,50583642456090),(720,126453501706273),(721,124808731189362),(722,8855477611153751400601),(723,134155586650226),(724,134154512908402),(725,72544183234952194754797647),(729,1675403390463148084),(730,136905641074802),(731,136905640812658),(733,134704402956403),(734,1008909128519385149),(736,7748465774756885626994),(740,75264229494205337832972438),(744,4243161012352003268634),(750,432),(755,1751936541212622854),(756,1121523314097250473),(757,1769950939722104838),(758,1787965338231586822),(759,14315123789751604543522),(760,282280554242613596177798856738),(761,1823994135250550790),(762,1842008533760032774),(763,15089887040847405711394),(764,3449143),(765,3481969),(766,3514655),(767,3547451),(768,130872677099352133174820886),(770,8486475169635688104086),(771,8265105228602035347534),(772,222849156487367541195838406662),(773,3318043),(774,282277532887434866873424109578),(775,1035928531555762223),(776,3514653),(779,10588822941716588077070),(781,74955503988154381854113816),(782,3547423),(783,14499591230488700059682),(784,62129588420650),(785,846820805547273054910897455129),(786,13097638680886774136866),(787,3187015),(788,12617998506),(789,3186983),(792,3186987),(795,3350827),(796,14647165200672710262850),(797,8264825971336050040848),(798,1058472920723415154),(800,1360149215174844454),(801,1121496922798080114),(802,3547439),(803,12618090910408166268998),(804,3186995),(805,1058448728514576498),(807,526983834202718259),(808,3383607),(809,1085496716369961130),(810,247723820377620494),(811,16644177953),(812,3547447),(813,120409074098346),(814,3383611),(815,124259512541298),(816,1010265461218782103974638534688),(818,1058472370632253645),(822,4169216388078565064718),(824,3547457),(825,14942313105852063088706),(826,277331515939561726011110653986),(827,1288077325875019802),(828,48384350666807),(829,74962256311735307723989106),(830,3357699279667998572614),(831,15052993570294320398402),(832,1504245711217672239),(835,130872971697813208642543630),(838,3383631),(840,3481935),(841,3514703),(844,3187027),(846,68007981018575742002372745),(847,3449175),(848,1058472920723611762),(849,3514711),(851,4243233067197262110767),(854,1396163716999209010),(855,532359555005559852862892752910),(856,3514715),(858,2028478672963555933725056765018140),(859,1121523315238363340),(862,8855491099951259574315),(863,3514721),(864,393245),(866,126457998663854),(869,93468018745393),(870,571983612963129055019895357466),(871,3481959),(875,1932087675817869326),(876,1053944579131490446),(877,3416427),(878,103915862761628),(879,3481963),(881,1085494518957662409),(882,8892109854235006476430),(883,1053945129088696474),(886,123159933321309),(887,128657021952174),(889,3416435),(890,3449203),(892,8634116677871190270156),(893,35365286459720864111280180),(895,14351864159359312551942),(896,1085496717980688557),(897,986399382491603098),(898,136354072371293),(900,1117010367546130458),(901,10551947485560401297437),(905,842273747780182166),(906,8855473083357954695207),(907,1080987068354658400),(908,32989308665882),(909,424),(910,4243215057748501389391),(911,72544035498868367010684970),(912,10201727009),(913,85216178167850),(916,12617969311018599497743),(917,131956429406352),(918,1121523315976298665),(922,136903762043084),(923,172629432950834),(926,1035946125620854898),(928,12415631392),(930,3210102802481504583694),(933,4868332966697140560263242429685792),(935,9187537021625127215218),(939,121510733349021),(943,1010189298781438891347935494169),(945,16711385121),(946,12618090910408166268950),(949,8264961050187745640480),(951,62126165450784),(954,7342448203917374709792),(955,136903761952921),(956,127007485706326),(959,69823841746828046554751146),(961,9150666051479267893455),(965,6510051384),(968,8523382168583801094294),(972,265743168031686678),(974,136354476015709),(975,120960977182834),(976,1040445326731444279),(977,127008023109787),(978,126037084249176273226006554),(979,1040451924875927735),(980,134153036587122),(981,1121523315976560841),(982,1121520566325100658),(983,1058472920454709362),(985,103366643630194),(986,32989040082969),(987,1035948325248549047),(989,1058470171474722986),(991,411078048925822023393198867443441444667426),(995,47834259308566),(999,123323051687098434535866390),(1001,118761685434482),(1003,7896044216647773003834),(1007,9187523502030688821363),(1011,15100739608),(1013,72543592885088743304986653),(1014,1117024653010133024),(1015,10552596076484711604256),(1016,819698566112337952),(1017,819717259890384928),(1018,71032915275520298536501362),(1019,9150666037732418379808),(1020,963141228878316783730038145047),(1021,131951596797985),(1022,1040434330542137494),(1023,34457595853725325345546272),(1028,12282405017),(1032,7583784977),(1034,981902378725490711),(1035,122414291183444772698456086),(1036,1666451723256750181),(1037,121510599155912),(1038,123709756661965),(1041,270242368068960270),(1045,842273747646120104),(1049,127005875363897),(1052,6899906535768945041562),(1059,1035926881885814886),(1061,995413729243398294),(1063,986406526230118514),(1064,109412029935226482185691215),(1065,9150620991290315456666),(1067,986406528176308338),(1073,2332729673507765141262236760932374),(1075,62569475050789542951002254),(1077,6369444173129812637842476311650351),(1078,1117012561536606283),(1079,136354475917425),(1080,136355549806798),(1081,3383583),(1082,409860005442093078),(1083,103911433003100),(1084,1040432130981970062),(1085,4026925088),(1086,1288079525166710806),(1087,12617998487),(1088,113813010899089),(1089,2941215),(1090,252227969559511054),(1091,102816283074587),(1092,1008908577555570715),(1093,1612415116274950179),(1094,8302021240799134081227),(1095,9150580471538992431218),(1096,1035947773545725979),(1097,3579078226250094272541),(1098,428),(1099,50031738748950),(1100,2147663886),(1101,413),(1102,53332488683552),(1104,279807395206457740615961870370),(1105,517972787932479526),(1106,1058466873409683663),(1107,13893189703),(1108,1360149213027287054),(1109,127008023109834),(1110,103366643654770),(1111,990912328974811250),(1112,1053921485226066017),(1113,101167351930994),(1114,129206509478030),(1115,1058448728514674830),(1116,11142297321521979711530),(1117,1771099121151471960078),(1118,846779546565165170),(1119,1441214006924009504),(1120,1734183115005916004366),(1121,1080949679992578107),(1122,13892698183),(1123,12683968544),(1124,136344676917263),(1125,101167352135703),(1126,100617260548135),(1127,108205613165563492789141574),(1128,1288079525166710798),(1129,513463689941573646),(1130,1040440377856114857),(1131,30239791300633),(1132,11142315338119512449038),(1133,15033565217),(1134,34458075451054643992690728),(1135,175925820325936),(1136,136355885252793),(1137,1288108115019358233),(1138,2213875027614258954266),(1139,2028466291749516060052333485178886),(1140,1044962122311065775),(1141,252227969559478286),(1142,4169446096400049102880),(1143,3221487645),(1144,3383643),(1145,1053960524197716082),(1146,3416379),(1147,1121496924475826326),(1148,86322065391674),(1149,1666395090622799925),(1150,420),(1151,3481903),(1152,132503232192687),(1153,981868287690989591),(1154,15385098021163707629627),(1155,1292580925502537766),(1156,1288061931168702486),(1157,1292580927314640918),(1158,72844680538322124993282214),(1159,7505070978810781986970028349177906),(1160,463901001410535438),(1161,1040432131183337622),(1162,3416445),(1163,14315123807345938333762),(1164,8301958157414907936913),(1165,53332219920413),(1166,247614305093061503704348508170),(1167,1062978718233223343),(1168,1062978720179241074),(1169,2213825487468333629454),(1170,3416411),(1171,1058472920119394418),(1172,127008023109774),(1173,118211393167502),(1174,108203104070562660382826534),(1175,517976086736068650),(1176,1085494517078286505),(1177,30790016974870),(1178,128653330300989),(1179,416),(1180,15033630753),(1181,69823546729544850863652978),(1182,2147696662),(1184,120960977658043),(1185,8634112177563386011744),(1186,121510666248348),(1187,1017933926738837618),(1188,8855446081554352824347),(1189,123709890977992),(1190,827016490278240978391219650574),(1191,8670987641972487217325),(1192,102816686727318),(1193,102816686727321),(1194,8892384613397849039017),(1195,3383659),(1196,10994750418568285085706),(1197,120410080493651),(1198,66194370657973198062354454),(1199,981863891188064346),(1200,262473513392659557448776220682),(1201,53332421566489),(1202,8486484158686758821927),(1203,827016490425324027076103684110),(1204,102816753819802),(1205,3959832618),(1207,8523229028602338467990),(1208,264949393987766175309473579014),(1209,11142315338119445266446),(1210,16175071328),(1211,55616786528941771532173456),(1212,2213825487468602064910),(1213,136349642858551),(1214,1117021362932006955),(1215,1072086299601816100144589045774),(1216,13208332681418425950255),(1217,123709890822301),(1218,129207314800782),(1219,131955220553745),(1220,136901614207129),(1221,1040432681274695830),(1222,129205167038621),(1223,2028481147634192094949027329687558),(1224,1040455772025569454),(1225,118761685475478),(1227,120410953302203),(1228,118210788810902),(1229,120960977617083),(1230,8265118744350733107257),(1231,103915594293390),(1232,96218677321870),(1233,11585073225236054728730),(1234,127007486189710),(1235,788222854663643278),(1236,13355960682153647882282),(1237,481918149437308975),(1238,481935743771099215),(1239,9150666051479267631279),(1240,1058466323049865370),(1241,7416487435123968778406),(1242,131951059410991),(1243,1711429987989159996),(1244,1013428127551529110),(1245,75264155662188648540119154),(1247,3449191),(1248,1035930730914758806),(1249,134705007009907),(1250,129207717552333),(1251,103367400792108542871592982),(1252,118211594494102),(1253,8892389116448727556210),(1254,1121520563573293170),(1255,136353267449871),(1256,8855446079355061403737),(1257,8080516178031825715357),(1258,1080993118353334442),(1259,63779392733266),(1260,1657386792527921199),(1262,124259109585010),(1263,247616118444883924500302872582),(1264,100617260679225),(1265,842273747041992818),(1266,7785513052),(1267,103371201177185291808202822),(1268,1017933926604423282),(1269,129207314800838),(1270,14351864157160289263626),(1271,120410617782426),(1272,1288077324331466777),(1273,124257364795506),(1275,2332724718724998253256490438705158),(1276,72544220164525770350887084),(1277,6567554351181762887706),(1278,1711431637659377756),(1279,53332421525578),(1280,156546838469044241108743050036491812356102),(1281,175925618802717),(1282,1630365194696540234),(1283,123705259122711),(1284,103916399558813),(1285,12765628837499559862301),(1286,134702725243050),(1288,1040449725517127830),(1289,1558298803491651610),(1290,32039412254177977467748358),(1292,131951059927073),(1293,1017916332539568242),(1295,193138595101796550231355113478),(1296,1085494518957400233),(1297,25841274978329),(1298,53332421574688),(1299,11806997156854105505824),(1300,972895731106570441),(1301,62126366777376),(1302,53332219789341),(1303,1080963976328511545),(1304,517972787932512298),(1305,63779258589244),(1306,10551947485560669921312),(1307,6510305368),(1308,14497276083),(1310,1035945575932575944),(1311,1058466873409683661),(1313,9150670547381374222488),(1314,26391433527334),(1315,1013430876934185105),(1316,1012721393541574235948188811274),(1317,3579082731498989117472),(1318,1842027227269890082),(1319,118209849516210),(1320,32989308600346),(1321,98967926169768),(1322,1080977165501472815),(1323,1630431714076123171),(1324,69520134538887693346340978),(1325,1053962174002225353),(1326,13892698187),(1327,14161477815),(1329,842274846687944858),(1331,53332421484570),(1333,108816532138533191453835302),(1334,517245814935963455138394303790344781029410),(1335,1630427866926506058),(1336,1117015867252736089),(1337,50031738871840),(1338,2292159900726768337504863288311823),(1339,247724370401951767),(1340,435578046347533668746836626380672511188998),(1341,963203791195364248659031146513),(1342,113808983547975),(1343,1013430327178428573),(1345,1040451924674601102),(1346,1630365194696343594),(1348,4026990624),(1349,62126433886240),(1350,136353267449953),(1352,1080993118353596618),(1353,8855495628300301713522),(1354,1080993118353457354),(1355,127008090284239),(1356,6789226010846232313882),(1357,2028466291749552967052931537059846),(1358,120960977641626),(1359,13208377720163478675494),(1360,1666430276203339874),(1362,1058472920589369458),(1363,118209782366374),(1364,190221619183645),(1365,990895282853224588),(1366,102815746965618),(1367,14497276102),(1368,1121523315976626377),(1370,14905419605058649391138),(1371,824258249557745814),(1372,120410819068061),(1374,1378133375638200343),(1375,1085496717980950733),(1376,120960977617053),(1377,7464206541237453734074509424951330),(1378,517946946456313882),(1379,7933018773990558343304),(1380,8670987630975357657242),(1381,127008761258150),(1382,136355885252797),(1383,63779258589276),(1384,52174531574135881641439197620817240110),(1385,3758489632),(1386,129207382008015),(1387,70730425516595134570651674),(1388,1080992568462647392),(1389,1053945128820097138),(1390,3959816224),(1391,114856808120259114409836573),(1392,124259512279154),(1394,118761684885527),(1395,1013430323218956363),(1396,842274297670320242),(1397,8892389116448593272946),(1400,8523287577596651708530),(1401,1085496717980852429),(1403,2150183024433192946639856491315210),(1405,14765744330),(1406,175925820325920),(1408,4026990640),(1409,247605539200129040543652315146),(1410,1288072927291637782),(1411,102816619479190),(1412,134704403030131),(1413,4543794601768025598484034134114448),(1414,347),(1416,130306826453197),(1417,846779546565034098),(1419,129206509478086),(1420,1058472920455176397),(1421,1012669108237898796818969673760),(1422,1080993118353580234),(1424,544759813907237043329574289551),(1425,1035947225669820618),(1427,1040451924875927757),(1428,120960977592525),(1429,127007486197961),(1430,8670987641972487307438),(1431,62129588371516),(1432,1080993118353580239),(1433,1058472920723677391),(1434,62568626423976765698785326),(1435,59485062437019639940397353020015870024),(1436,118761685926041),(1437,124258908258418),(1438,1288077325875019790),(1439,34458075464566542386429992),(1440,120410080764018),(1441,13893156879),(1443,1121523315909517519),(1444,481935193746874447),(1447,15100985398),(1448,1080987069697146934),(1449,12214460470),(1450,16174727222),(1452,71032915266509249380204658),(1454,12214599734),(1456,1080987068086222902),(1457,8080642292014457733263),(1458,1058448728716075162),(1459,1058472919582457970),(1460,14020034456107492974621),(1461,1080977172481187894),(1463,15089733922307694616582),(1464,1711543786435682336),(1465,14315123789751940145186),(1466,14942272563556993163270),(1468,10551893424772149936153),(1469,14905419600110645796898),(1470,1058459725644292241),(1471,102816485294234),(1472,8117288054694178029595),(1473,132503365746742),(1474,1058449279075868826),(1476,1035927981598785678),(1477,32039412254177977467789318),(1478,124807925784691),(1479,1040455773166624934),(1480,1044962122311000233),(1481,8670987648019868508330),(1482,8670987648019868377263),(1483,8597218666330316988586),(1484,124259512311922),(1485,1121520564580032626),(1486,1040428282691272873),(1487,1288079523354746894),(1489,1612398074918617126),(1490,123157785034785),(1491,1121523865061097589),(1492,8523413693780991590574),(1493,129204025663563),(1494,11031603344631304355874),(1495,63779392602162),(1496,16644972640),(1497,96768432914478),(1498,11437499272096421175334),(1500,3652689537967054733318),(1501,1044962121573064870),(1503,48384350666774),(1504,8855495625552529277082),(1505,8855495625550381531290),(1506,120960977428594),(1507,12349530278),(1508,8486511180284925698087),(1509,16375799922),(1510,10470162465),(1511,50031738748942),(1513,427411269541433626037819477481425268195334),(1514,69521499588903459315114023),(1515,1540279456911474743),(1518,1080990368231374945),(1519,1080966175620202523),(1521,12618036865013211848759),(1522,1540347076876484630),(1523,1823994136123162639),(1524,127008023109647),(1525,1117016964818419826),(1526,571992983282041853086264336499),(1527,8265069148672826400783),(1528,9150602976892477169778),(1529,436899197472956448),(1530,101716571013289),(1531,842269349196808334),(1532,1117016964482875506),(1533,1080987068354658362),(1534,1080966174814773306),(1535,1080983771161567322),(1536,71032952232058840738758770),(1538,1085496717980590253),(1539,1098993770350174322),(1540,8634112154473641828406),(1541,684626315781611544),(1542,1058470170803527855),(1544,1053944579802652841),(1546,1058466321506164850),(1547,990912328639144093),(1548,1035946675981107400),(1549,13355929156955920621615),(1551,7870322672225898957079418149060642),(1554,119861063303371),(1555,12349530151),(1557,1040455772025569327),(1558,8634085116382599127127),(1559,75264229494199290384801945),(1561,1053962173465329806),(1562,9150602974692983881842),(1563,1008921775722152029),(1564,109412682432649),(1565,7708172338655016640902271632629811),(1566,927841582420713487),(1568,3506273),(1569,15167873138),(1571,1058466322848276625),(1572,15101018170),(1573,120406858768467),(1574,1121511768352768114),(1575,13208386729564038815782),(1576,1121499123700424818),(1577,247606446115881703097323814922),(1578,70730646931632093518160014),(1580,34760196392131443825049614),(1581,126037084249175721389563930),(1582,8707921672960638042284),(1583,1080993118353195178),(1584,136351522848936),(1585,16174923854),(1586,13355924648408021327914),(1587,596757828733772546724802691217),(1588,124259243876466),(1589,129208119681138),(1590,8597025012095827361942),(1591,8634058060696819982379),(1592,124806650757288),(1594,1040432130981847154),(1595,10551929466763308433433),(1596,136903627563122),(1597,8671010163818981802098),(1598,481935193209544730),(1599,8634062633025789968498),(1601,990912328102273181),(1603,1013428124061474966),(1604,8080583733670604152890),(1606,463919145969901590),(1607,70730646877534465519370282),(1608,70729761325728686972256298),(1609,1080993118353236138),(1610,103366643867802),(1611,1040432681274720431),(1612,108816532386236119097557032),(1613,111833718681875605451677746),(1614,11437499272096421175318),(1615,8375664084311025746090),(1616,1288072926284922897),(1617,1711429987989159965),(1618,123159127375905),(1619,1053941280395296874),(1620,927840490828922958),(1621,8486430115490425069607),(1622,101167352160422),(1623,69823509827029160740732951),(1624,8265123242997524987979),(1625,117659959230487),(1626,963872585039691799),(1627,8486186851289478258711),(1628,16644972577),(1629,1008905284121591904),(1630,981884784526180375),(1631,1117019163639275559),(1632,12322888959833657655343),(1633,1396163716999208998),(1634,411077715929231053555777641852316439298054),(1635,127005942538286),(1636,517946396499173398),(1637,72542264476330953554747414),(1638,70730683775565250262589585),(1639,132506990739505),(1640,1441214007192444960),(1641,1771099123350495215630),(1642,175925887426585),(1643,4560929806862309745321056384879668932037148706),(1644,66497783078335928956305556),(1645,12550840477),(1646,1008919572671488015),(1647,2914801762269296590870),(1648,981897980947316763),(1650,4243233054552609906714),(1652,127005942538415),(1653,15052993577442286829634),(1655,747805852612901954708832616486),(1656,1288072925882269703),(1657,13356375013869389955087),(1658,14942313113000029519938),(1660,121502545149984),(1661,1080993118353318063),(1662,12765628834200420999227),(1664,74962256293718159898493070),(1665,52174511276858908223245567086349860904),(1666,1288112512663248928),(1667,1040432130981740587),(1668,9150666051479267631270),(1669,127005874397230),(1670,111829881547431942942285874),(1671,1117015867454496920),(1672,828762948696719399),(1673,123709554950237),(1674,1085494518957334697),(1675,65889777844154731103076358),(1676,11806956639300933353504),(1677,517963990832963606),(1678,123323641973908741550309414),(1679,59485224696296469153607600217912557602),(1680,103916131229862),(1681,118209849516213),(1682,11843219566322291957792),(1683,30225580694797580841009167),(1684,101167352111273),(1685,842272098311438490),(1687,1288061931168702478),(1689,1441182120080048145),(1690,1711431636585504828),(1691,113260167282749),(1692,104576326557677773400432651),(1693,1080992567254663265),(1694,108202661326189092844003375),(1695,117269494108169190139822114),(1696,130872972157180921396854798),(1697,2028481147634597981883036885663750),(1699,134152365236338),(1702,1058442131310518414),(1703,842269349196734606),(1704,136351656902713),(1705,1414224295265525810),(1706,1040451924875927702),(1707,1053944579131293735),(1708,824254950418817166),(1709,1022662088029662530512739385376),(1710,72544183262030423676157994),(1712,118210050850999),(1713,12765583798203945533455),(1715,1080983767806246939),(1716,287),(1717,127005942538409),(1718,1745010702),(1719,100615380738087),(1721,102266795655222),(1722,11806997156850347401248),(1723,247617327739620402908436430882),(1724,96722773211589328304013344),(1725,981886985562406939),(1726,66498483964537087903039633),(1727,128657893703713),(1728,8523368653384993406999),(1730,1612413468081176614),(1733,1080992567254687822),(1734,1080977172749623354),(1735,1053962166686457949),(1736,8265132240304329556001),(1737,136355885293748),(1738,1080987069697179706),(1740,108203104088588605979025455),(1741,123616834470147793982201890),(1742,8855491099955487432747),(1743,927843781712404495),(1744,123709756252274),(1745,123313975794438577060413468),(1746,7932928700348474990728),(1747,1080962878159519856),(1748,8855473096552094556231),(1749,136351924838427),(1750,136354073100315),(1751,981883686357368922),(1752,136349911621725),(1753,927827291655610446),(1754,1080949679992873053),(1755,114856808354500720858873916),(1757,1080977167783157775),(1758,119857237147681),(1759,8670960626971792859293),(1760,11585672299652530274351),(1761,8855495628299160641650),(1762,1035941171577012321),(1763,1053955570086527073),(1765,111829918476946136319320103),(1767,10470228001),(1768,8634085150470546735193),(1769,644071375254192175),(1770,120411020517559),(1771,1360149213027319846),(1772,7933045805483725889684),(1773,8634112174271495790734),(1775,1035946124346056878),(1776,12483526717),(1777,116010759012502),(1778,16644964449),(1779,6789108968389319205000),(1780,118210050842790),(1782,981897974974750798),(1783,1085468127255675049),(1784,11142315349115366932527),(1785,69521130730622216419066004),(1787,109412029908202684592807978),(1788,981897976048525402),(1789,481917599077490714),(1790,1441214006319906845),(1791,463901001343385614),(1792,123159932780577),(1793,12618036865563303231567),(1794,1292580925569687590),(1795,66498484090639526938230929),(1797,13355951674954057736271),(1798,15033663521),(1799,1085463728604979342),(1800,7969961801733878521992),(1801,1441214007192518703),(1804,487302960712060675306353483506986502111266),(1805,3948013107173992554522),(1806,1053962723153895575),(1808,8671005645374336917646),(1809,1121496924475957398),(1810,1040455772025577647),(1811,32040223946947669726396426),(1812,517964540790104090),(1813,12765664862997775466522),(1814,1117021358166696035),(1815,3357676757270472687630),(1817,1288077327485755417),(1818,12765664863547799822362),(1819,2957639),(1820,111834013960417611940257874),(1821,96722330548270654896406560),(1822,554663030772336848386302378016),(1825,1445703312900284454),(1826,8486344547104082747565),(1829,47832447057946),(1830,129660504260980009196535822),(1831,517972787127312463),(1832,1288072927291588630),(1833,199018785882147),(1834,1035927976699158551),(1835,1585320401255989280),(1836,6826056503580221866120),(1839,58830449360938),(1840,508936997617057817),(1842,1058472920723611849),(1843,282280554353321082217820389410),(1846,52174349017582079009859655311515041832),(1847,7018293144695921571928420030791706),(1849,17780452848009836217045239751548076058),(1850,123314123386405015691821122),(1852,131951865233441),(1853,343),(1856,8634004010904221769771),(1857,481918149437284378),(1858,2028466291749516073565333940879375),(1859,1558295504352813130),(1860,119856431841313),(1861,15975961310915394396174),(1863,199018786078797),(1864,1612345298024603689),(1865,16174415905),(1867,8634112156672665083962),(1869,14905446625006609326090),(1871,1080990919330308294),(1873,12765664862997775466555),(1874,63228495937586),(1875,3689646078158121992209),(1876,896341132625904374340834295882),(1877,126454307012669),(1878,16644243489),(1879,8855446063958139985952),(1880,86447051521488350125883479),(1882,129207314800791),(1883,103366643785774),(1886,62128581468192)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2563619 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x158417985ff1aa5 0x167c3be83a70dee 0x39942768703065a 0xf9403087e50832) (w 0x8be139848d07fa 0x9c134c5cf0aa1 0x6fc0a781531772 0x1bcc46c89730b3e)) (q (w 0x2ebc35388ff0dbe 0x33944d5871b126e 0xdc11788611b3a 0x8e41f2848d0786) (w 0x53e07c80610fca 0x1844d884fd1321 0x6fe139849b0776 0x1f94179c24d0745))) (q (q (w 0x6fc295814d12e6 0x126c07c80370776 0x1c6c47f84fd10c2 0x6fe03082731362) (w 0x378426f85930bb1 0x2a0c3f2849d0976 0x24dc72f870711ea 0x3e40df8d9d1136)) (q (w 0x218424d836d092a 0x9cc4d882f300c2 0x48e5ef81228867 0xbb46f282170bb1) (w 0x66409184b9107e 0x13bc3838e5f1b3a 0x218424e885b1136 0x18413989b109fa)))) (q (q (q (w 0xeec36c42178fca 0x85c2198e2502ca 0x126c1b6849505e6 0x18413989b109fa) (w 0x26943ab88c2842f 0x1f941398495037e 0x125c1b68268837f 0x6fc1f2814f175e)) (q (w 0x36744d5871b0dbe 0x1f9411c827310c2 0x26c20a7c0f900c2 0x9cc0a78ad5045e) (w 0x53e03087e50472 0x20841f280990291 0x13bc75241498806 0x5243e683ad10b6))) (q (q (w 0x13f4430807507ca 0x21ea0dfc061130a 0x341018a1f0236 0x68415f88a303fa) (w 0x1b64518814d0326 0xbcc1d6831f10b6 0x1d40ef83b10f2e 0x9cc4c284fd10c2)) (q (w 0xdc0df836d00c2 0x269442d41fd8006 0x1f9417181931462 0x6fc0fe87cd0472) (w 0xff41b68383065a 0xdc4c2886100f6 0xdc1e1806104e6 0x53446288a2837f))))) (q (q (q (q (w 0x244c146885b0db2 0x261443081490f9a 0x52603a807b00c2 0x2443ae88f710d1) (w 0x208403d8a191132 0x1440df80750806 0x286444c41fd8292 0x2640a48051037e)) (q (w 0x100c41081fd0f9a 0x14c4c286ee8293 0x1dd44f540538292 0x6fe1f286ef130a) (w 0x72c6d385911521 0x8a41c4865b15aa 0x18413983a3192a 0x291a0fec07b00ea))) (q (q (w 0x20fc25c89190a1a 0x6fc08f8e790ff6 0x100c410806f04e6 0x14c0fe87cd0292) (w 0x2a0c01b897280a7 0x1d414d86c5029a 0x6fe07c807b07fa 0x23fc4b98d271489)) (q (w 0x21820fec0030e36 0x1c6c47f87e5037e 0x167a0dfc0530292 0x1f3411c814f04ca) (w 0x218449b86f3037e 0x14c3f2814907ca 0x2f7c072414f80c2 0x12741a387031cf2)))) (q (q (q (w 0x2b544f5803709f6 0x15141c489850832 0x9cc0a48053029e 0x8e44b5405380c2) (w 0x52647a893681cb 0x47c0a7c5e1107d 0xa2c0058899037f 0x17bc37f88fd0bf2)) (q (w 0x1e5c43482a1053e 0x332400187e5109a 0x26c443081990472 0x52416582c90fca) (w 0xbb403082390116 0x5263f2827300a6 0xa8c047811701cd 0x52403e807f0eba))) (q (q (w 0x14c01f87e500c2 0x39e030812304e6 0x14c07382170f99 0x39c029845281cf) (w 0x212a10bca890293 0x15c585422f8142 0x289c2ed81c3043a 0xcb4337870f084e)) (q (w 0x1eac39681c50eae 0x17843bb822f024e 0xa8414f82a30eba 0xb9410b829d10d2) (w 0x13f4426879705ba 0x266c24e89ef00c2 0x14c4d882f30f9a 0x52407381df04e6)))))) (q (q (q (q (q (w 0x26414540bf817e 0x1b9a093c2e10462 0x49c0a4c9c3018e 0x216c38a8a310326) (w 0x266c4308821038a 0x126c1b682f30f9a 0x17e444a80f901ce 0x14c4d880bf11fa)) (q (w 0x266a093c06104e6 0x26c403080bf0292 0xb7c029827301ce 0x216c2778e5f0326) (w 0xdb405f81271752 0x13f407382f30936 0x9cc02989b110c2 0x10942dd405380c2))) (q (q (w 0x31c03d80611336 0x2fe13982dd048e 0xe2c17181930e3d 0x14c40782730f22) (w 0x1fc69540e783be 0x39c4108c770eba 0x1374045807d04ea 0x203c44a85fd017e)) (q (w 0x1f6229827300a6 0x1f407c8b650719 0x125203ec27300a6 0x39e459e40e79386) (w 0xadc43441278f9a 0x4fc0a083071bce 0x3a2c03a8149802a 0x36ec719875d0bba)))) (q (q (q (w 0x20845b280f9017e 0x22542fe807d0806 0x70e1398053101e 0x2fc11482fd024d) (w 0x1f4201882100ea 0x3e46dd88950bfa 0x6b4171412780a6 0x2d940e181271b4e)) (q (w 0xbfc69541c384e6 0x6e42a84145828a 0x5d410e83b70ada 0x77c50188991942) (w 0x49c3be8e79144e 0x5146d3825705fa 0x19a405f884d0f2e 0x1c6c36f85fd1136))) (q (q (w 0x1f3404c843b10c2 0x20841f281c305e6 0x2254351807d0806 0x49e1398053101e) (w 0xdc39d8161134d 0x74444c8ca101f2 0x26444a85fd101e 0x52466a875c828b)) (q (w 0x36a409381451432 0xbcc3e680990876 0xf9405f82e50386 0x1f4201882100ea) (w 0x2254351889b0cd2 0x31a03ec27300a6 0x2fc03e807b01ce 0xfc03ec06104e6))))) (q (q (q (q (w 0x2fe2778860807f 0x203a063c69d01d9 0x350c0e940e785b2 0x24f444c80cf0092) (w 0x1e5c08f80ed8006 0x46441f880f109a 0x26403e87e500a6 0x2dc26841279042)) (q (w 0x27c47b8de4816f 0x20fc07381270f9a 0x39e01f80530232 0x14c13980a50161) (w 0x332a058c0e70806 0x49e3e6875d011e 0x49c6ec807f0245 0x1f43f282730162))) (q (q (w 0x39c201803f00c2 0x19434e8062807f 0xd8c20a405b80b6 0x186708818b0032) (w 0x27c32140658142 0x1a5c0b383e28163 0x127c250863913da 0xc4b840e78006)) (q (w 0x49e00185ec8247 0x17d20a2c0030be5 0xc52441498006 0x70e00186728317) (w 0x19fa0e2c003122d 0xc2f341d18006 0x85e00185ea83a7 0x1bea114c0030a79)))) (q (q (q (w 0xc35a422f8006 0x9a600188a084cb 0x2dba139c00316e9 0xc0d142b78006) (w 0x54600181508347 0x33d2015c0030055 0xc66242d98006 0xc7e0018cea85e7)) (q (w 0x27b21c5c00317cd 0xc29943a38006 0xf8e00186fe875b 0x182220ac00314d9) (w 0xc11f44278006 0x10ce00184da847f 0x1152229c00312fd 0xc2a044558006))) (q (q (w 0x12360018d5a88cf 0xc42262c0031ce5 0xc16643118006 0xf8600183e0859b) (w 0x39d2190c0030641 0xc1e744d18006 0x134e0018a1e879f 0x19820e0c0030381)) (q (w 0xc75344db8006 0xbbe00182ee89bf 0x29e2270c0030ebd 0xc50045338006) (w 0xbde00182f68a7b 0x35da2a0c00314f5 0xc5e945918006 0x128600184a08b77))))))) (q (q (q (q (q (q (w 0xd7a2eac003131d 0x196414440038006 0x1f3407c87150bba 0x179e06b89e286bf) (w 0x7fa2f5cb0d1551 0x41a2f6c0f90406 0x289441845f38766 0x464056883f007e)) (q (w 0x28422fac7d30896 0x192c27c4609880a 0x184e2fa807118d2 0x110459d832f1b09) (w 0x1d74145846b0462 0xa8c43485f9137e 0x3e41af871511fa 0x1d4045885b0c26))) (q (q (w 0xec401987cd0bea 0x18e62df8bca8c27 0x2a5c31c81190bc9 0x2b2309c5f50c26) (w 0x184c074810d09d6 0x221c54440e9807e 0x24cc11880e9020a 0x22542fe85f50116)) (q (w 0x18e605085f481d3 0x3a431c82a30eb9 0x28dc41f40e98f9a 0x21a4074844b08c6) (w 0x2262074c03f1062 0x3e43ae8dbb022e 0x184c074828d0146 0x38f2074c5f50116)))) (q (q (q (w 0xb0c0f5410f821e 0x19c43228107062a 0x118e44a85dd0bfa 0x1cfa2fac0c914a1) (w 0x19da309c87b0436 0x42231cc0991216 0x100424a46438116 0x199e0e981c48cc3)) (q (w 0x31942a681bd0345 0x1b3c38d467386ea 0x114c2ee467f989e 0x1a7602680f88d2f) (w 0x93e127887f0529 0x1a9e1aa839b13bd 0x1aae0ba81b9167d 0x233a35ac50d09d5))) (q (q (w 0x94435ccc3509da 0xb2401282ca8def 0x1c6413f893c8df7 0x1c0e0e985ee8dff) (w 0x38a2387c5b50b51 0xbdc43d471f893a 0x53445142f785f6 0xcdc36b88948e77)) (q (w 0x1d7e4b7898a8daf 0x7023bac3d30439 0x22743c5887b0c22 0x2e2c50941c19882) (w 0x184644a86b10f12 0x60c44c80490291 0x59c3c287c509c2 0x1352270c8950bfa))))) (q (q (q (q (w 0x213226ac1070092 0x114c36147b187a2 0x12419d83b88ff7 0x21064b38bfe8677) (w 0x24f408380e709a9 0x27610b809c81cf 0xf241e683d101cd 0x39e44a86b10bfa)) (q (w 0x26c226ac21f11b5 0x16a242ec40301b2 0xa2a443c24b0b6e 0xe2c09e489f8cb2) (w 0x2f2444f85dc9143 0x1a0e10b8682913f 0x20ea461c3490659 0x61452948cf823e))) (q (q (w 0x2b1a0c2c1ff0402 0x242e25e8757002e 0x242c07a826b19b1 0x43403f84031bb2) (w 0x36446d8e0d1272 0x119459c40f59c1a 0x2b02135c4031b9e 0x100c135890b8972)) (q (w 0xbb456240f581ea 0x2b141858cc884d7 0x246608d8738922f 0x260c194c3291371) (w 0x2f34232893f89d6 0x259e086872111b6 0x13ac19489830725 0x14407c4329821a)))) (q (q (q (w 0xca619484be92db 0xa740aa8bb50fa5 0x1fc30280bd0986 0x181607c810d0142) (w 0x12fa3e9c2ed1d05 0xc02194c32908ca 0x14400d8141027e 0x130401888671556)) (q (w 0x142c49f401b8646 0x24e46e785e30036 0x6e08689670652 0x2b1a180cacd1795) (w 0xc8c4a28aaf06c6 0x43423284eb1832 0x12fc756801b01ea 0xca6050873c8037))) (q (q (w 0x111419680791af9 0x1306050807f08be 0x22042ee86590c09 0xcb41a784c1074a) (w 0x1fc22f844708da 0x2e94467846b0142 0x178449c8e0d11b6 0x35fa00dc10d0036)) (q (w 0x52c0e589ad0ac2 0xf9403c80f104de 0x384422280bd002a 0x380403f80a1021a) (w 0x12fa07acca501ea 0x22ac07a81cb88d6 0xcb401883ab074a 0x127400d845f1306)))))) (q (q (q (q (q (w 0x3d6234846c8037 0x6c26084650395 0x1fc050810d01ea 0x236c23280608037) (w 0xe4c050810d0036 0xacc617826c8037 0x3d611380f880c3 0x24e40e5c5e11d59)) (q (w 0x3c200dc01b04db 0x13a2043c08705fa 0x6c086802f05fe 0xbe46d8e0d1272) (w 0x52c00a8e591b49 0x6c08680d7010e 0xbc46d8e0d1272 0x52c1238082810f))) (q (q (w 0x1fc2368015065a 0x142456380d70142 0x236c01780870062 0x6c08689391c1a) (w 0x20400b8982802b 0x1ec03784eb0176 0x434050844500f2 0x6e00a84650036)) (q (w 0x119400d80651799 0x5200dc015021a 0xa2200ac01b0396 0x104c117401b8546) (w 0x34d41a18b71079a 0x299c17684a3144a 0x226c3348937122a 0x1961078696805f)))) (q (q (q (w 0x307c0ca827d0591 0xc2c233804b0bde 0x191418782a1053e 0x24f4572859c8097) (w 0x49c344838080df 0x13441aa84388103 0x2572041c4af063e 0x12415b4087818a)) (q (w 0xdc6ab828a8177 0x3c62ee88990cb2 0x228a1a7c0d106fd 0x397a1c0c00b001a) (w 0xa2a1d2c025004e 0x246c41343ab8472 0x88407c445f8ee2 0x6a60d480f888cf))) (q (q (w 0x3e2234cbf701f1 0xc416446d8bd2 0xbb43da44c18f1a 0x142e118859689d3) (w 0x165e0aa8d3d0516 0x20d22f4c50b0f8d 0xba43df46058eca 0xcf619e80f88d13)) (q (w 0x225444c86a30e51 0x14de29b80f88e53 0xc6618c82ff0491 0x20d44328e4f1025) (w 0x1dc66e180f88ecb 0x155a3dac3a5020d 0xd54006801f0736 0x24f444c889d0d46))))) (q (q (q (q (w 0x20a44138895177e 0x1a9a2abcd1b0f1a 0x1ca444e88070f12 0x24f444c801f001a) (w 0x1a9e44a86a3086e 0x20a441381490105 0x7c1fc847f0f1a 0x10e4006893d086e)) (q (w 0xfe644c88950d46 0x1a8c40286a70871 0x202a23fc895191a 0x3e223fc47f0e52) (w 0x3426945558aaa 0x123c31384a08d4f 0x2274351864706aa 0x1a640e2448f912a))) (q (q (w 0x189e56c85d68943 0x10c08380270dad 0xe6c1e68e0313ee 0x227404b861d0d3e) (w 0xe6e64685dd11fa 0x18ba34ccc0d01f1 0x1f620adc15b028a 0x209a317c23907da)) (q (w 0x2e2c08347299112 0x1ac42fe8a671c56 0xc245684889912a 0x181634f86048613) (w 0x134a1d5c0990755 0x25c0a4493f87be 0x218c533894589a2 0x884722448f891e)))) (q (q (q (w 0x20b472a88628443 0x20443ec49678f26 0xc2457e472f8e5e 0x23d444d866915ba) (w 0x25be5158309926e 0x112c07e871f09d5 0x1a8c08686470f8e 0x7ba38fc3ed112a)) (q (w 0x2f3a4b8c1350266 0x1ee46bd848f1a72 0xaec44a86b10f86 0x25fe1f689370de6) (w 0x26433b88630e51 0x1bcc40c82bb12fe 0xfb444a89370bfa 0x19dc737497f8052))) (q (q (w 0x263e10183149307 0x105a4c5c1851315 0x265641e899185da 0x26963c78837107e) (w 0x25da10fc21f0aa5 0x9444894553825e 0xacc67441b5836a 0x1f2c4c887cc934f)) (q (w 0x26e63e287850f72 0x1ef24dec1d505dd 0x204a4edc09916a6 0x277e3cd885f0006) (w 0x2cf2071c0e3050d 0x52436442879c0a 0x1af40f649ed89ea 0xc3c66146bd83de)))))))) (q (q (q (q (q (q (q (w 0x5943af898a93eb 0xdc70789ce8ebf 0x22c01b875e9317 0x22542fe893d020e) (w 0x20ce4198afc939f 0x22542fe8d63020d 0x24dc4928dab1086 0x2faa500c4bf106a)) (q (w 0xd3427b87af00e6 0x5946748e251596 0x2e4c5b34a0f89ee 0x28665288193142f) (w 0x268a50ec0a50d99 0x1b324d1c7d105da 0x178c50046cd8116 0x21d42c187369403))) (q (q (w 0x1b3443e861511ea 0xa22c1c0d305da 0x1b3604580990f5e 0x33a40fd8a0f0369) (w 0x38020dac22702ca 0x297471548758bc6 0x249401b89290052 0x21f60698937179e)) (q (w 0x33844e783d501f1 0x21f43f443d59402 0x2fa45e743d587aa 0x178c4bf487d8fd2) (w 0x14441ea881310fa 0x160c07c43d59402 0xdc3bc487d94e6 0x198c2fe88d1146a)))) (q (q (q (w 0x198e06987d11346 0x8f611e838b0c99 0x1fa247aca011025 0x284508487d90fa) (w 0xdb401b8e2f07ca 0x1be445583c51a1e 0x1fa42f1834b152e 0x23d41ea8a9715d6)) (q (w 0x1be6509884287ab 0xa42f18bf31085 0xf5641a83d50fd2 0xf5247ac5e31949) (w 0x1b9463343d59972 0x3e2113c051044e 0x17ba372c399139e 0x8410c8a018746))) (q (q (w 0x2f3c44b82e905ce 0x8e438c82cf059a 0x21543cd87d110d2 0xf5443e87e901a6) (w 0xbb468c42cf9026 0xb3e1678834941f 0x104494848f0051 0xc6a50fc0f9006e)) (q (w 0x1f7439384df1a16 0x287a26fc7e50f0e 0xec42888bcf139e 0x34143af4a1f81a6) (w 0x2214334803710e6 0xa23afc0d3062e 0x19c45074885952e 0x21f44188a358bba))))) (q (q (q (q (w 0x21a243ec3d50fd2 0x198c3f44a3787aa 0xb3e41a82cf10fa 0x39440f6808b1a21) (w 0x8c464b80f919ba 0xa74185830f0e32 0x177430e8645023e 0x22c48e87c68cc7)) (q (w 0x26bc2768e390836 0x167a20dc0150052 0x25c15f8149073e 0x83c7288e1303d6) (w 0x198c20d80f919ba 0x20dc3c780290a22 0x18743228671023e 0x245a15fc0150bba))) (q (q (w 0xdbc15f84c30132 0x1bcc2458cfd06ee 0x225449b8e290d62 0x2e94700872907da) (w 0x47c01483d5194a 0xafe51b82cf002a 0xddc253891d0e3d 0xaec44a86b11026)) (q (w 0xa41f689370de6 0x122c40c8397002a 0x24dc71486b10de6 0x1fa406983ed112a) (w 0xb3c00a8029057e 0x12fc16742bf906a 0xdb4453871e86df 0xfb444a86b10916)))) (q (q (q (w 0x1fa406980150052 0x20d416782bf06de 0xdc04c8778857f 0x210a167cbcf112e) (w 0xdbe4098a3707a2 0x52436484f31c15 0x1fa45e7804910ca 0x177430e816714ae)) (q (w 0x20d440989370db6 0x144451b836f0286 0x14142c5436f857e 0x17dc26843978a06) (w 0xdbc16787d0873f 0xb3e41a87e910fa 0x386c340833904e5 0x13cc4d786c701f2))) (q (q (w 0x1a4c36d854d09da 0x225449b83750ace 0x2e943f281430fc6 0xf5428887870faa) (w 0xb3c15f80150052 0x7b40a68c7a86df 0x83c02685dd0c8a 0x19ec652883f01f2)) (q (w 0x106e08f80150286 0xbb401b8d0714a1 0x386c67e80f91c9a 0xa4407886106ea) (w 0x225435880d3002a 0x19ee0b286d88cc7 0x22c43ec2510535 0x59433d80370216)))))) (q (q (q (q (q (w 0x34c20d85dd0c3a 0xf5416782bf06de 0x22c6b788de8cf7 0x20340268e5103da) (w 0x19ec07c820f0fa6 0x19c4322861d0cc6 0xdbc069841b0bba 0xdbe16782bf07aa)) (q (w 0x94420dc09f1225 0x3e41078df08cc7 0x20bc2ee86450cc6 0x20c470087510286) (w 0xf541b788030fb2 0xdbe1678117057e 0x198e15f81431085 0x130c33dc4b310d1))) (q (q (w 0x47c1b78663114f 0x12fa1b7c3d5059e 0x198e16782bf0286 0x7b251bc4bf059d) (w 0x83c128809f119a 0x177401b80f90c8a 0x1c9c3a4805b199a 0x16a403a8912919b)) (q (w 0x1c642d680f90462 0x34c1768a331d06 0x1ce608d8e890e72 0x1d6c46f829d1165) (w 0x16c4338c329477 0x191451d88d9006e 0x3e410785dd0ce2 0x4644668739199a)))) (q (q (q (w 0x4341ea8663146e 0x45c08d82bf0726 0x229a15fc36f059e 0xf5416782bf0cc6) (w 0xb3e22a84da857f 0xdbe1e482a50bee 0xa940ae8b7b1245 0x175426d43d5854e)) (q (w 0x2bf433786bf0792 0x85c0a2862d07aa 0x85e176808d0306 0x16c411b8c9b16e1) (w 0x81457e82170c36 0x137402684630412 0x314067883301f2 0x1e6c40988430dca))) (q (q (w 0x19c413d851110aa 0x1bcc44d87070bba 0x19c441943d5926e 0xafc1ea87e88bab) (w 0x18b61d1854087ab 0x694331c1450c69 0x21542a283088cdf 0x1fe460f47398fa2)) (q (w 0x2a244b582810c8a 0xbb439c84dd0bba 0x1e6c40987d10472 0xf561ea87e910aa) (w 0x21543e8896f10d1 0x20ce4d780f88e73 0x219e0ae802503dd 0x18f61ea863d057d))))) (q (q (q (q (w 0x276c42a879b01d9 0xafc4e580290c7a 0xf562f287e907aa 0x86402180490621) (w 0x18f61668899042a 0x1921eac3d51085 0x1cc4a348a7809a 0x204a3d7c4f70f5e)) (q (w 0x8c400e43d587aa 0x2e3475a8757052e 0xe241de8ad5068e 0x764218ce90832) (w 0x244c6f180771361 0x1d5c3c0407782ca 0x2b5401b83471a5e 0x19a44398985077a))) (q (q (w 0x1fa400e829d15fa 0x1d5c56a401d8712 0xf5400e82be852f 0x1de75a8076803b) (w 0x26405b82970f01 0x210c59982390052 0x2cac00e87e90fa2 0x1a841ea82bf0712)) (q (w 0x762f182bf07aa 0x2de3f48a3510d1 0x2da1eaca2b101d 0x83c01f40b7803a) (w 0x7439c87e88d43 0x27a200ec545016e 0x143a05bc4f718d6 0xafc00e80b7080e)))) (q (q (q (w 0xa5a287c4bf003b 0x7239cc3891656 0x12e435a48cd9d5a 0x10f408688cd0d6b) (w 0xafc00e89c50222 0x370407c401d8a1e 0x2a242ff829d19d2 0x143e00e8de10bba)) (q (w 0x17fc3c080c91345 0x233628787e90bba 0x204c432804d12e5 0x3e42ee86450fd2) (w 0x14e456588e9029a 0x264076453989fa 0x21543cd87d11086 0xa43f4881311b3))) (q (q (w 0x7427e86e30a72 0xafc466875710e2 0x3c04e4539897e 0x10fe21f8de2813b) (w 0xdb41dc85d50d29 0xcbc4c5843f0926 0x28747128165018a 0x25cc10b809c887f)) (q (w 0x10fc07c804d09ba 0x219437282ed019e 0x21543cd88131086 0x191413d84fd0a22) (w 0xafc29c842b0bba 0x134426d409d803a 0x33c081818b042f 0x210c37280ed0792))))))) (q (q (q (q (q (q (w 0x1aec42a879b1026 0xa444a85fd1136 0x1dd204ec7e9013a 0x25ac0ba829f0332) (w 0xb341768afd1356 0x1fa43e888430472 0x204c2c088550f36 0x7444d866910ca)) (q (w 0x3374032409d813a 0x12fc04e8870887f 0x8dc311861a813b 0x33a407c89ab040a) (w 0x2b7457e829d02ea 0x225433486a305da 0x9ec3d380291136 0x7443287e9057e))) (q (q (w 0xa2c0458d548927 0x14e63e88b8f029a 0xc4417481990591 0x1ab4067800b0542) (w 0xa41d58677167a 0x17f42fc85ff0a72 0x225447e85dd0472 0x1fa443284930fa2)) (q (w 0x13f415f88550f36 0x164204ec09d003a 0x15b41cf449387b6 0xe7e38885db073a) (w 0x142204ec4bf0139 0xcac2ee4539964e 0x25f40268979040a 0xbb454681b501f2)))) (q (q (q (w 0x9ec42187e910aa 0x7404e84bf1026 0x106c2e041b590e2 0x33a4608840704a2) (w 0x147466784628837 0x306c1de80370aca 0x24dc1b686db0786 0x106c07c897d1cbe)) (q (w 0x21943f482bf09da 0x6d457085e5003a 0x6d625f809d057e 0x32417586ff07b9) (w 0x31fa1eec89b0cd2 0xbb457e86ff018a 0xa220dc89b0cd2 0x27415f841b11b2))) (q (q (w 0x6d43e887e9097e 0x198220dc01d1026 0x227449e849d018a 0x10042258a110116) (w 0x175615f85c1952e 0x2ac2ec839d045d 0x188e44d870705da 0x20c11782f10bed)) (q (w 0x113c2268623095e 0x314150829f12ba 0x24f43cc87070d46 0xbc604c889b112a) (w 0x1e6c42a85d50052 0x1f4400e88650fd2 0x210c0da841b057e 0x239204ec09d097e))))) (q (q (q (q (w 0x1e3c21f41b5841e 0x254084441b906e 0x17564278028887f 0x1e5a043c0871279) (w 0x24f2311c1331bae 0x27205dc8990176 0x229c43446958bc6 0x21543bac79b1026)) (q (w 0x1f946cf8064919b 0x36ea46cc7dd0f0e 0x233407c48e59456 0x7427e8695135e) (w 0x12dc230893a91d3 0x2f7c3724461896a 0x12e46f08d191b6e 0x226c3838669093a))) (q (q (w 0x244c0458898896b 0x125436c85a3006e 0x5944e789af018a 0x3674176832a896f) (w 0x118c1078205109a 0x12dc07c88d911ca 0x742ee85e3096a 0xafc474827b013a)) (q (w 0x1f946cf88a88657 0x134740830c88c7 0x191423186bd01fe 0x534684430d8bba) (w 0x13f44d780f9061a 0xcac04e801d0bc6 0x118e6d08392861b 0xafc04e832b061a)))) (q (q (q (w 0xd1c55c8476861b 0x2ca42758e9f0a1a 0x137a195c4b90f06 0x4a419544779456) (w 0x2745458de108ee 0x26bc07c82bf007e 0x1a5400e830d09fa 0xe4c086832a88ef)) (q (w 0x7423b84fd0bc6 0xcae18682bf013a 0x17f468c8bdf020d 0xdc44d88950cd2) (w 0x252c6f08347078a 0xafc186809d0972 0x1e7c287430d8d2a 0x118c15f832b061a))) (q (q (w 0xafe04e82bf0656 0x1a5443484b3169d 0x27615f809d003a 0x177215fc88d115d) (w 0x118415f430d86d2 0x2b5c41342bf952e 0xbae17585f48657 0x7120fcc1f901f1)) (q (w 0xba1b4c1d307d6 0x20d4409802f81a6 0xa2230c8430fd2 0x215404580ed0f6e) (w 0x39b2231c8130f36 0xa54118859b0b62 0x17742ff88fd0dea 0x164c33a85d688ef)))))) (q (q (q (q (q (w 0x64c6f744b39cda 0x95c11b8c6112d6 0x301423184770966 0x16042a284fb03be) (w 0x21542ee85ff0e0e 0xbb440983c90f36 0x19a457e8175053a 0x2eba231cadd1136)) (q (w 0x16c411b8b711896 0x814062836f0c36 0x5d423180f90732 0x1e6c4098afd15ba) (w 0x1c1c35d866910aa 0x2dca231c27b1136 0xa7c4b584dd0ff2 0x2bf456e82390612))) (q (q (w 0x19a442a879b0fa2 0x1fa423188131136 0x210c04e854508c2 0x1c14069834288c3) (w 0x127457d4343906a 0xe242ad85650156 0x13ec3f482ed0686 0xd0e2308843013a)) (q (w 0x23c448a8c3b0e6d 0xbb4334866b0cba 0x210c1a18de488c3 0x6642b6854e8687) (w 0xa4048808288c7 0x8dc527861b0bee 0x21542cd85d90462 0x11de13d829d0f36)))) (q (q (q (w 0x13141f1808d0a81 0x16c430d85ef043a 0x1e6c42a81df08ee 0x9ec0ba88fd0dea) (w 0x8dc0a881fc811b 0x25f474189ab019e 0x21943cd885501f2 0xbb40468a8887c7)) (q (w 0x18b410e408d95ba 0x268c14f80cf0bde 0xf8c0ef808d0fa2 0x17fc36d817508c6) (w 0x2a242fe86a30e0e 0x13bc2ee893715ba 0x217c43288951136 0xbb42c088550f36))) (q (q (w 0x23604e83430fd2 0x2c6c18fc3db063d 0x219443489b707c7 0x226c38388550f36) (w 0xbb456e8afd02ea 0x1fa4046889b0cd2 0x178c046c8430686 0x84004866e8687)) (q (w 0x34bc09a81e30372 0x22542fe82eb1212 0x124623881285d7 0x34c2998899106a) (w 0x293c01489f10122 0x21541528e6d0462 0x226c33487e90f36 0xa740ba85dd0bfe))))) (q (q (q (q (w 0x11de07c85451512 0x31c38c849d1701 0x27c03f823716e2 0x4a423b87610c36) (w 0xbac184843d0fa2 0x1cfc51588550a8a 0x226c38386691022 0x8541768a8902ea)) (q (w 0x31e43487e915ba 0x74429783550a29 0x28cc58d83a10b5e 0x31c43284ef165e) (w 0x17f436786df02ea 0x225438d8add1512 0x217c3f4886905da 0xd0c04688550f36))) (q (q (w 0x8dc262408d813a 0xf1440940c78e32 0xbae2f1883a8253 0xd0e04580990ba9) (w 0xc421aac92b0659 0xb340218219042a 0x11de14e8a988743 0x52a122c245156d)) (q (w 0x2d0a259cd4d1ab2 0x41c25ac03718aa 0x13160c986ca896f 0x137e3e886ff1511) (w 0x294438c86ab1511 0x34c26f827b15ba 0x21543f4883505da 0x11dc54444df811a)))) (q (q (q (w 0x21ea287c2ed08ef 0xcdc37b453385f2 0x24f404588fd137e 0x2894225806e8a83) (w 0x13e457045938946 0xe5401380808b47 0x31442b40818772 0x175604b8080872b)) (q (w 0x204c4ef83370206 0x217c3cd88950d26 0x22741ce84d08beb 0xdc24e818b0156) (w 0x17d41c48985092e 0x33c062847b0a8a 0x1e6c42a88950bfa 0xe5401485a31086))) (q (q (w 0x32606487811b42 0xe5628385050bad 0x137c046809d0191 0xe5446e40c98fd2) (w 0x5d438382590372 0x226c544871914a2 0x1fa417680c915ba 0xa2064c08d04f6)) (q (w 0x284427439d9c96 0x2a2400386ff018a 0xbc45d8449785da 0x204c4c288650cf6) (w 0x26459e8003006e 0x11ec3cd885f0fa2 0x1c1c1ca88950bfa 0x354424b80291136))))))))) (q (q (q (q (q (q (q (q (w 0x3243f482ed1512 0xe04684df013a 0x2cf2046c9050cd5 0x12fc00140c989c6) (w 0x204c19b871e892f 0x54014885f106a 0x274001849709bf 0xdb42388a3c8beb)) (q (w 0x20d47148e2b093a 0x1ac4014810d1d5a 0x17d46d68015112a 0x11c624b8003013a) (w 0x35fc2448bab0bb5 0x27442f4489965e 0x122c53a86d68beb 0x159432785d68c37))) (q (q (w 0x21943e385610132 0x186c1b6837508fa 0x1ac444d8707066e 0x12a43cd8855112a) (w 0xe144be447d894e 0x291c0288b230a1a 0x127423e881300b6 0x2944118819313f6)) (q (w 0x178c43482ed0e6e 0x1fa4756873f1b5a 0xe4c08d8029021a 0x17fc2fa849708e2) (w 0x27400180150bba 0x5243e74051906a 0x17f40858cf10086 0x112c53f43858d46)))) (q (q (q (w 0x3f45f2849488e3 0x11f600a8029018a 0x10c0a483e9079d 0x17f40858cf10876) (w 0x2bea085c8950d46 0x42c08086d706da 0x178c19b886908fa 0x217c02f88130972)) (q (w 0x14401488550f36 0xc00a88950d46 0x130a080c497013a 0xe1404580990d72) (w 0xcdc23e87190462 0x1fa4409810105da 0x11ec014879b10be 0x23f44df88950d46))) (q (q (w 0x10f425c809d002a 0x14424b80030222 0xf9423884368203 0x43406280fd092a) (w 0x42e25c80150052 0x1cfc523881d0a19 0x40421e84b91d5a 0xc088811b092e)) (q (w 0x1a7c0e4400380a2 0xadc040869b0d1e 0xa419b80fd01fe 0x311c07c4051802a) (w 0x4062ef80028103 0x726322897108a5 0x203c3cb884d01cd 0xe82073cbff015e))))) (q (q (q (q (w 0x1f0c31e8bcf0012 0xf3e02483a0870b 0x20144138385107d 0xe163ed878f106e) (w 0xbb42c1869d18b1 0x34621f4c3d10fca 0x1f546f682ed08c2 0xfa65ff83e9101e)) (q (w 0x160c68c8d2501f1 0x2014413883f05da 0x86418b44378fb6 0xfa61f4843688c3) (w 0x17fc3ea82390e6d 0x2ffc07385dd07a2 0x9ac3e640e796d6 0xe12135c0af0fca))) (q (q (w 0x39e08083e901ce 0x160c07c8dbb11a5 0xbb40468d18870b 0x10dc5ff8d8d070a) (w 0x3af2046c10101ce 0x3634017880f1bda 0xa84230402f97fe 0xfa6024843e870b)) (q (w 0x2652017c101005d 0x20fc3e188970d9a 0x1f6c3c78837104e 0x404073808d005e) (w 0x2361568d22805f 0x164a21bc0a50e79 0x4046c6843f81a6 0x2f74199864688c3)))) (q (q (q (w 0x240a481d109a2 0x2f3c533849f0046 0x34c5258ea3112e 0x1bd440c82bb1b1a) (w 0x225447e86a30d62 0xbc230802907da 0x11860808bff0202 0x363421b8bf30051)) (q (w 0x2ffc2308101005e 0x143c3ed402f8202 0xbe01784378e52 0xa444b809916a1) (w 0x4045ff8d8d087e 0xb1c57e443f805e 0x2f3c33480430746 0x1f0c44d85dd112e))) (q (q (w 0x20dc40288270e52 0xbc21f87db0f1e 0xb1e0808d8c805f 0x40421fc3d1007d) (w 0xadc10b4461805e 0x213407683c9012e 0xaa210bc3d10f2e 0x203a238c4ad0b62)) (q (w 0xb1c0808461146a 0xe6e268839a858f 0x1eda23ec2b11a51 0xe6a24bc02f058e) (w 0xf4404b82b7109a 0x17f41e48899020e 0xf241cd449f912a 0x10c0a483d1109a)))))) (q (q (q (q (q (w 0x222c5ee849f0092 0x125c01488fd137e 0x125e16381011b1a 0x3af224fc7b7005d) (w 0x41c04b82b7063e 0x1e243ea88071132 0x143e40788950bfa 0x134c041838119ad)) (q (w 0x11dc10a80cf0206 0xbb456e88111d7a 0x1e2440381df0a1e 0x225435187d51016) (w 0x40440785dd0bfe 0xb1c24b849f0052 0x3e44728064858f 0x1e24080880f058e))) (q (q (w 0xb1e24b88070faa 0x3af424e879f1b65 0x11843ea8101101e 0x20fa163c02f058e) (w 0x226c33485df141e 0x118616387db0006 0x125e56e84c5125d 0x2a7a24fc461093d)) (q (w 0x2bf414e8bc7029a 0xcdc2ef883f15ba 0x23f44df849f0052 0x118441d889b0cd2) (w 0xb1c40287db0006 0x11864248308858f 0x264176839501d9 0x3652076c89b0e0e)))) (q (q (q (w 0x1ec4166449f8202 0xe8415b8106859b 0xade44a85fd07d2 0xe86163810116d5) (w 0xa8414f81b90e05 0xbb457e896b0df6 0x19a43cb884d059a 0xfa42ee85ff1136)) (q (w 0xb3611c88950bfa 0x4d409c86210f29 0x127c1e882cc898b 0x127e08083a1059b) (w 0x2bf4256829f0551 0x1e244078ebd15ba 0x19a424f88070faa 0xe8608083a11136))) (q (q (w 0x36341d5813301d9 0x2d42076c8fd0bf2 0xe141f142cd859a 0x203c4b78ebd15ba) (w 0xb3440387d50f12 0xb3644d866916a2 0x1e2440789911019 0x177c6c6843f100e)) (q (w 0xe84017865f09ee 0x85c6c6443f8006 0x226c35d8099127a 0x3af46cd8082842f) (w 0x1e24407879915ba 0x1a8c10b88070faa 0x4045a88099112a 0x20e163843f0052))))) (q (q (q (q (w 0x56a10bc5df16a1 0x2ffa0adc1710266 0x28943a9443f9cae 0x127e225846b197a) (w 0x111422383f51185 0x32740ad828a87eb 0x2b6460d415b8472 0x1e84108450f8fb6)) (q (w 0x32f446887488b07 0x2a5c494846b006e 0x17d604c808f0052 0xcb230dc32f0421) (w 0x17f42fa435386a6 0xfd22fac8951132 0x119450346218a12 0x2cec03a80c08c5b))) (q (q (w 0xa2c1448231053a 0xcb45658017029a 0x191e27b83870fea 0x81e10582070759) (w 0x167c4db83e50931 0x281416282c306da 0x3143e48c09125e 0x99c29887028417)) (q (w 0x26fc165859b063a 0x17742ff88fd0dea 0xf5c11442cb8116 0xfbc25784a0863b) (w 0xb0c2078255136e 0x24bc016859f08c6 0x17e4383823909de 0x24dc36d88fd0dea)))) (q (q (q (w 0x34c414878d019e 0x20b2016c89b07b6 0x1e7444e42c38b26 0x141c165844b093e) (w 0x13bc0dd81a10b36 0x1bd45628239016a 0x24f4047809511fa 0x49c301804e8343)) (q (w 0xb2e1b68a30809f 0xfbe26e8cab0515 0x203c16282071171 0x26141f7880b100e) (w 0x226426e8037008e 0x17e406280cf0686 0x81e2ee864511fa 0x229451f85090e99))) (q (q (w 0x1004225889d093a 0x22c0478029098e 0x81c1cc893d0cee 0x27b2103c8950bfa) (w 0x8f408341398272 0x37ec74185fd04b6 0x62c1cd423d912a 0x254341833e84b7)) (q (w 0x8d409142c58132 0x17e444c828b008e 0x96411f439b91fa 0x11ac3f4423f8512) (w 0x2640148405088a 0x22c3dc808f0e92 0x11c11f828a87df 0x3a6a11fc01f02aa))))))) (q (q (q (q (q (q (w 0x244401281b9028a 0x100604a81031bfe 0x1964082823f0211 0x10942d4423f8c3a) (w 0x10962258cf8881f 0x2ce224cc3ed13fd 0x165c3e3449f8806 0x34f402281390136)) (q (w 0x177432c8545066e 0x217a022c8fd137e 0xa2250c44b152e 0x128453844af8cbe) (w 0x14260628e288943 0x3e20afc15f01f1 0x6bc07c41ab8356 0x7ee0fd80f8835f))) (q (q (w 0x3e20ffc1ff01f1 0x77c0d84225844a 0x80610080f88363 0x3e20b2c16501f1) (w 0x7cc07c41f783ee 0x5860b080f883e7 0x3e2111c22301f1 0x253c07c41f183e2)) (q (w 0x193e4cf80f88c07 0x3e232ec88101f1 0x77c377466f9342 0x1a3e0ef86c48ceb) (w 0x3e234ac1df14b1 0x247c07c469b9262 0x1aae5be80f88d3b 0x2ea235ccb8901f1)))) (q (q (q (w 0x2e7407c46c583be 0x1b965fa80f88db3 0x3e2377cb9501f1 0x21e407c46f7916e) (w 0x1e8664f80f88f33 0x31723d8cd1501f1 0x1d3c07c47b783be 0x1f3e6ac80f88e9f)) (q (w 0x3e23f4cd4f01f1 0x77c6ef47f59a52 0x10660ef84188ff3 0x5a240ec1df1381) (w 0x180407c416983be 0x92612480f88c03 0x1b9a396c72d01f1 0x77c56d46e783be))) (q (q (w 0x213e5cb80f89053 0x3e242bcb8501f1 0x2fb407c48799592 0x223648980f89103) (w 0x10ba146c28d01f1 0x37c07c442f83be 0x225e5c880f881bf 0x3e2452cc9701f1)) (q (w 0x240407c48a9921a 0x6260c480f8915f 0x3e245bce0f01f1 0x31d407c464b8c96) (w 0x234667d80f89187 0x3e2469c1df1659 0x76407c47fd8ffa 0x1dfe3bf80f883b3))))) (q (q (q (q (w 0x3e2429c85301f1 0x45407c411d823a 0x236665780f8822b 0x3e246ecd0101f1) (w 0x319c07c42218442 0x23a60ef8b5891cb 0x3e221ac43501f1 0xa3c07c40fb81f6)) (q (w 0x73e0e780f8851f 0x3e218cc31901f1 0x255407c48f19c42 0x5f60be80f89203) (w 0x3e20efc1df06bd 0x3c407c4185830a 0xd7e26a80f881e3 0x3e226ac9a701f1))) (q (q (w 0x11f407c44b38966 0x87e10f80f888fb 0x3e203bc07701f1 0x333407c4227844e) (w 0x3e63af80f8920b 0xa23afc0150051 0x114444249099c6a 0x14841e244518896)) (q (w 0x24364c287d8910b 0xfb43e3800d127d 0x7c01b89850fb2 0x1f9433b8b3d0132) (w 0x177430e87870fb6 0x2bda489c0290762 0x1f8448888b90042 0x14042cd491f8f0e)))) (q (q (q (w 0xa7c48f45018a0e 0x5ec1078a8b070a 0x226c33487dd0fca 0xaa2283c5dd0c8a) (w 0x1aac4b683550812 0x2b4c18d82f50e4e 0x1e2e3ee87870f16 0x226449e801f127d)) (q (w 0x1f843c3828102b2 0x14b45d3491f8762 0xcbc1f28519175e 0xa2c0458447088a) (w 0x23f44df85dd0cb2 0x289420483209247 0xf6c1eb86ab06aa 0xdc4c28bfd0fb2))) (q (q (w 0x247c491827f1132 0xa74151874908d6 0xe84489842b0f16 0x1f8400187db0fba) (w 0x140418443558fca 0x151447e86f50613 0xd561aa84098472 0x10643c5ca2b04d5)) (q (w 0x151428384fb04f6 0xd561aa8eaf0742 0x1d7c70080d30ba1 0x2ac24e8d908a0f) (w 0x15744ea856503b6 0x25ac5628193018a 0x13ec5d2823905da 0x76e00185e106aa)))))) (q (q (q (q (q (w 0xa2c04d86fb03a5 0x32240e04355983e 0x150c6f08769018a 0xe243ee878710ba) (w 0x70406480288383 0x70644a85fd03b6 0x8a4134836d0a91 0xf6c1eb8b710786)) (q (w 0x1f644b68a250946 0x1e1c0ed81c117fa 0x1c1c44a86b10fba 0x1f9444d8669070a) (w 0x22620e0c7db1b1a 0x2e8c4f5426989c6 0x39b413f826889c7 0x2bf41ca8175053e))) (q (q (w 0x19a42a282ed15ba 0x17742ff889b0e0e 0x150e006851884d3 0xf7c0ea84d30b0a) (w 0x7c39480af1122 0x23f44df88990dfe 0x1c1c176839515ba 0x226c3348afd053e)) (q (w 0x39b409b827d04fe 0x2bf41ca8175053e 0xec413482ed15ba 0x19a40e081db0a8a) (w 0x17742ff889b0e0e 0x16142a1880a84d3 0x20440ea863d09a6 0xe5456e88fd137e)))) (q (q (q (w 0x33c44c829f0e0e 0x226c3348afd0dfe 0x4e468e454385da 0x216c40783e90176) (w 0x187437f80cf0a86 0x9f409b88fd137e 0x17fc14f8e6d04fe 0x2bf456e81750bba)) (q (w 0x226c38383950cd2 0x76c134854505da 0xfbc11f40bb8382 0x17740ed827b0fc2) (w 0x29cc41841398176 0x4e410381c19456 0x76c13d80bb1d5e 0x75205dc0030bc2))) (q (q (w 0x15cc05541398b0e 0x20604088da840f 0x56400685e90a35 0x35b4528802109a6) (w 0x1e3c04c87290e6e 0x23f44df85dd0bfe 0x380402b811f05da 0x1d7c4678ba511b6)) (q (w 0x20605d80810762 0x12741328a3f06a5 0x16d42eb85d90ade 0x9961ca847b0b5a) (w 0x1c64145815900a1 0x102c13285a90462 0x26433c87c707ca 0x11ec176811f107e))))) (q (q (q (q (w 0x196444d87070a8a 0xcdc1c980e10bba 0x26fc652888b119e 0x1162028c75f11fa) (w 0x52428a86a90a5e 0x33c428583e70086 0x1cdc33c87c71ada 0x47c41f80990e52)) (q (w 0xcdc44580511c02 0x2e9449c8ca5014e 0x2ec3af81db119e 0x26fc2ee85ff0c3a) (w 0x10e040800311fa 0x14620c84ed09c5 0x65415080470759 0x384c39b89110336))) (q (q (w 0x47c41f820f1bae 0x14470082ed072a 0x2e940aa8045194a 0x2ec3af81db119e) (w 0x191444d87070cd2 0x23f44df85dd0bfe 0x10e00185e10086 0x116151808f01f5)) (q (w 0x1464ff80d11c4d 0x10a040c2390611 0x38a021c0030bbe 0xba4173816f0266) (w 0x19645448ad3176a 0x23f437a85010bba 0x7402140a78472 0x17fc43588de803b)))) (q (q (q (w 0x2ee17686710cb2 0x38e04d81530515 0x17720b7c1950e05 0x105418a419b8176) (w 0x52a0edc6690e0e 0x2fa42fa417f82fe 0x74021827b01ce 0x996225889c81cf)) (q (w 0x1bd42cd862f13ad 0xf4471d426991fa 0x9e444d829d0cd2 0xfc55c80cd0606) (w 0x16e403980a100d2 0x2ac439a832d07ea 0x1f52066cb31002a 0x204076c7db01da))) (q (q (w 0x20647e86f50a8a 0x7401485df1662 0x9e40728ba484f3 0x1cb40a580cd0326) (w 0x177c62f857f0f6e 0x33613d8043003a 0x33455f83871639 0x167c062895a819b)) (q (w 0x23f437a8239016a 0x3961d087da816b 0xf942e5851d0881 0x166c2cf829d0b5a) (w 0x19642768239193a 0x365447e86f50bba 0xfd404586b7019a 0x9e6021801d0e6a)))))))) (q (q (q (q (q (q (w 0x2d4064cba50191 0x18741c485610326 0x2e94076427f8bba 0x64c2ac80b481db) (w 0x4c1dc40b589da 0x2b1437d80ff02b6 0xdb417683ab0132 0x20465280b50ac2)) (q (w 0x10c28880ed0472 0x1a4c2ee85ff0cb2 0x4e276827f112a 0x2061c481b10ac1) (w 0x2ea0d8c0831d5d 0x329408f878f0096 0x3b411c85010362 0x1bd42ee85ff0086))) (q (q (w 0x334009808111fa 0x1ce470640138052 0x3b61e888068103 0x6c62bf82790025) (w 0x6c213ccba501c9 0x4a0d8c01d0bbe 0x10c0d883871156 0x4c05a8d948027)) (q (w 0x6c41c380cd0ac2 0x742ef81b1074e 0x1f6c24c87d88027 0x3362838408816b) (w 0x16b42e5851d0779 0x13b43bb898904d2 0xdb4267855b0e92 0x1f6c3ec80b507da)))) (q (q (q (w 0x4c44a86a3019a 0x10c35b80290afe 0x10246ca40b5803a 0x141a0d8c0b5019b) (w 0x2d40d882790026 0x1aac2048bfa816b 0x2d435588db016a 0x6c62838278816b)) (q (w 0x2d600980b5019a 0x9ec3ec80e712fd 0x1e2a066c0430a22 0x3361d880cd04f6) (w 0x1bd4280896f1061 0x2e92073c23911fa 0xcbc3e342698a0e 0x1bec09a816e84ff))) (q (q (w 0xc2c14f82a10592 0x1bd407185010336 0x177447e86590bfe 0x332071c2390ebe) (w 0xa7c10340cd84d2 0x128c3cb81950412 0xf244b58add0176 0x8e41ea80e71456)) (q (w 0x17742a28eaf1b2a 0x38c6ca40e7819a 0x4c05a80cd01ce 0x322009c01d0bbe) (w 0xa424e80ab1ad2 0x15e42b286b715f6 0x7402183890ac2 0x25fa05ac0130356))))) (q (q (q (q (w 0x1f645fd86ab0d6e 0x74021851104f6 0x2d620480b50762 0x2b0c67785cf1b95) (w 0x1ba432286f50c62 0x226c2ee88fd0bde 0x83c545829f0542 0x1e1c3ee87e50ede)) (q (w 0x32602185110a8a 0x324071ca2b007d 0x2d4066841909da 0x742ef8013036e) (w 0x3260218083016b 0x32441b896f107d 0x177c05a85451b2a 0x10c04080b5803a))) (q (q (w 0x39e2b28ac28193 0xeac35681711a7d 0x1d7c2a281a50c62 0x5be41b878f0472) (w 0x17fc0b7804b1c25 0x1c6401286690cb2 0xbb44b5889b0bba 0x1e3c41b883f100a)) (q (w 0x6dc6ca8239023e 0x177c06480b50026 0x25b45d9404b803a 0x4c0d588db06be) (w 0x177c0664013816a 0x4e025801d0026 0x4c02581b10169 0x1eb2009c01d0bc2)))) (q (q (q (w 0x1aac196804b87fe 0x13dc00e87ab17f6 0x74205ac0430026 0x113c15083d7149a) (w 0xfe43ff8a8b089a 0x1f6c05a88e90052 0x1b343c387dd0fca 0x10c00984f71662)) (q (w 0x180c19640b584f6 0x1eac3a7804b139a 0x2d40e080c989ee 0x4c00e84f71662) (w 0x20c3ed40b58086 0x20fc1e78804819b 0x20c44c878f106e 0x4c05a80cd0d9a))) (q (q (w 0x101c59d40b58086 0x742f080b4819b 0x12c469832c816b 0x13dc3d580c90097) (w 0x2f040c9872282df 0x13dc05b864716ce 0x4c00a816f021a 0x2d42ee86590086)) (q (w 0x1ca450c40b7803a 0x1b3408f82ed016e 0x5bc27b88db1272 0x2e94021801d0026) (w 0x177c00e85e1016a 0x19743934013803a 0x1f6c50283df06da 0x1b6c74b87e30fca)))))) (q (q (q (q (q (w 0x10e009801d926e 0x1d4a05ac46b093d 0x13a456e80ab07c6 0x19a423083850ace) (w 0x1bd411c85011136 0x14c05a84c511fa 0x14e00180130086 0x15a4300829f1605)) (q (w 0xdb472f854d0326 0x19dc01b801f0786 0x1f941c28099167a 0x19a43ee8e970fc6) (w 0x1b6c2ee861d1136 0x14c0148013126e 0xdb40cc89a8816f 0x2c1e1831102b6))) (q (q (w 0x19dc1d58037019e 0x196430e8099167a 0xa449b86db0bba 0x23f437a82390a02) (w 0xc44277846282df 0x2cf433b80cf02b6 0x177432c861d0132 0x8e428089370db6)) (q (w 0xe140b8c8fd0dea 0x118444d8669098a 0x25ac1c781708333 0x11840cc879715ba) (w 0x177432c889b0cd2 0x26c07841718472 0xa405b823902e2 0x368a029c01300a6)))) (q (q (q (w 0xadc2cf8371081a 0x20144a18ea90156 0xf743c78ad9107e 0x24dc36d827b059a) (w 0x1bd411c850108f6 0x118413c801311fa 0x14e009805304f2 0x131413d802d0341)) (q (w 0x2244161402d8026 0x209a016c02d0137 0xb40b740ab8e6e 0x9ac26283850156) (w 0x226c334827b08c2 0x14c00985dd0bfe 0x14c01780430472 0x9540678916805b))) (q (q (w 0x196404c83ab0266 0x118c11c875f0bba 0x13bc2cd89370db6 0x2e9411c88fd0dea) (w 0x4c0168d7f119e 0xbe69d883c805b 0x216a021c2f518a5 0x17840014053817e)) (q (w 0x2de009867a8157 0x2da05fc21b10f5 0xb601680b78bc2 0xedc01b83bf0fa9) (w 0x281435e832f06da 0x1f8c3f281551302 0x177432287e11d2e 0x24dc36d88fd137e))))) (q (q (w 0x2182078c02d0026 0x3c401680131456 0x5c611c845682df 0xbb40aa83550ebd) (w 0x1e5442c816f0176 0x3c411c850102e2 0x19642ff86f5005a 0x4c2ee88fd0c8a)) (w 0x5b 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,2031802),(2,9150621008333282426977),(3,986406528108871734),(9,15772106807),(10,1761313),(13,1396146123604959254),(14,4868357730336286161249577688580142),(20,1753174),(21,247603725368623709387250311174),(22,1080990366889304119),(23,1080992568463442026),(25,102816619053134),(26,111611974221965),(31,16107921520),(33,30225396254376791973888010),(34,15975627995610272235545),(37,616565172294882412767006834735),(39,34155733279647849401892870),(40,2150183035314742952417014997123099),(41,8855491124144945102947),(45,68009715026031669142495374),(47,16644276257),(48,616563963000163936112596926579),(50,4169414546461900931086),(55,7969961764346053001242),(59,8671010166567828119598),(62,131956093706352),(64,8671010169317412692001),(65,8523404681632524541984),(66,15033622624),(67,8080110801832988901398),(68,75263491412736369298186390),(70,136903627563189),(73,8855256894083166822423),(77,69521278376633496222048288),(78,16644890810),(83,34760380715454793553133600),(85,1843386),(86,131956428636193),(87,1080983769819512859),(88,136901479833714),(89,1058448728715903022),(90,136903896260761),(91,131956496351287),(95,62126433763345),(99,2332742053813708535521707353702426),(100,9187537021627274248238),(102,124259512238194),(111,1085494515199189038),(113,1080984311051968544),(114,8265069188807416823840),(115,7464513551878353782900970876141602),(116,1080982120619196528),(118,113257281790049),(122,132503030603822),(123,136354609979506),(124,571983609863666220870838632480),(125,15975627996160028049430),(128,1974458),(130,157232310468630),(131,157232310468622),(132,157232310435854),(133,12618586376740551270427),(135,67707889498576275437781052),(137,119309226369078),(138,1117006519592108078),(140,16107970672),(142,136351992373294),(144,53332219985949),(145,32342455257719094366240774),(147,218255339896838),(148,136352730562638),(152,1558361475654434842),(156,34458555273569991657922594),(157,13578424996245335941165),(158,14905419600110310195234),(161,1058472921126355058),(162,222653386407942),(163,508963386433069073),(164,224852409663494),(165,12081004712),(167,136905304703072),(168,31133529438104465258635274),(173,6287831734170838832583886128627718),(174,10847144912192706764806),(175,100616656707630),(176,127004935774254),(178,127005875298350),(179,1288079526508888075),(180,126455045496879),(181,47832447057934),(185,891425031278863905493223014470),(187,121510599188622),(189,8855274856800871374880),(190,71032435610619940296351790),(191,101716906573991),(193,1841990940970115082),(194,833264898251276334),(195,1558357078010716186),(196,1040455770146414638),(197,123623216985037856403734538),(198,9150666051479267647654),(199,136355549880457),(209,2140029502325308604422),(211,10994736881380184383498),(212,102815948431406),(213,129204227498030),(215,129205167022126),(217,842273745968218226),(218,34154368279140338688589850),(223,136905304703009),(224,1080983761296154656),(225,1824012830304206920),(226,1747451636638908488),(227,128452353101016640017219596),(228,15975330754186642194446),(229,15100739617),(230,842273747243212914),(231,1085494515131858990),(232,1837523629186318408),(233,213857293385734),(234,282284485096417928274269052962),(235,8154429267762761384050),(236,1117021912754765870),(237,560801957901843578461484892612726463152160),(238,8892389092256384262289),(239,72544035498868365467181078),(248,97318256042030),(249,97318255845422),(250,7969822190145430036616),(251,94019452526638),(252,792727002435403815),(253,96768433111086),(254,264949393729511758277472731170),(255,96768164479022),(256,93469629595694),(261,34714790017238424358510784356600276217860557553691),(264,113812741292054),(267,1121519466343481398),(270,2271877479334687806636249575604240),(271,8671005642624953622574),(272,8892366574258851520558),(273,97318121644078),(274,132503030800430),(275,596757828733772537927501488174),(276,940868888227695156322321924168),(277,8892371075658583056529),(278,10552501493742019657754),(279,4317051569790144544820),(285,1378133375436881971),(286,282282669899700414925834027034),(287,1072090532207288853196399968278),(290,824258247879999602),(292,6936818037214422122542),(293,12148170866),(295,846779546632380530),(296,12282388594),(297,12550824050),(301,3189163110394501667810622568855292361585049610),(304,61057653792539602598674478),(305,132503366205497),(306,119303521927200),(310,1245217),(312,113259898847265),(313,1824007879146037254),(316,1008919578711842874),(319,109407246106646),(323,3209985700643714891790),(326,1080966727187955758),(327,1058466321506164782),(331,1058466322848481437),(340,34155844189823362929139746),(346,75264635128894884081279129),(348,1116996623853338792),(349,203417369329699),(351,8523409192380924551282),(352,8523382164185217736858),(353,69521278376587316397604890),(354,23576710133417695477161994),(355,1008919578712399904),(357,914293953456300074),(359,1010265461218782099026634604569),(364,1824012831176761416),(373,132506587021408),(375,279806791333785190817610465314),(376,36389928844256283442791988726119809056),(377,50180385232885341968731617219062284294),(379,3689785682599610654746),(384,1117009268505239666),(386,53330005327897),(390,47832514355232),(396,68613440102104832433602606),(397,7583760401),(398,7707597933872731179049123163349064),(399,1837530777085812829),(400,30226429398166602210934808),(404,1035946125620879474),(405,70730425570698803507068954),(406,14228750536),(413,1504258905692782599),(414,86446866914381592246206496),(415,12027664488512367419398),(416,12027736546106405347334),(417,986372988440338455),(418,9187464956337192558734),(423,2150183033501095941553142800908315),(424,136355885293757),(431,1008903634920259617),(432,75264487744112170787610739),(434,1040455773166624969),(435,66800678634040638034854036),(436,2332724719933924072871119613411334),(439,58488060295680909584238072413102014489),(443,1558295504352829451),(446,1486237360290619402),(447,262473514573395310948597170186),(448,517972787932028935),(450,1441214006856851488),(453,222654259019791),(454,1053962723422486682),(457,1277985),(458,25502195772),(459,202317723639856),(460,43433863675930),(461,19109822904840388723010964683852349462),(462,117651435421722),(463,588025710492306436655877579657330016190498),(465,1751930493898776586),(466,58830448975883),(468,111230030895666729744859183),(469,11437499287489785290790),(471,1630414673122517034),(476,1504245711217672206),(480,113812741644303),(496,30226687643573136355033104),(500,1288072927828508679),(504,23878351220449002249256982),(505,93698650796019503876988961),(507,118211795902578),(509,120410819158130),(511,14295916658),(512,262474420308425731350481559575),(514,14430134386),(515,14698569842),(519,995412629731557490),(523,34458555305117729574633504),(524,8670987648569691291695),(525,8265069148673967251488),(526,121510330515570),(527,940943845724080294948726726754),(530,121510598287392),(531,27202970916779489044283398),(532,73752592536779443454320793),(535,1053962723153895471),(537,123623216985037856403857422),(538,72846451511323793389076526),(539,8265123232007508983840),(540,1540279456911376406),(541,1540278906820018198),(542,1277980),(543,106394327545140722933628960),(545,8486430115488344629263),(552,1040445319886348313),(553,130869909538296972991266830),(554,15052993577442018426905),(555,58827831918639),(558,50029926785038),(559,8265123215508593377328),(560,70726403676006759702839328),(563,132503030833198),(564,842268248410013742),(566,1121523314097201198),(568,289712729979507478868819058722),(569,30239791194126),(570,75263048690874751508447377),(571,824191721117319194),(574,136901479964718),(575,69521499696976107013406742),(578,1558296054712647754),(579,3394610782210772647950),(580,63145348068154888557460047862876610586),(581,1558295504352788506),(582,124836680667673518697365536),(583,156546838469059099109592730127791477178378),(584,70726329902555008782991400),(585,34155844189828311335370786),(587,42921109856421877576589344),(591,120411020517529),(592,9150593980686123450457),(599,124259511713878),(601,8670793972341076508718),(602,8634112174271495790607),(603,708172433118169149335815847962),(607,16644833313),(608,569518308734706944349917413398),(609,12214255649),(610,15704399907),(611,986407080079573106),(614,63778184716348),(616,15052993577442018517068),(617,23575750736071234615853062),(618,1121523313090437166),(619,1558304301049856011),(620,34760565381070958293868591),(621,123323420558933362301591584),(622,43433863675926),(623,74961887331810691976683553),(624,55009703870686927526297625),(627,1585320401323098144),(628,32439284269081),(632,194620672491619),(633,194621209362531),(634,194621209395299),(635,129208120270962),(636,15705358563),(637,15436898419),(638,15705333875),(639,9150539939142346096754),(640,203417369485362),(644,698121170335785047),(646,123709622419609),(647,7342826558471187102530046285053999),(649,517973337956999210),(665,3221594144),(666,1837530227665338408),(667,1058448727105191982),(668,8523382169683648700569),(670,19109721492803252088469610600157429766),(672,614073572048117553036163022874),(675,1040456322385240206),(677,32342566095827116572925966),(681,554652754386361290527830343824),(682,11806974655894640771104),(683,67707889196797712646012950),(689,8782565635006407006921444038983686),(698,1085496717511073962),(701,8043613682685285965914),(702,130307833036989),(703,131957301805228),(705,8523328055558881411094),(708,10589363421503380185110),(710,1085494518957351078),(712,30226724577590380878692386),(713,968327252305772570),(715,7261870192064704909931283600498710),(718,50583642456090),(720,126453501706273),(721,1053968771340230770),(722,8855477611153751400601),(723,134155586650226),(724,134154512908402),(725,72544183234952194754797647),(729,1675403390463148084),(730,136905641074802),(731,136905640812658),(733,52174227224088951577941800193437548550),(734,1008909128519385149),(736,69823546725036846612226080),(740,75264229494205337832972438),(746,55497418982293728893644785155267813390),(750,432),(755,842273747042017394),(757,6107578397),(758,91268994965550),(759,14315123789751604543522),(760,282280554242613596177798856738),(761,1288072929170685978),(763,15089887040847405711394),(764,3449143),(765,3481969),(766,3514655),(767,3547451),(770,127248593081348227167084566),(771,8265105228602035347534),(772,1040449725315334258),(773,3318043),(774,282277532887434866873424109578),(775,1035928531555762223),(776,4178438850960381392350139125981190),(777,1116971880008876064),(779,10588822941716588077070),(781,113804218466326),(782,3547423),(783,14499591230488700059682),(784,8523382168583398432918),(785,1360219032015683619),(786,13097638680886774136866),(787,114856808354510618074284092),(788,12617998506),(789,3186983),(790,1013429227598831639),(792,3186987),(795,3350827),(796,3210102802481504583706),(797,8264825971336050040848),(798,279804674938837614119545470998),(800,1360149215174844454),(801,157240296472590),(802,3547439),(804,3186995),(805,1058448727104962606),(807,103915459821614),(808,3383607),(809,1085496716369961130),(810,247723820377620494),(811,16644177953),(812,3547447),(813,120409074098346),(814,113813010653230),(815,124259512541298),(816,990912328974418034),(817,164379270135814),(818,1058472370632253645),(819,30226244885683268952866822),(822,4169216388078565064718),(823,93469830922286),(824,3547457),(825,7342497225312352008643822783381510),(826,128657021952047),(827,1288077325875019802),(828,48384350666807),(830,3357699279667998572614),(831,517972787999858726),(832,1504245711217672239),(833,179772432924678),(835,130872971697813208642543630),(836,3367551376800415157656411500290138221190660130),(838,3383631),(839,126457998663727),(840,3481935),(841,3514703),(842,69520134538887692943245359),(843,3689565013364829323278),(844,1058470170803527726),(845,1085494517078237230),(846,1062978718233223214),(847,3449175),(848,131956092575791),(849,3514711),(851,23576673127328011293679626),(854,1396163716999209010),(855,532359555005559852862892752910),(856,3514715),(858,8302021233648617103513),(859,1121523315238363340),(860,1035927981263011886),(863,3514721),(864,393245),(866,8523413693780991590447),(869,93468018745393),(871,3481959),(875,463918595677175822),(876,1040428282355720238),(877,3416427),(878,103915862761628),(879,3481963),(881,1085494518957662409),(882,101716235460654),(883,1053945129088532527),(886,123159933321309),(887,8670987648019868377134),(889,3416435),(890,3449203),(891,1058448727910498350),(892,12766263914866007425050),(893,1414163272303001611),(895,2213875032562933694490),(896,1085496717980688557),(897,30225064149929771279663110),(898,136354072371293),(900,1117010367546130458),(901,10551947485560401297437),(903,1121513419297931378),(905,842273747780182166),(906,8855473083357954695207),(907,1080987068354658400),(908,32989308665882),(909,424),(910,4243215057748501389391),(911,8301552797160063942689),(912,10201727009),(916,1008926175781453851),(917,131956429406352),(918,1121523315976249390),(919,981886983012753498),(922,136903762043084),(925,752164366870962246),(926,1035946125620854898),(928,12415631392),(930,3210102802481504583694),(933,4868332966697140560263242429685792),(939,121510733349021),(943,704545),(945,16711385121),(946,9150639022733335093335),(949,8264961050187745640480),(951,62126165450784),(952,8855495628299160141870),(954,9150666037726915452960),(955,136903761952921),(956,127007485706326),(959,69823841746828046554710062),(961,9150666051479267893455),(968,8523382168583801094294),(972,1040432130646196270),(974,136354476015709),(975,120960977182834),(976,8375664084310824402990),(977,127008023109787),(978,126037084249176273226006554),(979,1040451924875927735),(980,134153036587122),(981,1121523315976560841),(982,1121520566325100658),(983,1058472920723677298),(984,1085494518957285422),(985,103366643630194),(986,10552019549200209526795),(989,1058470171474722986),(991,411078048925822023393198867443441444667426),(995,47834259308566),(999,824251650273296430),(1001,58827831894042),(1003,7896044216647773003834),(1007,9187523502030688821363),(1011,15100739608),(1012,842268247806033966),(1013,72543592885088743304986653),(1014,1117024653010133024),(1015,10552596076484711604256),(1016,819698566112337952),(1017,819717259890384928),(1018,101167352061998),(1019,9150666037732418379808),(1020,1035946124346056751),(1021,106691393146004389497143310),(1022,1040434330541932590),(1023,34457595853725325345546272),(1028,12282405017),(1034,981902378725490711),(1035,122414291183444772698456086),(1036,1666451723256750181),(1037,121510599155912),(1038,1035930730914562095),(1041,270242368068960270),(1044,1053945127477592111),(1045,842273747646120104),(1049,9150666051479267631150),(1052,6899906535768945041562),(1056,6774919089568719059797132448415758),(1059,1035926881885814886),(1061,995413729243398294),(1063,8597218666330316947502),(1064,109412029935226482185691215),(1065,9150620991289979781166),(1067,1058449279075696686),(1073,2332729673507765141262236760932374),(1075,50184320121860138040179832348880232454),(1078,1117012561536606283),(1079,136354475917425),(1080,136355549806798),(1081,3383583),(1082,132505781616673),(1083,103911433003100),(1084,8670987630975223283758),(1085,4026925088),(1086,100616455241842),(1087,12617998487),(1088,571992983282032842037309366318),(1089,2941215),(1090,1049465720663236750),(1091,136903292002418),(1092,19109802615014026643901939334563184646),(1094,1040432131183132718),(1095,9150580471538992431218),(1097,3579078226250094272541),(1098,428),(1099,1044962122310950958),(1100,2147663886),(1101,413),(1102,53332488683552),(1103,569520124632220564321810636822),(1104,30225064163442769587879951),(1105,517972787932479526),(1106,1040432681274720302),(1107,4169414564054959407136),(1108,72844680538322124657705006),(1109,127008023109834),(1110,103366643654770),(1111,132503232192558),(1112,1053921485226066017),(1113,101167351930994),(1114,129206509478030),(1115,1085458779393343534),(1116,11142297321521979711530),(1117,1771099121151471960078),(1118,846779546565165170),(1119,1441214006924009504),(1120,1734183115005916004366),(1121,1040432129639333934),(1122,13892698183),(1123,12683968544),(1124,136344676917263),(1125,101167352135703),(1126,1117024662808027168),(1127,126458870415393),(1128,1080993118353317934),(1130,1040440377856114857),(1131,30239791300633),(1132,69823509827029155036119063),(1133,15033565217),(1134,74962256293718159294316590),(1136,136355885252793),(1137,1288108115019358233),(1138,596757828733772546724601143342),(1139,2028466291749516060052333485178886),(1140,71032915266509249379713071),(1141,252227969559478286),(1142,4169446096400049102880),(1143,3221487645),(1144,8671005645374336647214),(1145,1053960524197716082),(1146,132504976212001),(1147,1121496924475826326),(1148,86322065391674),(1149,1666395090622799925),(1150,420),(1151,3481903),(1152,8892384613397848989742),(1153,981868287690989591),(1154,70730683775565250262343726),(1155,1292580925502537766),(1156,12766110732555360362522),(1157,123709756686493),(1158,8670902062030466531386),(1159,7505070978810781986970028349177906),(1160,463901001410535438),(1162,3416445),(1164,128652524994593),(1165,53332219920413),(1166,247614305093061503704348508170),(1168,1062978720179241074),(1170,3416411),(1171,1058472920119394418),(1172,127008023109774),(1174,108203104070562660382826534),(1175,517976086736068650),(1177,30790016974870),(1178,128653330300989),(1179,416),(1180,15033630753),(1182,2147696662),(1183,279803768207520856658942181382),(1184,120960977658043),(1185,8634112177563386011744),(1186,247617327592114009808916635658),(1188,8855446081554352824347),(1190,827016490278240978391219650574),(1192,102816686727318),(1193,102816686727321),(1195,3383659),(1196,10994750418568285085706),(1198,66194370657973198062354454),(1199,981863891188064346),(1200,262473513392659557448776220682),(1201,53332421566489),(1202,8486484158686758821927),(1203,4665494005707380626330798604795936),(1204,102816753819802),(1205,3959832618),(1206,113809185431598),(1207,34760786755517787174002720),(1208,166029410197518),(1210,16175071328),(1211,55616786528941771532173456),(1213,136349642858551),(1215,37222805977165799085346668970703962144),(1216,13208332681418425950255),(1217,57494912166266088324436146942078353434),(1218,129207314800782),(1219,131955220553745),(1220,136901614207129),(1222,129205167038621),(1223,175933739204640),(1224,34458555305117729507524640),(1225,118761685475478),(1227,120410953302203),(1228,118210788810902),(1229,120960977617083),(1230,8265118744350733107257),(1234,72544183261973241689235488),(1238,481935743771099215),(1240,1058466323049865370),(1241,7416487435123968778406),(1242,131951059410991),(1243,1711429987989159996),(1244,72544183090873840452419616),(1245,75264155662188648540119154),(1246,2312474501910114107491277431275554),(1247,3449191),(1249,134705007009907),(1251,103367400792108542871592982),(1252,118211594494102),(1256,8855446079355061403737),(1257,8080516178031825715357),(1259,63779392733266),(1260,1657386792527921199),(1262,124259109585010),(1264,100617260679225),(1265,842273747041992818),(1266,7785513052),(1267,103371201177185291808202822),(1269,129207314800838),(1271,120410617782426),(1273,124257364795506),(1274,11437373169107361644577),(1275,2332724718724998253256490438705158),(1276,72544220164525770350887084),(1278,1711431637659377756),(1279,53332421525578),(1280,247604632505755320172889169930),(1281,175925618802717),(1282,1630365194696540234),(1283,123705259122711),(1284,103916399558813),(1285,12765628837499559862301),(1286,134702725243050),(1288,1040449725517127830),(1289,1558298803491651610),(1290,32039412254177977467748358),(1291,71032915316054894205812850),(1293,1017916332539568242),(1295,38385657290198216411424001085967450144),(1296,1085494518957400233),(1297,25841274978329),(1298,53332421574688),(1299,11806997156854105505824),(1300,972895731106570441),(1301,62126366777376),(1302,53332219789341),(1303,1080963976328511545),(1304,517972787932512298),(1305,63779258589244),(1308,14497276083),(1313,9150670547381374222488),(1314,26391433527334),(1315,1013430876934185105),(1318,1842027227269890082),(1319,118209849516210),(1320,32989308600346),(1321,98967926169768),(1322,1080977165501472815),(1323,1630431714076123171),(1325,1053962174002225353),(1327,14161477815),(1329,842274846687944858),(1333,108816532138533191453835302),(1335,1630427866926506058),(1336,1117015867252736089),(1339,247724370401951767),(1342,113808983547975),(1345,1040451924674601102),(1346,1630365194696343594),(1348,4026990624),(1349,62126433886240),(1353,8855495628300301713522),(1354,1080993118353457354),(1355,127008090284239),(1357,2028466291749552967052931537059846),(1358,120960977641626),(1360,1666430276203339874),(1362,1058472920589369458),(1363,118209782366374),(1366,102815746965618),(1370,14905419605058649391138),(1374,1378133375638200343),(1375,1085496717980950733),(1376,120960977617053),(1377,7464206541237453734074509424951330),(1382,136355885252797),(1383,63779258589276),(1385,3758489632),(1388,1080992568462647392),(1390,3959816224),(1391,114856808120259114409836573),(1392,124259512279154),(1395,1013430323218956363),(1396,842274297670320242),(1400,8523287577596651708530),(1401,1085496717980852429),(1405,14765744330),(1406,175925820325920),(1408,4026990640),(1409,247605539200129040543652315146),(1410,1288072927291637782),(1411,102816619479190),(1412,134704403030131),(1416,130306826453197),(1417,846779546565034098),(1419,129206509478086),(1420,1058472920455176397),(1424,544759813907237043329574289551),(1427,1040451924875927757),(1431,62129588371516),(1432,1080993118353580239),(1434,62568626423976765698785326),(1435,59485062437019639940397353020015870024),(1436,118761685926041),(1438,1288077325875019790),(1440,120410080764018),(1441,13893156879),(1443,1121523315909517519),(1444,481935193746874447),(1447,15100985398),(1448,1080987069697146934),(1450,16174727222),(1454,12214599734),(1456,1080987068086222902),(1457,8080642292014457733263),(1460,14020034456107492974621),(1461,1080977172481187894),(1464,1711543786435682336),(1465,14315123789751940145186),(1468,10551893424772149936153),(1469,14905419600110645796898),(1471,102816485294234),(1473,132503365746742),(1478,124807925784691),(1479,1040455773166624934),(1484,124259512311922),(1485,1121520564580032626),(1487,1288079523354746894),(1489,1612398074918617126),(1490,123157785034785),(1494,11031603344631304355874),(1497,96768432914478),(1500,3652689537967054733318),(1501,1044962121573064870),(1505,8855495625550381531290),(1506,120960977428594),(1507,12349530278),(1508,8486511180284925698087),(1509,16375799922),(1511,50031738748942),(1514,69521499588903459315114023),(1515,1540279456911474743),(1521,12618036865013211848759),(1527,8265069148672826400783),(1528,9150602976892477169778),(1529,436899197472956448),(1532,1117016964482875506),(1534,1080966174814773306),(1535,1080983771161567322),(1536,71032952232058840738758770),(1539,1098993770350174322),(1540,8634112154473641828406),(1541,684626315781611544),(1546,1058466321506164850),(1547,990912328639144093),(1554,119861063303371),(1555,12349530151),(1557,1040455772025569327),(1558,8634085116382599127127),(1563,1008921775722152029),(1564,109412682432649),(1566,927841582420713487),(1569,15167873138),(1572,15101018170),(1574,1121511768352768114),(1575,13208386729564038815782),(1576,1121499123700424818),(1581,126037084249175721389563930),(1584,136351522848936),(1585,16174923854),(1588,124259243876466),(1590,8597025012095827361942),(1591,8634058060696819982379),(1592,124806650757288),(1596,136903627563122),(1597,8671010163818981802098),(1598,481935193209544730),(1601,990912328102273181),(1603,1013428124061474966),(1606,463919145969901590),(1607,70730646877534465519370282),(1608,70729761325728686972256298),(1609,1080993118353236138),(1610,103366643867802),(1612,108816532386236119097557032),(1617,1711429987989159965),(1618,123159127375905),(1619,1053941280395296874),(1620,927840490828922958),(1621,8486430115490425069607),(1622,101167352160422),(1624,8265123242997524987979),(1625,117659959230487),(1626,963872585039691799),(1627,8486186851289478258711),(1629,1008905284121591904),(1630,981884784526180375),(1631,1117019163639275559),(1632,12322888959833657655343),(1633,1396163716999208998),(1635,127005942538286),(1640,1441214007192444960),(1641,1771099123350495215630),(1645,12550840477),(1646,1008919572671488015),(1647,2914801762269296590870),(1655,747805852612901954708832616486),(1657,13356375013869389955087),(1665,52174511276858908223245567086349860904),(1670,111829881547431942942285874),(1673,123709554950237),(1675,65889777844154731103076358),(1676,11806956639300933353504),(1677,517963990832963606),(1678,123323641973908741550309414),(1679,59485224696296469153607600217912557602),(1680,103916131229862),(1681,118209849516213),(1685,842272098311438490),(1689,1441182120080048145),(1690,1711431636585504828),(1691,113260167282749),(1696,130872972157180921396854798),(1699,134152365236338),(1704,136351656902713),(1710,72544183262030423676157994),(1712,118210050850999),(1715,1080983767806246939),(1716,287),(1717,127005942538409),(1718,1745010702),(1721,102266795655222),(1722,11806997156850347401248),(1724,96722773211589328304013344),(1727,128657893703713),(1728,8523368653384993406999),(1733,1080992567254687822),(1735,1053962166686457949),(1737,136355885293748),(1740,108203104088588605979025455),(1742,8855491099955487432747),(1747,1080962878159519856),(1748,8855473096552094556231),(1751,981883686357368922),(1752,136349911621725),(1753,927827291655610446),(1754,1080949679992873053),(1755,114856808354500720858873916),(1757,1080977167783157775),(1758,119857237147681),(1759,8670960626971792859293),(1762,1035941171577012321),(1763,1053955570086527073),(1768,8634085150470546735193),(1769,644071375254192175),(1770,120411020517559),(1771,1360149213027319846),(1773,8634112174271495790734),(1776,12483526717),(1777,116010759012502),(1778,16644964449),(1779,6789108968389319205000),(1780,118210050842790),(1782,981897974974750798),(1785,69521130730622216419066004),(1787,109412029908202684592807978),(1788,981897976048525402),(1790,1441214006319906845),(1791,463901001343385614),(1792,123159932780577),(1795,66498484090639526938230929),(1798,15033663521),(1801,1441214007192518703),(1804,487302960712060675306353483506986502111266),(1805,3948013107173992554522),(1806,1053962723153895575),(1809,1121496924475957398),(1812,517964540790104090),(1813,12765664862997775466522),(1814,1117021358166696035),(1818,12765664863547799822362),(1819,2957639),(1825,1445703312900284454),(1831,517972787127312463),(1832,1288072927291588630),(1833,199018785882147),(1835,1585320401255989280),(1839,58830449360938),(1840,508936997617057817),(1843,282280554353321082217820389410),(1853,343),(1858,2028466291749516073565333940879375),(1859,1558295504352813130),(1863,199018786078797),(1864,1612345298024603689),(1865,16174415905),(1867,8634112156672665083962),(1871,1080990919330308294),(1873,12765664862997775466555),(1876,896341132625904374340834295882),(1877,126454307012669),(1878,16644243489),(1879,8855446063958139985952),(1880,86447051521488350125883479),(1882,129207314800791),(1883,103366643785774),(1886,62128581468192)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2563619 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19dc067800b02b5 0x2ee1d58099167a 0x169449488e30e91 0x187401684fd01ca) (w 0x3963ed80130bba 0x26743ae896d1815 0x3c654b85a51252 0x165456785911465)) (q (w 0x2c006828b0f8e 0x160c00f844f09a6 0xa404c8b3d0cee 0x9e41ef83b101ca) (w 0x177432c861d0fb6 0xe143f187dd0f0e 0x4c44d86690fca 0x2e00185e1005a))) (q (q (w 0x18f410a86fb1401 0x20fc40282ef05da 0x17fc01680830f1e 0x1bd411c85010bba) (w 0x396150829f11fa 0x39407880bb0051 0x196430e84fd04f6 0xa8c00984610bba)) (q (w 0xb40058511014e 0x2e016809d0bc2 0x1ab2053cc491749 0x28cc2d882ef061e) (w 0x14042ee86590ebe 0x4d417688fd0dea 0x35fc056823912d6 0x2e00580a70026)))) (q (q (q (w 0x2c2f0809d0059 0x27609a86228017 0x29e2b382f91585 0x83c45f8a8b053e) (w 0x14443c387e30fca 0x226c3748669005a 0x2182016c0130016 0x1bd411c850112de)) (q (w 0xb411c845711fa 0x2e94016c0130016 0x115c6bf40bb9892 0x8e40058013005a) (w 0x16ca005c0b70176 0xb6567889d0826 0xbd452686fd0926 0x1f743c387db082e))) (q (q (w 0x226c33483851892 0x2c00987e30fca 0xbe43748ac28177 0x1dbc545889b053e) (w 0x2e9405d40e5841e 0x11ac54b40bb9892 0x11bc1fd842881e3 0x14620adc5b50976)) (q (w 0x161442c8159066a 0x12b44b085bb0922 0x3af410a81d51322 0x26fc2ee85ff098a) (w 0xbb41ca8add11fa 0x2bf4150829f0e0e 0x12ba0b7c89b0cd2 0x1e5c43080af05e2))))) (q (q (q (q (w 0xe5437f80cf02de 0x2ec00582ed15fa 0x226c383866909f2 0x131409c416f8026) (w 0x226c383839515ba 0xbc4057413985da 0xe54544800b0dfe 0x2ec176889b0e0e)) (q (w 0xa400988610f2e 0xa7c09c875d01e2 0x17940b782ed1512 0x4c05d84e90016) (w 0x2c4d2816f0106 0x2ea041c0130176 0x7f209cc0831456 0x25ac544823304fa))) (q (q (w 0x3674176884d0f2e 0x20c05d813910c2 0x8cc35640838026 0x20fc56c89bd053e) (w 0x196408f878f106e 0x4e63af8d7f0bba 0x20a0adc15b1505 0x2ec00580130272)) (q (w 0xd1c196400b816e 0x65c10288b88027 0x187401c87b48107 0xbd470c40b78bba) (w 0x226c334831315a6 0x347a05dc8fd137e 0x8242f841398542 0xc4c569828505ea)))) (q (q (q (w 0x177432c889b0cd2 0x2e080800a82df 0x5c61e1836d1cbd 0x3af20ccc7570f3d) (w 0x1f343e187c10946 0x1c920cdc00b0f72 0xe241ef81a18cba 0x2c3e1819b0f9a)) (q (w 0x90c52787d6834b 0x25b42598809055a 0x6c63ec8bfd144a 0x52c0d58c931765) (w 0x1cbc41841b7811a 0x75601b896d179e 0xaa20dbc4fb036d 0x3af425984ad04ae))) (q (q (w 0x20c43c6872f15ba 0x20641e1836d1d46 0x6c40ea81b70052 0x11f449b89250de6) (w 0x69400184fb1662 0x13ec0d28b31086e 0x6de4b68b60834b 0xbb41058e91018d)) (q (w 0x1f143c2819b1ae6 0x1c1c60487cb0f9a 0x2c3dc87c91136 0x1b6c47e86f5137e) (w 0x3752063c1a5126e 0x7f60638003068a 0x81e4308d8f1d79 0x82e41880af0b25)))))) (q (q (q (q (q (w 0x26c119c497040d 0x125c41e409b8416 0x7f404d883f1076 0x2c8204dc1a5003a) (w 0x7542018dd5084a 0x41c38b808b018a 0x26c01b896d1132 0x31c00e85dd0c3a)) (q (w 0x297c24a409b834a 0x11dc24e829d018a 0x19a41768ebd15fa 0x20b20fec03f1136) (w 0x3a8c0fe88310466 0x1ac41e1836d1d52 0x7449b86db112a 0x26c01481a5018e))) (q (q (w 0x3af41ca831e818f 0x1c1c262818b05da 0x187408380cf1136 0xfc41840cf8bba) (w 0x2f3c38b80cf0317 0xa4063803712da 0x760d2801d0136 0x744dc89850335)) (q (w 0x1f343e18b350016 0x6c43ed409b8016 0x64c68140c78006 0x2bf410c82150d96) (w 0x3ac4176839515ba 0x19a4383861d0bfe 0x2c4005889b0bba 0xa41e18389018e)))) (q (q (q (w 0x26c001801d18f2 0x28941ed831c819f 0x1f6c3ec85670946 0x1c1c3ee87e30fca) (w 0x33c479419b9136 0xe520d2c09b003a 0x226c383899105da 0x6c649b86db1ca6)) (q (w 0x81c0d88bf31061 0xdb40cd89a50052 0x13e457081a50786 0x33e00e809b019e) (w 0x3ad42038c4d0529 0x31a0d2c5a304a2 0x7404d81a503aa 0x66a063c0cf0006))) (q (q (w 0x33c0d280c703aa 0x76001801d0136 0x28ca04dc1b71309 0xbb456e8ebd08e2) (w 0x1f143c2809b0f96 0x1f0204dc7c30f9a 0x44c54b809b12fe 0x14441d8800b0f72)) (q (w 0xab4663409b803a 0x11f43cc81ff14a6 0x378c50840c782ca 0x86c475808b196a) (w 0x1722067c7e50e4e 0x2a5c5c78bbb014a 0x3e448141a582ca 0x6ac0fd820311d6))))) (q (q (q (q (w 0x1dc01b81650296 0xab406781a50052 0x25b4663829d0566 0x59423e80c7006e) (w 0x1de001801d0136 0x13f429385c5198d 0x26c0b28077018f 0x26e203bc003003a)) (q (w 0xc00e80770192 0x3ec2ee409b8016 0x2294446829d0116 0x26c0b2807704a2) (w 0x2024259401d803a 0x130c46d893912da 0x52a03bc00b003a 0x64c5d9880906be))) (q (q (w 0x25b41e1836d1462 0x26e46d8939119e 0x1f3c04d8ae11bb5 0x35fc27c88db12da) (w 0x74261801500ee 0xaac66340778016 0x236c49c896d0966 0x26c48288da8137)) (q (w 0x7403b800b0986 0x7608080030bc2 0x1f3203bc3ff0e1d 0x2c3dc84c31456) (w 0xb9c344409b803a 0x1774545876f0c8a 0x20fc0ce80c9841e 0x2c41b878f107a)))) (q (q (q (w 0x26e080809a819f 0x27fc0e9840b0389 0x28941ad83c306da 0x10407cc7dd0f0e) (w 0x1941eb8037008e 0x1f743f287db0fb2 0x7427d84190f0e 0x13ec20c81c081f7)) (q (w 0x243207dc0fb003a 0xdc023804101f2 0x1f743c3806507ae 0x3e63ed801d0fca) (w 0x2c442b081930369 0x31406c8de10996 0x94420380771362 0x741c48afb007e))) (q (q (w 0x70400e40778006 0x26c07d8077034b 0x2c6435b407781f2 0x11c081888881f3) (w 0x1f6c3ec806510c6 0xec43c387dd0fca 0xe5426840fb803a 0xa5c21e8de10866)) (q (w 0x27ac01b834712e2 0x24542fe86450786 0x24dc44a85dd07ae 0x22ac0148eaf113a) (w 0xe2457d803f093a 0xa20d8c077003a 0x151400180fb01f2 0x3e60d880770a22))))))) (q (q (q (q (q (q (w 0x3e607c81b10349 0x12e27b87ab0095 0xc00e807701f2 0xcb203bc0030bc2) (w 0x22400b8df3162e 0x43404f8de700fe 0xacc46d8e0d002a 0x26c04080f99272)) (q (w 0x13b44eb40818006 0x15942e6836d0abe 0x64c0ca8ac31d46 0x2c0449286e9046e) (w 0x226c38c8a511c52 0x1e3c41f820f126e 0x144400e811f0e52 0x20470082ed07da))) (q (q (w 0xc07c8ba50ebe 0x3e402580770136 0x1dc001809b003a 0x48a025c0030bc2) (w 0x194748892f008e 0x1f743f187e11d2e 0x2a2c12f88fd137e 0x274515801d0ede)) (q (w 0x12c00e85dd0c8a 0x16bc0e14077807e 0x27941ed83d7027a 0x97c74884a3032e) (w 0x1f6449785671516 0x1f943f08e9702f6 0x70404e87dd0fc6 0x23f47578645137e)))) (q (q (q (w 0x1dc00e804b0bba 0x168c0e0819a80ef 0x8a42734081803a 0xf5c35f891501f3) (w 0x162c37886eb07b6 0x1c1c1eb80f881f7 0x20404d40f98d76 0x29a03bc0770096)) (q (w 0x40c431408184be 0x1dba0bdc48f014f 0x1f9468c820f0102 0x1ba433485110fc6) (w 0x1774322809d1136 0x38c00e4195803a 0x287c63780c881c7 0x74005820f072e))) (q (q (w 0x32644d86e90a22 0x3244268a1f1061 0x14440ca80cf01c6 0x742ee8645013a) (w 0x33e515801c8193 0x218411e803f015d 0x2740648195019e 0x7400585dd0c8a)) (q (w 0x178404d804b00ee 0x47c28740778006 0x24dc36d8d7f09de 0x2be03b801d0096) (w 0x379c07980590785 0x1d5c04f807f01b2 0x24e415988db021a 0x380406987d280b3))))) (q (q (q (q (w 0x12c6bf8ba5003a 0xebc01f40c980ee 0x233c3d580c900b2 0x13f449b86db015e) (w 0x67404d83930006 0x2e9400e804b1afe 0x2c449c401d80ee 0x7404d800300ee)) (q (w 0xc2ef80030bc2 0x12e2028886803b 0xa02cc29d0edd 0x1de00e800b042e) (w 0x2ac03b801d058d 0x26e6f2884280ef 0x22423a81ab0f75 0x27c03f88090296))) (q (q (w 0x13ec1598e0d021a 0x2c261800308fa 0x228a03fc0771272 0xacc03f8d7f184e) (w 0x233c65283371272 0x130c001801d0ebe 0xacc459800b00ee 0x2c03b84c31272)) (q (w 0x126c700407f8006 0xbb438c80c50906 0x22c11887c707ca 0x24e415982990526) (w 0x2ae1b6875f066e 0x746528bef03d9 0x53405540af841e 0x1a4403f8cc1015e)))) (q (q (q (w 0x2e94467871b11fe 0x1dc261875f194a 0x178400e80030016 0x178446d407f8006) (w 0x1fa055c0770006 0x24e405581bf09aa 0xc00580770986 0x2ae1598bc680ff)) (q (w 0x2e00584c31272 0x23fc005814d0c81 0xc0df8ca50e36 0x178403b807f003a) (w 0xf2416740038006 0xe08080028017 0x1db200ec68f0935 0xa03bc805145a))) (q (q (w 0xe245a0407f857a 0x88c39540af8006 0x32627d88d08163 0xe2434c84fb015d) (w 0x32400140cf8006 0x34e32580028193 0x32600180c901ba 0x217a06cca3110c9)) (q (w 0x40643480e3925e 0x65641d8ad90a25 0xe320cbc92f1b89 0x66e00182e300f6) (w 0xe0c3ab87351451 0xc4cb89410806 0x5c09281f4833b 0x305c03a8088834b)))))) (q (q (q (q (q (w 0x4940d28757065a 0x37441e189890706 0x2cf404380370896 0x18740ce80290132) (w 0xc3e581a90bba 0x1dec5b4887a8113 0x21844588089126a 0x33ca044c89b0e0e)) (q (w 0x24bc3e48b3d0ace 0x1c6c36f85dd0c3a 0x67401f81a58052 0x1274651419d8326) (w 0x226c383843d1282 0x1f40c981a50006 0x3240448003033a 0x65441e407d8bca))) (q (q (w 0x35fc49788ce8113 0x22403e8195837e 0x1f60c985e50192 0xa0cec2410005) (w 0xbf400141a5848e 0x6b60d680028357 0xa0d7c1af0005 0x37400141b184a6)) (q (w 0x36e06d800281bb 0xa0dac2d70005 0x35c00141b785a6 0x70616d800281af) (w 0xa0eac2df0005 0xb7400141f585c2 0x81e171800283fb 0x8ea0d3c07f034d)))) (q (q (q (w 0x1fc06a420b80fe 0x6a60d4800281ab 0xa10bc24d0005 0xbfc001421985a2) (w 0x8de16a80028467 0xa11cc07f11f1 0x2834001423b92a6 0x90633a8002847b)) (q (w 0xa121c6950005 0x266c00142478d3a 0x94e5568002849b 0xa12ac6290005) (w 0x2e6c00142699786 0x68e03f81a284d7 0xa13ccb990005 0x1ecc001427d960e))) (q (q (w 0xa663778002852f 0x2af215bc7a90005 0x1bdc00142bd80fe 0xb262348002858f) (w 0xa166c9690005 0x20ac00142d197e2 0xb5641c800285a7 0xa130c2610005)) (q (w 0x1fc58142d790fe 0xb7645e800285b7 0x33ba16fcae90005 0x301c00142e180fe) (w 0xb9e75b800285c7 0xa174ca1b0005 0x336c00142ed8f42 0xbc660a800285df))))) (q (q (q (q (w 0x345a17ecbc50005 0x1fc21342ff80fe 0xc2603f860c8607 0xa188c7e90005) (w 0x1fe400141dd83ba 0xc7e6b08002863b 0xa19ac81d0005 0x22b40014345992a)) (q (w 0x9261248002868f 0xa1a9cd2b0005 0x20a400143558dce 0xdc6641800286bf) (w 0xa1c3cde90005 0x2544001438f93c6 0xe8642b8002872b 0xa059c0b30005))) (q (q (w 0x387400143a790f2 0xeb64e980028757 0xa1d7cc510005 0xa3400143b79412) (w 0xefe5898002851b 0xa1e7c42f0005 0x250400143d58aaa 0xce019800287bb)) (q (w 0xa1f1c8a90005 0x6cc00143e794c6 0xfbe03f85f08367 0xa1fac7010005) (w 0x2bc400143f98e26 0xffe634800287f7 0xa0e6c1cd0005 0x196c001440998da)))) (q (q (q (w 0x104e4688002881b 0xa20ac9f30005 0x107c00144198ffa 0x7660ec8002883f) (w 0xa07bc0f70005 0x214c00144258efe 0x10a65bf8002884f 0xa08ec11d0005)) (q (w 0x1fc4ac4115822a 0x8861108002885f 0xa219cdbf0005 0x1dc400143f387e6) (w 0xa3e1478002886f 0xa18cc3190005 0x265c00144418bce 0x1166478800288af))) (q (q (w 0x158a230c5370005 0x16f4001446380fe 0x11be03f87fe88d3 0xa19ec33d0005) (w 0x5f40014471931a 0x3a6074800282fb 0xa23ac07f0ce5 0x1fc2004003849e)) (q (w 0x100603f8e66849f 0x10a11fc07f047d 0x1fc0b7404380fe 0x1f4064802e80ff) (w 0x38418185f2805f 0x177430e83e908f6 0x8720b7ce5f06f2 0x280c5b883d30542)))))))) (q (q (q (q (q (q (q (w 0x5bc3be8db5144e 0x216c02985130ada 0x1f343cb884d101e 0x226c3838669032e) (w 0x64c064802f0112 0x3240c9819500fa 0x19bc0a5402f8bca 0x1f3405f872480fb)) (q (w 0x1e2405f84d282df 0x6e40dd887a817f 0x2262010c0210346 0x3ac1b381959966) (w 0x27bc37280371096 0x1b40a5807d1582 0x81c119807b00e6 0x87606d842903aa))) (q (q (w 0x2264062808b16c5 0x187435c8037020e 0xb2403e43678bba 0x31401b82c98852) (w 0x2b7a1e9c677167a 0x1f0c3e587670962 0x8741b3802907a6 0x177430e889b0e0e)) (q (w 0x65a10ec0c9005e 0x1b02010cdc70042 0x36c01087730d96 0x18740838009006e) (w 0x66c062893d0bba 0x20fc17b877c8043 0x36c0108797109a 0xbc10e819b018a)))) (q (q (q (w 0x13bc20f40218192 0x35fc70688cf01b6 0x1b7c2f28021037e 0x32444d871b0e0e) (w 0xbe54288648043 0x3240cbc4f904f1 0xdc0fc40218042 0x187404c8b3d0516)) (q (w 0xbdc3b341f98cb2 0x10f210ec7850f8a 0xf44019436781b6 0x107e06e820687a7) (w 0x22741ef80630c75 0x126c61b8029006a 0x22409681f103ee 0x20240468cad14be))) (q (q (w 0x2b840a582ad05de 0x13e40c981a901ba 0x26c23e80c9051a 0x8410b841f0042) (w 0x18e159823a806b 0x8401a89390bca 0x219416583c28043 0x6bc0c9811d10be)) (q (w 0x26e08e81fe806b 0x1f4442f8be31025 0x225435184030052 0x6bc01a838d07ca) (w 0x13e4066803581ba 0x38b442f40c9835e 0x32401a81b0819b 0x3bc0758066806b))))) (q (q (q (q (w 0x9340fd8181060e 0x15403d88af0296 0x37423083a10852 0xd40108221083e) (w 0x19c418a4067819e 0x27bc42789008193 0x81c03d88af0296 0x374075c2210852)) (q (w 0xd603380350042 0x82033c0f511c9 0x87201ac0350bbe 0x3be2ee861d0cee) (w 0x4b61c383e7063d 0x2120c0c5df0135 0xe54538808b12ba 0x6041f380290476))) (q (q (w 0x177c20681a9025a 0x1f3a042c0350042 0x383446d83b712da 0x21601a8345010a) (w 0x80c07a88db10f5 0xd41a282e5010a 0x1d0452f40858042 0xa3c1c6834505ca)) (q (w 0x60646381fc81eb 0x177c04284bf01e9 0x702010c0350042 0x374010403585ca) (w 0x2164b68dda8043 0x1f2207ac01511b6 0x21b4432424d925e 0x3572147c02f1026)))) (q (q (q (w 0x702165c193035e 0x37dc40743878362 0x5ba1cac85b1062 0x20520b7c8990132) (w 0x225449e86b11c56 0x12d459e441f8052 0x120e2ee861d08ef 0x25c3c2893f0f99)) (q (w 0x41433b81070046 0x177430e8029083e 0x1ae44b6895e8047 0x20b4417892f0326) (w 0x107e27d84131062 0x24bc59781bb0345 0xf944ff82bb142a 0x128c1eb844b088a))) (q (q (w 0x22640458095144a 0x34447e86f50762 0x27fc496828a8347 0xf0c027836d02b2) (w 0x1ae40c9892f0f2a 0xdc08183c5065e 0x1b3c2ee86590346 0x34427d84130e36)) (q (w 0x28e40fe404f883e 0x128c2ed844b05ca 0x1c1c42c8567144a 0xdb40d041599136) (w 0x1f2c6048a0507be 0x1c6c36f8159009e 0x13e20f84fb0826 0xb140acc6d102e5)))))) (q (q (q (q (q (w 0xcbc0ac41738746 0xdc1c083c503a6 0x28941ad81731132 0x216c3e6805310c2) (w 0x3440278797109a 0x104c38d86cf0762 0x107c2c9841f09f6 0xdcc32481c4809f)) (q (w 0x113c226825d0416 0x1dac6868a050b32 0x120c3e687cb1812 0xa440c896707da) (w 0x1b7c1d8841f009e 0x104c47e86f50e36 0x164c011404f89f6 0x8420f804f018a))) (q (q (w 0xdc35c404f8762 0x6bc2ee861d020e 0x13c0d78253018a 0xa423b87c082b3) (w 0x8a20b9c5dd0c3a 0x1f343e583d70ace 0x128c22784830f8a 0x24dc48a8173144a)) (q (w 0x56427c83ff0052 0x323a027c021009e 0xe5443041599b16 0x2cda0b9c15907a2) (w 0x99c2d782db0a62 0x279427781a18376 0x202c6c5880d1b6e 0x104c07683d107ae)))) (q (q (q (w 0x1b3c44d870709f6 0x68e06884a30e36 0x203c43083e908e9 0x164c06881a300a6) (w 0x187427d84130856 0x71638d86df0bba 0x121421d83b30d4d 0xfb404c8b3d01a2)) (q (w 0x4d40e280291306 0x128c4c3835b02e6 0x1ac436f843f17fe 0x2dac30e86bb0d46) (w 0x177444d88950e36 0x34a0b9c4fb0826 0x3a46fc8593018a 0x716010804f02e6))) (q (q (w 0x82e0148d690679 0x7160278b6b038a 0x424062803708c1 0x362c1144105820a) (w 0xd6c1e8825d87ae 0x3b46fc8e570946 0x226c38386bb01d2 0xb6e260880284cf)) (q (w 0x3b41e884a304b9 0x26b2076c89b0e0e 0xfa41e484a311ce 0x1e5c426880f10c2) (w 0x7c22782db01da 0x19dc04c8b3d08fe 0x177430e82670052 0x13c0b981c516d6))))) (q (q (q (q (w 0x25b422c404f8042 0x13e08f804e81db 0x26741408ba3088d 0x4141ea80290116) (w 0x19c430e86cf067a 0x104c27685dd0e36 0x416027883b0f86 0xdc4db8481020d)) (q (w 0x64c1bd86b90086 0x20dc41f80891d52 0x11a420b4173907a 0x209c3c7883702e6) (w 0x226c383861d107a 0x20fc1c2871b0dbe 0x8408285dd0ce2 0x236a082c04f0f86))) (q (q (w 0x7ea076c10501da 0x221c0a68cbb0446 0x1f1c36783e50a36 0x104c27684fb0e36) (w 0x3b410f8805066e 0x20ec2f281af11b6 0x1f0c082875f0132 0x5404240ed809e)) (q (w 0xd6c1e58e84810b 0xcdc64686d70cfa 0x236c04288051962 0x1d7c04c80ed107a) (w 0x20dc3c78827020a 0x13c3e1883f1076 0x6bc08a404f8042 0x3b602785df010b)))) (q (q (q (w 0x164a082c4fb0531 0x82c41a81d9018a 0x177c42180210fa2 0x35c0694173809e) (w 0x3b408281731c1a 0x64c0b840ed8042 0x47408a80cd10ca 0x102c0e8417181da)) (q (w 0x15b41b685f713fe 0x34cc1ad82290786 0x21945128b7107b2 0x47441a87050e7e) (w 0x19c438388550f36 0x88403385dd1136 0x5c401080ed009e 0x186c45141718fa2))) (q (q (w 0x13c2ef817082e7 0x19c46d804f12ea 0x5c6076804f0442 0x26b420583cd0ccd) (w 0x28941f481670792 0x1e6c382881310ca 0x177430e883510aa 0x3b40b880210fa2)) (q (w 0x3b602785df1086 0xcdc33c84e512e9 0x1d7c26188cf194a 0x13e027817101da) (w 0x13ec0d781150531 0x309421a40ed8042 0xa54171826f11c2 0xec42f2807100f2))))))) (q (q (q (q (q (q (w 0xcc128838f05ba 0x13c01081af01da 0x5c6197873a81db 0x6d41e28ddb154e) (w 0x1408e885f10ca 0x840768843022a 0x35c21341c5809e 0x37dc50581930f02)) (q (w 0x217c41a881310ca 0x1c6c36f88950d62 0x210c0e280ed0042 0x13c07684f9082a) (w 0x7162ef841281db 0x64c1e381710401 0x2814497896d06da 0x20b441784ef12be))) (q (q (w 0x806526887a82e3 0x14640e882a90a62 0x2f1c4ff814d07d6 0xf14156836d065e) (w 0xf5c1ed814b0786 0x22c45b8896d0622 0x1e5442c88491b1e 0x1c1c2ee867108fa)) (q (w 0x1c6c36f81710d9e 0x13ec0e2828d1136 0x53404581728417 0xb4c1568bc7052a) (w 0x11f44b683110296 0xdcc1ed81a082e7 0x24bc59789fd06f6 0x226c38384a3140a)))) (q (q (q (w 0x13bc38d86df0d9e 0x6841ef87328343 0x87e1d8842b02e6 0x64c17280c503e9) (w 0x2cbc118859d0443 0x34341f684a3125e 0xec410f88190342 0x1b7c0b888fd0dea)) (q (w 0x13ec0e2828d0e36 0x2b0c56941a18416 0x2dc417c85af0552 0x128c2b38b2f13fa) (w 0x82c0d08793108a 0x1ba438386df02e2 0x177444d871b0ce2 0x5c627d81c5051a))) (q (q (w 0x5c20d0c96d0621 0x13ec0e280f50bbe 0x5c6010804f01da 0x7dc0a582ad178d) (w 0x10a105c47d0352 0x86c18d887b1d22 0xa34044871b0d9e 0x20f44a180b7106e)) (q (w 0x5cc39885df1076 0x3d40b8883b107a 0x3b427d81c50042 0xf6c0d14043809e) (w 0xf4421581590b26 0x88471a408997fe 0x37b40ac82311b6e 0x1bd41e88801121e))))) (q (q (q (q (w 0x2245ff87070d62 0xa3444d889511fa 0x13ec0e280430042 0x11d2044c04f01da) (w 0x2de1ba84ef0676 0x22607685df0111 0xcdc1f683750cf9 0x35fc4678e01194a)) (q (w 0x59c05b40f58ebe 0x1c6c2fe86930dbe 0x209c41e8805112a 0x10c07a80891076) (w 0x3b401084fb038a 0x22601b86ca8087 0x10c2ef83d30519 0x2e7a05bc04f01da))) (q (q (w 0x19ac30a83150112 0x10f406282e518b6 0x6bc05982dd0882 0x2262ef828d04a2) (w 0x209c04484f90829 0x3b40218021016e 0x35c18c4021809e 0x10c0108e0d082a)) (q (w 0x8602780ed08fa 0x38a2021c0d910bd 0xb9414b404f894a 0x2de203838c8113) (w 0x178c06cc10110c9 0x3b606780210326 0xfc172896d0c25 0x3b407582550d72)))) (q (q (q (w 0x100c1c640cf819e 0x38c43240eb835e 0x6bc076c5e3007e 0x242a07ac0210326) (w 0x81c1d3830700f6 0x3d40cd842904aa 0x33e06784fb0042 0x33e06780d3032d)) (q (w 0x3d627d85e30825 0x17f4084845d1979 0x64c06c4101912a 0x24bc41740d981ea) (w 0xdc22e4171905a 0x36606c802082e7 0x20c20cbc0210bc6 0xb940ea417182e2))) (q (q (w 0x65e0cb84268347 0x5ba0e2c2611921 0x376c10dc03712da 0xa5c17283ff0052) (w 0x33c0d784f9032e 0x118c1f48812843f 0x5340ff42218132 0x8a659e8221006e)) (q (w 0xa411481c50f81 0xe440c983ff0232 0x22542fe821f035e 0x65c0d784f90bba) (w 0xa5a067c021019e 0x65c0678203118e 0xa459e8b4e819f 0x33a0e2c8950bfa)))))) (q (q (q (q (q (w 0x65c12980210bc6 0x1f2c12687cc819f 0x281c6438028832f 0x8449e86770116) (w 0x65c44a85fd018a 0x178c0678193035e 0xde4381421f8042 0x93606e80ce8453)) (q (w 0x45212ec0f50041 0x264c014421f843e 0x225435885fd1306 0x314082893d0116) (w 0x24f40148a0708ca 0x3140108983169e 0x225435885fd019e 0x416126821f020a))) (q (q (w 0x13e41ff80c5096d 0x41412688950bfa 0x1cf2042c085019e 0x414067821f80e2) (w 0xe745a74085810a 0x3140108085020b 0x19dc5a74085819e 0x34e12e80d2819f)) (q (w 0x214126c0d70725 0x38c01f425d81a6 0x38c0c9811481c7 0x1682071c5e310ca) (w 0xf144b68119125e 0xfb4351843b065e 0x21940b888950132 0x178c0c984c30ebe)))) (q (q (q (w 0x84042825d01c6 0x13e407b40e3822a 0x38e071826184ba 0x840cd819301d9) (w 0x5c2076c25d01c6 0x178c43281591c9e 0x38c042875f0042 0x109a076c0ed04ba)) (q (w 0xe4a076c0ed0326 0x8407684df01b6 0x21613080e3010a 0x212071c19303a9) (w 0x32a2042c0210bc2 0x211c6538da710a2 0x3d401940ed9b5e 0x3d604280210762))) (q (q (w 0x20b212ec0dd01a5 0xcc49b8c5b0a82 0xb74172802904a2 0x17841c9843d043e) (w 0x97414c84fb01ae 0x3d40d780850042 0xa42069c0d3018a 0x242c0af80750e82)) (q (w 0xd141728021076e 0x10a07ac085042e 0xb3452f849b06da 0x85c103819306a6) (w 0x3d404283b10066 0x1d413e404381a6 0xe4c1db890b02be 0x841a285e10086))))) (q (q (q (q (w 0x1fd40a54043810a 0x6ac1198a89053a 0x3d6042834505ca 0x348c0b881731bb5) (w 0x85c10383530326 0xb9421e8a89053a 0xcc02180d3068a 0x3d607a80850762)) (q (w 0x25b414982af0e41 0x8640a58ddb02be 0x85c1034173802a 0x6ac11981730433) (w 0x10c07a8393068a 0x842f1808501a6 0x297c1f3829a8087 0x6a404282170756))) (q (q (w 0x86402180d3071a 0x278454440f5810a 0x2140d4812c82e7 0x11740248144825b) (w 0xedc12b843d027a 0x57c0ba821501da 0x59c0b98a8910f6 0x22542fe81a9051a)) (q (w 0x56438d86df14ae 0x137c172819302e2 0x105447e86f51032 0x21401081fd09f2) (w 0x34c02180f5025a 0x21410c8085042e 0x842f180210bc2 0x41c004893c8087)))) (q (q (q (w 0x310a004c8950bfa 0x10c06984f901b2 0x24f2024c0210bc6 0x19c4189829d1196) (w 0x10c06280350bba 0x10a01ac0850092 0xd4088843d01ae 0x842f08085042e)) (q (w 0xd64c781fe8043 0xdb4017404382c2 0x1c6c36f821b0786 0x1e0c01481930093) (w 0xb9405984fd0042 0x21601f84bf03fa 0x1e0441a870b0fa1 0xb9410d8043076e))) (q (q (w 0x177433888950bfa 0x10e27e87830052 0x1f441f680990f8d 0x7f2069c029106a) (w 0x34a021c0b30086 0x236c4b680d9918a 0x843c180850086 0xa2021c0b309fa)) (q (w 0x13f401087830092 0x46405981fd05ca 0x2372021c1930086 0xbbc0a58161023a) (w 0xe4c27e81a90042 0x223a021c0430166 0xd2024c2fd080e 0xd62ee821b0ce2))))))))) (q (q (q (q (q (q (q (q (w 0x2a5c202845b09fd 0x86c2a38034810b 0xa407b82e5006b 0x195a042c1fd010a) (w 0x153a076c1ff0446 0x3b44b689190ace 0xc640b0871b0dbe 0x179408c80850726)) (q (w 0x8402180f709da 0x17b2021c1930166 0x21c2042c87b006e 0xfa411440ed8086) (w 0x85442a879b005e 0x21ec4098865053e 0xb943e883851512 0x19c444a85fd0326))) (q (q (w 0x10c38d86df0bba 0x7f407681190166 0xbc573805e81db 0x1b7c0c9828f0166) (w 0x179408c80b30e36 0xbe103804301da 0x1e0c46e80370389 0x5842f281af09fa)) (q (w 0xbc0d481a50296 0xe3414740438042 0x1b7c2f2807b0232 0x64c021805f8e36) (w 0x1c82021c1af005e 0x6340c7896d0172 0x52c0b0889711ba 0x8403681a500e6)))) (q (q (q (w 0x4340d784fd0352 0x6bc0c9804300be 0xbe01781b1005e 0xb22021c2230db1) (w 0xf72017c02f023a 0x2a5c1b284571036 0x18741cf858880bf 0x2641438b3d0542)) (q (w 0x3b6721831280db 0x84c2ed81c70e19 0xa84015813d0ada 0xec01c814501da) (w 0x21946d8873f00da 0x7dc42a879b1086 0x64c21e809b029a 0x52c177825700ce))) (q (q (w 0x6a40d784fd0f62 0x7c42c6402b85ca 0xac3e840398042 0xe42f1802b8052) (w 0xbc0d784fd00be 0x7dc1e240398042 0x18e201dc34b171e 0x20d43c083ed0196)) (q (w 0xac0f983c5065e 0x1ec40a582ef0fa2 0x13f401d80290352 0x7f401c85e3035e) (w 0x7fa015c02f0042 0x6940154039910a 0xbc01087b10296 0xae0d784fd0352))))) (q (q (q (q (w 0x26444c83b50f8d 0x100c01487d11026 0x6bc015838d07ca 0x20d406582f68057) (w 0x10f442a879b1086 0x6ac036c5e300bf 0x1ec40a581fd0056 0x8401781af09fa)) (q (w 0x32c63e402b8352 0x1f2c3de87c10ece 0x1ec40d2814a8137 0x6a4010802f09fa) (w 0x21d2015c1af0056 0xbbc0a540ed9c9e 0xac2f18e0d0f62 0x840d781a909fa))) (q (q (w 0x4540cd402b805e 0x52c119806c81eb 0x3d406f81d50852 0x7640158021005e) (w 0x23d40cd80ec80db 0x35fc70688db044e 0x1b4086875f0bc6 0xae017802b03b2)) (q (w 0x101454b83510b51 0x2e4250889280db 0x30e421e812f1796 0xae418c827704ea) (w 0x210c0e7814b078a 0x144408e87d1106a 0x6a40d780670bc6 0x124036802901ee)))) (q (q (q (w 0x8401582970362 0x6bc05b8049805e 0x10142d440678056 0x15f42c7406d84ee) (w 0x16a456683270173 0x52c29d8225080a 0x6a4017802100da 0x1b60d7802b03fa)) (q (w 0x1a6c1a683230171 0x6ac0a5853b044a 0x7f4033806d00be 0x6bc01780210bc6) (w 0x397a024c0490352 0x2dc276887506ea 0x6ac1138bf911ea 0x4341c98d7f11b6))) (q (q (w 0x6bc0d881fd0092 0xbc01585e30326 0x38a2015c02b04a6 0x1e0c384402f8956) (w 0x3140d784fd0042 0x37401540498056 0xb2c316893c80bf 0x111422581130fd6)) (q (w 0x1c406b8079087a 0x17c024802b018a 0x19c4c1802880cf 0x22542fe86b100be) (w 0x6bc01580c50092 0x10f40178dbc8093 0x1d7c06280dd01ae 0x1260158049005f)))))) (q (q (q (q (q (w 0x23643b3804f0f85 0x13e014893d0132 0x18544928e351069 0xa437687d10cee) (w 0x8401d80d70bc6 0x6bc27e802b018a 0xcaa01dc05f0092 0x1e4376844504ca)) (q (w 0x3142f1807101ae 0x17c02481af0056 0x1d9401440678076 0x6bc02f803b00ce) (w 0x19e06b8e0c8077 0xac024803b0bc6 0xa417d80348077 0xd1c3d18c43087a))) (q (q (w 0x8401d802b046e 0x20d417d87a4806b 0xa43e886770c2a 0x3743d1843d0dda) (w 0x31401a85e3068e 0xec01581b5046e 0x11404d40358042 0x179423287e70bba)) (q (w 0x1e422284490a46 0x3741a38c4300e2 0x840d7802b046e 0x1792022c03b006a) (w 0xac0628045020a 0xac11b8346808b 0x47445b40498076 0x238423c81410aa6)))) (q (q (q (w 0x11242118d930a46 0x1ac15b89c9088a 0x1240388c4300f2 0x1142f1802b046e) (w 0xcaa036c0210076 0xa402486ed01de 0x1142f1805f00da 0x6bc01580c5006a)) (q (w 0xd41a38392806b 0xd601582370076 0x2e3401dc0711331 0x35c360843c808b) (w 0x41c01b8bb30406 0x17f401a802b018a 0x4745d94049912a 0xbc015405f806a))) (q (q (w 0xec082402f8092 0x7ec62185e50a46 0x314010802f006a 0x80c477403b8056) (w 0xac06b843d0076 0x351a01dc02b049a 0x119c0a5824b047a 0x8401d80df00be)) (q (w 0xae0158035005e 0x13f40d782170849 0xbe010802b1066 0xfec1a683250601) (w 0x21f41df82cd0296 0x6a401983b105be 0x230c0b28251154e 0xbc1288035884a))))) (q (q (q (q (w 0xbe010802b1066 0x52c2048d2105ad 0x6a427e8a210a4e 0xac0178165035e) (w 0xbb42c6403b8042 0x7ec1f18467114a 0xac01781650076 0xd4168402f8042)) (q (w 0xac0178251198e 0x7dc01c402b8042 0x13f401085250a56 0x5dc54e402f835e) (w 0x14841c185cb065a 0xd601081ff0786 0x170c0618d811131 0x25b42938019025e))) (q (q (w 0x178401a803703ee 0x9dc13a82cd05de 0x1cb40a581a503fa 0x8401587ab0352) (w 0x112c73d89e6806b 0x30c080403b8052 0xdc4b68019025e 0xd401d85cb0072)) (q (w 0x1eac017832f0696 0xbbc21e82cd0bc2 0x6940fe827704ea 0x6bc27e872d0296) (w 0x660d480210056 0x1f0a017cb3d16a1 0xd60818099043a 0x3400f83b5017d)))) (q (q (q (w 0xbc01a87c7127a 0xf9401488950bfa 0x17841c6803f01d6 0x6940fe82e505de) (w 0xac27e872d0296 0x6bc00c81a90042 0x112c065806e801b 0xbe16587eb17fe)) (q (w 0x13c01ac0cb17fd 0x3437682cb005e 0x1784177843d0032 0x13f4396814b034a) (w 0x6a4010802b035e 0x52c0d28180801b 0x3410181a90e5a 0x840d784fd0056))) (q (q (w 0x17841778e0c801b 0x6bc27e872d0296 0x3401581a90042 0xba00cc0dd001b) (w 0x10f4376804f0f46 0x6d4062801901ae 0xac010800d0bc2 0xac00685e100ce)) (q (w 0x10843a085ca801b 0xedc44084cb0a3e 0x15420980430296 0x270c014821b071a) (w 0xb9424a89ef0f22 0xb242f0807300f6 0xac214820703aa 0x75200cc00d0042))))))) (q (q (q (q (q (q (w 0xd2c236814b0466 0x279c06486a4805f 0xc9c58485cb0896 0xeec10182470afe) (w 0x11b429f86d9065e 0x11c417283b705da 0xe620984610742 0xee2ee81f916c1)) (q (w 0x624024c3b703a9 0xa401c804f89fa 0x34010802b005e 0x241c19e402f8032) (w 0xfb406584868073 0x53401cc0390f82 0x1bb450881fb0052 0x1ec03980370dba))) (q (q (w 0xe842f0843d0462 0x8401580b308c2 0x1560178019001a 0x8454b834b1d3d) (w 0x1b7401d405f89fa 0x68410381d50462 0x6240a5805f0052 0x1784006802109fa)) (q (w 0x10a4015802f00aa 0x5f40a5402f801a 0x34010804f08e2 0xa201dc02f0032) (w 0x5345c684490072 0xdc36e86ed03f6 0x1ec03985e1087a 0x2cc23083a10462)))) (q (q (q (w 0x64006802b0826 0x252408340398076 0x36dc0a5864f006e 0x1c1c44a85fd05ca) (w 0x754027c6ed1136 0x8427e81890076 0x640178039001a 0x642f0802a8033)) (q (w 0x209a00cc00d0852 0xa43768e290046 0xa444a85fd019e 0xec406b80dd0f46) (w 0x8e00c80c50042 0x41c01b8045058d 0xbe06288950bfa 0xbc49289091029))) (q (q (w 0x104c0628937127a 0x2ffa017c5e10dda 0x1784376832b0b26 0x17f433b8029018a) (w 0xbc062809b112a 0x6401180dd01ae 0x10c0a540198056 0x178470688db08e2)) (q (w 0x6844b6807c8047 0x6240248762805f 0x3400c802309fa 0x1d8a011c0210056) (w 0x64011803981ae 0xe400684290056 0x7fa006c02b0032 0x5ba00cc96d0446))))) (q (q (q (q (w 0x6401482e5010a 0xac23681610696 0x17407940238042 0x88c018819103fe) (w 0x111419680690e56 0x16a462685bf0b6a 0x17840eb84050692 0xac29f816108da)) (q (w 0x1d145a840318042 0x7fc626803707ca 0x2c42f080290322 0xd8c2f081a90296) (w 0x2dc1c88031069a 0xa5c0d883070046 0x14fc0b0800d086e 0x6a40a5846d065e))) (q (q (w 0x3412980210056 0x2f4659893c8047 0xadc0978c4d0b7e 0xd1c038807900d6) (w 0x3142f0834b0032 0x340da8161046e 0x66010802b08da 0xd3439582231365)) (q (w 0xadc62685bf088a 0x8dc2f0807100f2 0x584015846d036a 0x52c00680190042) (w 0xc1a00cc0230352 0xc60d881c101ae 0x65201cc233068d 0x1e40358c4d0aa6)))) (q (q (q (w 0x17840db864f006e 0x1c40068039027e 0xb9c010802b0f46 0x8c006802f0062) (w 0xc1c1c3402f8032 0x37402782548063 0x178406b8031027e 0x8c01084370056)) (q (w 0x66006802f0032 0x52c2a784ed0e59 0x8412980390326 0x159c38d86df01ae) (w 0x641c98d7f037e 0x3421b802b0bc2 0x32435940198042 0x80c225845f090a))) (q (q (w 0x14741b681ff0b96 0x25b41e283c30a46 0xb9416683e50b6e 0x221c20386ed0492) (w 0x9ac0a083190bc2 0x84015800d0032 0x1d2c4af8d668047 0x25dc659810f127a)) (q (w 0x3ba017c029025e 0xbc01182cb006a 0x12c20380750052 0x10a416688870bc2) (w 0x10f4124827505ca 0x6413581410632 0x641d7800d0056 0xad2011c00d0056)))))) (q (q (q (q (q (w 0x8c1c989390356 0x178400c824b0b6e 0xac2ef802b001a 0xe8416a86dc801b) (w 0x11f40fd80c70166 0xab40c2820b071e 0x840158165178e 0x1c420c4019801a)) (q (w 0x36010800d0032 0x1cfa00cc4fb04d1 0x24ca010c85f028e 0x23f42fc8285196e) (w 0xae0f3828a8047 0x83c6eb844303d5 0x23fc65f8dd6805f 0x21a4018c00d0e36))) (q (q (w 0x93c08340358326 0x68c3f640399132 0x8201dc035001a 0x244401b8ead00b6) (w 0x83c42f810d001a 0x8608f800d1086 0x8442f84d91025 0x44400c843d10ca)) (q (w 0xec3af84c310d2 0xb8200cc00d006a 0xd60dd8021975a 0xee0de8bad085d) (w 0xbe441682730279 0xbc53b8b31127a 0xe145458a451172 0x11c3b7829f0cd2)))) (q (q (q (w 0x1ba4107839700ca 0x1c6c47f809d1136 0x2a2c17280e3005f 0xda4242404389f6) (w 0x128c1ed83d706da 0x22d43e187c1152a 0x10461e8b4f1662 0x1f140328037008e)) (q (w 0x1ac427d80430f0a 0x18c40d34043912a 0x1260408858808b 0xb9402480e31171) (w 0x83c545876f013a 0x1c6c47f889b0dd2 0xdc53e8c3c8097 0x19450281e71146))) (q (q (w 0x1f2460481970f96 0x1b6c02587850f8a 0xa12021c043126e 0xb82025c235053e) (w 0x18cc5bd887b05f2 0x11c02081270716 0x21343cb85450072 0x2ea027c71b11fe)) (q (w 0x14c43080830272 0x1b3c2fc804b009e 0x1c6c47e85fd11fe 0x1f3442d8715112a) (w 0x340218797109a 0x13e0c982068087 0x15600685e11791 0xa2c6eb8231009d))))) (q (q (q (q (w 0x1d7c04c811f00aa 0x17e438d88ff0986 0x13e0df800d11fa 0x10a02ac5e11afd) (w 0x48a00cc019009e 0x254104867f0a06 0x17f444c89110072 0x23f42fc804b112a)) (q (w 0x25c401c404f826a 0x1c6c47f88950bfa 0x2ee45bd85328073 0xf14197851b0716) (w 0x3184409804b02da 0x13402088550f36 0x55401c8037008e 0x13ec1fa8545001a))) (q (q (w 0x17e438d86cf0032 0x1763e8885f11fa 0x5e40cf81491a39 0x22644888dff012a) (w 0x1c6c36781550a2e 0xdc026812880bf 0x21944c0805f065e 0x1b3c2c0879b019a)) (q (w 0x3442f805f8e36 0x6402e87d100cf 0x5e40a4853480bb 0x19fc0f6801106b2) (w 0x177c02e40699146 0xc3c488405d8032 0x23d44c280d880d7 0x540358037009a)))) (q (q (q (w 0x26447e85f90512 0x130c00681550ebe 0x1b600c805d0bbe 0x1b4038c11f05d5) (w 0x29aa036c05d0032 0x160443284ef1d22 0x1ac1c586d50bbe 0x554144828b026e)) (q (w 0x1b3c3af84c30132 0x3447e85f90e36 0x17400c806d00e2 0x11602285ee8033) (w 0x22fc15080351bad 0xb1201ac20f1516 0xb141cd405d86b2 0x67c09a8531114e))) (q (q (w 0x1b3c6cc83590a06 0x1ae0aa88a30e36 0x6ec03580410089 0xa846eb804f072e) (w 0x83c54588bf013a 0x23fc44d86e90cd2 0x2912022c1550e36 0x23fc0f5404f82aa)) (q (w 0x177c021406b8e36 0x1c633181a680db 0x1b442f4073804a 0xbe442a802080eb) (w 0x4d4569887b0542 0x1c6c47f8155009e 0x146a010c00d0a8a 0x8241028bb91192)))))))) (q (q (q (q (q (w 0x134020806d0042 0x6412b8039008e 0x1c6c36781550a8a 0xb82010c00d00ea) (w 0x1b43e840758c6a 0x177c03340218042 0x10c5aa80210086 0xdc4c28c3c8043)) (q (w 0x17e44fa4043801a 0x444177843c80cf 0x217a00cc0190042 0x178c37c40218bbe) (w 0x26141e1836d106a 0x151401c80370bbe 0x318c00688950d62 0x31400683990042))) (q (q (w 0x165c21d40218032 0xdb45098b8280db 0xdc4c283c30f82 0x1ef42fe86b1020e) (w 0x340108399112a 0xea010c019018a 0x394017838505ea 0x1e4c422885b1516)) (q (w 0xbe44d86690a8a 0x1e422288b50e69 0xbe4107807480fb 0x2743f688690716) (w 0x1c6c47f854500fa 0x41c01b893d0116 0x22542fe86770052 0x1d60068155018a)))) (q (q (q (w 0x3344107838505e5 0x36ec40387890096 0x104017815500ea 0x13ec1cc8009020e) (w 0x22542fe8019018a 0x1c6c47f889b0cd2 0x3401088fd0bf2 0x1f040c38a94805f)) (q (w 0x2d3c59888b50f86 0x1f340328037187a 0x1ac401787850f8a 0x13ec0068021112a) (w 0xbca010c019018a 0xbe1c2829f0502 0x216c45f8cd1041e 0x145a03ac793108a))) (q (q (w 0x1e5c029898100ba 0x1760aa871b0d9e 0x178c06e82c31075 0x23fc44d866900ea) (w 0x24f400680090e36 0x177c02f4075818a 0x17f433b802900ea 0x3401080c5112a)) (q (w 0x12c022405f8032 0x1d40aa805f00ba 0x41c33b80410052 0x640628399127a) (w 0x23f42fc88950bfa 0xbca022c00d0042 0x83c0f38e9104be 0x1f340cb88bf1516))))) (q (q (q (q (w 0x1774322889b0cd2 0x1e1460488fd137e 0x1f442ef87c90f8a 0x18740228009020e) (w 0x6401080c50bba 0xbc5454009801a 0x201c4078a55117e 0x24f433b80291252)) (q (w 0x19a40268047006e 0x191404e861d1136 0x4ec09e40218bba 0x2dec0f4402f8daa) (w 0x12c15088550246 0x19dc3bc40458512 0x204a025c5dd0c3a 0x794144405d809a))) (q (q (w 0x1d6362800c80bf 0x19203eca7703d9 0x1f3400687c50f0a 0xe5c1c5802e810b) (w 0xa7c32286e9013a 0x2a2c2ee889b0542 0xa204dc20f0ede 0x196402f40b182d6)) (q (w 0x1914350807c80bf 0x2ce00685dd1132 0x1b1c5bd84f111f5 0x213441880b784e6) (w 0x27403e8107041e 0x191430e86f5012a 0x2cc2ee88fd1132 0x2400685450a22)))) (q (q (q (w 0x7bc0dc80728167 0xa0c2cf407383da 0x13b40c983e503de 0x191455f857513de) (w 0x2e647e86f50bba 0x3405c86210ec1 0x2dc41a40b98116 0x25c406280b910aa)) (q (w 0x191437a810700fa 0x23f404780950bfa 0x3444c88950bba 0x177c05885450a22) (w 0x2282059c0b30012 0x2de2b882a1053e 0x14446dd80e50ede 0x177c0268789100e))) (w 0x174059800d0012 0x5cc0b3001a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,103366442541170),(2,9150621008333282426977),(3,986406528108871734),(4,126456051949600),(5,123323420558933361697226777),(6,46),(9,1040448076048335047),(10,1761313),(12,126456052269171),(13,1396146123604959254),(14,8486488673287744471087),(16,72544071820363624471543823),(17,8486186851839771033647),(20,1753174),(21,93693780387187691868045327),(22,921061847783628040607403245600),(23,8195004637900106881454827540643874),(24,1117019163639816234),(25,12281856078),(26,435611610307816872533463741180366018592800),(28,3911173644627768246286),(29,269902968788015713165857013770),(31,16107921520),(33,1058466321169563663),(34,4505172530421555001505739322637732601454051334),(36,7464506159599604325383778089697314),(37,8523328085245695361050),(39,463901001410535466),(40,2150183035314742952417014997123099),(41,8855491124144945102947),(42,136904902000673),(44,101712409255968),(45,68009715026031669142495374),(46,136353266655247),(47,130868286256344784326279183),(48,616563963000163936112596926579),(49,16711606425),(50,4169414546461900931086),(51,15532550353470882103329),(52,411080209164827897938397697040097113915402),(53,26391433527310),(54,59489890163013391590610494728813535254),(55,7969961764346053001242),(56,3910907925651811024902),(57,747747821996754572120248401926),(58,1040455773166624950),(59,8265069172312930631712),(62,91275928738951233525702670),(63,2312442299751138332531257260654624),(64,911158025016506628074706960418),(65,11142315362309238022189),(66,1080963969751187470),(67,8080110801832988901398),(68,10335699005),(70,136903627563189),(73,8855256894083166822423),(77,72539718600435810556968975),(78,166042362306595),(83,19109721485375612037220243545558048783),(85,136901479940249),(86,131956428636193),(87,129207314800754),(88,117651435421710),(89,8670789433001280536590),(90,136903896260761),(91,279807395796685990932607418383),(92,8670897556230003679264),(102,1117021365884313699),(105,9150566962938663297094),(106,1270064574820999178),(107,1286299),(109,14698127515),(110,1794203),(114,34156139360230597164548128),(115,7464513551878353782900970876141602),(116,131955824672880),(120,1121523315238363289),(123,16644849778),(124,8356635041189584632615435204362272),(125,2312474501910003427047728377888800),(131,157232310468622),(132,157232310435854),(133,12618586376740551270427),(137,119309226369078),(140,16107970672),(144,53332219985949),(145,32342455257719094366240774),(152,1558361475654434842),(158,14905419600110310195234),(161,1058472921126355058),(162,222653386407942),(165,12081004712),(167,136905304703072),(168,31133529438104465258635274),(173,616563963110808357464184045682),(174,10847144912192706764806),(179,1288079526508888075),(180,126455045496879),(189,156546838469059099109592730127791477088266),(191,101716906573991),(193,1841990940970115082),(197,16107044954),(204,120409946300530),(206,12282405043),(211,1342130966025822218),(213,12685058205),(214,15772000427),(216,1466482),(217,100615649935474),(223,136905304703009),(224,12617924778),(225,1824012830304206920),(228,15975330754186642194446),(229,15100739617),(230,100616924930162),(232,1837523629186318408),(233,213857293385734),(237,560801957901843578461484892612726463152160),(238,1085496714423672977),(239,72544035498868365467181078),(250,103366039781530),(254,12617924762),(256,15089887038648113971232),(259,11946770586),(264,113812741292054),(267,1499315),(268,12282314906),(272,8782991535044645919209969240293408),(277,8892371075658583056529),(278,10552501493742019657754),(279,4317051569790144544820),(281,12684992669),(284,10537361498),(285,12349530265),(287,130870426294833415283015702),(288,15705202735),(289,8486331036854419079215),(290,824258247879999602),(295,32040334496790677607899159),(296,12282388594),(301,3189163110394501667810622568855292361585049610),(305,132503366205497),(308,1080993118353178778),(309,136904365744242),(310,1245217),(312,113259898847265),(313,1824007879146037254),(316,15168397426),(318,12282282134),(319,109407246106646),(349,203417369329699),(350,168229104672791),(351,8523409192380924551282),(352,8523382164185217736858),(358,12416622746),(359,1010265461218782099026634604569),(364,1824012831176761416),(367,101167352037490),(372,124257230577778),(376,129207314604146),(377,50180385232885341968731617219062284294),(382,14765744242),(383,8043185755498802659334),(385,3320567071050024697862),(386,53330005327897),(388,34457706651298199509360650),(390,47832514355232),(398,126458267099183),(399,14429913271),(400,30226429398166602210934808),(404,1035946125620879474),(406,14228750536),(410,126456119345199),(415,12027664488512367419398),(416,12027736546106405347334),(417,986372988440338455),(418,12617965722),(423,2150183033501095941553142800908315),(426,128654807089199),(431,128653196148783),(432,75264487744112170787610739),(435,14698111004),(439,58488060295680909584238072413102014489),(440,120960977551517),(443,1558295504352829451),(446,1486237360290619402),(447,262473514573395310948597170186),(453,222654259019791),(457,1277985),(459,202317723639856),(460,43433863675930),(465,1751930493898776586),(466,58830448975883),(468,111230030895666729744859183),(470,986388935117963421),(475,12684951709),(476,1504245711217672206),(480,113812741644303),(487,128657558978607),(496,30226687643573136355033104),(499,101716369662106),(503,34458075442046894512341026),(504,23878351220449002249256982),(505,11437674927875386957857),(506,132506923581613),(507,118211795902578),(508,100617461899414),(511,15168364658),(512,34458075482579291158675490),(514,14430134386),(515,14698569842),(518,14698340522),(519,995412629731557490),(523,34458555305117729574633504),(525,8265069148673967251488),(526,121510330515570),(535,1342132619454013450),(537,1058466873409642653),(540,1540279456911376406),(541,1540278906820018198),(542,1277980),(543,106394327545140722933628960),(544,100616723734642),(552,1040445319886348313),(553,130869909538296972991266830),(554,15052993577442018426905),(561,1072090531616979522691956654086),(567,4206249492763375951904),(568,15772000413),(569,30239791194126),(578,1558296054712647754),(580,63145348068154888557460047862876610586),(581,1558295504352788506),(582,124836680667673518697365536),(583,156546838469059099109592730127791477178378),(591,120411020517529),(607,16644833313),(609,12214255649),(611,986407080079573106),(614,63778184716348),(616,15052993577442018517068),(619,1558304301049856011),(621,123323420558933362301591584),(622,43433863675926),(623,74961887331810691976683553),(624,55009703870686927526297625),(633,194621209362531),(634,194621209395299),(635,129208120270962),(636,15705358563),(637,15436898419),(638,15705333875),(640,203417369485362),(644,698121170335785047),(646,123709622419609),(649,517973337956999210),(668,8523382169683648700569),(670,19109721492803252088469610600157429766),(677,32342566095827116572925966),(683,67707889196797712646012950),(701,8043613682685285965914),(705,8523328055558881411094),(712,30226724577590380878692386),(713,968327252305772570),(723,134155586650226),(725,72544183234952194754797647),(736,69823546725036846612226080),(746,55497418982293728893644785155267813390),(750,432),(757,6107578397),(763,15089887040847405711394),(764,3449143),(765,3481969),(766,3514655),(770,127248593081348227167084566),(771,8265105228602035347534),(772,1040449725315334258),(773,3318043),(775,1035928531555762223),(776,4178438850960381392350139125981190),(779,10588822941716588077070),(782,3547423),(783,14499591230488700059682),(784,8523382168583398432918),(786,13097638680886774136866),(787,114856808354510618074284092),(789,3186983),(792,3186987),(795,3350827),(801,157240296472590),(802,3547439),(808,3383607),(809,1085496716369961130),(810,247723820377620494),(811,16644177953),(812,3547447),(815,124259512541298),(816,990912328974418034),(818,1058472370632253645),(819,30226244885683268952866822),(822,4169216388078565064718),(824,3547457),(827,1288077325875019802),(832,1504245711217672239),(833,179772432924678),(835,130872971697813208642543630),(838,3383631),(839,126457998663727),(840,3481935),(841,3514703),(843,3689565013364829323278),(847,3449175),(849,3514711),(855,532359555005559852862892752910),(856,3514715),(858,8302021233648617103513),(859,1121523315238363340),(863,3514721),(866,8523413693780991590447),(875,463918595677175822),(877,3416427),(881,1085494518957662409),(890,3449203),(898,136354072371293),(906,8855473083357954695207),(909,424),(910,4243215057748501389391),(911,8301552797160063942689),(939,121510733349021),(943,704545),(946,9150639022733335093335),(949,8264961050187745640480),(951,62126165450784),(954,9150666037726915452960),(955,136903761952921),(974,136354476015709),(975,120960977182834),(977,127008023109787),(979,1040451924875927735),(981,1121523315976560841),(982,1121520566325100658),(983,1058472920723677298),(991,411078048925822023393198867443441444667426),(995,47834259308566),(1007,9187523502030688821363),(1011,15100739608),(1015,10552596076484711604256),(1016,819698566112337952),(1017,819717259890384928),(1019,9150666037732418379808),(1021,106691393146004389497143310),(1035,122414291183444772698456086),(1036,1666451723256750181),(1041,270242368068960270),(1056,6774919089568719059797132448415758),(1073,2332729673507765141262236760932374),(1075,50184320121860138040179832348880232454),(1079,136354475917425),(1081,3383583),(1082,132505781616673),(1083,103911433003100),(1085,4026925088),(1086,100616455241842),(1089,2941215),(1098,428),(1100,2147663886),(1101,413),(1102,53332488683552),(1103,569520124632220564321810636822),(1105,517972787932479526),(1114,129206509478030),(1117,1771099121151471960078),(1119,1441214006924009504),(1120,1734183115005916004366),(1126,1117024662808027168),(1127,126458870415393),(1130,1040440377856114857),(1131,30239791300633),(1133,15033565217),(1139,2028466291749516060052333485178886),(1140,71032915266509249379713071),(1141,252227969559478286),(1142,4169446096400049102880),(1143,3221487645),(1146,132504976212001),(1147,1121496924475826326),(1150,420),(1151,3481903),(1157,123709756686493),(1160,463901001410535438),(1162,3416445),(1165,53332219920413),(1166,247614305093061503704348508170),(1168,1062978720179241074),(1170,3416411),(1171,1058472920119394418),(1172,127008023109774),(1178,128653330300989),(1179,416),(1180,15033630753),(1182,2147696662),(1186,247617327592114009808916635658),(1190,827016490278240978391219650574),(1195,3383659),(1198,66194370657973198062354454),(1201,53332421566489),(1202,8486484158686758821927),(1208,166029410197518),(1213,136349642858551),(1216,13208332681418425950255),(1218,129207314800782),(1220,136901614207129),(1242,131951059410991),(1245,75264155662188648540119154),(1247,3449191),(1251,103367400792108542871592982),(1256,8855446079355061403737),(1259,63779392733266),(1260,1657386792527921199),(1262,124259109585010),(1275,2332724718724998253256490438705158),(1276,72544220164525770350887084),(1279,53332421525578),(1281,175925618802717),(1282,1630365194696540234),(1283,123705259122711),(1288,1040449725517127830),(1291,71032915316054894205812850),(1297,25841274978329),(1298,53332421574688),(1299,11806997156854105505824),(1303,1080963976328511545),(1313,9150670547381374222488),(1314,26391433527334),(1315,1013430876934185105),(1318,1842027227269890082),(1322,1080977165501472815),(1325,1053962174002225353),(1327,14161477815),(1333,108816532138533191453835302),(1335,1630427866926506058),(1336,1117015867252736089),(1345,1040451924674601102),(1348,4026990624),(1349,62126433886240),(1353,8855495628300301713522),(1355,127008090284239),(1357,2028466291749552967052931537059846),(1360,1666430276203339874),(1362,1058472920589369458),(1370,14905419605058649391138),(1376,120960977617053),(1377,7464206541237453734074509424951330),(1383,63779258589276),(1385,3758489632),(1388,1080992568462647392),(1401,1085496717980852429),(1410,1288072927291637782),(1427,1040451924875927757),(1432,1080993118353580239),(1436,118761685926041),(1438,1288077325875019790),(1441,13893156879),(1443,1121523315909517519),(1444,481935193746874447),(1447,15100985398),(1448,1080987069697146934),(1450,16174727222),(1454,12214599734),(1461,1080977172481187894),(1464,1711543786435682336),(1465,14315123789751940145186),(1468,10551893424772149936153),(1469,14905419600110645796898),(1507,12349530278),(1508,8486511180284925698087),(1514,69521499588903459315114023),(1515,1540279456911474743),(1536,71032952232058840738758770),(1557,1040455772025569327),(1558,8634085116382599127127),(1566,927841582420713487),(1575,13208386729564038815782),(1584,136351522848936),(1592,124806650757288),(1597,8671010163818981802098),(1612,108816532386236119097557032),(1618,123159127375905),(1621,8486430115490425069607),(1624,8265123242997524987979),(1625,117659959230487),(1627,8486186851289478258711),(1630,981884784526180375),(1631,1117019163639275559),(1633,1396163716999208998),(1640,1441214007192444960),(1641,1771099123350495215630),(1646,1008919572671488015),(1647,2914801762269296590870),(1673,123709554950237),(1677,517963990832963606),(1690,1711431636585504828),(1691,113260167282749),(1696,130872972157180921396854798),(1704,136351656902713),(1710,72544183262030423676157994),(1716,287),(1717,127005942538409),(1718,1745010702),(1722,11806997156850347401248),(1724,96722773211589328304013344),(1727,128657893703713),(1733,1080992567254687822),(1747,1080962878159519856),(1748,8855473096552094556231),(1752,136349911621725),(1753,927827291655610446),(1754,1080949679992873053),(1757,1080977167783157775),(1758,119857237147681),(1769,644071375254192175),(1771,1360149213027319846),(1778,16644964449),(1790,1441214006319906845),(1792,123159932780577),(1795,66498484090639526938230929),(1798,15033663521),(1801,1441214007192518703),(1805,3948013107173992554522),(1809,1121496924475957398),(1812,517964540790104090),(1819,2957639),(1831,517972787127312463),(1832,1288072927291588630),(1833,199018785882147),(1835,1585320401255989280),(1840,508936997617057817),(1859,1558295504352813130),(1863,199018786078797),(1864,1612345298024603689),(1865,16174415905),(1871,1080990919330308294),(1877,126454307012669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2563619 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ee5b9829f1405 0xde41ba83a30606 0x11ac223832f0d02 0x83c42688610eba) (w 0x23c045897100fa 0x41c3388693012a 0x22542fe8b3d0052 0x2e42ee86451132)) (q (w 0x19440740bd801a 0x19144b880bd100e 0x39205ec00d0bba 0x1346dd87891b16) (w 0x340048511017a 0x1fdc00640bd8172 0x1d5c70340bd817a 0x280c1728781024a))) (q (q (w 0x2fe2ee86711512 0xa04061c12303dd 0x2fc31040c7853e 0xbd45bd8273106a) (w 0x1d8439f80c71512 0x22c4b8886510aa 0x41c0628095011e 0x82410688950bfa)) (q (w 0x1774322889900fa 0x1abc44e407d801a 0x20d43ce884306ea 0x1b8c2ef807c817f) (w 0x22542fe8b3d0052 0x2f42ef805d09fa 0x1f605c800d0012 0xf942cf828300e5)))) (q (q (q (w 0xa403a8a1109da 0x26404a8107013a 0x17f432286f50116 0x22542ee88fd1132) (w 0x2c2039c545001a 0x1ce03984fd00ea 0xdc004892900f9 0x26e04d800c8163)) (q (w 0x20c44348863029d 0x261405880290136 0x843228103013a 0xec4288800d0bba) (w 0x2403e8073006e 0x30ac1f6827e8173 0x40c04d803f1062 0x13f403a80210052))) (q (q (w 0x144400680730172 0x9ca010c00900fa 0x1a0a039c13d012a 0xd5c21683410576) (w 0x23f437a855701a6 0xac2a840758052 0xf0c1aa836d0462 0x177432c8037001a)) (q (w 0x23ba015c9370db6 0x1e3417f81d30176 0x2064014843b07da 0x2d0c4c280b1065e) (w 0x1a8c33886f50206 0x22542ee88fd0096 0x10401b800900fa 0x25600680b3008e))))) (q (q (q (q (w 0xc0c02281e511dd 0x2194729847b028a 0x196436d83c306da 0x177449b804b0c8a) (w 0x22640238041006e 0x13f436280290132 0x1d2022c5df001a 0x10401480990762)) (q (w 0x226402285e3008e 0x26401085df0a22 0x25427e86c50052 0x86006800900fa) (w 0x3461e8b550109 0x10c03240458042 0x10e00687c50f0a 0x38a4226834f0909))) (q (q (w 0x28941f6835b07ae 0x1f1402187c10946 0xa444a86b10762 0x44c0048045152e) (w 0x845ae85450042 0x22fc0408a8a8087 0x1ba42ee8671041e 0x1e1428880459136)) (q (w 0x1f3402187cb0f9a 0x2d540108009001a 0x35c1a240098042 0x10e06d83448043) (w 0x37f4545876d05ca 0x342ee867107a2 0xfc004800d0836 0x148c03c82688097)))) (q (q (q (w 0x52c2238445035a 0xc7c0468e230b8e 0x1d610b80a504fa 0x179203cc2b11ad5) (w 0x184203ac00900ea 0xf5c4018047014e 0x1f620d83d100ca 0xf2421f81671289)) (q (w 0x203c41f88311132 0x27440c807d1b76 0x17f435f86450dea 0xa444a85dd11fa) (w 0x1514006804b00ea 0x1a1c26e404b8a22 0x34da03ac04d0bba 0x2a2c03a82e50086))) (q (q (w 0x2401f800d041e 0x58c0d6814a8087 0xa5414d8207059a 0x46402c831e80fb) (w 0x216107807480b3 0x2402580590019 0x1bd440c877480b3 0x1784021805911fa)) (q (w 0x22021c00d0096 0x12e021800d063a 0x11c52281bb00e1 0x2f1c032814d0082) (w 0x2a2c107829d072e 0x226c37485450ede 0x41c013825a80b3 0x208442d894d0792)))))) (q (q (q (q (q (w 0x21346dd880f107e 0x1a4c322809d00b2 0x3444a85dd0bfa 0x178402580430012) (w 0x204a013c00d119a 0x1ba40404043810a 0x12e44d876f1516 0x1e2452a8059901a)) (q (w 0x340048511010a 0x16bc0e84071804e 0x3a442c88a4d159e 0x13bc1eb89bf07b6) (w 0x203447e876f1516 0x202c4038789100a 0x340048071010a 0x1843ae4071804e))) (q (q (w 0x213426d84550896 0x28c3ae4061907e 0x213426d845500c2 0x20c2030c83f0792) (w 0x17dc01f85b11a6a 0x1b0c3888061149a 0x81441f8797109a 0x7ba042c00d0412)) (q (w 0x3540c9800102ba 0x23613d847b075a 0x20c4420801104e5 0x18ac35d868d011a) (w 0x2dec5b980610c16 0x42408382f5149a 0x187450183131aea 0x213404286710c8a)))) (q (q (q (w 0x144441f880f0f2e 0x46006820900f2 0x1f7c0518521088d 0xa7418f408588d6) (w 0x2143ae40118022 0x293414e82a7178e 0x12343348315062e 0x440e486c300c2)) (q (w 0x203c3cb884d001a 0x20841e785aa8023 0x60c1674061901e 0xe643ae86bf074a) (w 0xd8444a83c91132 0x2134006801100a6 0x218441f880f0f2e 0x1c46dd806110d2))) (q (q (w 0x46013800d0012 0x9e30e86431a81 0x22030c5e10021 0x464030800d0086) (w 0x293418940118022 0x2c102820906de 0x10e33486bb0017 0x2dcc315815d0185)) (q (w 0x38dc19f40618412 0x228c6278a6b06b2 0x1c6277804703ca 0x54414d85b11541) (w 0x22c1d28069029a 0x8240388899020e 0x22542fe84ef040a 0x1bd44df85dd0c8a))))) (q (q (q (q (w 0x1b4c64c407191fa 0xa74748861f178e 0x21ec56982f905ea 0x42042c8fd137e) (w 0xf34190408d8bbe 0x36c42cd889d0b5e 0x31841fa81dd09da 0xf2402187610456)) (q (w 0x83444d88430e7e 0x25c447e86f50a02 0x8c40ce85dd0c8a 0x1d404580c500fa) (w 0x13421584dd0732 0x22742188680812b 0x7743298db106da 0x8ac1fc8c61035a))) (q (q (w 0x1a4c421873f0ec2 0x1374048808b112a 0x1d410680950052 0x514315886680eb) (w 0x25c41048b7b16e6 0x1d603a800c8123 0x3443283cf017d 0x1d402684dd0116)) (q (w 0xf3c3b24095801a 0x23403a8095104a 0x1d600680090022 0x400781a703dd) (w 0x8145b980910c62 0x442f180748003 0x3c0468812801f 0x1d618e800c801f)))) (q (q (q (w 0x2092048c3370ba9 0x151423d809100ea 0x210a048c00d009a 0x1a4c04885e3000a) (w 0x3143228971112a 0x13426e839910be 0x246409800d0bba 0x19342cd82bd1511)) (q (w 0x5440a285b105ea 0xe94102806902ae 0x219442f80cd08a6 0x25c447e86f510aa) (w 0xe642ee8645009a 0x3c048881309ba 0x1604004800d011a 0x173c544400f8022))) (q (q (w 0x7845e38513053a 0x187c3698a6b029a 0x81447e89bf0b62 0x702008c0850412) (w 0x5346eb8193042e 0x2a2c14e82e5178e 0xeb441840698ede 0x369c2668db5035a)) (q (w 0x95c2d882f516e2 0x83c426883f0002 0x9ec44c8107004e 0x19c444a85fd0a8a) (w 0x191404e889b0e0e 0x5ec41840018bba 0x8421e408d907e 0x345458dfd05ca))))))) (q (q (q (q (q (q (w 0x261404680288043 0x401b80411252 0x17841d8851100f2 0x21340068645013a) (w 0x177c2ee86710042 0xcd404f89d08003 0x2cc44188a25063a 0x8441f800109f6)) (q (w 0x177c00685dd0ce2 0x6004800f0bc2 0x140c28289d91099 0x2a5c04b88208043) (w 0x28945b8844b00c2 0x177432286710946 0x8403285110e0e 0x62c44c889b0dd2))) (q (q (w 0x19443085e1107e 0x191404e827b004e 0x226c37480210bba 0x36c49a4027801a) (w 0x2a2c10783550102 0x1ba401f82170ede 0x1774322809d1136 0x18dc268403f801a)) (q (w 0x174c2178ad9113a 0x2b0c3df85e10ade 0x97c04082f9103e 0x19143b78a8b041e) (w 0x226c37480210bba 0x17840464081801a 0x24a401f80811042 0x8401380370082)))) (q (q (q (w 0xec413d800d013a 0x226c37485dd0c8a 0x3c00085df0a22 0x4455040278012) (w 0x218442d80530c1e 0x1bd444c80650116 0x1774322809d11fa 0xfe44d86e90042)) (q (w 0x27da034c0690019 0x228c28983330ad6 0x7940f1807113ae 0x216c02980850022) (w 0x104023806910c2 0x3404e8021007e 0x1ba42ee86450762 0x3c01385df1136))) (q (q (w 0xd52000c0010012 0x20fa008c00d042e 0x19146f280690232 0x9e00480010bba) (w 0xfe4218e571069 0x22c10b87a300f9 0xf9a029c34b0422 0x6b414a829b01ba)) (q (w 0x1a63f7840d042e 0x38a4226835b00a1 0x20d4382803f07da 0x14644a86bf1086) (w 0x14c01480691032 0x225447e85fd0dea 0x14e2f185450762 0x1e9c22585e3007d))))) (q (q (q (q (w 0xfe44a86bf152e 0x1a5a034c0dd0021 0x2dc404b810300c2 0x210c3ce8863091e) (w 0x1c1c2ee86450ce2 0xfb426b879b1136 0x178c41a88950d62 0x14440068865104a)) (q (w 0x1a447e86f51032 0x14c1d8827b007e 0x3c01380010012 0x343f7860e807f) (w 0x1444124053842e 0x178c47e86f51032 0x1d444a85fd00a6 0xec4000803f0a8a))) (q (q (w 0x3e0138009001e 0x146004803f00e9 0x1e7441a85090009 0x1a42f188251086) (w 0x9c01f800f00a2 0xc0a000c0010012 0x7b4012800582a6 0x329466e8e5100d6)) (q (w 0x191444a85fd0132 0x2742f0875f0bba 0x47c23d85dd0c8a 0x40df820f0222) (w 0x10bc2c54009801a 0x51429486350a5a 0x1f1c0a68153065e 0xfb403581ed01a2)))) (q (q (q (w 0x32947008cdd1ca2 0x191444a85fd0132 0x1d7c44d86e90bba 0x1774322809d0bc2) (w 0x6fc08f820f0012 0x151400680010986 0x81c2ac8c2a8013 0xdc43e3832f00f6)) (q (w 0x179448584b907ca 0x130c04c843d01b6 0x444004800d0ebe 0x344c242400f8002) (w 0x1f1c1ab83390a7a 0x1ac4086883507da 0x1774322809d112a 0x3444d86e90042))) (q (q (w 0x26447e86050896 0x3c2f288130ebe 0x144400084c30012 0x3e00683cf0013) (w 0x17846528e4f1c01 0x1d94000875f00aa 0x43af8009001e 0x178c2ef84be8013)) (q (w 0x26004800f8002 0xce448e8a9b1d0d 0x33742f08812804b 0x26408f8d6d009a) (w 0x34000875f0986 0x260048019018a 0x64c1d680790bc9 0x20fc66e820f00d6)))))) (q (q (q (q (q (w 0x862013c11f1c1a 0x13ac74f84fd0ab2 0xdb40868681065e 0xdc444a86931026) (w 0x9c21e85e10972 0x24000811106ce 0x2ac2f24027801a 0x337410781ed029a)) (q (w 0x17743228939107e 0x242f0803f823e 0x2028c00d0002 0x104424240538726) (w 0xd5c19c80250a7a 0x22543588d1b0f8e 0xcc438f402587da 0x3f404b848b0a7a))) (q (q (w 0x20d41f68377004a 0x27444a86b10a22 0x1bd440c85dd0c8a 0x14400a875f11fa) (w 0x240068027007e 0x9e02888130002 0x36c11583b70689 0xfe2f18e0d1272)) (q (w 0x22c0ee83f90295 0x8ac72780251afe 0xddc2888e0d1272 0x1ac443a88f507da) (w 0x23f437a8819112a 0x54749803f0ebe 0x177432289710bc6 0x3401388f5009a)))) (q (q (q (w 0x72012c0090002 0x36c02686d706da 0x1d7c4678e0d194a 0x14c347890a803b) (w 0x940048001003a 0x5a4060401d801a 0x22c22582b30156 0x38044e3871d097e)) (q (w 0x4344678ca51272 0x9e3af88950d46 0x7401385e109bd 0x340008009004a) (w 0x7606d82c08013 0x1d5c19683fd1581 0x1eac2f240259c1a 0xe241c184fd004a))) (q (q (w 0x47068009003a 0x645988010804b 0x383406d802509f6 0x902012c0090002) (w 0x242c25c83710712 0x94004800d00a6 0x172c29f8c70804b 0x8c40fe89890356)) (q (w 0x13b42cc859f0b5a 0x23f437a84711856 0x1d7c1f687c7065e 0x35b41e0848a804f) (w 0x30aa01fc8950d62 0xfc062802709fa 0x2f5c3e3844b065e 0x383400484c30132))))) (q (q (q (q (w 0x1a8c70083ed1272 0x43af800d112a 0x449c8063004a 0xfb42f540278bca) (w 0x943af8dbd087a 0x15641de40518002 0x13b42cf8231040e 0x30ac27e88fd0dea)) (q (w 0x1f1c197803f018a 0x264006883507da 0x1784012875f0986 0x14e01380010012) (w 0x1d44119857b0475 0x15611c8117068a 0x43af832f0e3d 0x167c11888d480c3))) (q (q (w 0x52a034c4ed18e2 0x184034852b02c6 0x1bd41a282330356 0x14c02a83ed11fa) (w 0x1d7c012802700a2 0x9e02880d70002 0x3143e3832f007d 0x2426180190132)) (q (w 0x9470083ed004e 0x24e403180010ebe 0xfe00084bf0002 0x330c4bd805b0e7d) (w 0x35b401b803d03ce 0x21a40188099018a 0x196408684c30032 0x1d7c00680270bba)))) (q (q (q (w 0x14400080090bc2 0x83c0354019807e 0xcbc1e28037004f 0x81c0c9875f0e3e) (w 0x15408c821701ae 0xfc0288019001a 0x3c01280010012 0x12c417d88ec8003)) (q (w 0x32ac00d874c8013 0x6627b83fe801f 0x18741108c3d0211 0x53419784390d4a) (w 0x3427b8c7b1856 0x398200dc0290002 0x3a012cb791956 0x23ac3288c3d009a))) (q (q (w 0x3e45f820f0cd2 0x6ca018c4f701ed 0x2c14083808b018a 0x1340008033001a) (w 0xfe0008033001a 0x48418140519ad2 0x1d343038963045a 0x13466e88730f12)) (q (w 0x23ac3348041008e 0x32cc014820f117e 0x23ac439804280a7 0x21343cb87cd167a) (w 0x36ec41f880f0eba 0x10e659802900a6 0x97c2fd80e71241 0x186409981930376)))))))) (q (q (q (q (q (q (q (w 0x2c1466f8cd31046 0x83c2888001009a 0xa8c3de4053801a 0x14c51740558e9a) (w 0x32cc006804300aa 0x177c49c80010032 0x10c538801a8087 0x400c8cb31272)) (q (w 0x10e26e800c8037 0x2a9427540539026 0x4341c984b90866 0x178402980010286) (w 0x400c8cb30036 0x1345ea866c8037 0x1d3401287bc80c3 0x22fc334887300c2))) (q (q (w 0x3a449c800d0036 0x1fcc07440258002 0x9402a800d0002 0x211400540259272) (w 0xfc45e481550eb2 0x1aec334804d11d6 0x1d1a030cb0510e6 0x2e3e287c30016)) (q (w 0x19a435d897100c2 0x2c1430c887311fe 0x1d62030c04d11d6 0xe6006808f0072) (w 0x1d1c00384e11979 0x13400080390f86 0x1e2a2800d00c2 0x23c01cc23f0bb9)))) (q (q (q (w 0x1c3a687bd1016 0x94131800d0002 0x1ef2003c01b1272 0x34000806108de) (w 0x940218054804b 0x24e400380291966 0x178c38a40078036 0x3e0078b4f07e2)) (q (w 0x340078a07169d 0x235c2f18a54801f 0x3c3a687bd1956 0x3e00d8007001a) (w 0x6e569820500fd 0x1c00785e11aa1 0x297a003c0070396 0x94427b892705d2))) (q (q (w 0x64c220400f8002 0x4fc0a6830703de 0x90c16f80030282 0x142001c00d0002) (w 0x1a012c0071272 0x9c3ae404380a2 0x34019804d022e 0xe4c00084410326)) (q (w 0x1c01285e30086 0x9643780e8800f 0x1ef2013c7f10019 0x9c402874d060a) (w 0x2c0478760804f 0x1afc338864512e2 0x13444a85dd09ba 0x3410780e90bbe))))) (q (q (q (q (w 0x79444c400b8002 0x1d343de808f00fe 0x354400588070f12 0x83c10280e90bbe) (w 0x24e40068001004e 0x1ef402a846e8017 0x32cc006800109ba 0x24e400580278052)) (q (w 0x1dbc2f180e88017 0x340008b4f0546 0x9e013800b0fce 0x1b1c48e84f31d1d) (w 0xdd413980d10772 0x330c3a881531692 0x1a8c32c86db0216 0x24dc2a58d6d0d26))) (q (q (w 0x1d543ad88950bba 0x1346a88655022e 0x130c1388cb30bc2 0x9c00a875f0726) (w 0x2c00680070002 0xcc1cc800c8017 0x386c3a840278002 0x45c08883670eb6)) (q (w 0xcc00680270ebe 0x2c00880c50002 0x13dc13c4007800e 0x14fc600400b8002) (w 0x6b44fc814b0646 0x13dc50b84f704d6 0x9e00080308023 0x20f2018c2a30edd)))) (q (q (q (w 0x10e107878f0096 0x1561e8878900b1 0x34107801515a5 0x1dbc04981de80b3) (w 0x354402c80e880c3 0x400383b10066 0x177c2e0884280b3 0x840e440638002)) (q (w 0x1a644d85dd0dd2 0x1d44038c7fb1cad 0x11cc3a987550e86 0x1adc5938b47001a) (w 0x2a5c2258929006e 0x1f0403887c280eb 0x3403a87850f8a 0x2c9c5a383b10066))) (q (q (w 0x24a401b80010d6e 0x3a41078a970896 0x1c60008007001a 0x12a03ac4f71661) (w 0x83c02184510e86 0xa42888c2d13a2 0x4151846e8097 0x21c3a94079801a)) (q (w 0x1d4014804b00f2 0x3e2025c00d0002 0x1e7c502849d12ae 0xdb41ed827909da) (w 0x159c48d8767003a 0x1f0c3e5820f08a2 0x12c3e287470f9a 0x403a83b10066)))))) (q (q (q (q (q (w 0xcc0388cb3001a 0x12e00080070762 0x1d6c3ae856701c9 0x1ee00680790e86) (w 0x199a025c5e10095 0x11342b780470082 0x2894072889906b6 0x1d543a1875d0ea2)) (q (w 0x1e600680790ea6 0x1d1c3e089630f85 0xa4288814300f2 0xcc038804b1966) (w 0x12e00080070762 0x1ec02080810f99 0x1774322809d1132 0x1c40148cb30096))) (q (q (w 0x1c1d88033001a 0x12e2ef85110002 0x1c038c001015d 0x1f6000865e80f3) (w 0x4006803900f5 0x14bc16c802c80f7 0x276409e86fd0f86 0xa9417c8a4d169e)) (q (w 0x1845118a8b0dd2 0x1f243e585671136 0x1e143e287470f9a 0x1f40148cb300f6) (w 0xcc006807909f2 0x12c00080070762 0xe43ac402d8bbe 0xc6000800d0062)))) (q (q (q (w 0xa9417c815105e5 0x2a2c32280470082 0x177444c8a230ede 0x1e143e287470f92) (w 0xc6006820f0062 0x77a030c24f0b25 0xc43e6875d0546 0xbca03cc00d1966)) (q (w 0x1ee12f8cb70542 0x1d1c5a780a90ed5 0x11c010809d00f6 0x1a465e86e90c8a) (w 0x226c2ee876f1516 0x1c1d880330062 0x3a4006820f0002 0x1c1d8803300f2))) (q (q (w 0x177c016804b0002 0xafc0318058805b 0xc60008007005a 0xc4014830d0fa1) (w 0xec4019802d1aa2 0x290a018c001000e 0x22c5088a5b07ee 0x1dbc0748b431132)) (q (w 0x344748a970696 0x12e00083b10066 0x6c461589dd0025 0x41d88033001a) (w 0xa423787d08027 0x354400680310096 0x1c1d88033005a 0x17c44c40318002))))) (q (q (q (q (w 0x1f4400685dd15a6 0x12e00083b10066 0x8c3aa87430801 0x1f44000800d011e) (w 0x2a2410282090096 0xc46a8800d15a6 0x1c1d88033005a 0x6a003c26d0002)) (q (w 0x3442a879b197e 0x8fc405401b8002 0x3400085dd09ba 0x401c800c8047) (w 0xc600087ae805b 0x216c59e88831301 0x189201ccdbb1b52 0xfc427a81b9053e))) (q (q (w 0x2cf430b88c119be 0x1c5442680390132 0x46dd8797101e 0x12f42194039801a) (w 0x16605a80068097 0x8e01480990045 0x2c02c805f96a2 0x16600080af0bca)) (q (w 0x18e00380010651 0x2c03180230fa1 0x405780590bbe 0x3342011c00105e2) (w 0x400c4059805e 0x2740e1802e8033 0x23fc227844d0042 0xa8414f86e907ae)))) (q (q (q (w 0x2a2c44d871b0b06 0x18e04c85110ede 0x11341c58ab503b5 0x2264150829f089e) (w 0x3444d846f0b06 0x1e625180990002 0x18c4188797109a 0x640088029001a)) (q (w 0x18dc217407b8002 0x10407c84d10f7e 0xf6c1eb825f05f2 0x1dbc545806511fe) (w 0x226c38d8a25041e 0x1f143e087cd0946 0x1514006807b0f0a 0x400c80290a22))) (q (q (w 0x39405b806480f7 0x20dc3c7883f08de 0x64014807b0f86 0x8c000800d0a22) (w 0x259440b802e80cb 0x27401a828102aa 0x23fc150829f0042 0x2a2c2fe86690dd2)) (q (w 0x225444d871b0ede 0x4074800d0a8a 0x2a2c0628088805f 0x1f0c3e084a300de) (w 0x1c23580e9005e 0x3403280010046 0xbc032805e805f 0x216c40b8058806b))))))) (q (q (q (q (q (q (w 0xa7c4228793105a 0x17f433486e90542 0x225444d846f005a 0x16600680010132) (w 0x1041bf88e713fd 0xf5c034844d008e 0x1f341078a2507b6 0x1e143e287c30f82)) (q (w 0xa401a83b100b2 0x1940118545005e 0x264029402f801a 0x344748024806b) (w 0xbc43740258002 0x17c031884280bf 0xbc0128029001a 0xbc434802f0fa2))) (q (q (w 0x32fc66f8812804b 0x184016405f841e 0x217c3cd8843106a 0x1640144061801a) (w 0xbc01287d100c2 0x23da012c0230a8a 0x41288007013e 0x177c012c0250bca)) (q (w 0x16626e8812805f 0x3400c80290132 0x6601787d1005e 0x13dc00c8af30025) (w 0x182009c0250002 0x4c01187d10a8a 0xb442f4019805e 0xa43e880238132)))) (q (q (q (w 0xbc009801900c3 0x6b42bb8d788027 0xaac1748c71039a 0x19a4001829d055e) (w 0x13430c887311fe 0xcc003800d007e 0x4c0128001001e 0xe2007c5e10007)) (q (w 0x4e04c800d00be 0x1d45a7800f0069 0x401880290bc6 0x119424f40198006) (w 0x178c0094025800e 0x9401480af169e 0xc2a280010032 0x178c3fb4013801e))) (q (q (w 0x660078003001a 0x2ce2012ccbf1175 0x11940008007080a 0xc6001802f800e) (w 0x107401b805b0991 0x464523820f004a 0x4ac33281b10a1a 0xa404c8143000e)) (q (w 0x1cfa01ac00d0002 0xd44da8025007a 0x640008143001a 0x264001800f0026) (w 0xc2f180310052 0xe0288003169e 0x3e34f89bf00d9 0x42009c5df0159))))) (q (q (q (q (w 0x64c13440118002 0x346b6806b018a 0x1eb200cc00109ee 0x2a4c196836d0262) (w 0x6401b80ff116a 0x24dc49280110f56 0x6fc005820f1c02 0x1d7c04c8015001a)) (q (w 0x427b80030986 0x3a005c0270bbe 0xcdc0f6863f0bf2 0x343af8ca519ba) (w 0x12a4297822e801f 0x12242eb89d9094e 0xa8414f830b0076 0x10407f81931986))) (q (q (w 0x1ac448a86e90bf2 0x226c47e8911009e 0x1c47008895126e 0x1514000820f001e) (w 0x20dc261875f0132 0x233c08f8bc90f1e 0x4c00680030016 0xc08f88430006)) (q (w 0x3e04f80068017 0x21f414a824502fd 0x94422081ad001e 0x2a008c0070002) (w 0xc1c980110bc2 0x43402586b48027 0xe4c00380110016 0x50c42f40158006)))) (q (q (q (w 0x2c00980150033 0xc00083930022 0x23f40338910804b 0x204c0aa875f009a) (w 0x130c009800d004a 0x9600183930022 0x16a00cc0010031 0x330c32b830f1ba6)) (q (w 0x640aa88fd0bf2 0x130c0068015004a 0x434008800b0ebe 0x4c00380030726) (w 0x44dd86608007 0xdc0ad400b81b6 0x34dc6d988ec8023 0x3c407483d1101a))) (q (q (w 0x4e00680070002 0x21ec51380631a6d 0x19a4023846303ca 0x137444d85dd1132) (w 0x400980290132 0x39441f4013801a 0x4c00ac78f15b2 0x4e2ef8511001a)) (q (w 0xd040f282010d09 0x1f1c010809d08c6 0xc2437488ff008e 0x113c22682a1003e) (w 0x226c38d85dd1132 0x13744ae846f127a 0x384288847b0002 0x20fa00cc00d01b6)))))) (q (q (q (q (q (w 0x144400680190086 0xa400080db0686 0x2e2ef80130016 0x19a442d8eab19a1) (w 0xa404c889b005a 0x2c00684f900fa 0x2164022885a8027 0x36c1a1802d0f26)) (q (w 0x2c000800d0026 0x42005c0030bbe 0x29ba008c0070002 0x7241b682790dc2) (w 0x1d9c5b58011003a 0x1f3410785670012 0x400687cb0f8a 0x14c42c840098bbe))) (q (q (w 0x1ba41ed89d901f2 0x1f342b384171136 0x1f2c3e187c50f0a 0x43e4800d0006) (w 0x2c3e180090bbe 0x83c02a40098006 0x400380f101d2 0x2812005c00d0a22)) (q (w 0x13cc417883106fa 0x4f4364868b102e 0x79443d82f9149a 0x104010809d08c6) (w 0x1ba447f85fd008e 0x2264150829f0db6 0x1c6c44a85dd09ba 0x26423789371136)))) (q (q (q (w 0x1444000800b0052 0x3400a8003001a 0x177c28880090006 0x1240aa82f28017) (w 0x23fc0238021013a 0x1a4150829f0dd2 0x1dbc545889b0e36 0x3a4008c00d041e)) (q (w 0xb442d40138002 0x4c01480990022 0x2e2ef80030016 0x1f2c3c280450f99) (w 0x177c288800d0006 0x14bc44d80f88023 0x83c251856701f6 0x1f043e280010f9a))) (q (q (w 0x442ef87c9001a 0x2400587c30f96 0x28430440098006 0x112c1cc80768017) (w 0xd0c26380c501b6 0x2400080590116 0x14e454b4011801a 0xbf2008c0070022)) (q (w 0x2a0c0d88407081e 0x226401b80530002 0x2400880290132 0x2fa008c0090fa2) (w 0x22c4328813009a 0x44004800d00b2 0x4003800b0006 0x4cc42a80788017))))) (q (q (q (q (w 0x42ee8463106a 0x26444c80470132 0x26402c8843001a 0x24006800b0052) (w 0x2e00487d10022 0x13e4000865f00c1 0x46004800b0006 0x164c5b882a100e5)) (q (w 0x1e7400d802d0106 0x1e6c4218865106a 0x226c334885510be 0xa4006871b11fe) (w 0x4449b89150046 0x1f44004800b0006 0x12004c0510012 0x394403581ed033e))) (q (q (w 0x1e3c04c8ca519ba 0x17f438d88ff023e 0xdaa002c75f112a 0xeec0cc8777002e) (w 0x1400e815b0706 0x2b41d4820f0a5a 0x38446d80070bbe 0xe4c08f889b0dd2)) (q (w 0x130c0018d7f0002 0x1623d800d0012 0x169c2ef85ad0c4d 0x227c66182310616) (w 0x26400284f91792 0x23f42fc889b0e0e 0xc0068001023e 0x16004875f0986)))) (q (q (q (w 0xf2c340819f1239 0x32946588d5d1692 0x1a443c788371afe 0x2b4700875f0e36) (w 0x7d425388768017 0x153c747819307c2 0x5341c581ec8023 0x13b427985270d8e)) (q (w 0x23fc000800d0022 0x35c0d885110e36 0x14b41ae800b0762 0x2b456c83a9041e) (w 0x20dc46d80570bbe 0x35fc44d86e90f1e 0xe4c08f89370db6 0x3804001800d0002))) (q (q (w 0xfba002c009000a 0x20c66182590542 0x144678bc9113e 0x23f438d85f911fe) (w 0x26408f88370f1e 0x130c001800d1afe 0x12fc00080090ebe 0x3c43e40058012)) (q (w 0x400681ef029a 0x2e38d88ff0326 0x140198441009a 0x400680090726) (w 0xd7a004c5e1000b 0x159c015400f818a 0x2cf40298869018a 0x22542fe80990cee))))))))) (q (q (q (w 0xc00285e310ca 0xbc0148005169e 0x48a008c009000a 0x2194150829f02a6) (w 0x83c70981eb03da 0x1c6c47f86690232 0x178c44d86e90042 0x130c0048003001a)) (q (w 0x3141f980050022 0x26447e85f91ada 0x17400884c30ebe 0x35b2009c00d0012) (w 0x4c02d8037001e 0x130c04c8003001a 0x4408683930ebe 0x1cfc0008005000e))) (q (w 0xe00880090236 0x2c001400580a2 0x13400283930882 0x40018033001a) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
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
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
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
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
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
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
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
  intro h15 h31 h32 h40 h55 h59 h60 h61 h62 h67 h69 h73 h79 h95 h96 h126 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2563619 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4103,(R u1 Z8 1),(R u1 Z8 1)⟩,(R (R Z1181 u95 95) u119 119),Z2102,Z3341⟩,⟨(R u73 Z488 73),Z1349,Z2285,Z3642⟩,⟨(R u15 Z729 15),(R (R Z1548 u96 96) u126 126),(R u34 (R u18 Z2551 18) 34),Z3861⟩,⟨(R u82 Z999 82),Z1877,Z2859,(R Z3959 u60 60)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4120,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1212,(R u98 Z2154 98),Z3489⟩,⟨(R u73 Z542 73),(R u32 Z1399 32),Z2331,Z3721⟩,⟨(R u32 Z793 32),(R u34 (R Z1729 u2 2) 34),Z2630,Z3895⟩,⟨Z1043,(R u34 Z1922 34),Z2946,Z4020⟩⟩,⟨⟨⟨(R u15 Z314 15),Z4138,(R u15 Z314 15),(R u15 Z314 15)⟩,Z1262,(R (R Z2217 u111 111) u123 123),Z3540⟩,⟨Z616,Z1453,Z2370,Z3763⟩,⟨(R u82 Z907 82),Z1769,Z2696,Z3918⟩,⟨(R u18 Z1088 18),(R (R Z2007 u104 104) u119 119),(R u128 Z3110 128),Z4040⟩⟩,⟨⟨⟨(R Z401 u104 104),Z4158,(R Z401 u104 104),(R Z401 u104 104)⟩,(R u18 Z1302 18),Z2254,Z3594⟩,⟨Z671,(R Z1498 u125 125),(R u40 Z2446 40),Z3809⟩,⟨Z950,(R u98 Z1828 98),(R (R Z2750 u119 119) u125 125),(R Z3938 u60 60)⟩,⟨Z1130,(R u40 Z2033 40),(R u128 (R u127 Z3296 127) 128),Z4059⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4107,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u32 Z1187 32),Z2117,Z3445⟩,⟨Z498,(R (R Z1366 u31 31) u59 59),(R Z2300 u61 61),Z3665⟩,⟨(R (R u15 Z749 15) u31 31),(R u32 Z1617 32),(R u98 (R u82 Z2577 82) 98),Z3874⟩,⟨(R u82 Z1009 82),Z1892,(R u40 Z2878 40),Z3993⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4125,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1224,Z2166,Z3496⟩,⟨Z575,(R Z1418 u60 60),(R u62 Z2337 62),Z3732⟩,⟨Z818,(R u98 Z1740 98),(R (R Z2645 u119 119) u123 123),Z3904⟩,⟨Z1051,(R u98 Z1938 98),(R (R Z2961 u123 123) u125 125),Z4025⟩⟩,⟨⟨⟨(R u15 Z318 15),Z4143,(R u15 Z318 15),(R u15 Z318 15)⟩,Z1268,(R (R Z2222 u111 111) u123 123),Z3553⟩,⟨(R u15 Z621 15),(R (R Z1469 u31 31) u61 61),(R Z2380 u126 126),Z3774⟩,⟨(R u82 Z914 82),Z1780,Z2707,Z3924⟩,⟨(R u82 Z1103 82),(R u40 Z2013 40),Z3117,Z4044⟩⟩,⟨⟨⟨(R u73 (R u65 Z434 65) 73),(R Z4163 u60 60),(R u73 (R u65 Z434 65) 73),(R u73 (R u65 Z434 65) 73)⟩,(R u82 Z1316 82),Z2258,Z3614⟩,⟨Z707,(R u32 Z1502 32),(R u128 Z2473 128),Z3826⟩,⟨(R (R Z966 u67 67) u81 81),(R u98 Z1841 98),Z2757,Z3945⟩,⟨(R (R Z1151 u31 31) u55 55),Z2067,Z3318,(R Z4063 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4111,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1192,(R u34 Z2128 34),Z3456⟩,⟨(R u15 Z519 15),(R Z1388 u95 95),(R (R Z2323 u111 111) u125 125),Z3684⟩,⟨(R u32 (R u15 Z780 15) 32),(R (R u32 (R Z1628 u31 31) 32) u64 64),Z2594,Z3879⟩,⟨Z1021,(R (R Z1904 u69 69) u97 97),Z2912,Z4002⟩⟩,⟨⟨⟨Z288,Z4129,Z288,Z288⟩,Z1235,Z2179,Z3517⟩,⟨Z600,Z1429,(R u62 Z2345 62),Z3739⟩,⟨(R (R Z828 u79 79) u96 96),Z1751,Z2654,Z3909⟩,⟨(R (R Z1070 u69 69) u81 81),Z1958,(R u62 Z2972 62),Z4029⟩⟩,⟨⟨⟨Z336,Z4147,Z336,Z336⟩,(R u73 Z1277 73),Z2230,Z3572⟩,⟨(R u15 Z633 15),Z1478,(R u63 (R u15 Z2392 15) 63),Z3793⟩,⟨Z924,(R (R Z1796 u67 67) u97 97),(R (R Z2724 u55 55) u61 61),Z3930⟩,⟨(R u82 Z1113 82),(R u40 Z2019 40),(R u62 Z3196 62),(R Z4048 u60 60)⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),(R u82 Z1328 82),Z2267,Z3619⟩,⟨Z718,(R u62 Z1509 62),Z2511,Z3831⟩,⟨(R u18 Z972 18),Z1855,(R u62 Z2768 62),Z3951⟩,⟨Z1156,(R Z2088 u9 9),Z3324,Z4085⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4116,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u32 Z1200 32),(R u34 Z2137 34),Z3464⟩,⟨(R u15 Z531 15),(R (R Z1392 u95 95) u123 123),(R Z2327 u125 125),Z3697⟩,⟨(R u15 Z784 15),(R u34 (R u1 Z1663 1) 34),(R (R Z2619 u55 55) u59 59),Z3883⟩,⟨Z1032,(R u34 Z1911 34),(R (R Z2933 u59 59) u61 61),Z4011⟩⟩,⟨⟨⟨(R u15 Z302 15),Z4134,(R u15 Z302 15),(R u15 Z302 15)⟩,Z1248,(R Z2195 u59 59),Z3531⟩,⟨Z612,(R Z1442 u96 96),Z2359,Z3756⟩,⟨(R u18 (R u1 Z840 1) 18),Z1764,Z2679,Z3913⟩,⟨(R u18 Z1077 18),(R Z1984 u55 55),Z3007,Z4034⟩⟩,⟨⟨⟨Z380,Z4153,Z380,Z380⟩,(R u18 Z1290 18),(R Z2249 u60 60),Z3579⟩,⟨(R u73 Z651 73),(R Z1494 u95 95),(R u63 Z2399 63),Z3801⟩,⟨Z937,(R u34 Z1802 34),Z2745,Z3934⟩,⟨(R u82 Z1120 82),(R u40 Z2026 40),(R (R u62 (R Z3200 u61 61) 62) u64 64),Z4055⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),Z1337,Z2275,Z3635⟩,⟨Z722,(R u62 (R u32 Z1515 32) 62),(R (R Z2537 u81 81) u97 97),Z3847⟩,⟨(R u18 Z983 18),Z1868,Z2789,Z3955⟩,⟨(R Z1176 u95 95),(R u73 Z2094 73),Z3333,Z4093⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4104,(R u1 Z14 1),(R u1 Z14 1)⟩,Z1182,(R u73 Z2103 73),Z3385⟩,⟨(R u73 Z489 73),Z1355,Z2294,Z3644⟩,⟨(R u15 Z735 15),(R (R Z1549 u96 96) u126 126),(R u34 (R u18 Z2557 18) 34),Z3866⟩,⟨(R u82 Z1000 82),Z1880,(R u40 Z2871 40),Z3981⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4121,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1214,(R u98 Z2157 98),Z3491⟩,⟨Z548,(R u32 Z1400 32),(R u62 Z2332 62),Z3722⟩,⟨(R u32 Z796 32),(R u98 Z1735 98),Z2636,Z3896⟩,⟨Z1044,(R u34 Z1924 34),Z2958,Z4022⟩⟩,⟨⟨⟨(R u15 Z315 15),(R Z4139 u60 60),(R u15 Z315 15),(R u15 Z315 15)⟩,(R u73 Z1264 73),(R Z2218 u111 111),Z3542⟩,⟨Z617,Z1455,(R Z2376 u126 126),Z3764⟩,⟨(R u82 Z909 82),Z1770,Z2699,Z3920⟩,⟨(R u18 Z1089 18),(R (R (R Z2008 u104 104) u111 111) u119 119),(R u128 Z3114 128),Z4041⟩⟩,⟨⟨⟨(R Z403 u104 104),Z4159,(R Z403 u104 104),(R Z403 u104 104)⟩,(R u18 Z1303 18),Z2255,Z3595⟩,⟨Z694,(R (R Z1499 u95 95) u125 125),(R u40 Z2450 40),Z3813⟩,⟨Z952,(R u98 Z1829 98),(R (R Z2752 u119 119) u125 125),Z3941⟩,⟨Z1132,(R u40 Z2034 40),(R u128 (R u127 Z3298 127) 128),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4108,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1189,(R u34 Z2119 34),Z3447⟩,⟨Z512,(R (R Z1367 u31 31) u59 59),(R Z2302 u61 61),Z3670⟩,⟨(R (R u15 Z750 15) u31 31),(R u32 Z1618 32),(R u98 (R u82 Z2583 82) 98),Z3875⟩,⟨(R u82 Z1010 82),(R (R Z1900 u69 69) u97 97),(R (R Z2881 u55 55) u64 64),Z3995⟩⟩,⟨⟨⟨Z249,Z4126,Z249,Z249⟩,Z1227,Z2170,Z3498⟩,⟨Z588,Z1423,(R u62 Z2339 62),Z3733⟩,⟨Z821,(R u98 Z1742 98),(R (R Z2646 u119 119) u123 123),Z3906⟩,⟨Z1053,(R u98 Z1948 98),(R (R Z2964 u123 123) u125 125),Z4026⟩⟩,⟨⟨⟨Z319,Z4144,Z319,Z319⟩,(R u73 Z1271 73),Z2223,Z3559⟩,⟨(R u15 Z622 15),(R (R Z1470 u31 31) u61 61),(R Z2381 u126 126),Z3784⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z1789,Z2719,Z3926⟩,⟨(R u82 Z1107 82),(R u40 Z2014 40),(R Z3121 u123 123),Z4045⟩⟩,⟨⟨⟨(R u73 (R u65 Z437 65) 73),(R Z4165 u60 60),(R u73 (R u65 Z437 65) 73),(R u73 (R u65 Z437 65) 73)⟩,(R u82 Z1319 82),Z2259,Z3615⟩,⟨Z713,(R u32 Z1503 32),(R (R Z2483 u104 104) u111 111),Z3827⟩,⟨(R (R Z967 u67 67) u81 81),(R Z1850 u104 104),(R u62 Z2761 62),Z3947⟩,⟨(R (R Z1153 u31 31) u55 55),Z2070,Z3319,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R Z4112 u60 60),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u32 Z1196 32),(R u34 Z2131 34),Z3460⟩,⟨Z522,(R (R Z1389 u95 95) u123 123),(R Z2324 u111 111),Z3686⟩,⟨(R u15 Z781 15),(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2598,Z3880⟩,⟨Z1023,Z1905,Z2921,Z4005⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4130,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1236,Z2185,Z3521⟩,⟨Z606,Z1430,Z2351,Z3741⟩,⟨(R u18 (R u1 Z833 1) 18),Z1754,(R Z2671 u60 60),Z3910⟩,⟨(R (R Z1072 u69 69) u81 81),(R u40 Z1962 40),(R Z2989 u60 60),Z4030⟩⟩,⟨⟨⟨(R (R (R Z347 u67 67) u69 69) u79 79),Z4148,(R (R (R Z347 u67 67) u69 69) u79 79),(R (R (R Z347 u67 67) u69 69) u79 79)⟩,(R u73 Z1280 73),Z2236,Z3574⟩,⟨(R u15 Z634 15),Z1479,(R u63 Z2394 63),Z3794⟩,⟨Z934,Z1799,(R (R Z2726 u55 55) u61 61),Z3931⟩,⟨(R u82 Z1114 82),(R u40 Z2020 40),(R u62 Z3197 62),Z4051⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),(R u82 Z1329 82),Z2268,Z3620⟩,⟨Z719,(R u62 Z1510 62),Z2512,Z3835⟩,⟨(R u18 Z974 18),Z1860,Z2776,Z3952⟩,⟨Z1158,(R Z2089 u9 9),Z3325,Z4087⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4117,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R u32 Z1202 32),(R u98 Z2145 98),Z3465⟩,⟨Z532,(R (R Z1393 u95 95) u123 123),(R (R Z2328 u111 111) u125 125),Z3706⟩,⟨(R u32 (R u15 Z785 15) 32),(R u34 (R u1 Z1666 1) 34),(R (R Z2620 u55 55) u59 59),Z3884⟩,⟨Z1037,(R u40 (R u34 Z1916 34) 40),(R (R Z2934 u59 59) u61 61),(R Z4013 u60 60)⟩⟩,⟨⟨⟨(R u15 Z305 15),Z4135,(R u15 Z305 15),(R u15 Z305 15)⟩,(R Z1256 u9 9),(R Z2196 u59 59),Z3536⟩,⟨Z613,(R Z1446 u96 96),Z2362,Z3758⟩,⟨(R u18 Z890 18),Z1765,Z2680,Z3914⟩,⟨(R u18 Z1081 18),Z1997,(R Z3016 u126 126),Z4036⟩⟩,⟨⟨⟨Z382,Z4154,Z382,Z382⟩,(R u18 Z1293 18),Z2250,Z3582⟩,⟨Z654,(R (R Z1495 u95 95) u125 125),(R u63 (R u15 Z2401 15) 63),Z3803⟩,⟨Z940,(R u40 (R u34 Z1810 34) 40),(R (R Z2747 u119 119) u125 125),Z3935⟩,⟨(R u82 Z1121 82),(R u40 Z2028 40),(R (R u62 (R Z3201 u61 61) 62) u64 64),Z4056⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),Z1341,Z2276,Z3637⟩,⟨Z723,(R u62 (R u32 Z1516 32) 62),(R (R Z2538 u81 81) u97 97),Z3848⟩,⟨(R u18 Z985 18),Z1872,(R Z2801 u126 126),Z3956⟩,⟨(R (R Z1177 u95 95) u119 119),Z2096,Z3335,Z4095⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),Z4105,(R (R (R u1 Z18 1) u2 2) u9 9),(R (R (R u1 Z18 1) u2 2) u9 9)⟩,(R u32 Z1184 32),(R u73 Z2106 73),Z3424⟩,⟨(R u73 Z491 73),(R (R Z1363 u31 31) u59 59),(R Z2297 u61 61),Z3651⟩,⟨(R (R u15 Z747 15) u31 31),(R (R Z1550 u96 96) u126 126),(R u34 (R u18 Z2560 18) 34),Z3868⟩,⟨(R u82 Z1007 82),Z1881,Z2872,Z3983⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4122 u60 60),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1215,(R u98 Z2160 98),Z3493⟩,⟨(R u73 Z554 73),(R u32 Z1406 32),Z2333,Z3724⟩,⟨Z814,(R u98 Z1736 98),(R (R Z2641 u119 119) u123 123),Z3901⟩,⟨Z1046,(R u98 Z1936 98),(R (R Z2959 u123 123) u125 125),Z4023⟩⟩,⟨⟨⟨Z316,Z4141,Z316,Z316⟩,Z1265,(R (R Z2219 u111 111) u123 123),Z3543⟩,⟨Z618,Z1464,(R Z2378 u126 126),Z3765⟩,⟨(R u82 Z910 82),Z1777,Z2700,Z3922⟩,⟨(R u18 Z1094 18),(R (R (R Z2009 u104 104) u111 111) u119 119),(R u128 Z3115 128),Z4042⟩⟩,⟨⟨⟨(R Z404 u104 104),(R Z4160 u60 60),(R Z404 u104 104),(R Z404 u104 104)⟩,(R u18 Z1305 18),Z2256,Z3596⟩,⟨Z695,Z1500,(R u40 Z2453 40),Z3816⟩,⟨Z961,(R u98 Z1839 98),Z2753,Z3943⟩,⟨Z1135,Z2064,(R u128 (R (R Z3316 u96 96) u126 126) 128),Z4061⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4109,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u32 Z1190 32),(R u34 Z2122 34),Z3449⟩,⟨(R u15 Z517 15),Z1370,Z2307,Z3680⟩,⟨Z777,(R u32 Z1620 32),(R u98 (R u82 Z2586 82) 98),Z3877⟩,⟨(R u82 Z1011 82),(R (R Z1901 u69 69) u97 97),(R u128 Z2903 128),Z3997⟩⟩,⟨⟨⟨Z261,Z4127,Z261,Z261⟩,(R Z1230 u96 96),Z2172,Z3500⟩,⟨Z590,Z1424,(R u62 Z2341 62),Z3735⟩,⟨(R (R Z826 u79 79) u96 96),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2647,Z3907⟩,⟨Z1058,(R u98 Z1950 98),Z2965,Z4027⟩⟩,⟨⟨⟨(R u15 Z320 15),Z4145,(R u15 Z320 15),(R u15 Z320 15)⟩,(R u73 Z1273 73),Z2224,Z3560⟩,⟨Z628,(R (R Z1471 u31 31) u61 61),(R u63 Z2385 63),Z3787⟩,⟨Z917,(R (R Z1794 u67 67) u97 97),(R (R Z2721 u55 55) u61 61),Z3928⟩,⟨(R u82 Z1108 82),(R u40 Z2016 40),(R u62 Z3194 62),Z4046⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),(R u82 Z1323 82),Z2262,Z3617⟩,⟨Z715,(R u62 (R u32 Z1504 32) 62),Z2488,Z3829⟩,⟨Z970,Z1852,(R u62 Z2762 62),Z3949⟩,⟨(R (R Z1154 u31 31) u55 55),Z2076,Z3321,Z4081⟩⟩⟩,⟨⟨⟨⟨Z184,Z4114,Z184,Z184⟩,(R u32 Z1197 32),(R u34 Z2132 34),Z3462⟩,⟨(R u15 Z529 15),(R (R Z1390 u95 95) u123 123),(R (R Z2325 u111 111) u125 125),Z3688⟩,⟨(R u15 Z782 15),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R Z2615 u55 55) u59 59),Z3881⟩,⟨Z1025,(R u40 (R u34 Z1906 34) 40),Z2922,Z4007⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R Z4131 u60 60),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1239,(R Z2191 u59 59),Z3524⟩,⟨Z607,Z1436,Z2356,Z3745⟩,⟨(R u18 (R u1 Z836 1) 18),Z1756,(R Z2673 u60 60),Z3911⟩,⟨(R (R Z1074 u69 69) u81 81),(R u40 Z1965 40),Z2994,Z4031⟩⟩,⟨⟨⟨(R (R (R Z348 u67 67) u69 69) u79 79),(R Z4149 u60 60),(R (R (R Z348 u67 67) u69 69) u79 79),(R (R (R Z348 u67 67) u69 69) u79 79)⟩,(R Z1283 u81 81),Z2241,Z3575⟩,⟨(R Z643 u9 9),Z1481,(R u63 Z2396 63),Z3799⟩,⟨Z935,(R u40 (R u34 Z1800 34) 40),Z2732,Z3932⟩,⟨(R u82 Z1115 82),(R u40 Z2021 40),(R (R u62 (R Z3198 u61 61) 62) u64 64),Z4053⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),(R u82 Z1331 82),Z2269,Z3632⟩,⟨Z720,(R u62 (R u32 Z1513 32) 62),Z2513,Z3837⟩,⟨(R u18 Z981 18),Z1866,Z2782,Z3953⟩,⟨Z1161,Z2091,Z3327,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u1 Z195 1),Z4118,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1205,(R u98 Z2148 98),Z3467⟩,⟨(R Z536 u9 9),Z1394,Z2329,Z3718⟩,⟨(R u15 Z786 15),(R u34 (R u1 Z1668 1) 34),Z2623,Z3885⟩,⟨Z1038,(R u40 (R u34 Z1917 34) 40),(R (R Z2935 u59 59) u61 61),Z4017⟩⟩,⟨⟨⟨(R u15 Z308 15),Z4136,(R u15 Z308 15),(R u15 Z308 15)⟩,(R Z1259 u9 9),Z2198,Z3538⟩,⟨Z614,Z1447,Z2364,Z3759⟩,⟨(R u18 (R Z900 u2 2) 18),Z1766,Z2681,Z3915⟩,⟨(R u18 Z1083 18),(R (R (R Z2005 u104 104) u111 111) u119 119),(R Z3017 u126 126),Z4038⟩⟩,⟨⟨⟨Z384,Z4155,Z384,Z384⟩,(R u18 Z1297 18),Z2252,Z3589⟩,⟨(R u73 Z663 73),(R (R Z1496 u95 95) u125 125),(R u63 (R u15 Z2402 15) 63),Z3805⟩,⟨Z941,(R u40 (R u34 Z1811 34) 40),(R (R Z2748 u119 119) u125 125),Z3936⟩,⟨Z1126,(R u40 Z2029 40),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4057⟩⟩,⟨⟨(R u73 Z455 73),Z1343,Z2281,Z3639⟩,⟨(R u15 Z725 15),Z1532,(R (R Z2539 u81 81) u97 97),Z3849⟩,⟨(R u82 Z997 82),Z1874,(R Z2804 u126 126),Z3957⟩,⟨(R (R Z1179 u95 95) u119 119),(R u73 Z2097 73),Z3337,Z4097⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z89 1),Z4106,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1186,(R u73 Z2109 73),Z3439⟩,⟨Z497,(R (R Z1364 u31 31) u59 59),(R Z2299 u61 61),Z3661⟩,⟨(R (R u15 Z748 15) u31 31),(R (R Z1552 u96 96) u126 126),(R u34 (R u18 Z2561 18) 34),Z3873⟩,⟨(R u82 Z1008 82),Z1886,(R u40 Z2875 40),Z3985⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4124,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1218,(R u98 Z2161 98),Z3495⟩,⟨Z565,(R u32 Z1411 32),(R u62 Z2335 62),Z3726⟩,⟨Z816,(R u98 Z1739 98),(R (R Z2642 u119 119) u123 123),Z3902⟩,⟨Z1048,(R u98 Z1937 98),(R (R Z2960 u123 123) u125 125),Z4024⟩⟩,⟨⟨⟨(R u15 Z317 15),Z4142,(R u15 Z317 15),(R u15 Z317 15)⟩,(R u73 Z1267 73),(R (R Z2221 u111 111) u123 123),Z3546⟩,⟨(R u15 Z620 15),(R Z1468 u31 31),(R Z2379 u126 126),Z3773⟩,⟨(R u82 Z912 82),Z1778,Z2706,Z3923⟩,⟨Z1100,(R (R Z2010 u111 111) u119 119),(R u128 Z3116 128),Z4043⟩⟩,⟨⟨⟨(R Z405 u104 104),Z4162,(R Z405 u104 104),(R Z405 u104 104)⟩,(R u18 Z1306 18),Z2257,Z3613⟩,⟨Z706,(R u32 Z1501 32),(R Z2458 u64 64),Z3823⟩,⟨(R (R Z964 u67 67) u81 81),(R u98 Z1840 98),(R u62 Z2755 62),Z3944⟩,⟨Z1141,Z2065,Z3317,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4110,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u32 Z1191 32),(R u34 Z2125 34),Z3452⟩,⟨(R u15 Z518 15),Z1375,Z2311,Z3683⟩,⟨(R u15 Z778 15),(R u32 Z1623 32),(R u98 (R u82 Z2587 82) 98),Z3878⟩,⟨(R u82 Z1012 82),(R (R Z1903 u69 69) u97 97),(R (R Z2908 u104 104) u119 119),Z3999⟩⟩,⟨⟨⟨Z287,Z4128,Z287,Z287⟩,(R Z1234 u96 96),Z2174,Z3505⟩,⟨Z599,Z1428,(R u62 Z2343 62),Z3738⟩,⟨(R (R Z827 u79 79) u96 96),Z1746,Z2653,Z3908⟩,⟨Z1064,(R Z1955 u104 104),(R u62 Z2971 62),Z4028⟩⟩,⟨⟨⟨Z323,Z4146,Z323,Z323⟩,Z1274,Z2228,Z3561⟩,⟨(R u15 Z632 15),(R (R Z1473 u31 31) u61 61),(R u63 Z2388 63),Z3789⟩,⟨Z922,(R (R Z1795 u67 67) u97 97),(R (R Z2722 u55 55) u61 61),Z3929⟩,⟨(R u82 Z1109 82),(R u40 Z2017 40),(R u62 Z3195 62),Z4047⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),(R u82 Z1325 82),Z2265,Z3618⟩,⟨Z717,(R u62 Z1507 62),Z2499,Z3830⟩,⟨(R u18 Z971 18),Z1854,(R u62 Z2767 62),Z3950⟩,⟨(R (R Z1155 u31 31) u55 55),(R Z2086 u9 9),Z3323,Z4083⟩⟩⟩,⟨⟨⟨⟨Z185,Z4115,Z185,Z185⟩,(R u32 Z1199 32),(R u34 Z2134 34),Z3463⟩,⟨(R u15 Z530 15),(R Z1391 u123 123),(R (R Z2326 u111 111) u125 125),Z3691⟩,⟨(R u32 (R u15 Z783 15) 32),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R Z2616 u55 55) u59 59),Z3882⟩,⟨Z1027,(R u34 Z1910 34),Z2932,Z4009⟩⟩,⟨⟨⟨Z300,Z4133,Z300,Z300⟩,Z1242,(R Z2193 u59 59),Z3525⟩,⟨Z611,Z1440,Z2357,Z3749⟩,⟨(R u18 (R u1 Z838 1) 18),Z1763,Z2678,Z3912⟩,⟨Z1076,Z1971,Z2995,(R Z4032 u60 60)⟩⟩,⟨⟨⟨Z353,(R Z4150 u60 60),Z353,Z353⟩,Z1288,(R Z2247 u60 60),Z3578⟩,⟨(R u73 Z650 73),Z1490,(R u63 (R u15 Z2398 15) 63),Z3800⟩,⟨Z936,(R u34 Z1801 34),Z2736,Z3933⟩,⟨(R u82 Z1119 82),(R u40 Z2025 40),(R (R u62 (R Z3199 u61 61) 62) u64 64),Z4054⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),(R u82 Z1332 82),Z2273,Z3633⟩,⟨Z721,(R u32 Z1514 32),Z2525,Z3841⟩,⟨(R u18 Z982 18),Z1867,Z2783,Z3954⟩,⟨Z1167,Z2093,Z3328,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u1 Z205 1),Z4119,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1211,(R u98 Z2151 98),Z3488⟩,⟨(R u73 Z541 73),(R u32 Z1395 32),Z2330,Z3719⟩,⟨(R u32 (R u15 Z787 15) 32),(R u34 (R u1 Z1669 1) 34),Z2624,Z3886⟩,⟨Z1039,(R u40 (R u34 Z1918 34) 40),(R (R Z2938 u59 59) u61 61),Z4018⟩⟩,⟨⟨⟨(R u15 Z309 15),Z4137,(R u15 Z309 15),(R u15 Z309 15)⟩,(R Z1260 u9 9),Z2211,Z3539⟩,⟨Z615,Z1452,Z2368,Z3762⟩,⟨(R u82 Z906 82),Z1768,Z2682,(R Z3916 u60 60)⟩,⟨(R u18 Z1087 18),(R (R Z2006 u104 104) u111 111),(R u128 Z3109 128),Z4039⟩⟩,⟨⟨⟨Z385,(R Z4156 u60 60),Z385,Z385⟩,(R u18 Z1299 18),Z2253,Z3591⟩,⟨(R (R Z668 u69 69) u79 79),(R (R Z1497 u95 95) u125 125),Z2435,Z3806⟩,⟨Z948,(R u98 Z1827 98),(R Z2749 u119 119),Z3937⟩,⟨Z1129,(R u40 Z2031 40),(R u128 (R u127 Z3295 127) 128),Z4058⟩⟩,⟨⟨(R u73 Z486 73),Z1344,Z2283,Z3641⟩,⟨(R u15 Z726 15),Z1534,Z2541,Z3854⟩,⟨(R u82 Z998 82),Z1875,(R Z2805 u126 126),Z3958⟩,⟨(R (R Z1180 u95 95) u119 119),(R u73 Z2100 73),Z3339,(R Z4099 u60 60)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
