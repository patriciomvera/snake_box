import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s2569631 : Store4 := (node (node (node (node (node (lf 155659) (lf 7315628109) (lf 3539287) (lf 155659)) (node (lf 100615582834823) (lf 119311441666201) (lf 131953610063926) (lf 100615582834823)) (node (lf 1941693) (lf 15906463915) (lf 1941693) (lf 1941693)) (node (lf 103916399648939) (lf 1024115) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 110511187435657) (lf 7583965201) (lf 3244397) (lf 110511187435657)) (node (lf 7969822190145161576584) (lf 14161633435) (lf 131955757547606) (lf 7969822190145161576584)) (node (lf 12953460911) (lf 1941709) (lf 12953460911) (lf 12953460911)) (node (lf 16980091067) (lf 1958111) (lf 16980091067) (lf 16980091067))) (node (node (lf 3154239499) (lf 6241820755) (lf 3416479) (lf 3154239499)) (node (lf 106113677861009) (lf 139103053717661) (lf 106113677861009) (lf 106113677861009)) (node (lf 133053122240658) (lf 1085498367919587536) (lf 133053122240658) (lf 133053122240658)) (node (lf 696397) (lf 3440943) (lf 696397) (lf 696397))) (node (node (lf 12013707411) (lf 999917878962077846) (lf 105563585773596) (lf 12013707411)) (node (lf 12550791339) (lf 1071984270166999238) (lf 12550791339) (lf 12550791339)) (node (lf 1515577) (lf 136905641320661) (lf 1515577) (lf 1515577)) (node (lf 14027399367) (lf 3178821) (lf 14027399367) (lf 14027399367)))) (node (node (node (lf 1204363) (lf 14832771277) (lf 3473761) (lf 1204363)) (node (lf 819738705199775878) (lf 977398781112287384) (lf 117660227125306) (lf 819738705199775878)) (node (lf 26941189316623) (lf 130857723248842) (lf 26941189316623) (lf 26941189316623)) (node (lf 103366643826842) (lf 8389566573) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 2885804043) (lf 114912656949392) (lf 3457393) (lf 2885804043)) (node (lf 12550643867) (lf 120960373571738) (lf 136354877866086) (lf 12550643867)) (node (lf 132504104607919) (lf 1974511) (lf 132504104607919) (lf 132504104607919)) (node (lf 16980091037) (lf 3449251) (lf 16980091037) (lf 16980091037))) (node (node (lf 95667176464522) (lf 14832836821) (lf 102264245534736) (lf 95667176464522)) (node (lf 1368103) (lf 193520221225040) (lf 1368103) (lf 1368103)) (node (lf 7852204085) (lf 1085498367650955440) (lf 7852204085) (lf 7852204085)) (node (lf 1745101) (lf 3359031) (lf 1745101) (lf 1745101))) (node (node (lf 14161207443) (lf 5973401673) (lf 1490998) (lf 14161207443)) (node (lf 1400971) (lf 1908841) (lf 1400971) (lf 1400971)) (node (lf 66524279136297) (lf 138554908754132) (lf 66524279136297) (lf 66524279136297)) (node (lf 15638077641) (lf 3342661) (lf 15638077641) (lf 15638077641)))) (node (node (node (lf 11208302727) (lf 183623811121166) (lf 3162467) (lf 11208302727)) (node (lf 10330573028832560988180) (lf 14967087315) (lf 136351925076026) (lf 10330573028832560988180)) (node (lf 1071953480082866342) (lf 130857051963562) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 1548349) (lf 8389500989) (lf 1548349) (lf 1548349))) (node (node (lf 13624270987) (lf 47834460741651) (lf 3309941) (lf 13624270987)) (node (lf 10478164998020038606868) (lf 6241820701) (lf 138554706460786) (lf 10478164998020038606868)) (node (lf 132504104607889) (lf 1958063) (lf 132504104607889) (lf 132504104607889)) (node (lf 175926223011888) (lf 3244301) (lf 175926223011888) (lf 175926223011888))) (node (node (lf 88520417992841) (lf 16443416725) (lf 1245208) (lf 88520417992841)) (node (lf 127005338427527) (lf 1859683) (lf 127005338427527) (lf 127005338427527)) (node (lf 1396146674501730326) (lf 134706483585203) (lf 1396146674501730326) (lf 1396146674501730326)) (node (lf 6912925767) (lf 3350935) (lf 6912925767) (lf 6912925767))) (node (node (lf 10182981059645284720658) (lf 8120901717) (lf 1884262) (lf 10182981059645284720658)) (node (lf 12550758539) (lf 136904835915977) (lf 12550758539) (lf 12550758539)) (node (lf 106115288719513) (lf 1693419987324829752) (lf 106115288719513) (lf 106115288719513)) (node (lf 15638012041) (lf 3440975) (lf 15638012041) (lf 15638012041)))) (node (node (node (lf 13355901063) (lf 663625) (lf 3424615) (lf 13355901063)) (node (lf 6789122479188201341064) (lf 14832787611) (lf 131954281152576) (lf 6789122479188201341064)) (node (lf 35737416622121) (lf 16175177933) (lf 35737416622121) (lf 35737416622121)) (node (lf 68723839311901) (lf 139104597410012) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 1207006482650996746) (lf 16309215443) (lf 3424633) (lf 1207006482650996746)) (node (lf 8117414155484147122316) (lf 16980353237) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 133603213631667) (lf 1657386792527724592) (lf 133603213631667) (lf 133603213631667)) (node (lf 106115490054320) (lf 3178789) (lf 106115490054320) (lf 106115490054320))) (node (node (lf 7674638256168252833928) (lf 1540279456911474710) (lf 126454038577176) (lf 7674638256168252833928)) (node (lf 126455515504774) (lf 1612345848116297798) (lf 126455515504774) (lf 126455515504774)) (node (lf 101167352135846) (lf 133605831098546) (lf 101167352135846) (lf 101167352135846)) (node (lf 117661167575174) (lf 3473729) (lf 117661167575174) (lf 117661167575174))) (node (node (lf 47832446984211) (lf 8120901657) (lf 2064508) (lf 47832446984211)) (node (lf 1941675) (lf 136355080093896) (lf 1941675) (lf 1941675)) (node (lf 105565532897432) (lf 136905574121688) (lf 105565532897432) (lf 105565532897432)) (node (lf 1679563) (lf 3342675) (lf 1679563) (lf 1679563))))) (node (node (node (node (lf 141838208024582) (lf 14027432139) (lf 3318163) (lf 141838208024582)) (node (lf 118207768879239) (lf 136903762043033) (lf 136351656640566) (lf 118207768879239)) (node (lf 1941645) (lf 16040878283) (lf 1941645) (lf 1941645)) (node (lf 103916399648923) (lf 1024059) (lf 103916399648923) (lf 103916399648923))) (node (node (lf 83572548509830) (lf 132505178579089) (lf 3285391) (lf 83572548509830)) (node (lf 7969822190145161560200) (lf 122060556353738) (lf 136353804124246) (lf 7969822190145161560200)) (node (lf 11879702673) (lf 139104396091597) (lf 11879702673) (lf 11879702673)) (node (lf 139100906021021) (lf 1949918) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 96216999387275) (lf 7852433429) (lf 3383707) (lf 96216999387275)) (node (lf 88521156264080) (lf 139103053652125) (lf 88521156264080) (lf 88521156264080)) (node (lf 133053390676114) (lf 1085498367919587504) (lf 133053390676114) (lf 133053390676114)) (node (lf 178126521466952) (lf 3506479) (lf 178126521466952) (lf 178126521466952))) (node (node (lf 14161191059) (lf 999917328870719638) (lf 117658213859356) (lf 14161191059)) (node (lf 1433771) (lf 1071984270166999206) (lf 1433771) (lf 1433771)) (node (lf 66524279136309) (lf 139104664576213) (lf 66524279136309) (lf 66524279136309)) (node (lf 14564270279) (lf 3227973) (lf 14564270279) (lf 14564270279)))) (node (node (node (lf 9799024774) (lf 15906611405) (lf 3490145) (lf 9799024774)) (node (lf 963853893275631750) (lf 1117012018962530456) (lf 126456320278586) (lf 963853893275631750)) (node (lf 1360113478899417126) (lf 130857723248810) (lf 1360113478899417126) (lf 1360113478899417126)) (node (lf 103366643761306) (lf 8389566557) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 5033287691) (lf 131955422757008) (lf 3482023) (lf 5033287691)) (node (lf 12550627475) (lf 122059885199514) (lf 138553901154406) (lf 12550627475)) (node (lf 12953460881) (lf 16175194343) (lf 12953460881) (lf 12953460881)) (node (lf 1581121) (lf 3482023) (lf 1581121) (lf 1581121))) (node (node (lf 95667176464518) (lf 16443449557) (lf 105562780467216) (lf 95667176464518)) (node (lf 56628540203047) (lf 23623073880) (lf 56628540203047) (lf 56628540203047)) (node (lf 1499191) (lf 1085497268139327664) (lf 1499191) (lf 1499191)) (node (lf 14228750536) (lf 3473719) (lf 14228750536) (lf 14228750536))) (node (node (lf 12013756563) (lf 8120901719) (lf 1523770) (lf 12013756563)) (node (lf 102816082649227) (lf 66528037642343) (lf 102816082649227) (lf 102816082649227)) (node (lf 66524279136281) (lf 138555110105300) (lf 66524279136281) (lf 66524279136281)) (node (lf 14027399305) (lf 3162443) (lf 14027399305) (lf 14027399305)))) (node (node (node (lf 11208351879) (lf 183623408467982) (lf 3309923) (lf 11208351879)) (node (lf 101715631349911) (lf 14967087307) (lf 138550948364346) (lf 101715631349911)) (node (lf 1071953480082866318) (lf 1941613) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 35738222026781) (lf 8389369917) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 11476885643) (lf 1522279351851835410) (lf 3342709) (lf 11476885643)) (node (lf 10478164998020038606860) (lf 8389369933) (lf 138555109113976) (lf 10478164998020038606860)) (node (lf 1466419) (lf 16040911023) (lf 1466419) (lf 1466419)) (node (lf 175926222979120) (lf 3277077) (lf 175926222979120) (lf 175926222979120))) (node (node (lf 6493974569610265067656) (lf 1761367) (lf 100065759117336) (lf 6493974569610265067656)) (node (lf 127005875298439) (lf 23757471843) (lf 127005875298439) (lf 127005875298439)) (node (lf 1396146124410372118) (lf 134156727894226) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 127008023060679) (lf 3375425) (lf 127008023060679) (lf 127008023060679))) (node (node (lf 116558702747794) (lf 5973385241) (lf 1966192) (lf 116558702747794)) (node (lf 1450155) (lf 136905372803273) (lf 1450155) (lf 1450155)) (node (lf 136902151184567) (lf 136905641238745) (lf 136902151184567) (lf 136902151184567)) (node (lf 8560262142083443769480) (lf 3457359) (lf 8560262142083443769480) (lf 8560262142083443769480)))) (node (node (node (lf 13356032135) (lf 925777) (lf 3457383) (lf 13356032135)) (node (lf 7969714099905612644488) (lf 14832722075) (lf 136352327729216) (lf 7969714099905612644488)) (node (lf 35737416622097) (lf 1974509) (lf 35737416622097) (lf 35737416622097)) (node (lf 12953559227) (lf 139104597409980) (lf 12953559227) (lf 12953559227))) (node (node (lf 10537279629) (lf 133605092909203) (lf 3449251) (lf 10537279629)) (node (lf 88521223381137) (lf 16980353229) (lf 88521223381137) (lf 88521223381137)) (node (lf 133602945163411) (lf 1657386792259289136) (lf 133602945163411) (lf 133602945163411)) (node (lf 106115490054304) (lf 3326245) (lf 106115490054304) (lf 106115490054304))) (node (node (lf 3422724115) (lf 1540279456911376406) (lf 131951596797976) (lf 3422724115)) (node (lf 126456052375686) (lf 1612345848116297766) (lf 126456052375686) (lf 126456052375686)) (node (lf 101167352135830) (lf 2007157) (lf 101167352135830) (lf 101167352135830)) (node (lf 126457260597382) (lf 3506497) (lf 126457260597382) (lf 126457260597382))) (node (node (lf 47832446984199) (lf 136903762043093) (lf 105565330604086) (lf 47832446984199)) (node (lf 1548465) (lf 136355549880520) (lf 1548465) (lf 1548465)) (node (lf 136352328261814) (lf 136905574121656) (lf 136352328261814) (lf 136352328261814)) (node (lf 1663115) (lf 3359063) (lf 1663115) (lf 1663115))))) (node (node (node (node (lf 1138823) (lf 14832738507) (lf 3375457) (lf 1138823)) (node (lf 118209782161559) (lf 136903762026649) (lf 138550679928886) (lf 118209782161559)) (node (lf 1062952877965000844) (lf 16040878251) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 102816351084699) (lf 942139) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 1006739467) (lf 132505178546321) (lf 3375473) (lf 1006739467)) (node (lf 1269787) (lf 122060556353690) (lf 138552827412566) (lf 1269787)) (node (lf 16174686383) (lf 16980517101) (lf 16174686383) (lf 16174686383)) (node (lf 12953559197) (lf 3326211) (lf 12953559197) (lf 12953559197))) (node (node (lf 96216999387271) (lf 14564368595) (lf 1179664) (lf 96216999387271)) (node (lf 105563922071696) (lf 1135028616360984732) (lf 105563922071696) (lf 105563922071696)) (node (lf 3557187605) (lf 8892402629997261095088) (lf 3557187605) (lf 3557187605)) (node (lf 1679561) (lf 3522863) (lf 1679561) (lf 1679561))) (node (node (lf 10403111059) (lf 1777753) (lf 138548935098396) (lf 10403111059)) (node (lf 12550758539) (lf 1071984270166769830) (lf 12550758539) (lf 12550758539)) (node (lf 35737953558553) (lf 139104933028053) (lf 35737953558553) (lf 35737953558553)) (node (lf 15638012103) (lf 3260741) (lf 15638012103) (lf 15638012103)))) (node (node (node (lf 1543626759) (lf 183623811153990) (lf 3514795) (lf 1543626759)) (node (lf 963870386017198226) (lf 1117012018962432152) (lf 131953878499386) (lf 963870386017198226)) (node (lf 1360113478899417102) (lf 130857723052202) (lf 1360113478899417102) (lf 1360113478899417102)) (node (lf 846779546229620890) (lf 8389566525) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 10403045515) (lf 131955422724240) (lf 3506545) (lf 10403045515)) (node (lf 12550627467) (lf 1810525) (lf 138554572243056) (lf 12550627467)) (node (lf 16174817457) (lf 16175194287) (lf 16174817457) (lf 16174817457)) (node (lf 1441187618913452080) (lf 3514795) (lf 1441187618913452080) (lf 1441187618913452080))) (node (node (lf 95667109314694) (lf 14564368533) (lf 136349106503696) (lf 95667109314694)) (node (lf 100617059360903) (lf 23623073872) (lf 100617059360903) (lf 100617059360903)) (node (lf 1396146674501828646) (lf 1990771) (lf 1396146674501828646) (lf 1396146674501828646)) (node (lf 1630279) (lf 3506487) (lf 1630279) (lf 1630279))) (node (node (lf 14161240211) (lf 5973401625) (lf 1572928) (lf 14161240211)) (node (lf 12550791339) (lf 136905372803303) (lf 12550791339) (lf 12550791339)) (node (lf 35737953542169) (lf 1693419988130267224) (lf 35737953542169) (lf 35737953542169)) (node (lf 15638143177) (lf 3342667) (lf 15638143177) (lf 15638143177)))) (node (node (node (lf 13355835527) (lf 1712209) (lf 3342691) (lf 13355835527)) (node (lf 101715631349909) (lf 14967087259) (lf 117660629778496) (lf 101715631349909)) (node (lf 1071952929991475342) (lf 200119438647372) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 68723839311931) (lf 139104664395965) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 13624369291) (lf 118211795902611) (lf 3252619) (lf 13624369291)) (node (lf 121506840682651) (lf 6241755165) (lf 121506840682651) (lf 121506840682651)) (node (lf 11289920815357093109778) (lf 1657386792527921232) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 106115557105825) (lf 3522841) (lf 106115557105825) (lf 106115557105825))) (node (node (lf 7674638247921714299016) (lf 48934106488855) (lf 105563317338136) (lf 7674638247921714299016)) (node (lf 100067236438150) (lf 16309346531) (lf 100067236438150) (lf 100067236438150)) (node (lf 101717107957927) (lf 134156727894194) (lf 101717107957927) (lf 101717107957927)) (node (lf 127007083520135) (lf 3408193) (lf 127007083520135) (lf 127007083520135))) (node (node (lf 1237015) (lf 8120901705) (lf 1982578) (lf 1237015)) (node (lf 1548459) (lf 136355549880550) (lf 1548459) (lf 1548459)) (node (lf 136901614297241) (lf 136905641238713) (lf 136901614297241) (lf 136901614297241)) (node (lf 1663051) (lf 3490127) (lf 1663051) (lf 1663051)))) (node (node (node (lf 7305658333200028598407) (lf 663569) (lf 3506535) (lf 7305658333200028598407)) (node (lf 7969822190145161576596) (lf 14967005387) (lf 138551351017536) (lf 7969822190145161576596)) (node (lf 62126769446959) (lf 16980484301) (lf 62126769446959) (lf 62126769446959)) (node (lf 139101174472891) (lf 139104597278908) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 1171471) (lf 16309182611) (lf 3506553) (lf 1171471)) (node (lf 106113677893785) (lf 14832738461) (lf 106113677893785) (lf 106113677893785)) (node (lf 133603213598867) (lf 132507191877809) (lf 133603213598867) (lf 133603213598867)) (node (lf 106115489988768) (lf 3162411) (lf 106115489988768) (lf 106115489988768))) (node (node (lf 5570224147) (lf 999917878962176198) (lf 136349643374616) (lf 5570224147)) (node (lf 1400875) (lf 1612345848116068390) (lf 1400875) (lf 1400875)) (node (lf 101167352037526) (lf 13724936101522781667380) (lf 101167352037526) (lf 101167352037526)) (node (lf 126458200121478) (lf 3522881) (lf 126458200121478) (lf 126458200121478))) (node (node (lf 100615582834835) (lf 119311441764505) (lf 117659958689846) (lf 100615582834835)) (node (lf 1941681) (lf 16040960203) (lf 1941681) (lf 1941681)) (node (lf 136351858475160) (lf 136905573990584) (lf 136351858475160) (lf 136351858475160)) (node (lf 6241755211) (lf 3473751) (lf 6241755211) (lf 6241755211))))) (node (node (node (node (lf 1204359) (lf 15906480331) (lf 3440993) (lf 1204359)) (node (lf 118209782145171) (lf 136903761928345) (lf 105565599039546) (lf 118209782145171)) (node (lf 1433647) (lf 15235375275) (lf 1433647) (lf 1433647)) (node (lf 103366643826858) (lf 2072701) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 5033271307) (lf 131955422757064) (lf 3441009) (lf 5033271307)) (node (lf 10537361547) (lf 122060556288154) (lf 131956831289446) (lf 10537361547)) (node (lf 106114751783057) (lf 16980484301) (lf 106114751783057) (lf 106114751783057)) (node (lf 16980123837) (lf 3350935) (lf 16980123837) (lf 16980123837))) (node (node (lf 79174434898054) (lf 16443416787) (lf 100065222246416) (lf 79174434898054)) (node (lf 19596214312) (lf 1827031) (lf 19596214312) (lf 19596214312)) (node (lf 7852171315) (lf 1085498367919390896) (lf 7852171315) (lf 7852171315)) (node (lf 1745097) (lf 3326259) (lf 1745097) (lf 1745097))) (node (node (lf 12013723795) (lf 5973401685) (lf 1425454) (lf 12013723795)) (node (lf 1532075) (lf 1071983720075411622) (lf 1532075) (lf 1532075)) (node (lf 66524816023607) (lf 136355885498580) (lf 66524816023607) (lf 66524816023607)) (node (lf 14564335817) (lf 3293509) (lf 14564335817) (lf 14564335817)))) (node (node (node (lf 9597689991) (lf 183623811153934) (lf 3539297) (lf 9597689991)) (node (lf 1253401) (lf 1117012018828214424) (lf 133053390143546) (lf 1253401)) (node (lf 1360113478899384334) (lf 129757540335786) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 102816283967642) (lf 8389501021) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 11476787339) (lf 1728595) (lf 3539313) (lf 11476787339)) (node (lf 837755303000948874) (lf 8389369941) (lf 136355683172466) (lf 837755303000948874)) (node (lf 16174686353) (lf 1958119) (lf 16174686353) (lf 16174686353)) (node (lf 175926223011896) (lf 3547567) (lf 175926223011896) (lf 175926223011896))) (node (node (lf 1187857) (lf 16443482325) (lf 138548129792016) (lf 1187857)) (node (lf 127005875364007) (lf 23623041104) (lf 127005875364007) (lf 127005875364007)) (node (lf 1396146674501828630) (lf 134706483716275) (lf 1396146674501828630) (lf 1396146674501828630)) (node (lf 5839069255) (lf 3522871) (lf 5839069255) (lf 5839069255))) (node (node (lf 14161436819) (lf 66526426882073) (lf 1753174) (lf 14161436819)) (node (lf 11745452171) (lf 132506789404873) (lf 11745452171) (lf 11745452171)) (node (lf 66524816023577) (lf 1693419988130136120) (lf 66524816023577) (lf 66524816023577)) (node (lf 14564270217) (lf 3359055) (lf 14564270217) (lf 14564270217)))) (node (node (node (lf 11208417415) (lf 663629) (lf 3359079) (lf 11208417415)) (node (lf 101715631349897) (lf 14832787659) (lf 126456722931776) (lf 101715631349897)) (node (lf 1450033) (lf 16980517101) (lf 1450033) (lf 1450033)) (node (lf 68723839311925) (lf 139104127525053) (lf 68723839311925) (lf 68723839311925))) (node (node (lf 13624500363) (lf 16309199059) (lf 3375481) (lf 13624500363)) (node (lf 121508719763613) (lf 8389369885) (lf 121508719763613) (lf 121508719763613)) (node (lf 102816619585683) (lf 1657386792527921200) (lf 102816619585683) (lf 102816619585683)) (node (lf 106115288670369) (lf 3391773) (lf 106115288670369) (lf 106115288670369))) (node (node (lf 7674638256168252850316) (lf 1540279456911474758) (lf 117657945423896) (lf 7674638256168252850316)) (node (lf 126456052433063) (lf 16242229475) (lf 126456052433063) (lf 126456052433063)) (node (lf 100617327796375) (lf 134156727763122) (lf 100617327796375) (lf 100617327796375)) (node (lf 127008023044231) (lf 3440961) (lf 127008023044231) (lf 127008023044231))) (node (node (lf 47832447000599) (lf 5973286937) (lf 2031736) (lf 47832447000599)) (node (lf 1400973) (lf 131957033582792) (lf 1400973) (lf 1400973)) (node (lf 136902151184537) (lf 136905641107641) (lf 136902151184537) (lf 136902151184537)) (node (lf 181424519471114) (lf 3539279) (lf 181424519471114) (lf 181424519471114)))) (node (node (node (lf 84122371432583) (lf 7583965201) (lf 3539303) (lf 84122371432583)) (node (lf 7969822186296669536392) (lf 14966939803) (lf 126458199326806) (lf 7969822186296669536392)) (node (lf 62125695688721) (lf 2072813) (lf 62125695688721) (lf 62125695688721)) (node (lf 12685107357) (lf 139104060407996) (lf 12685107357) (lf 12685107357))) (node (node (lf 3154255887) (lf 1089988771796639890) (lf 3187075) (lf 3154255887)) (node (lf 106113677893777) (lf 16980353181) (lf 106113677893777) (lf 106113677893777)) (node (lf 102266796662930) (lf 132507057856689) (lf 102266796662930) (lf 102266796662930)) (node (lf 106115221553312) (lf 3359023) (lf 106115221553312) (lf 106115221553312))) (node (node (lf 10134659219) (lf 999917878962176150) (lf 1277980) (lf 10134659219)) (node (lf 163831125205002) (lf 1612345298024710182) (lf 163831125205002) (lf 163831125205002)) (node (lf 100617260679318) (lf 139104933028083) (lf 100617260679318) (lf 100617260679318)) (node (lf 1646665) (lf 3547567) (lf 1646665) (lf 1646665))) (node (node (lf 118207768879251) (lf 136903762043081) (lf 126456051843126) (lf 118207768879251)) (node (lf 1548429) (lf 16040960171) (lf 1548429) (lf 1548429)) (node (lf 1531963) (lf 136904768684216) (lf 1531963) (lf 1531963)) (node (lf 5436448781) (lf 3490135) (lf 5436448781) (lf 5436448781))))))
set_option maxRecDepth 65536 in
private def p2569631 : Prog := (q (q (q (q (q (q (q (q (q (w 0x72a25ac21b0419 0x110c20b44b783ce 0xf7225dc3d30973 0x10ec21c43dd875e) (w 0x109a25fc3d7097b 0xb82213c4390876 0xa040e544c185aa 0xefe22183be8987)) (q (w 0x10e621c843b080d 0x131e1b784c5859e 0x1012264c2eb06d9 0x88422244cb8886) (w 0xeac20d44cd88e6 0x133e22184248837 0xc541f184350841 0x3340ae43158386))) (q (q (w 0xefc21244218102 0x134e08e81b289a3 0x135623380ed08d5 0x105a26bc13d0015) (w 0xc418644cf899e 0x3e41cd44d98226 0xc5c1a044db81ea 0x137e206840a89bb)) (q (w 0x138e16684e187b6 0xfd21f9c42b07e5 0x10ae1e183f5881a 0x69c1cf80fd0379) (w 0x130e13e84c289cb 0x6c2273c23904b9 0x110c1e444e989c2 0x13ae25f836e8793)))) (q (q (q (w 0x544276c3c907a5 0xeb61d683cc89df 0xf121fdc44307f5 0xaec0e543af875e) (w 0x13c61fd8404878b 0xeea279c3e10385 0xdf21d3c0c7074e 0x2b40c543bb86be)) (q (w 0x6e4079818689eb 0xcc0c344f78336 0xb5418544f98312 0xfbe22183ee89f7) (w 0x13f61088443880a 0xb7227fc26504b5 0xd7c1bc45018832 0xea61d485008a07))) (q (q (w 0x6f2191c323068d 0x11aa280c1a7025a 0xe041c184750272 0x64c232450588f2) (w 0xbac16e4195832a 0x9f411a825e88cb 0xd0c0f482f8846b 0x4dc0ad427d868e)) (q (w 0xeac21442f980fa 0x3d4080830c8757 0x134626883368853 0x1172283c34708e5) (w 0xdba284c16502ce 0x32c16f450b82d6 0xbc01883108a1b 0x143e0b381b2805f))))) (q (q (q (q (w 0xe62288c3170615 0x59c2364513862e 0xf1615c83c48a2b 0x13b40a745178546) (w 0xa640c544ed835e 0xab41ad839c8533 0x146e05582a48a33 0x147607a80fb0225)) (q (w 0xe7a11fc247047d 0xd0228fc1910626 0x32c0a6452185de 0xfae21f83ea8a47) (w 0xaaa292c16b0935 0x10ec20c45278472 0x10ee268810e8833 0xdba268c2490395))) (q (q (w 0xbdc1bc452984de 0x14b60fd82aa8a57 0xdaa297c0d902bd 0x5f40dd4395872a) (w 0x14ce09c815e8a63 0x62a29ac139031d 0x3ec0dd45378336 0x92c1cc4539837e)) (q (w 0x13a627482ca8a77 0x10b229ec221059d 0x8e412f453f881a 0x150e13682ca8a83) (w 0xa9227dc32f09f5 0xd62102c2ab040a 0x78417242ab8272 0x6640d7454583d2)))) (q (q (q (w 0xd461a883668a8f 0xb3a275c4eb035d 0x6ea2a4c25b09e2 0x13141b8454b817a) (w 0x102a262c2eb04f2 0x7ec188440b8a7e 0x53c1d683fe8a7f 0x153610d8334875b)) (q (w 0xb3a2a7c0f10a69 0x102c19a45518432 0x10a40c345538596 0xfa61f481c28aab) (w 0x15222abc2ad0595 0x133c16c455980ee 0x133e175821b066a 0x9721ffc40d07fd))) (q (q (w 0xf742a3440d83b6 0xf7c1e7455b881e 0x97400c825e879f 0x156e2ad82ca8abb) (w 0x157e174826506fd 0xce2206c55d0819 0x86c16645618436 0x56c00b80d88ac7)) (q (w 0xc840e5456582b2 0x104421f83e08acf 0xf8c0e143e18386 0x104619783a287c7) (w 0xb84171801b03b1 0x15ae17d82e08ad3 0xe622b6c2370395 0x7d4186456f86be)))))) (q (q (q (q (q (w 0xf142b7457181ba 0x96c27882c88ae7 0xf9e1f381c289e3 0xd4a2bac1f90545) (w 0x10e41b6457786d6 0x15ee19483a28af3 0xe6227ec4fd059d 0x132c20b457d8572)) (q (w 0x132e0e884b4882f 0x72a2bfc0670015 0xbb41a0458183f2 0x56c00b81588b07) (w 0x18603080728b0b 0xe52293c2c70a4d 0x1fc11a4395849e 0x15661368558846b))) (q (q (w 0x31a001c3a50005 0xf940e140c78772 0xe9622083b68387 0xef21dac3df0769) (w 0x10d41f143b7887e 0x70e21181c28773 0xf1a1dec40307cd 0xf4400143c787a2)) (q (w 0xd4612383508007 0x14ba1e8c0d3027d 0x6c21efc00700d2 0x91c1ac43e387ba) (w 0xcac1d143e586aa 0x6960d281bc87cf 0x1052201c36b06ad 0x12fc1b844158006)))) (q (q (q (w 0x45c17481b30847 0xe7a21ac3470682 0x3e4188443f833a 0x96603b82588883) (w 0x2a25fc0130015 0xa8c1528065006a 0x2a2c3c25f0aba 0xfd410645898106)) (q (w 0x16361b283988b17 0xf7a2c7c31b0685 0x137c16743df80de 0xb0416181ca8b23) (w 0x6bc1ee83f68583 0x14ee124853a87ef 0xd02177c2ef05c1 0xd0a2c9c1e503c2))) (q (q (w 0x13022cac34703d2 0xb5418444c1865e 0xd722ccc32f0b2f 0x5261b683710292) (w 0x834015800d0005 0x8cc1fc836d8422 0x17612b825b00ba 0x8ce18c81f90611)) (q (w 0x7da1fcc131037d 0x166e108820d0056 0x13722cec21b059d 0x167e17484dd8652) (w 0xbac19a82010629 0xc5607a830a8403 0x161e16382390b0d 0xb2a2d0c2c70af5))))) (q (q (q (q (w 0x16960d785a389c2 0x14b22d3c0850a81 0xdb41f6452d815a 0x7d4107436d8b36) (w 0x165e22085968b53 0x16b619785ab85aa 0x16be17381e505c5 0xe7a2d8c19d0315)) (q (w 0x64c27445b3862e 0x10b62c8842c8b6b 0x75c1304335866a 0x79c0f684dc8b6f) (w 0x16ee07383108b73 0x66c2dec0e70315 0x170609c81588b7f 0x284051805f00e5))) (q (q (w 0x28e15b82cc80bf 0x13ca184c4410611 0x7f41f5c59b07d6 0x1106098834683fb) (w 0xb8c170801b01a9 0x13ce0a1815e85c3 0x9ee13f827b0395 0x166e15782670591)) (q (w 0x170e14382850395 0x12da2e2c177037d 0xe7a25bc2490412 0xe7a2e3c31f0852) (w 0x10422e4c31f0342 0xb1c1d145cb858e 0x62c03581408b9b 0x39c18745cf830e)))) (q (q (q (w 0x174e19782d68ba3 0x57a001c00307d9 0x67c2de43ed826e 0xc7c0d4839e8bab) (w 0x4e407381868baf 0x176e11e83588bb3 0xa8a1a5c12f0695 0x15ba2eec20b040e)) (q (w 0x177413d45df8576 0x15ba2eec239058e 0x17742ef45e1863e 0xf8416945dd84f6) (w 0x8c400181f687c3 0x95c015800d0382 0xfec25a821100ba 0xb24278840507de))) (q (q (w 0x66c0dc40038436 0xae09c8564801b 0xd1a0fbc31f0735 0x96225ac31b025e) (w 0x16340e5425984da 0x10e416544f1878a 0x177e09581bc8b1b 0x97a2a7c0ad0a9d)) (q (w 0xd4a2f1c23b010e 0x8dc1a945e586c2 0x16e429d81ca8bcf 0x4f40c7453b862e) (w 0x10c61de84308b73 0xb3a2f4c26b059d 0x102c19d45798af2 0x14f6110853d0bd7))))))) (q (q (q (q (q (q (w 0x17b61cc84b706f1 0x15aa2f5c5eb059d 0x1a4005456b85aa 0x3c40c54069802e) (w 0x156e15b855a8bdf 0x17c60cc82b709d1 0x2a2f9c16f0905 0xb5418845f58066)) (q (w 0x10c07781128bef 0x9e40b785a48bf3 0xc8e11183228bf7 0xd4a2fec0a90315) (w 0x62a122c24b048a 0xb5c18845ff81da 0x180e16a82448c03 0xa32302c443041d))) (q (q (w 0x522145c28b038e 0x4ac0d241498862 0xa3609e8188834b 0x101c1c484bd0991) (w 0xb2617582c90aa6 0xe260c5806b030d 0x982203c3c50549 0x9f2034c25d00d2)) (q (w 0x80c1144431824a 0x72c12482a48aa7 0x13be27781b28c0f 0x76a304c13f06b1) (w 0x76e131825f03c6 0x1822305c23906b1 0x81430346098472 0x13be0b284ee8c0f)))) (q (q (q (w 0x13ca306c0d505cd 0xedc063460f81b2 0x4c00a82e6818f 0x97c0e98606876f) (w 0x604187460784c6 0xa5e1cc839b052e 0xa9a14cc3970531 0xe8a308c3110742)) (q (w 0x184217ec2fd053a 0x60e14c839d0306 0x6041d182910739 0xa5c17e818305fe) (w 0xd541a9806f027e 0x81c188418186be 0xfc22241838616 0xa460e88210840f))) (q (q (w 0xcd214bc21f0675 0x181416742998436 0x7b417b42ff8436 0x7e419085d085ef) (w 0xcd6037813f0396 0x84c01e808d0039 0x74412b83fd07e6 0x962046c46f04ca)) (q (w 0x11fc22c8077075a 0x35c0468259893e 0x7ec1d1800b0662 0x8bc09981f5053a) (w 0x119a046c06f02c2 0xacc1f543ad8a46 0x121410d80030b36 0xfcc20283ad0902))))) (q (q (q (q (w 0x10041fe83fb079e 0xfae13281d104ae 0xeb410d85910799 0x9641f5847d0942) (w 0x7bc04685bb0662 0xcd40ef81e3050e 0x4cc0c0834d0472 0x5841228265045e)) (q (w 0x1bc17b837b027e 0x16aa046c35506a6 0xd4c208832f053a 0x4fa046c08d03bf) (w 0x15ec194829d0b76 0xd541a9806f011a 0xca418d830a811b 0xc2c17e835283df))) (q (q (w 0x1bc09f80e70622 0xd4a17ec35506a6 0xa840c543358472 0x39c08180ff061e) (w 0x11b41fb84ca875b 0x644237847308e2 0x7d415085bf0316 0x1bc09f80e702c2)) (q (w 0x11b42a3845e8543 0x153421783dd08f2 0x74423743eb88e6 0x153421283ef0422) (w 0x5dc12c84730436 0x81a12cc16107d6 0x119c12c803d00aa 0x40407e818b0152)))) (q (q (q (w 0xeb4150830f0626 0x14ac0f881e9066a 0x7bc17e8331065e 0xde409f82e901ce) (w 0x4cc0c0808d06fa 0xd541a9806f045e 0x8be080818a811b 0xea41f842598616)) (q (w 0x12fa150c1d10996 0xb60898111005a 0x38417ec18b0712 0xe6c1278366866b) (w 0xc2a1d4c39f06cf 0x2040af43ad81fa 0xf941b5415f819a 0x16341b743eb86aa))) (q (q (w 0x63c07a818887e3 0xff62d781d887ef 0x125222cc2d505cd 0x172223ec49703a2) (w 0xd9e0d0831f06ce 0x173a16dc4b905b5 0x38c08a447f8342 0xcb61968430892b)) (q (w 0xc7c1854431864a 0x132e19880e3097f 0x76a291c3170685 0x874167452b8476) (w 0xb9619782e48a9b 0x2222c6c35f0735 0xc322c8c25f0aba 0x119c01f810d01ba)))))) (q (q (q (q (q (w 0x16ee1e2839e8b37 0x17461c180e708d5 0x40407e83310669 0x184607181ee8c0b) (w 0x8ae11581c50459 0x17f2116c2eb066d 0x6740dc45fd8346 0x6c428f83388c27)) (q (w 0x103c20483dd0756 0xcac2904409859e 0xbb419583428a3f 0x1486194834685db) (w 0xebc1f785a90b35 0x81c166840f080a 0x45c092833d08ce 0xcf61128445042a))) (q (q (w 0xcf42cdc3290b29 0xcf6192839f055a 0xc9419e80fb0b35 0x82419485c6867b) (w 0x82619e82290aa6 0xa8c2038035015d 0x11bc22882c7046a 0xba42bc826b04f2)) (q (w 0x91c1ad84770686 0x13c419482b90732 0x3ec10482230396 0xcf42dd81a10352) (w 0x72a01ac325042a 0x78c26040af844a 0xb1c303420983da 0xb840f281d983b2)))) (q (q (q (w 0x4ec035806701c6 0xb54197800700de 0xd8c282813e8453 0x7e40e5823706a6) (w 0xb54114800b03aa 0x2a114c0e7006e 0xf942c081d5047a 0xb5401b822906b2)) (q (w 0x8f40fd800a806f 0x8d6215810e8453 0x754114831f0aed 0xcbc01b830b038e) (w 0x19c0ec424785aa 0xbea0ecc00700d6 0x2c0eb856903de 0xf940fd823703b2))) (q (q (w 0xdc0c182470396 0xde2d682d5065e 0x11e20ecc0f90b31 0x8a42cb42378706) (w 0x8a616a832f03aa 0x72c2c081d90305 0xb54197822903b3 0x762114c03706c2)) (q (w 0xb5401b8361065e 0x135c1c1846a83b3 0x8a41ac81d903aa 0x77a0eac47905aa) (w 0x13ea0eac1d505aa 0x7661af831f09b6 0x754074832f0a7d 0xde16a803703b2))))) (q (q (q (q (w 0x18320eac3d10015 0xb9c0ea80070276 0x766156839e83ab 0x3a407181d50bb5) (w 0xdc16a832f01ce 0xd601a834683bf 0x42c1df8425052d 0xedc02a8445023e)) (q (w 0x77c0f481f10016 0xd7c01a847305f6 0x7541aa85d108f2 0x3dc07180e708ce) (w 0x37407480f901e6 0xcbc17380c905d2 0x3a601b84c105aa 0x77e19782d5097e))) (q (q (w 0x8a60678605027d 0x1114103811f0875 0xba40ea802f00aa 0xdc17380c90982) (w 0xb54074830b0626 0x31a017c467065e 0xa406f816302d2 0xf3c085810f029a)) (q (w 0x47c19b842f075e 0x18341db8055088a 0xbc0bf813908d2 0xd54099822908ce) (w 0x71c0f481f106d6 0x324174847705f6 0xc4c01b84c105ce 0x77c08180fd08e6)))) (q (q (q (w 0xcbc16a80e90616 0x72c1b085e68053 0x60c01b84c105e2 0xa416a832f01d2) (w 0xa616a80e903de 0xbe16a80e903dd 0xcbc0e383610ad5 0x15dc17881ca818f)) (q (w 0x1bc1a9831f018e 0x60c18580370982 0xa416a832f01d2 0xc7c1b54029805e) (w 0xd541f281cb05e2 0x3a418581830052 0xcbc16a80370982 0xbe11b846a8053))) (q (q (w 0x117201bc1e905f5 0x115a063c26b04da 0x9e422840df84f2 0x31c06f84a281d3) (w 0x9740f2840c818f 0x58e19883a281bf 0x5a609081a70371 0x5740ac80670285)) (q (w 0x117c11080a28287 0x28e06080bd088a 0x83a0acc0ef09b1 0x81c10e810d0ae2) (w 0x11d2086c467088a 0xc741cf41838052 0x7140e4828883ab 0x72616384e6838b)))))))) (q (q (q (q (q (q (q (w 0x160a0efc3290465 0xd8c2be42218656 0x8ce19485228453 0x12a0acc33102b1) (w 0x15aa024c049000a 0xfc108404b865e 0xb72123c1d1043a 0xcc016425d83a2)) (q (w 0xb8c2d782fa805b 0xa5e07181108067 0xae625582eb0965 0x11da171c0f309f5) (w 0xbee17482eb06f6 0xd2173c3fd05cd 0x1940444035864a 0xcb618d832c866f))) (q (q (w 0x61a19ec3170751 0x484006434381f2 0xe6611c855c86c7 0x2a153c0a9054d) (w 0x62a1e8c2f90842 0x11408a43e5833e 0xc342e9830e822b 0x101e09c818687fb)) (q (w 0x4e42e0801702b5 0x98c0f184d0881b 0x101c1b3442184be 0xa3a215c19b01ce) (w 0xa6c1fe41e383c6 0x10be040809e851f 0x11121b4c13906d1 0xe0423a443b823e)))) (q (q (q (w 0x1760e8805c88af 0x7340e881c908dd 0x11761bf82e905ba 0x30a268c3810305) (w 0x6e226cc15d0102 0xca428844e7825a 0x148e0d384e68a23 0x72a2b4c35f06f5)) (q (w 0xcac170456b8446 0xe6c1ba823285c3 0xc5c0d3812d0a46 0x81421082a486eb) (w 0x722102c2c70472 0x7220f2c1e503da 0x12fa0e4c1e103ce 0x6842ec41e181ce))) (q (q (w 0x108608e81b0854b 0x10ca25fc07f0b11 0x55408843c7878e 0xc5c2204433830e) (w 0xabc1de44418652 0x15c60b781ae877b 0xb320cbc197074d 0xabc1f442018402)) (q (w 0x9d42a842af8566 0xef615983bc8aa3 0xb322bec0ad0015 0xf641d58339071e) (w 0x13d22c0c3db09be 0x8f428d44f581e2 0x118e15b84628a37 0xce4166831303b1))))) (q (q (q (q (w 0xf641ed83ab09be 0x36e00980da83b3 0xe72081c1030171 0x5f40dc433986be) (w 0x162610d84c48b07 0x16322cbc5950b75 0xe0c25245a9863e 0xb8c19f82e08b5b)) (q (w 0xc742b942e185aa 0x602171c2870b86 0x151428f431d85aa 0x8a42b5433f8656) (w 0xc5c19483470b2a 0xc5c194827c8a8b 0x1be037813e8ad7 0xc32290c3170a41))) (q (q (w 0x2ba2e0c0f301fa 0x33c14b40af8446 0x171e03e800a8447 0xbde1dd82f70ad1) (w 0x15a419c81ed0581 0xab428942c18776 0x176e07a833c8ba7 0x179e2ca80f50b75)) (q (w 0xdfa303c2ad0ac5 0x18360ba82f1050e 0xf9230ac167035d 0x64419a461781da) (w 0x185a30cc167035e 0x143a30bc0c50152 0x137c2a6450f8236 0x143c236454d87b6)))) (q (q (q (w 0x11dc234850f8a9a 0x186e13584768a9b 0x153630b84670a9a 0xfbc14884d108e1) (w 0x185e10e82cf080a 0x119c08980eb07a1 0x11e430b803d040e 0x2a407983e487a3)) (q (w 0x3142a6861b07a2 0x3dc05c43d1888a 0x314054819f07ca 0x2a04ac3d1012a) (w 0x59c2ad40b98156 0x11e4135846908be 0x25405d846d08ee 0xf46091811281ef))) (q (q (w 0x62a1f2c13907ed 0x7ec214454d81f2 0x96230bc0f10316 0x57406980e705ae) (w 0xf9430b800b0102 0x34c300425985f2 0x2040ad815d030a 0x2b414f800b081a)) (q (w 0x12ba12cc2f904b2 0x96407b44af8702 0x5842ad845e81ef 0x180623c846d04d6) (w 0x25405d80f708ee 0x3de2c081b0812b 0x1822c0c0a90ba9 0x17561be809f06c2)))))) (q (q (q (q (q (w 0x10a230dc3210619 0x744286461d853e 0xc18c84728c3f 0xd3c1be82650b86) (w 0xd340c28311061a 0xc6407385548633 0xadc268847103a2 0xa7c22b847908be)) (q (w 0x954109455588f2 0x9c038814509da 0xecc01c8001004a 0x7fc1dc81c30762) (w 0x137c05880b3059a 0xf541ed83ef074a 0x151c134826707a6 0x6642aa81610ab6))) (q (q (w 0x11e422f82b708d2 0x23c05280c5009e 0xc2a000c581012a 0x3b408a40258202) (w 0xd3c2e1837c804f 0x404214830b03f2 0x174401cc3f70316 0x404a838108ea)) (q (w 0x2c0138466809f 0x185c09e80c90196 0x134423a814d08e2 0x151c06283d30792) (w 0xfdc099838108be 0x42c0804f02c2 0x9e15b845e8003 0xbb2000c00108d1)))) (q (q (q (w 0x1522027c10101f6 0x1c60e782690432 0x11e2052c1f90b85 0x7c21740018002) (w 0xdf41b482510016 0x159a058c17505f2 0x2c41fe8287050a 0x2a059c139030a)) (q (w 0x2cc0ad81158102 0xbe406280ad053e 0x29421440b382ea 0x185c07380b10316) (w 0x29605983f7018a 0x2058c0e70c35 0x11b404a8581014a 0x2562be83e48003))) (q (q (w 0x2960c581b50225 0xcd2059c26b0595 0xc6405241298252 0x119c26a81f5030e) (w 0xa44123820d007a 0x744166840507de 0xe042388475043a 0x66c013844509a2)) (q (w 0x2f40bf817708f2 0x4a423940a58182 0x87412382c908ce 0x11c4165840507de) (w 0x9c22284d104d6 0x29423c819b08ee 0x17d2013c0c1017a 0x56c0c481870102))))) (q (q (q (q (w 0x5c417c819b0a0a 0x60138000814b 0x2f605b80b50b79 0x2dc05a85d10315) (w 0x117205bc479018a 0xf3420d83ff09fe 0x4a60e881530796 0xc10581170a0d)) (q (w 0x99425b85c30be2 0x32c09480750baa 0x185c00584d5003e 0x11c40e8813d0072) (w 0x117c1c084d108ea 0x5fc05b80bb0aaa 0x11e40998001055a 0x119a01cc46908da))) (q (q (w 0x111428781170c32 0x117c1ee80bb0366 0x59c165855b081e 0x11a401c847704d6) (w 0x4156847908da 0x2de1c084788073 0xa541fb412988ea 0xe600080390267)) (q (w 0x158c10a84b508e5 0x151c1ed84df059a 0x11b405e80c508be 0xab401c816108f2) (w 0x93c1b440398002 0x2f605e8000828b 0xdf412480b10589 0xa4c01c814502ea)))) (q (q (q (w 0xe2058c001017a 0x12bc259414584b2 0xe409c81450c02 0x409980b1017a) (w 0x7b41444001804e 0x9e1be837b0492 0x114a01cc0a90b79 0x1152058c5090be6)) (q (w 0x114205ec5090a4a 0x39c0f7413380ee 0x53616d8404828b 0x137c1b785190595) (w 0x54e1eb83db097a 0xd0a0c2c31708e5 0xab41f841c38342 0x73e1cd839f06b6))) (q (q (w 0x7fe1d0831f0001 0x16f2105c1a10b19 0x50405582478342 0xe8400081ff0416) (w 0xf641d5856083ff 0x2105c11d0362 0x9260ff83a10386 0x9561cf82950311)) (q (w 0x40ff82490342 0x86c20441ff8742 0x6842a64249823a 0xa260d085b2850b) (w 0xb162268167088d 0xd44164c3010551 0x2a41ce8189073e 0xb6e2fe82bf0346))))))) (q (q (q (q (q (q (w 0xc06135824908e5 0x47410d81d909a5 0x766234816708e6 0x11dc0ec83970601) (w 0xd0e09783488633 0xdc416782e9042a 0xf5c1ed84bd09be 0x9ac1d08167035e)) (q (w 0x119c18b83188693 0x6bc15685a28633 0xc0613581670602 0x86c27482ad0811) (w 0x6441808481023a 0x76623b826b03b2 0x59c0e781910691 0x76423b846904d6))) (q (q (w 0x31423684670632 0xe8400081ff05b6 0xe7c11f82c8839f 0x68c054839d0672) (w 0x15820d1c5fd057e 0x3942bf41d9823a 0x72c010809f0102 0x62c03981750b86)) (q (w 0x95414a82bb049e 0xc320ffc39f0736 0x157c167423f83f6 0xf6c1d584df0676) (w 0x47410d81b107b2 0x8fe1d0823e849f 0x7fa164c4f50015 0x6840ba82f9063e)))) (q (q (q (w 0x5d417c81a3018a 0xe840008253039e 0x4e414283a883ff 0x161400542538312) (w 0x94c14a85c8850b 0x40e781ff0342 0x102c2b141cf8742 0xb1c23741ff83b2)) (q (w 0x1820e7c1cf04a7 0x138426942db84a2 0xe842cb43198ac6 0xafc2eb4349862e) (w 0x73c01780c506a3 0x32c11a829086d3 0x47401a8472846b 0x187a1bdc3a1022e))) (q (q (w 0xc740c0847105a2 0xe141e984750972 0x117c0c9837b0362 0x119c017846b08d2) (w 0x73c23783690176 0x137c2e982ca872f 0x11e41ed835b0602 0x59c2ad81af09d6)) (q (w 0x11a4235819304d6 0xda405d845f08ee 0x73c2378467072e 0x73c235430188da) (w 0xe5e1c1844e86d3 0x15a413282e90a79 0x144c23943a58776 0x11d415f835f074a))))) (q (q (q (q (w 0xe14062844506f6 0xc041b48175046e 0x4bc01a43a588ce 0x117c0c9824f08e6) (w 0xda411b83a50176 0xc040ba84670742 0xfbc18b810c8603 0x103c2028473075e)) (q (w 0x87415f82cf0812 0x11dc222823704d6 0xc0423580c50742 0x167a086c1cf08de) (w 0xb3c2398149042a 0x12f426f82490aa2 0xf6c15682b50562 0x13a423c838507ae))) (q (q (w 0x64c13583830362 0x43405d845f08ee 0x119c237830108d6 0x8a40e540bb839e) (w 0xe142a28474821b 0x1114239838308f2 0x2ec08b811d0236 0x2ee0e7846708d6)) (q (w 0x11b20a4c2e30775 0x16542a940bb8176 0xe8418b830d0a42 0x2ee16380ba839f) (w 0x3cc005801f00a5 0xec0c5828d01ca 0xe2c275401f833e 0x6842f7403b8726)))) (q (q (q (w 0x264126806081cb 0xadc27140618142 0x57400880608133 0xd1a008c0810b0a) (w 0x412030c5950aa6 0xe0c24641058322 0x4bc2c74249895a 0x55c050424d8742)) (q (w 0x72c30681f10aca 0x170c1bf837d06ca 0xb0c0ea40a182ea 0xb040a141578352) (w 0x5d40d481570142 0x50e1cb84488143 0x6ca0abc381091d 0xafc2d9415382a6))) (q (q (w 0x7561d083228353 0x12d2142c4f90509 0x44164428d8742 0xc5c2ca810c8023) (w 0x66407b410d83aa 0x7e054801e81ef 0x11d410d80f708be 0x7ba0eac4790702)) (q (w 0x42c16f80dd05a2 0x6c41e983bf0972 0x11cc00f845f0332 0x11c406581d103aa) (w 0x81c1c084d108ea 0x11bc235846908f2 0xba41a1401f807a 0x1114239841905ba)))))) (q (q (q (q (q (w 0x85410e821b0782 0x32c0e88235021e 0x11a423c84d108e2 0x119c00f83a108de) (w 0x5040e1401f8176 0xa540558339073e 0x9ac0b3815281bb 0x374123410b88ee)) (q (w 0x11ac234846f0216 0x1414142401f803e 0x117a06ec17505f2 0x11dc13585f10072) (w 0xe606e846f08f2 0x5d417c81a30021 0x86c21681d88023 0xea4189831708e6))) (q (q (w 0x4423b826b0bb2 0x2ec233803908de 0x46163801f08d6 0x74416e82e90499) (w 0x7e01484710196 0xc6c0c5829f0619 0xe623c83a10ba2 0x1761f783fb00b9)) (q (w 0x119c08e803908e5 0xc5c11285ba8073 0x11cc22280390a42 0x46c08e811708d6) (w 0x972008c4670022 0x7a42dd40398196 0x3761198521062e 0x11e4085c5d908ad)))) (q (q (q (w 0x3dc0cf845e8283 0x3de23984790436 0x1114103821d0469 0x7c1f1841e82a7) (w 0x134423a847102a6 0x11bc23c81910702 0x3de23480f708ce 0x10740fa82150b15)) (q (w 0x7c0e88429051a 0xe04268847508e2 0x11bc23484790742 0x474239811b088a) (w 0x4423580f708ce 0x440d0846a803f 0x159200fc2c7003e 0x5d423c850509a2))) (q (q (w 0x58412c40f7803e 0x11e41d0845f0ab6 0x11bc0cf847704d6 0x68400f801101ee) (w 0x46163846b0022 0x11d200fc38508e9 0x67e1c280f78b52 0xc4c1b7842703b1)) (q (w 0xafc1ce839f06b6 0xe7a0d1c26b02ce 0x6a423941b1857e 0x11dc23784690346) (w 0x137c2ab839c8347 0x6bc27583db06b6 0x9ac0d1845f0326 0x8dc0cf847702ce))))) (q (q (q (q (w 0x44237846708d2 0x68e11b8010833f 0x11d412781850b19 0x28422f8193070a) (w 0x95a050c17f02ea 0x10941fd805d0482 0x86c17580030676 0x117a001c1d104d6)) (q (w 0xe7c15682bf0b6a 0x9ac0018473062e 0x61623a802908e2 0x45c08e834908e5) (w 0x28423b8385030a 0x4423780bb08ce 0x522050c1a3033e 0x107c1ee81ad02c2))) (q (q (w 0x60423882d10c3e 0x11a41c284750052 0x4423780a10322 0x2ee23381a306f6) (w 0x5d41c2814908e9 0x2ee00881a30176 0xc23980fb0069 0x11d401484710742)) (q (w 0x11cc08684448293 0x52408b811d0236 0x2ec23b838508ea 0x4423784670742) (w 0xc52008c1a30142 0x1bc1aa40a18742 0xb1c008406f86a6 0xa4c1cf401188da)))) (q (q (q (w 0x4361c184868177 0xcf208dc29108e1 0x10ec2394149834e 0x67e1d7810f030b) (w 0x12aa0d1c0c107f1 0x1214258823505c2 0xe5c10e8383070a 0x420d4c11708ce)) (q (w 0xa400f41ad8a72 0x6e20a9c15308e2 0x70e09681cf01ea 0xe8418d80610851) (w 0x6d606081b500c3 0x81c23781a908d5 0xb1c00880c108ce 0x3040e181b50372))) (q (q (w 0x54a0d4c011035a 0x54e234846b030a 0x4412984670182 0x11ba0c2c1ad0352) (w 0x73a0a9c2c702a6 0x140406081b70bce 0x12c20d4c3a1062e 0x124a0d6c3850706)) (q (w 0xb540abc1ad02ae 0xc6c07a81ef04fa 0xe840608131037a 0x16640ab413182ee) (w 0xd1c2ca827d0aa6 0x5dc09883a10636 0x4b400881850352 0x8411341318022))))))))) (q (q (q (q (q (q (q (q (w 0x8602b80530406 0xb5c14e81c70805 0xdc10182e5044e 0x3c00a813f00b2) (w 0xc402680070026 0x3fc21480a10042 0x3040de81a70202 0x6140bb81310742)) (q (w 0x4c423381530022 0xbc14984e4801f 0x61400781b70b82 0x9f2007c0110742) (w 0xc6c14f85cf0bee 0x66c1d085bf01ce 0x44096800d02ee 0xa7c2e0400d801e))) (q (q (w 0xe840cd81b90b7e 0x133a009c00f0022 0x1284251849f039a 0x25c0008049003a) (w 0x2c18980c10126 0xc340de80d705a2 0x17242e085f70622 0xb1c14a829f015a)) (q (w 0x16fc07385cf0712 0xe8400981770336 0x6006800f0022 0x5c40d180fb00c1) (w 0x28a006c0110002 0x11e4239820f0886 0x171a007c0c1099a 0x15fa009c15b0b0a)))) (q (q (q (w 0x3a00ac15d09b2 0x341d0842903ea 0x3ec0df80c1040e 0x40b881a708ce) (w 0x5c4273800d8022 0x83a007c0110002 0xfd40608207099a 0x54064810f0786)) (q (w 0x170411f81f50026 0x81c00780f301fa 0x152c0dc80c1022e 0xe84233800d0376) (w 0x6008800102e2 0x11bc238800308ed 0x66c2ef400d88e6 0x6e409580c2801f))) (q (q (w 0x40d380118376 0x760e884a6802b 0xd6c16584390a51 0xc7c1cf839b055a) (w 0x9e40d3816108de 0xb1c228817308ee 0xde00f846a8043 0x744175810905b9)) (q (w 0xa4238811b001a 0xe141f784b908ea 0x11cc10d82cf080a 0x36237847708d6) (w 0x52014c3130ae5 0xd4408380010042 0xb1c063401588da 0xb1c23184a48043))))) (q (q (q (q (w 0x1360a0802e8093 0x136026819b005d 0x11b2029c10d0939 0xaaa00ac015009a) (w 0xf7c03285b9060a 0x54208404d8116 0x6c406140578356 0x6ec0dc812b01fa)) (q (w 0x522030c19d00b3 0x6c0ed408b86ea 0x15da049c15d04c6 0x2fc0d24097848a) (w 0x12441c184b28143 0x13cc00d860e8147 0x8e404940bf87be 0x1660d380588127))) (q (q (w 0x98a06bc1a703ed 0xa62084c25f03c6 0xbec13281ed0052 0x11cc1af85690776) (w 0x7c23881730a46 0x7e017846b00ae 0xa60478059005d 0x5842bd858908e5)) (q (w 0x11dc0d580150052 0x7e02b8471003e 0x61c0ad80650be9 0x4e4206819b0312) (w 0x11e40cd810a8053 0x7c0308059803e 0x5cc2154061811e 0x7e00f805900c2)))) (q (q (q (w 0x12b425980030955 0x7c22840038706 0x1860b882f680b3 0x18417883c50bc1) (w 0x24a030c1710ad2 0x182032c171010a 0x11ba030c1710a46 0x23e23b826b00ca)) (q (w 0x15ec04780650019 0xbc0d5801500c2 0x3601b805700b2 0x3cc21f828f0b61) (w 0x294228401581fa 0x184a02bc00d003e 0x5c40148057002a 0x3600f800d08a2))) (q (q (w 0xe6200ac03f0899 0xcbc2fb401f858e 0x15e14d818a8053 0x112202cc1d108e1) (w 0x109c2644061870a 0x4dc0054065845a 0x24e1358488811f 0xc2a052c16308cd)) (q (w 0x34233410b8662 0x1242087c163001b 0x92c08440938126 0x178c09d808706ae) (w 0x137c2ce41098476 0x13406c85328237 0xbc09483a30662 0x3c411783fc809b)))))) (q (q (q (q (q (w 0x14ba078c0ad03f6 0x2a043c137010e 0x13404380f181e2 0x42404a408782c6) (w 0x17ea043c04d010e 0x11ac228846d032a 0x149c15180a7055a 0x8e4084800b03f6)) (q (w 0x21c0268157021e 0x1f406c83ec809b 0x58c02680f100fb 0xe341c584e8810f) (w 0xcc403e8094814f 0x1f602680870746 0x8e40ed408782ae 0xe441c784e8812b))) (q (q (w 0xe0c053848b00ca 0xe001846e80cb 0xa053c493010a 0x124c0538095069a) (w 0x14c08e834d00ca 0x134043810f08ce 0x1f4124816300fa 0x9ac2d3846e8007)) (q (w 0x134043800304ca 0x13608d83da8007 0x622029c0ad0171 0x3940014065811e) (w 0x1f40d0806480fb 0x17aa001c0530006 0x11b4175811d0436 0x14e238810f08ce)))) (q (q (q (w 0x2fa032c08508a1 0x19412f82610472 0x994135827908de 0xe239800300a6) (w 0xcc4029c0ef0a7d 0xe0b1800280cb 0x11da03ec3310bf1 0x2162bd80038006)) (q (w 0x1182043c5db0a21 0xd62047c49d056e 0x63a035c06b00da 0x4cc237406d81d6) (w 0x26e039809a812b 0x166a053c0bd08f5 0x86c23940b9862e 0x29618c80a4817f))) (q (q (w 0x6bc08b819105f9 0xb440a640d98366 0x25604a846881cb 0x3ae139827707d1) (w 0x134a004c0090059 0x86c27e402d809a 0xd741e38134809b 0x3c60cc842081df)) (q (w 0x2ea084c295048d 0xe8418f85c101f6 0x29e05880a68177 0xf4206fc0df06f1) (w 0x5541bf412981c6 0x4c61d082f10b5e 0x961d080e30049 0x26a099c1610631))))) (q (q (q (q (w 0xbf204dc1c703ce 0x4d6070819b0242 0x44209bc17906fd 0xeea06dc11301b6) (w 0x16342e7413f8b86 0x3620a0c0f301fa 0x6ba06cc0ed0662 0x31404d4149832e)) (q (w 0x7e4153409b83d6 0x704118836c829b 0xfbc1fd805d04ae 0x1760e882cf080a) (w 0x10ca09ac3a10269 0xd8c09080e10336 0x14404e40e18742 0xd6c1f84051813e))) (q (q (w 0x85c1f082d8813b 0xfcc20d82110432 0x386070800c813f 0x1732076c0ed0215) (w 0x58404e410b8742 0x5c408580c702d2 0xe6c1cf82ad02d2 0x27623b831f034e)) (q (w 0x28e04e80e10145 0x88a085c159008d 0xa820a9c1210742 0x7d425684ab0572) (w 0x55e1c18429094a 0x24c24681d10099 0xf40ab848b0912 0x6e4080851d04fa)))) (q (q (q (w 0x484070809d0742 0xb441f5404d858e 0x7441c282df08ea 0x11c416584050972) (w 0x55e1d082968127 0x32402681550125 0x28c090826b02ae 0x27416385ad013a)) (q (w 0xe8411180e108d6 0x15b4154404d8242 0x56401881f30642 0x11c11580230012) (w 0xbfc23940098742 0x58405f84c68047 0x8c0fa84290372 0x4ec11e835706b6))) (q (q (w 0xa2c00480430016 0xb5c01e82ad0042 0x3340ee832d05ea 0x4841d080e30222) (w 0x28c0268153058e 0x304080810a8013 0x240b881bf0372 0xe840718111019a)) (q (w 0x33402340098242 0xe8407180530222 0x8a010c0090242 0x24135831103ea) (w 0x274051804d0092 0x33c19680a1007a 0x4841d080e30222 0xe8407181130042))))))) (q (q (q (q (q (q (w 0x5a401740098242 0x3400480e102e6 0xb9c1db84948013 0x96a006c0cf0666) (w 0x14ca010c26d00ee 0x16ba00cc01b0032 0x3b200dc33301a2 0x3ec0a040238c0a)) (q (w 0x90c02d80ee8063 0x142c048814f028e 0xed4137807702d6 0xfec21b8401079e) (w 0x12613583f08087 0x11a2026c0ad00d9 0x138405940538a2a 0xe7202dc46d035e))) (q (q (w 0x24087406d8342 0x11c402c84648013 0x1de237847708e6 0x36a048c3ad0225) (w 0x4f41ac409381c6 0x14c23b409d8476 0x2860b784c480a7 0x126c22a85890931)) (q (w 0x92c1b540a3892e 0x1f6091807c815b 0x1522066c16b0b11 0xe1423540cf80ba) (w 0x3b62d4803681c3 0x96a077c2650b45 0x11f4085c21b00ba 0x101420883fb092e)))) (q (q (q (w 0x3bc0d785430932 0x9940b08037069a 0x1152077c27f08de 0xa1c0d380ef0b4a) (w 0xf142bd82ad04ca 0x3be07681610322 0x29622d80a508a9 0x6bc1ed84df0a85)) (q (w 0x11f41fd810a821f 0x125c2a1826d080a 0xd34052810f0932 0x5840c8857b055a) (w 0x11bc07681a705e2 0x3bc28183c503ca 0x105c16c40a5806e 0x604168847d0ac6))) (q (q (w 0xba41568499092e 0x27a085c0370a06 0x154253801d007a 0xb3413384cd0436) (w 0xf641ed84df0596 0xab41a6810b035e 0xdc237850305d2 0x15ec0f280a502ea)) (q (w 0x7a417881610322 0x3fc07d850303e2 0xdc1e280ef034e 0x7b41dd401d81da) (w 0xdc1e2801d0ad2 0x10a42c6401d805e 0xbc00e83a1063e 0x7600e8293006e))))) (q (q (q (q (w 0xba02ac1fd0419 0x7601b801d0bc2 0xb2c1678219055d 0x27e1948344806f) (w 0x296228816f08ed 0x994135801f08dd 0xfc08f823481db 0x1c163852a807f)) (q (w 0x82403485ae81df 0xcbc16a82c703a6 0x42e197845880d3 0x9e1af813f004d) (w 0x43e30182090395 0x6cc0d781170209 0x25e04b855c820b 0x56a019c0d10065))) (q (q (w 0x944081411f82ea 0x42e08584748207 0x11fa091c60b08e9 0x160a09ec00901ce) (w 0x2426d80f306be 0xc4298413f833a 0xc60ce8009037a 0x10fc19c80fd0b05)) (q (w 0x11da0a0c19d0012 0xe6c1ad81478092 0x5840bb80fd055a 0x11bc0dd81bd09ca) (w 0xa24266414f833a 0x51c13582ad098e 0x5840a780c108de 0xd6c06b414782ee)))) (q (q (q (w 0x51e0bb8477028e 0xe6c02b834f061d 0x184c07980fd087e 0x4f40ce814709ee) (w 0x50405a80c2828f 0x14dc01886130256 0xc609e8147027e 0xc40be835f01ad)) (q (w 0xc6004813d028e 0x2d60e8821d0a91 0x120c00a82350951 0x30e1ac8474802b) (w 0x11d201fc21f007d 0x40bc40d781de 0x3f41938335004e 0xe840d0806d0736))) (q (q (w 0x1712013c2c70062 0x13ec23a406d824e 0x3a6074847681df 0x11d207ec23908e9) (w 0xb5423a412b86ae 0x4fe26b8474827b 0x11d20a0c35f08e9 0x4e423a4147847a)) (q (w 0x53e1b084748273 0x11d209dc13b08e9 0xd3416b41538a4e 0x55e2b7847482ab) (w 0x11d20acc53308e9 0x8a423a415b8982 0x5a62ee847482bb 0x11d2015c02b08e9)))))) (q (q (q (q (q (w 0x182423a404b8096 0x236046847482d7 0x11d20b8c34d06cd 0xd3419e401f803e) (w 0x5d6206847482e7 0x11d20bbc40708e9 0x176423a41818b1a 0x61e0e48474830b)) (q (w 0xff20c4c20508e9 0x79423a418b869a 0x65619c8474831f 0x11d20cbc3bb08e9) (w 0xa423a4199863a 0x67628d84748053 0x22a037c06f08e9 0xd34043408b869a))) (q (q (w 0x1ae0358474810f 0x11d20d1c2a508e9 0xf9423a41a58a6a 0x6600c8474834f) (w 0x11d20d4c5e508e9 0x161c23a41ab8bc2 0x6c62d58474835b 0x11d2076c0ed08e9)) (q (w 0x1a423a409d813a 0x43e087847480d3 0x11d20dac54f08e9 0x25c23a41b78a82) (w 0x9e0138474812f 0x8a0dcc2c50895 0x61c1a04023827a 0x8740dc4187831e)))) (q (q (q (w 0xba413580490af2 0x87400a418f8682 0x45c28f818f089a 0x520c7c3290b2a) (w 0x31402f4015827a 0x7ac00a8049017a 0x11bc0c78215096e 0x119c1cd835b030e)) (q (w 0x4b409280fb02f6 0xca42ca8117025e 0xab4192815d0296 0x144200ac3c5057e) (w 0x541e280b901e6 0xe7c07d856a802b 0x3d40778325002a 0x561928015073e))) (q (q (w 0x13c417985ed013d 0x5040c082bb01f6 0x5619280150356 0xd2a02fc1550a21) (w 0x51400e409f844a 0x26a05cc01502aa 0x4dc06a8007002e 0xbb419f84b7024a)) (q (w 0x27c0a580b90442 0xafc19283c505e6 0x17a003c0150116 0x1c1cf804f01ea) (w 0x21a003c015064a 0x13e00a800702aa 0x3ec027832b0069 0x1e00a800702e6))))) (q (q (q (q (w 0x30a00ac59305dd 0x94416d807300c6 0x1ac0338188806b 0x17e0b5804f8246) (w 0xc5c0ae80150395 0x4aa00ac13d03be 0x64406e4063872a 0x59c0d98615022e)) (q (w 0x6f4060804680d7 0x44c08081fb01a2 0x36c07780290222 0x5f4000812101c6) (w 0xf9c02540298012 0x12c1b9808c8097 0x1a40ad810b01a6 0xb1c00285b703ae))) (q (q (w 0x17fc00e4005827a 0x24c2e080fb053e 0x72025c0010742 0x72c061801b027e) (w 0x1940fc829d029e 0xe8409e81b1011a 0x11c07180908037 0xe8409e803300ca)) (q (w 0x17602e80b4808f 0x11c423b844504d6 0x11c26682c708de 0x11c2023c0e10002) (w 0x384222818300ba 0x11bc23b805d84d6 0x540a14069858e 0x50a00ac3a100c2)))) (q (q (q (w 0x1a410e80150862 0x5600e80470002 0x172023c26d059d 0x742378477043a) (w 0x1b202ec445058e 0x75c08540618182 0x6da002c005002e 0xcc40944017858e)) (q (w 0x1b6198809280d3 0x11da019c3330065 0x117a02dc05300b6 0x1ce236847901e2) (w 0x84a043c09d00bd 0xb1c131408b80b2 0x1fe03f80d68123 0x24e10a84df008d))) (q (q (w 0x7204dc38b0a15 0x3e40bb409d8b92 0x9e0d0839b004e 0x1144163826d08dd) (w 0x11e40b8846a813f 0x10d205cc381070a 0x24c1ed40bd842a 0xe8418b806b086a)) (q (w 0x103c1ee85708127 0x172023c0470322 0xc5c0ae8435015e 0x28423840af8742) (w 0x5bc0578473017e 0x2e423b8183013e 0x122050c00908da 0xec2fd8049871a)))))))) (q (q (q (q (q (q (q (w 0x11e408680af82de 0x11dc004809f0142 0x85402340a184a6 0x11cc18b843504aa) (w 0x11e40c184710b12 0x4e41d0816f015e 0x2e404f80a108da 0x11e12984770012)) (q (w 0x2fc2a440a188d2 0x11e4049818300b2 0x27c0588477015e 0xb1c04a846f0172) (w 0x1112049c0a1008e 0x2d410a80bf0882 0x16423684710a92 0x27c049802f0306))) (q (q (w 0x2e4163809508de 0x26c1654047808e 0xfec0218405086e 0x11dc0c180590042) (w 0xb1c23780b9013e 0x1144050804702fe 0x272021c01d0043 0x10c01080478212)) (q (w 0x4c40e54043816e 0x43c0d480c30036 0x4f418481f9053a 0x11c23c401b8742) (w 0x60a023c01d0702 0x9c00e40938086 0x692013c0210282 0x742e881850c3a)))) (q (q (q (w 0x841d0802708f2 0xa3422240218086 0x156405a8215017e 0x11a42388059012a) (w 0x27c163802108de 0x2e2010c4510126 0x19c0284027808e 0xd4056800b0186)) (q (w 0xa74034817b0996 0x184403780650066 0xe8409e8309001a 0x540008027058e) (w 0x4013801b0042 0x40c1b540338042 0x132c185829f0526 0x38c006806f004a))) (q (q (w 0xb1c1d0813d0612 0xcc0108001004e 0x8400080270036 0xf4c1f7808a801b) (w 0x4c07f8161020a 0x7d4149813b073e 0xc3401e80450016 0x38c18f806900fa)) (q (w 0x9c1d0801508da 0xb1c23780210002 0x1b2009c02f001a 0x3401080010176) (w 0x69a006c02f0026 0x57c00580138156 0x40138139009a 0x9c011401b8042))))) (q (q (q (q (w 0x8e00680210002 0x85405f84dd08f1 0x17a405982e90716 0x12f426f837106de) (w 0x406c83d707b6 0xb1c237826b0042 0x6c236847700a6 0x12c0104025801a)) (q (w 0x94006801b0046 0x30401481be801b 0x9c1d08015024e 0x5600680210002) (w 0x400a806100b9 0x3200ac00d0042 0x540108001026a 0x3620a82d28003))) (q (q (w 0x15ea00ac00102c5 0x4208401b8002 0x85c15982cc8043 0x9607580368047) (w 0x9e011816d074e 0xe8a00ac01508cd 0x108c0d740298002 0xeac26f82008067)) (q (w 0xf641ed827104ea 0x86c17586150066 0x99415681ac8067 0x37a01ac59d0ac6) (w 0x407e814102d2 0xf60008574806f 0x86c2b181d100a9 0x17a021c26904ce)))) (q (q (q (w 0x33a022c03501ca 0x114237805904d6 0x60c238800905d6 0x11da022c0bf08e6) (w 0x11c40658045003a 0x3840b184670306 0x116000857b0002 0x1642023c0010a2d)) (q (w 0x40ed404b8002 0x146000852c809b 0xa02ac0010339 0x404240038002) (w 0x17e000809680bb 0xaa000c0010299 0x114234402b820e 0x46c21e40458012))) (q (q (w 0x117a030c2eb06e2 0xcc0d68193057e 0x184132826b08de 0x11dc235847301c2) (w 0x114029846d08e2 0xbc00383870296 0x9ac05e85e8800f 0x73403a8090805f)) (q (w 0xf2425c81510a1a 0x7400340338196 0x138401740078042 0x181c0ab401d80d6) (w 0x82c1ed831309be 0xc4c0ff402f8842 0x6440ca8181055a 0xbe2368473005e)))))) (q (q (q (q (q (w 0x11b2003c00708d1 0x3b42f54065808a 0x86c23b800305d6 0xd2001c47108e6) (w 0xbc11b406789be 0x11cc0c1811d0006 0x384003806508d6 0xe00d8045002a)) (q (w 0xa003c0230049 0x2a4001402381ce 0x1160c68002804b 0xa032c1390005) (w 0x68400140698336 0x1b60ac800280d7 0xa015c02b0005 0x144001406f8b92))) (q (q (w 0x1d60c2800280a3 0xa02ac0550005 0x3c001405780ae 0x1f60f08002801f) (w 0xa042c1a70005 0x6d400140198032 0xc601880028117 0xa049c1a30005)) (q (w 0x4001409782ea 0xe00980028003 0x3f4043805f0015 0x14c13580608027) (w 0x17e239847108ee 0x152021c0430b39 0x10a02ac14700c6 0x1672021c3f509be)))) (q (q (q (w 0x15c0c5406184ca 0x8c035831f00de 0x9c0a44023816e 0xf4c20280070232) (w 0x9e1838044800f 0x52022c26d0a91 0x24a017c023005e 0x5e40cb40578046)) (q (w 0xbc0e2853a80c7 0x15c0cc803700c6 0x154013402f8046 0x144044857f009e) (w 0x8c07e81530312 0x18400f4027805e 0x134c1ed84df0046 0x9c002c0050146))) (q (q (w 0x11cc01780a7002a 0x3f402640278046 0x9c01185cb066e 0x29c0118473000a) (w 0x11ca002c015005e 0x9e05380a3005a 0x9c197813d00f9 0x8c00a8005018e)) (q (w 0x25a002c01b005e 0x9e02e80a302c2 0x29400a80e90059 0x84011802708e6) (w 0x1601780050036 0x9e269806707b5 0x8c239801508da 0x11440b28468805f))))) (q (q (q (q (w 0xbe017846d006f 0x13bc0a883c9000d 0xbe00d802e800f 0x11c423c80cb000d) (w 0xdc00a845108d2 0x14236802f012a 0x9c00a40058042 0x6c23940078046)) (q (w 0x9a003c007004f 0x9e00a826d005a 0x1144013800708dd 0x1c0b0802a800f) (w 0x8400a802308da 0x1040064005800a 0x11a400e8476800f 0xc0c027400d862e))) (q (q (w 0x7c025833702a6 0x3f40028009002e 0xb44046401d8046 0x440b083770066) (w 0x240348035080a 0x8400d847308e2 0x9ec01e82bd002a 0x3f40028029003a)) (q (w 0x1400484690046 0x11c406684768023 0x6c239802108a2 0x1400484690022) (w 0x16405f80448023 0x254237801b08a2 0x8400280090022 0x8c03580f6800b)))) (q (q (q (w 0x5c02884be8023 0x8c002828301fa 0x1cc25d850c803b 0x1cc05f8098803f) (w 0x54239847908be 0x10c20e40278022 0xdfc1de81328053 0xe416982e90826)) (q (w 0x11c403880290c3e 0x54011846d08f2 0x84008801d08de 0x8d4003861e8023) (w 0x11b405f811d0052 0x44238807900f6 0x11bc01080150046 0xaf40004007803a))) (q (q (w 0x170c00384728003 0x11a400280270002 0x22c0018114800f 0x8c0028065023e) (w 0x4400d80068023 0x1425f8016800f 0x4601180fd00a2 0x20c04881cd003d)) (q (w 0x11c009800b05a2 0x130c14081f90002 0x1fc02884710022 0x1401180fd08e6) (w 0x60108015000e 0x84000805f08dd 0x16a000c469000e 0x9ac23c803b0092))))))) (q (q (q (w 0x11b40298477001a 0x42d0846f0652 0x23c2b14001800e 0xf4c20281af0932) (w 0x1dc07e8090801b 0x1d40c8800d0972 0x21406480250126 0x25c040816100da)) (q (w 0xc00d800b0032 0x8400380010116 0xf2000c0050046 0x3f400884c30576) (w 0x401880050046 0x4060800e8007 0xa416e4007800a 0x11cc02c80cb05d6))) (q (q (w 0x54234847108ee 0x3600080090042 0x1114238803f08e5 0x6c00e846f08d2) (w 0x1c01080010012 0x107c286400f802a 0x20c04881cd033e 0x4c00580cb05a2)) (q (w 0x3f403f805108e2 0xc002802308d2 0x3c00a8007040e 0x600080090042) (w 0x4237800f0019 0x36 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2569631 : (runProg 5 (evenMask 217) (s2569631,get4 s2569631 0) p2569631).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h16 h31 h39 h55 h59 h61 h64 h79 h86 h90 h95 h97 h103 h109 h112 h117 h123 h125 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u84 := (R u86 (R u82 Z906 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u48 := (R (R (R Z3972 u15 15) u79 79) u112 112)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have good : Claims4 f s2569631 := ⟨⟨⟨⟨⟨(R u1 Z12 1),(R u34 Z1922 34),Z3724,(R u1 Z12 1)⟩,⟨Z546,Z2258,Z4046,Z546⟩,⟨(R u86 (R u82 Z1120 82) 86),(R u117 Z2736 117),(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨Z1478,(R u63 (R u61 Z3125 61) 63),Z1478,Z1478⟩⟩,⟨⟨Z185,(R u48 Z2031 48),Z3813,Z185⟩,⟨Z616,(R u109 Z2320 109),Z4120,Z616⟩,⟨(R u86 Z1210 86),(R u117 (R u86 Z2789 86) 117),(R u86 Z1210 86),(R u86 Z1210 86)⟩,⟨(R u86 Z1535 86),(R u127 Z3260 127),(R u86 Z1535 86),(R u86 Z1535 86)⟩⟩,⟨⟨(R u39 Z316 39),(R u34 Z2122 34),Z3875,(R u39 Z316 39)⟩,⟨Z820,Z2374,Z820,Z820⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z2906 u128 128),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u34 Z1723 34),Z3539,(R u34 Z1723 34),(R u34 Z1723 34)⟩⟩,⟨⟨(R u65 Z440 65),(R Z2221 u123 123),Z3946,(R u65 Z440 65)⟩,⟨(R u86 Z1051 86),(R Z2641 u123 123),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z1394,Z2994,Z1394,Z1394⟩,⟨(R u98 Z1826 98),Z3632,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u98 Z1942 98),Z3761,(R u65 Z28 65)⟩,⟨(R Z559 u79 79),(R Z2271 u112 112),Z4054,(R Z559 u79 79)⟩,⟨Z1135,(R (R u117 Z2747 117) u125 125),Z1135,Z1135⟩,⟨(R (R Z1496 u95 95) u125 125),(R u61 Z3182 61),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z2059 u103 103) u112 112),Z3829,(R u1 Z206 1)⟩,⟨(R u109 Z654 109),(R (R u109 Z2327 109) u125 125),Z4156,(R u109 Z654 109)⟩,⟨Z1217,(R u127 (R u117 Z2834 117) 127),Z1217,Z1217⟩,⟨(R u86 Z1546 86),Z3333,(R u86 Z1546 86),(R u86 Z1546 86)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R u98 Z2154 98),Z3902,(R (R Z350 u79 79) u103 103)⟩,⟨Z917,(R (R u48 (R Z2456 u47 47) 48) u64 64),Z917,Z917⟩,⟨(R u18 Z1303 18),(R Z2910 u128 128),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R u98 Z1739 98),Z3572,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨(R u65 Z447 65),(R u48 Z2228 48),(R (R Z3964 u15 15) u79 79),(R u65 Z447 65)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z2647,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z1403,(R (R Z3016 u90 90) u114 114),Z1403,Z1403⟩,⟨(R u98 Z1837 98),Z3641,(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3765,(R u65 Z117 65)⟩,⟨(R Z588 u16 16),(R u109 Z2303 109),Z4063,(R Z588 u16 16)⟩,⟨(R Z1177 u95 95),(R (R u117 Z2752 117) u125 125),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z1500,(R u61 Z3186 61),Z1500,Z1500⟩⟩,⟨⟨(R u65 Z233 65),Z2068,Z3848,(R u65 Z233 65)⟩,⟨(R Z694 u16 16),(R u48 Z2342 48),Z4166,(R Z694 u16 16)⟩,⟨Z1228,(R u127 (R u117 Z2847 117) 127),Z1228,Z1228⟩,⟨(R (R (R Z1630 u16 16) u31 31) u64 64),Z3375,(R (R (R Z1630 u16 16) u31 31) u64 64),(R (R (R Z1630 u16 16) u31 31) u64 64)⟩⟩,⟨⟨Z384,(R u98 Z2163 98),(R (R Z3919 u15 15) u79 79),Z384⟩,⟨Z962,Z2488,Z962,Z962⟩,⟨(R (R Z1366 u31 31) u59 59),Z2948,(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩,⟨(R u39 Z1763 39),Z3613,(R u39 Z1763 39),(R u39 Z1763 39)⟩⟩,⟨⟨(R Z483 u2 2),(R u48 Z2235 48),(R (R Z3975 u15 15) u79 79),(R Z483 u2 2)⟩,⟨(R u117 Z1069 117),Z2681,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1426,(R (R Z3096 u59 59) u64 64),Z1426,Z1426⟩,⟨(R u98 Z1841 98),Z3683,(R u98 Z1841 98),(R u98 Z1841 98)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u48 (R u39 Z2016 39) 48),Z3787,(R u65 Z129 65)⟩,⟨Z612,(R u109 Z2309 109),Z4075,Z612⟩,⟨Z1187,(R u117 Z2782 117),Z1187,Z1187⟩,⟨Z1516,(R (R Z3224 u125 125) u128 128),Z1516,Z1516⟩⟩,⟨⟨(R (R Z270 u2 2) u22 22),(R u109 Z2102 109),Z3860,(R (R Z270 u2 2) u22 22)⟩,⟨Z722,(R u109 Z2361 109),Z722,Z722⟩,⟨Z1274,(R (R Z2883 u55 55) u64 64),Z1274,Z1274⟩,⟨(R (R Z1654 u95 95) u128 128),Z3488,(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩⟩,⟨⟨Z405,(R (R Z2193 u47 47) u59 59),Z3934,Z405⟩,⟨(R (R Z966 u81 81) u84 84),(R (R Z2615 u55 55) u59 59),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z2964 u123 123) u125 125),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R (R Z1794 u97 97) u103 103),Z3617,(R (R Z1794 u97 97) u103 103),(R (R Z1794 u97 97) u103 103)⟩⟩,⟨⟨Z528,(R u48 Z2242 48),(R (R Z3980 u15 15) u79 79),Z528⟩,⟨(R u86 (R u82 Z1109 82) 86),(R (R Z2697 u84 84) u114 114),(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨(R (R Z1441 u84 84) u90 90),(R (R Z3118 u123 123) u128 128),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u117 (R u109 Z1886 109) 117),Z3706,(R u117 (R u109 Z1886 109) 117),(R u117 (R u109 Z1886 109) 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u98 Z1932 98),Z3756,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z547,Z2259,Z4048,Z547⟩,⟨(R u86 (R u82 Z1121 82) 86),(R u117 Z2738 117),(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨Z1479,(R u63 (R u61 Z3128 61) 63),Z1479,Z1479⟩⟩,⟨⟨(R (R Z188 u66 66) u84 84),Z2053,Z3823,(R (R Z188 u66 66) u84 84)⟩,⟨Z617,(R (R u109 Z2323 109) u125 125),Z4122,Z617⟩,⟨(R u86 Z1211 86),Z2793,(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨Z1536,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z1536,Z1536⟩⟩,⟨⟨Z329,(R u34 Z2137 34),Z3881,Z329⟩,⟨(R (R Z825 u79 79) u112 112),Z2375,(R (R Z825 u79 79) u112 112),(R (R Z825 u79 79) u112 112)⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z2907 u128 128),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3542,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩,⟨⟨(R u65 Z441 65),(R Z2222 u123 123),Z3950,(R u65 Z441 65)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R Z2642 u123 123),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z1398,Z2997,Z1398,Z1398⟩,⟨(R u98 Z1827 98),Z3635,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u98 Z1948 98),Z3762,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R Z560 u79 79),(R Z2272 u112 112),Z4059,(R Z560 u79 79)⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R u117 Z2748 117) u125 125),(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩,⟨(R (R Z1497 u95 95) u125 125),(R u61 Z3183 61),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z2061 u103 103) u112 112),Z3830,(R u1 Z207 1)⟩,⟨(R u109 Z663 109),(R (R u109 Z2328 109) u125 125),Z4157,(R u109 Z663 109)⟩,⟨(R u86 Z1222 86),(R u127 Z2837 127),(R u86 Z1222 86),(R u86 Z1222 86)⟩,⟨Z1606,Z3335,Z1606,Z1606⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R u98 Z2157 98),Z3903,(R (R Z351 u79 79) u103 103)⟩,⟨Z935,(R (R u48 (R (R Z2458 u16 16) u47 47) 48) u64 64),Z935,Z935⟩,⟨Z1341,(R Z2911 u128 128),Z1341,Z1341⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3577,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩,⟨⟨(R u65 Z449 65),(R u48 Z2229 48),(R (R Z3965 u15 15) u79 79),(R u65 Z449 65)⟩,⟨Z1063,Z2652,Z1063,Z1063⟩,⟨Z1404,(R (R Z3017 u90 90) u114 114),Z1404,Z1404⟩,⟨(R u98 Z1838 98),Z3661,(R u98 Z1838 98),(R u98 Z1838 98)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3773,(R u65 Z126 65)⟩,⟨Z597,(R u109 Z2304 109),Z4064,Z597⟩,⟨(R Z1179 u95 95),Z2753,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z1503,(R u61 Z3187 61),Z1503,Z1503⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z2089 u33 33) u45 45),Z3849,(R u65 Z237 65)⟩,⟨(R Z695 u16 16),(R u48 Z2343 48),Z4167,(R Z695 u16 16)⟩,⟨Z1235,(R u127 Z2850 127),Z1235,Z1235⟩,⟨(R (R (R Z1631 u16 16) u31 31) u64 64),Z3417,(R (R (R Z1631 u16 16) u31 31) u64 64),(R (R (R Z1631 u16 16) u31 31) u64 64)⟩⟩,⟨⟨Z400,Z2170,Z3923,Z400⟩,⟨Z963,(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),Z963,Z963⟩,⟨(R (R Z1367 u31 31) u59 59),(R (R Z2959 u123 123) u125 125),(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩,⟨Z1780,Z3614,Z1780,Z1780⟩⟩,⟨⟨(R (R Z510 u66 66) u90 90),(R u48 Z2236 48),(R (R Z3977 u15 15) u79 79),(R (R Z510 u66 66) u90 90)⟩,⟨(R u86 (R u82 Z1103 82) 86),Z2690,(R u86 (R u82 Z1103 82) 86),(R u86 (R u82 Z1103 82) 86)⟩,⟨Z1427,Z3111,Z1427,Z1427⟩,⟨Z1850,Z3684,Z1850,Z1850⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u48 (R u39 Z2019 39) 48),Z3789,(R u65 Z130 65)⟩,⟨Z613,(R u109 Z2311 109),Z4077,Z613⟩,⟨Z1190,(R u117 (R u86 Z2783 86) 117),Z1190,Z1190⟩,⟨(R u86 Z1528 86),(R (R Z3225 u125 125) u128 128),(R u86 Z1528 86),(R u86 Z1528 86)⟩⟩,⟨⟨(R u86 Z287 86),Z2106,Z3861,(R u86 Z287 86)⟩,⟨Z814,(R u109 Z2363 109),Z814,Z814⟩,⟨Z1277,(R (R Z2884 u55 55) u64 64),Z1277,Z1277⟩,⟨(R (R Z1655 u95 95) u128 128),Z3496,(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z2195 u47 47) u59 59),Z3936,(R u1 Z414 1)⟩,⟨(R (R Z967 u81 81) u84 84),(R (R Z2616 u55 55) u59 59),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R (R Z1390 u95 95) u123 123),Z2965,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R (R Z1795 u97 97) u103 103),Z3618,(R (R Z1795 u97 97) u103 103),(R (R Z1795 u97 97) u103 103)⟩⟩,⟨⟨Z532,Z2252,Z4035,Z532⟩,⟨(R u86 (R u82 Z1113 82) 86),(R (R Z2699 u84 84) u114 114),(R u86 (R u82 Z1113 82) 86),(R u86 (R u82 Z1113 82) 86)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z3119 u123 123) u128 128),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u117 (R u109 Z1898 109) 117),Z3716,(R u117 (R u109 Z1898 109) 117),(R u117 (R u109 Z1898 109) 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u98 Z1936 98),Z3758,(R u65 Z24 65)⟩,⟨Z548,Z2265,Z4049,Z548⟩,⟨(R u86 Z1126 86),(R u117 Z2739 117),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z1490,(R u63 (R u61 Z3137 61) 63),Z1490,Z1490⟩⟩,⟨⟨(R u1 Z195 1),Z2056,Z3826,(R u1 Z195 1)⟩,⟨Z618,(R (R u109 Z2325 109) u125 125),Z4123,Z618⟩,⟨(R u86 Z1212 86),(R u86 Z2794 86),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R u86 Z1540 86),Z3327,(R u86 Z1540 86),(R u86 Z1540 86)⟩⟩,⟨⟨Z332,(R u98 Z2145 98),(R (R Z3897 u15 15) u79 79),Z332⟩,⟨(R (R Z827 u79 79) u112 112),(R Z2381 u112 112),(R (R Z827 u79 79) u112 112),(R (R Z827 u79 79) u112 112)⟩,⟨(R u18 Z1296 18),Z2908,(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R u98 Z1735 98),Z3543,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨(R u65 Z443 65),Z2223,Z3960,(R u65 Z443 65)⟩,⟨(R u86 Z1057 86),(R Z2645 u123 123),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z1400,Z3003,Z1400,Z1400⟩,⟨(R u98 Z1828 98),Z3637,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3763,(R u1 Z99 1)⟩,⟨(R Z561 u79 79),(R Z2274 u112 112),Z4061,(R Z561 u79 79)⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R u117 Z2750 117) u125 125),(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩,⟨(R Z1498 u125 125),(R u61 Z3184 61),(R Z1498 u125 125),(R Z1498 u125 125)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z2062 u103 103) u112 112),Z3831,(R u65 Z231 65)⟩,⟨(R u109 Z664 109),Z2329,Z4164,(R u109 Z664 109)⟩,⟨(R u86 Z1223 86),(R u127 Z2841 127),(R u86 Z1223 86),(R u86 Z1223 86)⟩,⟨(R (R Z1628 u31 31) u64 64),Z3337,(R (R Z1628 u31 31) u64 64),(R (R Z1628 u31 31) u64 64)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R u98 Z2158 98),Z3916,(R (R Z352 u79 79) u103 103)⟩,⟨Z960,(R (R u48 (R (R Z2459 u16 16) u47 47) 48) u64 64),Z960,Z960⟩,⟨(R (R Z1363 u31 31) u59 59),Z2912,(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩,⟨Z1746,Z3578,Z1746,Z1746⟩⟩,⟨⟨(R u65 Z450 65),(R u48 Z2230 48),(R (R Z3966 u15 15) u79 79),(R u65 Z450 65)⟩,⟨(R u117 Z1064 117),Z2678,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1406,(R (R Z3092 u59 59) u64 64),Z1406,Z1406⟩,⟨(R u98 Z1839 98),Z3670,(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2011,Z3774,(R u65 Z127 65)⟩,⟨Z603,(R u109 Z2306 109),Z4068,Z603⟩,⟨(R Z1181 u95 95),(R (R (R Z2778 u22 22) u50 50) u53 53),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z1504,Z3222,Z1504,Z1504⟩⟩,⟨⟨(R u65 Z238 65),Z2094,Z3854,(R u65 Z238 65)⟩,⟨Z701,(R u48 Z2344 48),Z701,Z701⟩,⟨(R Z1260 u17 17),(R (R Z2880 u55 55) u64 64),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z1646,Z3439,Z1646,Z1646⟩⟩,⟨⟨Z402,Z2179,Z3925,Z402⟩,⟨(R (R Z964 u81 81) u84 84),(R u117 Z2525 117),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z1369,(R (R Z2960 u123 123) u125 125),Z1369,Z1369⟩,⟨Z1782,Z3615,Z1782,Z1782⟩⟩,⟨⟨Z512,(R u48 Z2240 48),(R (R Z3978 u15 15) u79 79),Z512⟩,⟨(R u86 (R u82 Z1107 82) 86),(R (R Z2695 u84 84) u114 114),(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨Z1430,Z3112,Z1430,Z1430⟩,⟨Z1852,Z3686,Z1852,Z1852⟩⟩⟩,⟨⟨⟨Z139,(R u48 (R u39 Z2020 39) 48),Z3791,Z139⟩,⟨Z614,(R u109 Z2313 109),Z4078,Z614⟩,⟨Z1191,(R u117 Z2787 117),Z1191,Z1191⟩,⟨Z1530,(R (R Z3226 u125 125) u128 128),Z1530,Z1530⟩⟩,⟨⟨Z300,(R u109 Z2109 109),Z3863,Z300⟩,⟨Z815,(R u109 Z2364 109),Z815,Z815⟩,⟨Z1280,Z2895,Z1280,Z1280⟩,⟨(R (R Z1656 u95 95) u128 128),Z3517,(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩⟩,⟨⟨(R u1 Z421 1),(R Z2217 u123 123),Z3938,(R u1 Z421 1)⟩,⟨Z1023,(R (R Z2619 u55 55) u59 59),Z1023,Z1023⟩,⟨(R (R Z1392 u95 95) u123 123),(R Z2990 u50 50),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R (R Z1798 u97 97) u103 103),Z3619,(R (R Z1798 u97 97) u103 103),(R (R Z1798 u97 97) u103 103)⟩⟩,⟨⟨Z541,Z2253,Z4039,Z541⟩,⟨(R u86 (R u82 Z1115 82) 86),(R u117 Z2729 117),(R u86 (R u82 Z1115 82) 86),(R u86 (R u82 Z1115 82) 86)⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R Z3120 u123 123) u128 128),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u34 Z1910 34),Z3721,(R u34 Z1910 34),(R u34 Z1910 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u98 Z1937 98),Z3760,(R u65 Z25 65)⟩,⟨Z554,Z2269,Z4050,Z554⟩,⟨Z1129,(R u117 Z2745 117),Z1129,Z1129⟩,⟨(R (R Z1495 u95 95) u125 125),Z3177,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z2058 u103 103) u112 112),Z3828,(R u1 Z201 1)⟩,⟨(R u109 Z653 109),(R (R u109 Z2326 109) u125 125),Z4154,(R u109 Z653 109)⟩,⟨Z1216,(R u86 Z2799 86),Z1216,Z1216⟩,⟨(R u86 Z1541 86),Z3328,(R u86 Z1541 86),(R u86 Z1541 86)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R u98 Z2151 98),Z3901,(R (R Z348 u79 79) u103 103)⟩,⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u22 22) u50 50),(R u127 (R u109 Z2420 109) 127),(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u22 22) u50 50),(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u22 22) u50 50)⟩,⟨(R u18 Z1297 18),(R Z2909 u128 128),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R u98 Z1736 98),Z3561,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨(R u65 Z446 65),(R u48 Z2224 48),(R (R Z3963 u15 15) u79 79),(R u65 Z446 65)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z2646 u123 123),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z1401,(R (R Z3015 u90 90) u114 114),Z1401,Z1401⟩,⟨(R u98 Z1836 98),Z3639,(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3764,(R u65 Z115 65)⟩,⟨Z565,(R Z2275 u112 112),Z4062,Z565⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R u117 Z2751 117) u125 125),(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩,⟨(R (R Z1499 u95 95) u125 125),(R u61 Z3185 61),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z232 65),Z2064,Z3832,(R u65 Z232 65)⟩,⟨(R Z665 u79 79),(R u48 Z2341 48),Z4165,(R Z665 u79 79)⟩,⟨(R u86 Z1224 86),(R u127 (R u117 Z2843 117) 127),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R (R (R Z1629 u16 16) u31 31) u64 64),Z3339,(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R (R Z1629 u16 16) u31 31) u64 64)⟩⟩,⟨⟨Z353,(R u98 Z2160 98),Z3917,Z353⟩,⟨Z961,(R (R u48 (R (R Z2460 u16 16) u47 47) 48) u64 64),Z961,Z961⟩,⟨(R (R Z1364 u31 31) u59 59),Z2947,(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩,⟨(R u39 Z1751 39),Z3579,(R u39 Z1751 39),(R u39 Z1751 39)⟩⟩,⟨⟨(R u65 Z452 65),Z2233,(R (R Z3970 u15 15) u79 79),(R u65 Z452 65)⟩,⟨(R u117 Z1065 117),Z2679,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1413,(R (R Z3094 u59 59) u64 64),Z1413,Z1413⟩,⟨(R u98 Z1840 98),Z3680,(R u98 Z1840 98),(R u98 Z1840 98)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u48 (R u39 Z2013 39) 48),Z3784,(R u65 Z128 65)⟩,⟨Z608,(R u109 Z2307 109),Z4073,Z608⟩,⟨Z1182,(R u117 Z2781 117),Z1182,Z1182⟩,⟨Z1513,Z3223,Z1513,Z1513⟩⟩,⟨⟨(R u65 Z239 65),(R u109 Z2096 109),Z3858,(R u65 Z239 65)⟩,⟨Z713,(R u48 Z2345 48),Z713,Z713⟩,⟨Z1273,(R (R Z2881 u55 55) u64 64),Z1273,Z1273⟩,⟨Z1649,Z3452,Z1649,Z1649⟩⟩,⟨⟨Z403,(R (R Z2191 u47 47) u59 59),Z3929,Z403⟩,⟨(R (R Z965 u81 81) u84 84),(R (R (R Z2538 u81 81) u97 97) u114 114),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z1381,(R (R Z2961 u123 123) u125 125),Z1381,Z1381⟩,⟨Z1792,Z3616,Z1792,Z1792⟩⟩,⟨⟨Z522,(R u48 Z2241 48),(R (R Z3979 u15 15) u79 79),Z522⟩,⟨(R u86 (R u82 Z1108 82) 86),(R (R Z2696 u84 84) u114 114),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z1439,Z3113,Z1439,Z1439⟩,⟨(R (R (R Z1877 u33 33) u45 45) u53 53),Z3688,(R (R (R Z1877 u33 33) u45 45) u53 53),(R (R (R Z1877 u33 33) u45 45) u53 53)⟩⟩⟩,⟨⟨⟨Z172,(R u39 Z2021 39),Z3792,Z172⟩,⟨Z615,(R u109 Z2317 109),Z4118,Z615⟩,⟨Z1192,(R u117 (R u86 Z2788 86) 117),Z1192,Z1192⟩,⟨(R u86 Z1534 86),(R (R Z3227 u125 125) u128 128),(R u86 Z1534 86),(R u86 Z1534 86)⟩⟩,⟨⟨(R u39 Z310 39),(R Z2114 u97 97),Z3866,(R u39 Z310 39)⟩,⟨Z817,(R u109 Z2365 109),Z817,Z817⟩,⟨(R (R Z1282 u81 81) u90 90),Z2898,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R (R Z1657 u95 95) u128 128),Z3536,(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩⟩,⟨⟨(R u65 Z434 65),(R Z2219 u123 123),(R (R Z3940 u15 15) u79 79),(R u65 Z434 65)⟩,⟨(R (R (R Z1048 u17 17) u22 22) u53 53),(R (R Z2620 u55 55) u59 59),(R (R (R Z1048 u17 17) u22 22) u53 53),(R (R (R Z1048 u17 17) u22 22) u53 53)⟩,⟨(R (R Z1393 u95 95) u123 123),Z2992,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨Z1799,Z3620,Z1799,Z1799⟩⟩,⟨⟨Z542,Z2257,Z4044,Z542⟩,⟨(R u86 (R u82 Z1119 82) 86),(R u117 Z2730 117),(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨Z1447,(R (R Z3122 u123 123) u128 128),Z1447,Z1447⟩,⟨(R u34 Z1918 34),Z3722,(R u34 Z1918 34),(R u34 Z1918 34)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2569631 ok2569631)
