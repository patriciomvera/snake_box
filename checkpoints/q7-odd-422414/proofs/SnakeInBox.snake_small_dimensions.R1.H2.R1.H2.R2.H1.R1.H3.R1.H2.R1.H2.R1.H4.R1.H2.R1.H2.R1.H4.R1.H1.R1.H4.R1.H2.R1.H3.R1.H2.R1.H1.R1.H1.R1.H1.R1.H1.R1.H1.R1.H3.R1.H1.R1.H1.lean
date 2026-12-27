import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2541410 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 3441023) (lf 141838208024582) (lf 141838208024582)) (lf 1417261) (lf 15906480269) (lf 62129722695761)) (node (node (lf 112711552966797) (lf 131954281152576) (lf 112711552966797) (lf 112711552966797)) (lf 8855301943827497320616) (lf 1540278906820018198) (lf 13872528070710125068344)) (node (lf 117657878806662) (lf 66524279136309) (lf 105181121517887267174711324) (lf 3440927)) (node (lf 30239724199943) (lf 178126521466952) (lf 136904835915945) (lf 3359063))) (node (node (node (lf 11208302727) (lf 138548129792016) (lf 11208302727) (lf 11208302727)) (lf 26941189349415) (lf 1728595) (lf 1085498367650955440)) (node (node (lf 95667109314694) (lf 133055269191766) (lf 95667109314694) (lf 95667109314694)) (lf 11289920815357093109778) (lf 1777753) (lf 14020102025498287898684)) (node (lf 6107389979) (lf 136902151184565) (lf 193522637176920) (lf 3359023)) (node (lf 819750800968704134) (lf 126458200121478) (lf 1630361895557480490) (lf 3514795))) (node (node (node (lf 92368641532038) (lf 119858445107246) (lf 92368641532038) (lf 92368641532038)) (lf 1071953480082833550) (lf 120410953375891) (lf 134156727763122)) (node (node (lf 3422740499) (lf 138554169589866) (lf 3422740499) (lf 3422740499)) (lf 3557187605) (lf 136354006221012) (lf 1056889)) (node (lf 51131384569883) (lf 102816351084699) (lf 1612345848116297766) (lf 3506491)) (node (lf 12416589993) (lf 14564270217) (lf 1941613) (lf 3178861))) (node (node (node (lf 13624254603) (lf 138550679928886) (lf 13624254603) (lf 13624254603)) (lf 97318524526737) (lf 14564368595) (lf 136905641320629)) (node (lf 116558702747794) (lf 30239992635415) (lf 999920078253867210) (lf 3547567)) (node (lf 19193315342) (lf 68723839311917) (lf 1044962122311188646) (lf 3293509)) (node (lf 10994736874783114616842) (lf 5436448843) (lf 130307900154029) (lf 3342709)))) (node (node (node (node (lf 9799024774) (lf 95667175669776) (lf 9799024774) (lf 9799024774)) (lf 4094042157) (lf 5436448785) (lf 13577380161132188991568)) (node (node (lf 1140973579) (lf 1753174) (lf 1140973579) (lf 1140973579)) (lf 8855301943827363070096) (lf 122610110881991) (lf 136905641238713)) (node (lf 1261056277933637652) (lf 66524279136297) (lf 121510733389981) (lf 3178789)) (node (lf 10847144907794660253702) (lf 14228750536) (lf 136904835670185) (lf 3391835))) (node (node (node (lf 13355835527) (lf 1277980) (lf 13355835527) (lf 13355835527)) (lf 1360113478899417126) (lf 63227623530515) (lf 64329148424243)) (node (node (lf 114909770817679) (lf 128657491050586) (lf 114909770817679) (lf 114909770817679)) (lf 102816485367955) (lf 8120901719) (lf 16980541660)) (node (lf 102814874558603) (lf 1116994424628740264) (lf 63229100089443) (lf 3506479)) (node (lf 1384489) (lf 7047028807) (lf 130307900334283) (lf 3342691))) (node (node (node (lf 1138699) (lf 136351119769646) (lf 1138699) (lf 1138699)) (lf 62125695688749) (lf 1089988771796639890) (lf 68727597867123)) (node (node (lf 5570453523) (lf 136355683172466) (lf 5570453523) (lf 5570453523)) (lf 4094074901) (lf 51133398278171) (lf 1056833)) (node (lf 121506572230797) (lf 12550750362) (lf 128108608643271) (lf 3309885)) (node (lf 15637881001) (lf 58829979607051) (lf 68726792478797) (lf 3285391))) (node (node (node (lf 11476885643) (lf 119859250413626) (lf 11476885643) (lf 11476885643)) (lf 132503030849705) (lf 14832836821) (lf 139104933028021)) (node (lf 188423) (lf 1396146124410372118) (lf 999919527894007962) (lf 3244303)) (node (lf 12886220944) (lf 1581121) (lf 66528037642343) (lf 3342663)) (node (lf 129204361732267) (lf 7315529805) (lf 139104127393965) (lf 3449251)))) (node (node (node (node (lf 1543626759) (lf 1179664) (lf 1543626759) (lf 1543626759)) (lf 11879686315) (lf 7583965201) (lf 132507192107185)) (node (node (lf 3154239495) (lf 1966192) (lf 3154239495) (lf 3154239495)) (lf 63225878454323) (lf 122609976631447) (lf 136905574121656)) (node (lf 1946378251) (lf 4362543145) (lf 1135028616763703500) (lf 3309861)) (node (lf 127005338443943) (lf 1468220762355195910) (lf 1117020816129196200) (lf 3244381))) (node (node (node (lf 7305658333200028598407) (lf 128653330300956) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 97318524510375) (lf 63228026183699) (lf 1666395641519685682)) (node (node (lf 7674638247921714299016) (lf 138553095848026) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 133602945163411) (lf 8120901717) (lf 3129472)) (node (lf 120409073868939) (lf 33539064487979) (lf 15705358563) (lf 3309875)) (node (lf 3825606697) (lf 14027399367) (lf 131407411962027) (lf 3178857))) (node (node (node (lf 2885804043) (lf 1490998) (lf 2885804043) (lf 2885804043)) (lf 62126769446959) (lf 6241820755) (lf 68727329415221)) (node (lf 10403111059) (lf 16443154611) (lf 1558296054712647706) (lf 3260675)) (node (lf 990879889489084564) (lf 35738222026797) (lf 128108608413863) (lf 3440961)) (node (lf 32438747504683) (lf 120410282221707) (lf 13429734148749316948012) (lf 3482023))) (node (node (node (lf 9887797121270329483274) (lf 133053390143546) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 106114751766673) (lf 14832803989) (lf 1135041812513849524)) (node (lf 3691175955) (lf 100617327796375) (lf 8389369947) (lf 3424537)) (node (lf 1417385) (lf 1441222253865271344) (lf 66527500754985) (lf 3342667)) (node (lf 102816082649227) (lf 14027432139) (lf 16175194347) (lf 3375485)))) (node (node (node (node (lf 4764917767) (lf 128652524994576) (lf 4764917767) (lf 4764917767)) (lf 15906250925) (lf 131955422757064) (lf 1085498367919587536)) (node (node (lf 783705509597364358) (lf 119861129461846) (lf 783705509597364358) (lf 783705509597364358)) (lf 63225610002451) (lf 999917878962176150) (lf 2072701)) (node (lf 3959644179) (lf 136901614297269) (lf 1135028616360984732) (lf 3162411)) (node (lf 100617059360903) (lf 127008023044231) (lf 59930564976683) (lf 3408225))) (node (node (node (lf 92918464454791) (lf 138548935098396) (lf 92918464454791) (lf 92918464454791)) (lf 131403384971407) (lf 120410953392339) (lf 134706483585203)) (node (node (lf 1204243) (lf 136354877866086) (lf 1204243) (lf 1204243)) (lf 1089973376486105234) (lf 991321) (lf 8658067569)) (node (lf 981886983818403978) (lf 1414163272303001642) (lf 57731273482311) (lf 3506487)) (node (lf 11879653543) (lf 14564335817) (lf 1071986469458690218) (lf 3359083))) (node (node (node (lf 5033517067) (lf 128655075131446) (lf 5033517067) (lf 5033517067)) (lf 35737416572945) (lf 7852466261) (lf 13724936101522781667380)) (node (lf 14161240211) (lf 1499191) (lf 122610379350171) (lf 3350935)) (node (lf 1812127759) (lf 68723570860077) (lf 131407143297191) (lf 3547567)) (node (lf 58827831894059) (lf 119860459298954) (lf 132507057873101) (lf 3424627))) (node (node (node (lf 112711552835723) (lf 117660629778496) (lf 112711552835723) (lf 112711552835723)) (lf 132504104607913) (lf 47834326425623) (lf 66528305946681)) (node (lf 5838921751) (lf 101167352037526) (lf 6241820701) (lf 3490077)) (node (lf 1368103) (lf 12953518240) (lf 136905372803303) (lf 3162451)) (node (lf 837765199746654346) (lf 14832771277) (lf 16040943791) (lf 3539325))))) (node (node (node (node (node (lf 1138823) (lf 3473791) (lf 1138823) (lf 1138823)) (lf 3288703019) (lf 8707854109071898132620) (lf 62129722695729)) (node (node (lf 918828891648401546) (lf 133053792796736) (lf 918828891648401546) (lf 918828891648401546)) (lf 8855234388183685070992) (lf 122610110882003) (lf 13872528070709319761976)) (node (lf 117659959222418) (lf 35737953558569) (lf 139103053766869) (lf 3473695)) (node (lf 56628540203047) (lf 1679561) (lf 136905372803273) (lf 3424599))) (node (node (node (lf 13355786375) (lf 100066027552796) (lf 13355786375) (lf 13355786375)) (lf 26941189349391) (lf 50033618231379) (lf 1085497268139327664)) (node (node (lf 1187857) (lf 136353804124246) (lf 1187857) (lf 1187857)) (lf 102816619602099) (lf 5973401685) (lf 139104664527069)) (node (lf 85232590957988797898440714) (lf 136902151184553) (lf 193522637176912) (lf 3408175)) (node (lf 1035927981531660455) (lf 1646665) (lf 131407546245347) (lf 3539297))) (node (node (node (lf 109960827576454) (lf 126455514972206) (lf 109960827576454) (lf 109960827576454)) (lf 1071952929991475342) (lf 133605092909203) (lf 1099011914909499570)) (node (node (lf 5570224147) (lf 133057014022256) (lf 5570224147) (lf 5570224147)) (lf 7852171315) (lf 136354006221000) (lf 8658034753)) (node (lf 10478164998020038606868) (lf 102816283967642) (lf 1612345848116068390) (lf 3522875)) (node (lf 11879653513) (lf 15638012041) (lf 68727060930667) (lf 3244397))) (node (node (node (lf 10403045515) (lf 105565599039546) (lf 10403045515) (lf 10403045515)) (lf 132503030849709) (lf 14832804051) (lf 139104664576213)) (node (lf 116560313360530) (lf 1396146674501828646) (lf 999920078253867162) (lf 3383707)) (node (lf 106113677893777) (lf 68723839311901) (lf 1071984270166769830) (lf 3342661)) (node (lf 10994736881380184383498) (lf 6241755211) (lf 139104396091597) (lf 3252619)))) (node (node (node (node (lf 1105927) (lf 100065222246416) (lf 1105927) (lf 1105927)) (lf 7315267629) (lf 7583965257) (lf 13577380161132188991536)) (node (node (lf 1140973575) (lf 1785946) (lf 1140973575) (lf 1140973575)) (lf 1466419) (lf 122610110881943) (lf 136905641107641)) (node (lf 1261056277933637640) (lf 8120639543) (lf 139103053766813) (lf 3195173)) (node (lf 10847144912192706764806) (lf 1630279) (lf 1117024664621465800) (lf 3473755))) (node (node (node (lf 11208417415) (lf 117658213859356) (lf 11208417415) (lf 11208417415)) (lf 1360113478899417102) (lf 63228026216531) (lf 63228563054643)) (node (node (lf 97317584773261) (lf 131956025983066) (lf 97317584773261) (lf 97317584773261)) (lf 133603213615283) (lf 729175) (lf 16980476124)) (node (lf 120407060603019) (lf 1116998273120780456) (lf 194621209362531) (lf 3522863)) (node (lf 3288670247) (lf 5973352521) (lf 130307900334251) (lf 3424615))) (node (node (node (lf 1006739467) (lf 138550143057966) (lf 1006739467) (lf 1006739467)) (lf 35737416622121) (lf 1089990970819895442) (lf 66528306159701)) (node (node (lf 10403094675) (lf 138554706460786) (lf 10403094675) (lf 10403094675)) (lf 7852236853) (lf 51133398212635) (lf 3162371)) (node (lf 121506840682637) (lf 102816283967642) (lf 128108608643239) (lf 3350935)) (node (lf 15637749897) (lf 1486237360156401674) (lf 68726792478765) (lf 3375473))) (node (node (node (lf 13624369291) (lf 126456320278586) (lf 13624369291) (lf 13624369291)) (lf 106114751783057) (lf 16443449557) (lf 139104664330421)) (node (lf 450583) (lf 101717107957927) (lf 1810525) (lf 3522833)) (node (lf 368681) (lf 35738222010417) (lf 62129454243913) (lf 3162443)) (node (lf 102815948431499) (lf 5436448781) (lf 1080994218401956012) (lf 3539321)))) (node (node (node (node (lf 2617368583) (lf 117657408552976) (lf 2617368583) (lf 2617368583)) (lf 11611234445) (lf 12396716465226405969936) (lf 132507057856721)) (node (node (lf 9961448974183116652550) (lf 1982578) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 63225475784723) (lf 118211661586583) (lf 136905573990584)) (node (lf 3959660571) (lf 66524816023593) (lf 995415378645057692) (lf 3326245)) (node (lf 100616656707719) (lf 1468229558448218118) (lf 1117024664621220008) (lf 3342685))) (node (node (node (lf 1122313) (lf 131951865233436) (lf 1122313) (lf 1122313)) (lf 131403519221927) (lf 12470404365078758055954) (lf 1666395090623021106)) (node (node (lf 7674638256168252850316) (lf 128658296356966) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 133603213598867) (lf 729173) (lf 1958111)) (node (lf 837755303000948874) (lf 33539064487963) (lf 16242229475) (lf 3326259)) (node (lf 3288670217) (lf 14564270279) (lf 131407411765419) (lf 3211625))) (node (node (node (lf 5033287691) (lf 117659958689846) (lf 5033287691) (lf 5033287691)) (lf 62125695688721) (lf 7852433491) (lf 68727597867093)) (node (lf 12013723795) (lf 16443187381) (lf 1558296054712582170) (lf 3285391)) (node (lf 990879889489084556) (lf 35738222026781) (lf 131407143526599) (lf 3473729)) (node (lf 58827026571307) (lf 129206375243915) (lf 13429788191944845393964) (lf 3506545))) (node (node (node (lf 86321394720907) (lf 136351925076026) (lf 86321394720907) (lf 86321394720907)) (lf 132504104607917) (lf 16443416725) (lf 1135043461982617780)) (node (lf 5838659603) (lf 828762948696850582) (lf 6241869853) (lf 3490073)) (node (lf 1482921) (lf 106115288670369) (lf 66528037642281) (lf 3178833)) (node (lf 129205167055019) (lf 14832738507) (lf 16175194343) (lf 3391869)))) (node (node (node (node (lf 4765048839) (lf 131951059927056) (lf 4765048839) (lf 4765048839)) (lf 15906218125) (lf 114912656949392) (lf 1085498367919587504)) (node (node (lf 79174434898054) (lf 126458199326806) (lf 79174434898054) (lf 79174434898054)) (lf 63225878437907) (lf 972895731106496662) (lf 14020102025498824900700)) (node (lf 6107127827) (lf 106115288719529) (lf 14967070935) (lf 3244331)) (node (lf 127005875364007) (lf 126458200129735) (lf 1630362445917470794) (lf 3440993))) (node (node (node (lf 110510650499207) (lf 105564793733166) (lf 110510650499207) (lf 110510650499207)) (lf 792729753094504590) (lf 133605092925651) (lf 133605898215603)) (node (node (lf 1543675923) (lf 138553901154406) (lf 1543675923) (lf 1543675923)) (lf 1482805) (lf 136903762043093) (lf 1056893)) (node (lf 981886983751221386) (lf 1414163272303001626) (lf 57731273482279) (lf 3522871)) (node (lf 12416524455) (lf 15638077641) (lf 1071986469458493610) (lf 3391851))) (node (node (node (lf 9597722763) (lf 131953610063926) (lf 9597722763) (lf 9597722763)) (lf 62126769446953) (lf 7852499029) (lf 13724936103172250435636)) (node (lf 14161436819) (lf 31339772796967) (lf 121510733439131) (lf 3449251)) (node (lf 157231907782670) (lf 68723570860061) (lf 1071984270166999238) (lf 3178821)) (node (lf 58827026554891) (lf 128656552321162) (lf 132507057873069) (lf 3178869))) (node (node (node (lf 95118293082253) (lf 119859653066816) (lf 95118293082253) (lf 95118293082253)) (lf 132503030800529) (lf 1540279456911474758) (lf 66527500640313)) (node (lf 118209782145171) (lf 100617260679318) (lf 8389369933) (lf 3522845)) (node (lf 30239724216359) (lf 12953452704) (lf 132506789404873) (lf 3277139)) (node (lf 1053937981860438154) (lf 15906513101) (lf 16040911023) (lf 3359103))))) (node (node (node (node (node (lf 1204359) (lf 3506559) (lf 1204359) (lf 1204359)) (lf 4094009387) (lf 1712209) (lf 62129722499121)) (node (node (lf 918828892453707914) (lf 136352327729216) (lf 918828892453707914) (lf 918828892453707914)) (lf 8855301943827497320592) (lf 119311441748167) (lf 113643749955257345633878072)) (node (lf 117659959222406) (lf 4362543159) (lf 121510733455517) (lf 3490079)) (node (lf 56628003266567) (lf 1745097) (lf 136905372803241) (lf 3490135))) (node (node (node (lf 10134610055) (lf 102265050841116) (lf 10134610055) (lf 10134610055)) (lf 26941189316623) (lf 63227757764691) (lf 1990771)) (node (node (lf 10035389090457605750792) (lf 138552827412566) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 100617462112403) (lf 66526426882133) (lf 139104597410012)) (node (lf 102814874558611) (lf 864792845495992488) (lf 193522637144144) (lf 3440943)) (node (lf 1035923583082487942) (lf 5436416071) (lf 131407546245323) (lf 3162467))) (node (node (node (lf 109962438189190) (lf 131953073193006) (lf 109962438189190) (lf 109962438189190)) (lf 1450033) (lf 133605361344659) (lf 133605831098546)) (node (node (lf 3422773267) (lf 136355548954736) (lf 3422773267) (lf 3422773267)) (lf 4094107701) (lf 136354006204616) (lf 1056881)) (node (lf 10478164998020038606860) (lf 12550815914) (lf 1612345298024710182) (lf 3178813)) (node (lf 15637815465) (lf 8560262142083443769480) (lf 62129722712141) (lf 3309933))) (node (node (node (lf 11476787339) (lf 1523770) (lf 11476787339) (lf 11476787339)) (lf 106114751783081) (lf 16443416787) (lf 139104664576181)) (node (lf 1237015) (lf 1396146674501828630) (lf 999920078253801626) (lf 3227913)) (node (lf 10805805200) (lf 95509714816837451367415836) (lf 1071983720075411622) (lf 3162439)) (node (lf 102816082665643) (lf 7315497035) (lf 139104396091565) (lf 3375481)))) (node (node (node (node (lf 1006706695) (lf 102264245534736) (lf 1006706695) (lf 1006706695)) (lf 7315365933) (lf 5436416017) (lf 13577380161132188794928)) (node (node (lf 3154255887) (lf 1884262) (lf 3154255887) (lf 3154255887)) (lf 32439284441139) (lf 119311441649815) (lf 136904835801273)) (node (lf 1269787) (lf 4362543157) (lf 139103053717661) (lf 3227941)) (node (lf 100617059377319) (lf 56630687899719) (lf 1117024664621465768) (lf 3490139))) (node (node (node (lf 13355901063) (lf 119857237147676) (lf 13355901063) (lf 13355901063)) (lf 1360113478899384334) (lf 50033618214931) (lf 1666395641519816786)) (node (node (lf 6493974569610265067656) (lf 133055537627226) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 102816619585683) (lf 66526426882121) (lf 139104597410012)) (node (lf 120409073885339) (lf 1116998273120764072) (lf 194621209395299) (lf 3162419)) (node (lf 3825541159) (lf 7047094345) (lf 130307900137643) (lf 3457383))) (node (node (node (lf 2885787659) (lf 102266795671606) (lf 2885787659) (lf 2885787659)) (lf 62125695688745) (lf 1744981) (lf 66528306159669)) (node (node (lf 12013707411) (lf 138555109113976) (lf 12013707411) (lf 12013707411)) (lf 12416622771) (lf 50033349713947) (lf 3187075)) (node (lf 720662262378037388) (lf 102816283967642) (lf 131407277777095) (lf 3375425)) (node (lf 8560118009301034123400) (lf 1486246156249423882) (lf 68727060930637) (lf 3441009))) (node (node (node (lf 13624500363) (lf 128655343566906) (lf 13624500363) (lf 13624500363)) (lf 132504104607919) (lf 14564368533) (lf 1135043461982863540)) (node (lf 712727) (lf 101717107957911) (lf 6241869909) (lf 3178773)) (node (lf 434217) (lf 1441222253865304120) (lf 62129454243881) (lf 3195211)) (node (lf 129205167038635) (lf 7315628109) (lf 1135037413930401964) (lf 3187075)))) (node (node (node (node (lf 4764852231) (lf 119856431841296) (lf 4764852231) (lf 4764852231)) (lf 15906218155) (lf 132505178579089) (lf 132507057856689)) (node (node (lf 96216999387275) (lf 2031736) (lf 96216999387275) (lf 96216999387275)) (lf 32439284424723) (lf 122609976533143) (lf 136904768684216)) (node (lf 6107144219) (lf 8120705081) (lf 1135028616763703452) (lf 3162407)) (node (lf 127005875314855) (lf 127008023060679) (lf 1925227) (lf 3318163))) (node (node (node (lf 4899086345) (lf 133051376877596) (lf 4899086345) (lf 4899086345)) (lf 96218744414351) (lf 12470512451469814947858) (lf 134706483716307)) (node (node (lf 7674638256168252850312) (lf 131956831289446) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 837769598330101906) (lf 8120901705) (lf 1949918)) (node (lf 981870491076804746) (lf 33539064422427) (lf 16242262243) (lf 3359031)) (node (lf 7046832169) (lf 15638012103) (lf 129207851638955) (lf 3309929))) (node (node (node (lf 2885902347) (lf 119858981978166) (lf 2885902347) (lf 2885902347)) (lf 35737416605713) (lf 5704933397) (lf 68727597867061)) (node (lf 14161207443) (lf 16443154581) (lf 1558295504352788506) (lf 3293443)) (node (lf 990878240020267148) (lf 68723839311931) (lf 131407143526567) (lf 3506497)) (node (lf 58827831877675) (lf 129207314768011) (lf 13429788193594314162220) (lf 3539313))) (node (node (node (lf 95117487743115) (lf 138550948364346) (lf 95117487743115) (lf 95117487743115)) (lf 132503030833297) (lf 1761367) (lf 2039929)) (node (lf 3691175943) (lf 101167352135846) (lf 68725718605853) (lf 3244315)) (node (lf 1482925) (lf 106115221553312) (lf 13282196222757367775272) (lf 3244369)) (node (lf 129204361715851) (lf 15906480331) (lf 16175194287) (lf 3416479)))) (node (node (node (node (lf 9597689991) (lf 133050571571216) (lf 9597689991) (lf 9597689991)) (lf 1062946280693907596) (lf 131955422757008) (lf 8892402629997261095088)) (node (node (lf 95667176464522) (lf 128657222615126) (lf 95667176464522) (lf 95667176464522)) (lf 11289668611578937106450) (lf 999917878962077846) (lf 14020102025498824900668)) (node (lf 3959644171) (lf 136902151184567) (lf 14967062742) (lf 3309867)) (node (lf 127005338427527) (lf 117661167575174) (lf 1630362445917470762) (lf 3473761))) (node (node (node (lf 110512261111943) (lf 1425454) (lf 110512261111943) (lf 110512261111943)) (lf 1071953480082866342) (lf 133605361361107) (lf 134156727894226)) (node (node (lf 1812111379) (lf 131957099724906) (lf 1812111379) (lf 1812111379)) (lf 3825639475) (lf 136903762043081) (lf 8658067521)) (node (lf 1286173) (lf 1414163272302936090) (lf 56631493189671) (lf 3359035)) (node (lf 11342766217) (lf 14027399305) (lf 1062978719843958954) (lf 3457387))) (node (node (node (lf 10403029131) (lf 133053121708086) (lf 10403029131) (lf 10403029131)) (lf 62126769446929) (lf 6241820693) (lf 139104933028083)) (node (lf 1220629) (lf 31339772796951) (lf 121510733373595) (lf 3482023)) (node (lf 19193348118) (lf 68723839311925) (lf 1071984270166999206) (lf 3195205)) (node (lf 58827831861259) (lf 128657491845258) (lf 139104127639757) (lf 3277173))) (node (node (node (lf 112710479126669) (lf 126456722931776) (lf 112710479126669) (lf 112710479126669)) (lf 132504104607889) (lf 1540279456911474710) (lf 13872528070710125199448)) (node (lf 118209782145159) (lf 1515577) (lf 6241755165) (lf 3359007)) (node (lf 56628003282983) (lf 106115221553312) (lf 132506789404841) (lf 3293523)) (node (lf 1053944578930204810) (lf 15906611405) (lf 1080995317913796782) (lf 3383707))))) (node (node (node (node (node (lf 1204363) (lf 3539327) (lf 1204363) (lf 1204363)) (lf 7315234859) (lf 7583965261) (lf 62129454063665)) (node (node (lf 1171471) (lf 138551351017536) (lf 1171471) (lf 1171471)) (lf 8855301943827497287824) (lf 119311441748119) (lf 136905641238745)) (node (lf 5972877321) (lf 66524816023607) (lf 139103053766861) (lf 3522847)) (node (lf 56628540137479) (lf 1745101) (lf 132506789159081) (lf 3359067))) (node (node (node (lf 11208351879) (lf 105563585773596) (lf 11208351879) (lf 11208351879)) (lf 25841409253391) (lf 63228026200147) (lf 64329148555347)) (node (node (lf 88520417992845) (lf 126458467762266) (lf 88520417992845) (lf 88520417992845)) (lf 133602945179827) (lf 5973401673) (lf 16980541676)) (node (lf 120407060603027) (lf 1116998273120780468) (lf 1859683) (lf 3457327)) (node (lf 1035927981128999046) (lf 5973286983) (lf 131407546245291) (lf 3309923))) (node (node (node (lf 109962438246537) (lf 133052584837166) (lf 109962438246537) (lf 109962438246537)) (lf 35737416622125) (lf 981902380739747986) (lf 2007157)) (node (node (lf 5570256915) (lf 138554572243056) (lf 5570256915) (lf 5570256915)) (lf 7852204085) (lf 1794139) (lf 8657969217)) (node (lf 121506840682651) (lf 12550815898) (lf 131407277777123) (lf 3277117)) (node (lf 12416524425) (lf 1663051) (lf 62129722712109) (lf 3342701))) (node (node (node (lf 13624270987) (lf 117660227125306) (lf 13624270987) (lf 13624270987)) (lf 97318524493969) (lf 14295916693) (lf 139104933028053)) (node (lf 188435) (lf 1396146674501730326) (lf 990912328639266970) (lf 3244301)) (node (lf 12886220956) (lf 95509714830349899516968988) (lf 1908841) (lf 3211591)) (node (lf 96218878664843) (lf 6241787981) (lf 132507057627309) (lf 3424633)))) (node (node (node (node (lf 4764803079) (lf 105562780467216) (lf 4764803079) (lf 4764803079)) (lf 7315234829) (lf 62127843385361) (lf 13577380161131920359472)) (node (node (lf 3154239499) (lf 1917034) (lf 3154239499) (lf 3154239499)) (lf 63225610018867) (lf 122609976631495) (lf 136905574121688)) (node (lf 1946378259) (lf 66524816023605) (lf 139103053652125) (lf 3260709)) (node (lf 96218610196615) (lf 56630687883271) (lf 1080992019110232232) (lf 3539291))) (node (node (node (lf 13356032135) (lf 126454307012636) (lf 13356032135) (lf 13356032135)) (lf 1360112928808026126) (lf 63227757748243) (lf 1666395641519816754)) (node (node (lf 7674566190327676371080) (lf 136354072559706) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 133603213631667) (lf 8120901719) (lf 139104597410012)) (node (lf 120409073868947) (lf 1531963) (lf 133606435250403) (lf 3277107)) (node (lf 7046766631) (lf 5436416009) (lf 131407411962059) (lf 3539303))) (node (node (node (lf 1812062219) (lf 105565330604086) (lf 1812062219) (lf 1812062219)) (lf 35737416622097) (lf 5973385299) (lf 68727329415253)) (node (lf 14161191059) (lf 12148170901) (lf 1558296054712647754) (lf 3227907)) (node (lf 8117288054694580748428) (lf 35738222026805) (lf 131407277777063) (lf 3408193)) (node (lf 1400875) (lf 129207314784459) (lf 68727060930605) (lf 3457393))) (node (node (node (lf 7453250302387237781643) (lf 131953878499386) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 132503030849681) (lf 16443482325) (lf 1117027414004367540)) (node (lf 5838921751) (lf 101717107859607) (lf 6241869901) (lf 3227925)) (node (lf 160532187676712) (lf 1441222253865304112) (lf 66527500755017) (lf 3244363)) (node (lf 129204227498123) (lf 7315496973) (lf 1135039063399170220) (lf 3219847)))) (node (node (node (node (lf 2617434119) (lf 126453501706256) (lf 2617434119) (lf 2617434119)) (lf 11879686285) (lf 132505178546321) (lf 132507057660081)) (node (node (lf 96216999387271) (lf 2064508) (lf 96216999387271) (lf 96216999387271)) (lf 63225878470707) (lf 999917878962176198) (lf 1121530463204868280)) (node (lf 50031738724379) (lf 106115288719541) (lf 1135028616763637916) (lf 3309863)) (node (lf 127004935774343) (lf 118210990497927) (lf 59930565173323) (lf 3375457))) (node (node (node (lf 9740205152083120300038) (lf 136349911810076) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 131403384971431) (lf 12470512453668838203410) (lf 134706483716275)) (node (node (lf 7674638256168252833928) (lf 133056342933606) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1089971177462849682) (lf 729161) (lf 8658067577)) (node (lf 981886983818403986) (lf 32439015923739) (lf 1892455) (lf 3424567)) (node (lf 7046897705) (lf 13490512009) (lf 1071986469458690250) (lf 3342697))) (node (node (node (lf 5033385995) (lf 126456051843126) (lf 5033385995) (lf 5033385995)) (lf 62126769446957) (lf 6241853525) (lf 13724918087124272185396)) (node (lf 12013756563) (lf 1098979476296319124) (lf 122610379350227) (lf 3326211)) (node (lf 990879889489035404) (lf 68723570860085) (lf 127008828350631) (lf 3522881)) (node (lf 32438747488267) (lf 128657491853515) (lf 139104396091627) (lf 3391859))) (node (node (node (lf 95118293049483) (lf 1572928) (lf 95118293049483) (lf 95118293049483)) (lf 106114751733905) (lf 48934106587159) (lf 66528306077753)) (node (lf 5838659591) (lf 101167352135830) (lf 8389369941) (lf 3391773)) (node (lf 12081004712) (lf 12953518256) (lf 13282196226605859799080) (lf 3260753)) (node (lf 129205167022219) (lf 13758980237) (lf 16040943847) (lf 3506557)))) (node (node (node (node (lf 10134560903) (lf 136349106503696) (lf 10134560903) (lf 10134560903)) (lf 1433647) (lf 131955422724240) (lf 1085498367919390896)) (node (node (lf 95667176464518) (lf 131955757547606) (lf 95667176464518) (lf 95667176464518)) (lf 11289920813158069854226) (lf 999917328870719638) (lf 14020102025498824769596)) (node (lf 6107127819) (lf 136901614297257) (lf 6241853521) (lf 3326251)) (node (lf 127005875298439) (lf 126457260597382) (lf 1630362445917274154) (lf 3490145))) (node (node (node (lf 110512261177481) (lf 117659421818926) (lf 110512261177481) (lf 110512261177481)) (lf 1071953480082866318) (lf 133605361377491) (lf 134156727894194)) (node (node (lf 1812127763) (lf 136355146301546) (lf 1812127763) (lf 1812127763)) (lf 4094074931) (lf 119311374647496) (lf 8658034801)) (node (lf 51129237069845) (lf 1414162721943142426) (lf 1612345848116297798) (lf 3391803)) (node (lf 15637749927) (lf 15638143177) (lf 1071985919098699946) (lf 3539307))) (node (node (node (lf 11476770955) (lf 136351656640566) (lf 11476770955) (lf 11476770955)) (lf 106114751783085) (lf 7852433429) (lf 136905641320661)) (node (lf 10182981059645553156114) (lf 31339772698647) (lf 122610245066955) (lf 3514795)) (node (lf 19193348110) (lf 35738221912093) (lf 8781695141208057757862) (lf 3227973)) (node (lf 10994520702001000833034) (lf 1679437) (lf 139104127639725) (lf 3309941))) (node (node (node (lf 112711552868493) (lf 128655746220096) (lf 112711552868493) (lf 112711552868493)) (lf 7084346957107568115856) (lf 1540279456911376406) (lf 13872528070710125199416)) (node (lf 100065692762246) (lf 35737953558581) (lf 8389369885) (lf 3408159)) (node (lf 56628540153895) (lf 696397) (lf 136904835915977) (lf 3342675)) (node (lf 1053944579064422538) (lf 14832738445) (lf 1974385) (lf 3408255))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20ea467c43f092d 0x203a41dc25304ba 0x202641d880904a2 0x1bf2407c3b90711) (w 0x23463a6883b8ffa 0x1fa439248d382ba 0x23563fe874c8e4b 0x231246bc8d106dd)) (q (w 0x4840ae48d98972 0x2376457887311b7 0x1d5a46fc0650131 0x23861b887578dc2) (w 0x1d52471c4b91171 0x239638283710dbe 0x1f9a473c10d068d 0x23ae3a888e98fd2))) (q (q (w 0x1f363f387e90f99 0x156a476c3b90989 0x1ff439048ef8a5e 0x23c63f4879a8e43) (w 0x23ce29287e78fce 0x21aa47ac5690cf9 0x1e5a47bc8a70242 0x23ee0b088f99076)) (q (w 0x23f637187fb0d61 0x1fea47fc7fd0fc9 0x1ac43cb89018ffa 0x1cf2482c5251207) (w 0x104440b473d8ffa 0x1b743d64907916a 0xbda484c5450f5b 0x24043f2490b8376)))) (q (q (q (w 0x23d4486c6b11203 0x23fe47f8734921f 0x164a488c2fd05ed 0x100c1c44913837e) (w 0x1c1e3708706922b 0x1f8c3e1491782be 0x5bc2e9870d1233 0x174c48c875e9237)) (q (w 0x7cc12149198702 0x247e0c18228923b 0x434490c1cf0691 0x18d42db49238456) (w 0x249e39087ca924b 0xd12494c10d0691 0x9441b8492b855e 0x22ac2798832925b))) (q (q (w 0x24c619682f6925f 0x1b7c402c8050d61 0x1f4438149338e0a 0x104429249358e4e) (w 0x24e6090815e926f 0x183a49dc1d90455 0xdc4292893d8cf6 0x24fe3a687970f96)) (q (w 0x1cb24a0c2b30011 0xa7c384872d8fda 0xc1c171494382de 0x251e1698672928b) (w 0x1adc32a83570d39 0x9342b9860a9293 0x253601080449297 0x253e1d883b90939))))) (q (q (q (q (w 0x186a4a8c3b1073d 0x19c2dd495384c6 0x98c2ed8955847e 0x156424e495783d2) (w 0x24d40af49598d6a 0x2576075816092b7 0x1a9a4afc2cd0569 0x1cf43a64961842a)) (q (w 0x25962eb861892c7 0x1572377c7e30ddd 0x197432049678336 0x25ae2c1868e92d3) (w 0x1e7a371c6e30fe1 0x25be3aa896d8f42 0x9e41be49718a46 0x1b6e36d873692e7))) (q (q (w 0x148a371c6e30df9 0x1fd43a746fd91f2 0x4ac00449758fe6 0x1ff43c34977824e) (w 0x1d024bcc7970f0f 0x1fd439f497b8dbe 0x1e324bfc6ff12fb 0x4a4004497b92f6)) (q (w 0x1b643b14981824a 0x1ac24c1c7130702 0x8641bd48019002 0x66c11e49858d56) (w 0x26264b7836e930f 0x8b44c5c6dd0e4d 0xbf4173498d8ea6 0x4e40038136931f)))) (q (q (q (w 0x4e63fe8734826f 0xa2c19d47358e9a 0x264e36f87389323 0x1c044cac7e90f05) (w 0x1e024ccc47f132f 0x1b6c38047818ffa 0x1c9c3e888029337 0x267e116899d8d62)) (q (w 0xdea395c6e10e55 0x66c17d49a184be 0x269628383889347 0x1fca3c0c7810f2d) (w 0x1b7c38249a78fea 0x1c160df81768dbf 0x5da4d4c1c50d21 0x1b4c39749ab84be))) (q (q (w 0xe02369c70f0542 0x1b6438949ad8eb6 0x18c12146d982de 0x35c17580090e27) (w 0x26be0f28349068a 0x26aa4d8c65d0d25 0x8441a249ab84ca 0x198438249b386ee)) (q (w 0xd12382c6930d2a 0x224dac34700d2 0x7cc11e49b783e2 0x26ee0f985ba9373) (w 0x18fa4dec26d06ed 0x14bc2dc49bf8cba 0x26364c6836e9383 0x231a4e1c7f50f11)))))) (q (q (q (q (q (w 0x231a4e2c8bb0af2 0x1a3a425c84b04da 0x1b0444249c78cba 0x15f42b149c98d92) (w 0x1c9439b49cb8322 0x1cde139837a8e4b 0x1c9c36e870302c1 0x26664cc81608e4f)) (q (w 0x27360cd85fb0ac5 0x20e24e7c19b0485 0x1fea4e8c35506a6 0x2356358836f11aa) (w 0x5824e9c1f10485 0x1c4c1a448e591ca 0x8b2389c6b303e2 0x254431047278e4e))) (q (q (w 0x186c1dd859092a3 0x44c41749d58c3e 0x24cc0b049d790d6 0x1b1436088c493b3) (w 0x2776151834493b7 0x277e1dc83bf0c41 0x14d24f0c6dd0f9d 0x21224f1c06b0b76)) (q (w 0x17ba4f2c83f0952 0x1ff43dc49e787f6 0xd6c0ec833c8f73 0xcac0b9832693d3) (w 0x5c40ba8328864f 0x27ae12783708657 0x5923ecc7e90fb1 0x19405649ed825a)))) (q (q (q (w 0xfec2f649ef80be 0xf6a4f8c6210c36 0x27ce27184e907e6 0x27d634f897506d9) (w 0x27de42a8183114d 0xd1a4fcc7e50d05 0x258c19d49fb859a 0x27fe392822e93fb)) (q (w 0x1c24500c7ed0d95 0x76c501c16f0002 0x192c3404a0583a6 0x282625c8680940f) (w 0x8ba3ebc7f50fad 0x1b2c0004a0b83b2 0x192431846cb8d9a 0xb9c47f86828d9b))) (q (q (w 0x283610881fc91ff 0x1462507c30506d9 0x258c19e4a1188c6 0x285613c83769427) (w 0x1d0a50bc183045d 0x192434f46e18dc2 0x28261858a088e87 0x21da50cc1830a89)) (q (w 0x1cf43f84a1b86aa 0x16fa50fc33b143b 0x16fa510c06900d6 0x1a0a511c06500ce) (w 0x15a44fc4a258fce 0x289e2eb85b893f3 0x1a9236ec6dd0ea5 0x73c1214a298c8e))))) (q (q (q (q (w 0x1b7636e87ce9457 0x183a516c6470d51 0x175c3524a2f8822 0x28ce043822a9463) (w 0x13844d2c5031349 0x4bc22084e8946b 0x28e6235866e946f 0x1aa239ac73505c9)) (q (w 0x17045144a3b85a2 0x136c1a44a298c5a 0x28fe2758a2c947b 0x8fa3dec7d10f79) (w 0xa5c19d4a418372 0x1eee3fa87ba9487 0xdda522c4650891 0x17043554a478636))) (q (q (w 0x292e37083389493 0xb8a493c9270455 0x9143104a4d8306 0x294623786aa949f) (w 0x1de63ad87ed0ef1 0x225a3b5c7ed0ed5 0x9143064a538c92 0x2114127881a94ab)) (q (w 0x296610f825114af 0x1a8252bc80914ad 0xc2c4424a5b8b86 0x297e1d9839e94bb) (w 0x13a2530c49f0932 0x170c3064a63887e 0x1eae3f487aa94cb 0x299e015802f093d)))) (q (q (q (w 0x138a534c4690711 0x7142c84a6b87e6 0xe22536c6190c3e 0xbea537c46b0782) (w 0x5c41964a718516 0x16f42fb853294e7 0x1a54169867094eb 0x5c41424a778d1e)) (q (w 0x14a443f4285850e 0x28a42cd428790fa 0x159c323868e94f3 0x29f62b3869494f7) (w 0x163a53fc2cd0649 0x2a0634786930392 0x90a541c1c50d29 0x6ec0d24a8583ea))) (q (q (w 0x2a2617d8a8785ee 0xe040008a010eb5 0x17ec2fc85308eb7 0xa3414a8a029403) (w 0xde40e083289517 0x149c31f4a8d86f6 0xbf42b38690951f 0xd32548c2e70a82)) (q (w 0x69417a4a93855e 0x5ba54ac173062e 0x11ac35249839306 0x2a6632e86a4952f) (w 0x221a01fc03f0711 0xe7254dc6bb0d92 0x26242904a9d8766 0x14541c385169313))))))) (q (q (q (q (q (q (w 0x145e3d087d28a2b 0x12623e9c2af05f5 0x11bc31e4a9f887e 0x2a8e21e84e31543) (w 0x1a3a4fec9fd06dd 0x1a4a552c589097a 0x1262553c68f0392 0x5ba554c49f0766)) (q (w 0xffc05846d38da6 0x17dc4e04aab87f2 0x2ab647c85209383 0x4342758aaf82ba) (w 0x29ac2744ab189c2 0x2ace076815c94d7 0x1bfa55ac2af0c89 0x24043404ab78fea))) (q (q (w 0x2ae632489018d62 0x1ffa55dc9030a41 0x1ac42678abd9386 0xcf255fc6bb09e2) (w 0x1ac1ed497f92fe 0x582560c4e309c2 0x2b161728ac39336 0x2b1e16886390cdd)) (q (w 0x19f2564c3fd0bd9 0x186a565c5670c8e 0x170c2cd4acd84f2 0x8c1db8044959f) (w 0x2b462bc8620876f 0x236c3c4cab70f11 0x1d6a55bc12109a6 0x1ac2211c42d0846)))) (q (q (q (w 0x1f463e8842d9006 0x188430c82191591 0x186c2f383889007 0xb441a24ac993be) (w 0x2b56089815c95a7 0x15a425c88f30d05 0x2cc00e804491e7 0x13c4269401d816e)) (q (w 0x2906520824295af 0x25e626889790a41 0xf3436b874b0ee1 0x17742db4ad98002) (w 0x145e28b879e95b7 0x18223cfc2af0c7d 0x1e122b5c56b0816 0x2b7617289939326))) (q (q (w 0x14824cdc99b05c9 0x2aca3c1c78311e2 0x582478c7a30e0e 0x5724cbc47d132e) (w 0x13cc55d4adf9266 0x2a4e0fb8a9295c3 0x1ac2571c4eb1575 0x2b963fa87ff8ffe)) (q (w 0x48456f47f38fe6 0x2ba627f8aba95cf 0x2aea575c39f0935 0x1fcc34d4aed89e2) (w 0x1d8e3b1838095df 0x1e12578c9750d41 0x7dc4a047858f42 0xad400381f895e7))))) (q (q (q (q (w 0xcfc370880695eb 0x23e40ae4af78d62 0x1cee3ac873a95f3 0x2bee35882e5100e) (w 0x2bf624b802d0931 0x125a3e7c7d10f9d 0x1a523e8cafd073e 0xac0d24aff863e)) (q (w 0x2c0e17a82f71603 0x2c02582c12115ed 0x2c0617a82f702e6 0x572583c5f10d69) (w 0x24343414b0981f2 0x2c362b4853e9617 0xbd2587c1c105f1 0x6ec34a4b118636))) (q (q (w 0x18fa589c5810aba 0x1ad258ac661054e 0x1d7c1c04b178bee 0x2c663cb85208ebf) (w 0x244e2ad89130ac9 0xcf439fcae50e7d 0x2c6e2bc868e95cb 0xbda58ec3d30b79)) (q (w 0x48419f4b1f8d16 0x1ff43cb85229643 0x2c8e1c5849a8ffb 0x1fee35887fd0ff5) (w 0x6fc2c747fd89e2 0x19841538640964b 0x2ca609084d2964f 0xe02595c4c50931)))) (q (q (q (w 0xb4433947618ec2 0xbe2596c63d0c8a 0x82c48c4b2f94ce 0x2cc63f3867c9233) (w 0x14fc2a281af0aed 0x1de63bc8380835f 0x13823c6c7a10f19 0x3e41724b3388d2)) (q (w 0x29b62f88a6c966b 0x16e42db806d07b1 0x1cfe39f833a966f 0x2af63588abd09a1) (w 0x186259cc1c906ed 0xc141b84b3b8af2 0xbdc01582f4967b 0x2d0603583d8967f))) (q (q (w 0x25325a1c31d0d25 0x146c531494d837a 0x295e1b48a5694c7 0x149247ac6bf11e9) (w 0x1b045044b458d92 0x255e2fa89569413 0x252a49bc6c5126d 0x1b244c4494b8d7e)) (q (w 0x23ce36088f29313 0x249fc6c3127d 0x1b5c00046d58daa 0x1b3e36780008daf) (w 0x5ba000c6d10001 0x1c2c0b746d18e12 0x1c2e386816e8e13 0x5ba386c70f02dd)))))) (q (q (q (q (q (w 0x1d741c0416f8e22 0x1ac640386b08703 0x1bc237bc7f50ded 0x1e8437946f18fd2) (w 0x1be63d086f88de7 0x1bea375c7590dd5 0x1fb43d246fb8eb2 0x1c463f687648e1f)) (q (w 0x1c6238ac7ed0e29 0x1fbc3b647198fda 0x1c263f787088eb3 0x1b921c0c7ef0701) (w 0x1f8c36746e58fc6 0x1c2e3f1870a8d9f 0x1dda3aec7e30ebd 0x1f24000475f8f92))) (q (q (w 0x1c363e4870c8003 0x1b523b2c7950ef9 0x1e543b046d58f2a 0x1c7e3a5871e8ec3) (w 0x1b5a399c74b0e65 0x119456346d78e96 0x1db603489e28e97 0x1ff23bbc6bb15d9)) (q (w 0x12943b0477d8d76 0xb3c07144a5895a 0x241cc8446895b 0xbb44af479581b6) (w 0x1e9601081a48f43 0x18f422380db0c7d 0x1f8e1a9836c8f93 0x187a3f4c9c30ffd)))) (q (q (q (w 0xeac4c147ed87fa 0x15bc2b889828fdf 0x1ff603481fa8feb 0x201e00280d51511) (w 0x1d324f1c0d9068d 0x1f3c3064ac791fa 0x2bb636e860c8f9f 0x5da5a3c6d50e61)) (q (w 0x2d2e1398b4984f2 0x1912550c4631541 0x1ad25a6c63f08ca 0x154c35a4b4f8be6) (w 0x3cc36b4b51892e 0x2d560b08b5381ee 0x2c6a5abc3610db1 0x2b1c1b84b598cbe))) (q (q (w 0x2d76578836e96b7 0xdba5afc0d5088d 0x23ac3414aed95da 0x108432048eb86e2) (w 0xbdc0ca832c96c3 0xa2c5474b638fa6 0x2d962bc8802951f 0x2d725b3c28b1221)) (q (w 0x186431085c1048a 0x170c3e74b5d8af2 0x3ec07e800896d3 0x2db60dc82f496d7) (w 0x11f4086842109c5 0x1b7c3c280ed1566 0xabc1a34b6f900a 0x2dce1cc849e96e3))))) (q (q (q (q (w 0x5da371c6e30d35 0xdb25bac3210646 0x165c34d4b77958e 0x2de64d384cf0c5a) (w 0x29525bdc6290d3d 0x39456f4a558b82 0x16fc10a85ee96fb 0x2e06077847c96ff)) (q (w 0x18b25c1c0270011 0x3b44cb4b858c8e 0x175c59b4b87895e 0x17443b087c49713) (w 0x260a5c5c20d0f8b 0x18ba5c6c5cf0b9a 0x1da41c94b8f8516 0x199c3544b918dae))) (q (q (w 0x2e5621084989727 0x1a7c17e86470d25 0x2e661aa88d4972f 0x2e6e1b886dd0c1d) (w 0x2e7608a84f509a1 0xd1a403c0db100d 0x2e860868b9f8516 0x16da5d1c029093d)) (q (w 0x1de421a4ba587e6 0x1de636b8768886b 0x2e9e286850f0711 0x1f1a5d4c3870989) (w 0x11a454b4bab8db2 0x112a5d6c4c5152f 0x2ebe24e849701aa 0x156a2e8c7c30ba1)))) (q (q (q (w 0x2ec61ca85f30af6 0x18625d9c3950ab5 0x186a5dac3b50762 0x23ba5dbc61f0776) (w 0x14bc2db48ef8bee 0x19625ddc5f71773 0x18f25dec683058e 0x19f25dfc6630876)) (q (w 0x199431f4bbd977a 0x11fc06184369783 0xfd41ed4bc388f6 0x2f1e0b1837a978b) (w 0x1e463ae87910a01 0x2f262ec83cf0b6d 0x25925e5c51b0d69 0x3f45b949658be2))) (q (q (w 0x2f361d984c496e7 0x182430783ed1231 0xf8c2cd49198ad2 0x1b643db43e387da) (w 0x2f461ca8496979f 0xdb45e9c96f0a41 0x2f5e0958a6297ab 0x2f662b283b50ab9)) (q (w 0x2c0633989471601 0x26225edc12d068d 0x13fc2904bdd86a6 0x2f86202861897bf) (w 0x17c42eb89251461 0x2ee41f98b36924b 0xe6424e4be38a5e 0x2f9e1cb838897cb)))))))) (q (q (q (q (q (q (q (w 0x125a5d4c3831751 0x1bf40ae4be9976a 0xee41df896497d7 0x17c42eb8be917db) (w 0x2fbe31a86a697d3 0x7dc5f8c1290691 0x2fbe5f78b3697e7 0x2fd627280d90891)) (q (w 0x278a33cc6790d3d 0x7b41a449e381b6 0xe141d88bae97ef 0xe141ca8bae97f3) (w 0x2ff60728b9497f7 0x1aaa5ffc3fb0d55 0xf6c2724c018bc6 0x112400380d91807))) (q (q (w 0x191c4804c059582 0x302615782f4980f 0xe22605ca2d1201 0x1a42284c5090a0a) (w 0xdb434f82fd0c8e 0x1e8c3cc8757134e 0x15e45ae84050a46 0x30361cb849c96bb)) (q (w 0xdda607c29b0c61 0xbc0d04c11863a 0x30562f186a49827 0x139421083c714f1) (w 0x304c2ad4a7989c6 0xb3415c4c138aba 0x2d9260bc2fb05f2 0x12843494b658be6)))) (q (q (q (w 0x306e2c183889833 0x307625e84bb0711 0x2f925d9c57f1765 0xfe44074c1f81fa) (w 0x160c53b480f88d2 0x19c43494c21870a 0x2fd65fa84e09847 0x582612c5dd0711)) (q (w 0xdb2052c0a5020e 0x49c271410786aa 0x30a61aa836e984f 0xac0dd82ef0341) (w 0x1a42615c49d0ac2 0x1c5a616c6690632 0x30ac34a47178daa 0xf3c56d4c2f872a))) (q (q (w 0x30c62ef86aa95b7 0x3fa619c6690d51 0x17743554c358056 0xd2406b82b6986f) (w 0x21c0584c39868a 0xe141dd8a769877 0x1b4438c81de94ef 0x20043ec862c987b)) (q (w 0x310615682fa987f 0x29ec3044c4381f6 0x269c3ce89e10d36 0xc643494a7b8f32) (w 0x311e210849a988b 0x2b7a624c2a3068d 0x160457f4c4b821a 0x186c0e08694989b))))) (q (q (q (q (w 0x313e2eb85f10b0a 0x572628c66902ed 0x12242ad4c5381ca 0x2c7e58f863e98ab) (w 0xd12622c6611889 0x31661578c5783da 0x2a6262dc4450c89 0x9d43114c5d934a)) (q (w 0x31862fe86b498bf 0x1382631c0eb02b9 0x2a62632c3fd07ea 0xe0c25f4c678a0e) (w 0x146c6328c1c98d3 0x38c0aa4c6b887e 0x1984155864098db 0x30746358c6698df))) (q (q (w 0x31ae32e86a698cf 0x2a62638c5e50d4d 0x2c0a639c3890bc6 0x5642684c75855e) (w 0x31e600180fe98ef 0xe2263dc1c50b1d 0x4340af4c7d8bb2 0x320610a81f898ff)) (q (w 0x320e1c286671501 0xf364d6876b0799 0x18b431982c30cb5 0x18b62ef86a68587) (w 0x1dae2ed82750c3d 0xe225c0c4ab1701 0x145c3064b939726 0x11ec00c8392990b)))) (q (q (q (w 0x30dc1c44c8788fa 0x322e3a586ac9913 0x1d9a3f3c7e70a41 0xe1428943818702) (w 0x95c12d86d88ecf 0x15c40bf8540991b 0x323e07c816082ff 0xde2648c2bd1285)) (q (w 0xc741bc4c9382c6 0x1d843ef8656992b 0x32661f98a68992f 0x325e1658459192d) (w 0x326e22180fb0931 0x327621d865f0c79 0x325e3508c970d35 0x175c5f68a970711))) (q (q (w 0x238647087a2952f 0x2b3230ec5c10c39 0xacc1a64acd8afa 0x3286397829c993f) (w 0x1f7a651c28b0c65 0x11146134ca58ec2 0x329e230844a984f 0x32a62ad83bf1225)) (q (w 0x17aa598cb310a49 0x181c1b84cab870e 0x23a43a685250d06 0x201440088fd12da) (w 0x32b628b860e8c0f 0x11f2657c411126e 0x10ac23d4cb18856 0x32d64a083469967)))))) (q (q (q (q (q (w 0x265e076842b132d 0xcf24fcc8fd13f1 0x3bc173497b92f6 0x32e614582f4996f) (w 0x1cce14e87330ec5 0x2b1265dc6690d25 0x1a8c3474cbd81d6 0x330633286a8997f)) (q (w 0x1a52661c73b05cd 0x8643534cc58646 0x33262a786b4998f 0x19c2665c24506ed) (w 0x333e3488ccd88d6 0x32162088c85126d 0x1672668ccad0a49 0x45c2684cd3839e))) (q (q (w 0x27842b3860e99ab 0xac06a800899af 0x336e0f8834899b3 0xd3266ec31510bd) (w 0x25c4614434d83e6 0x14bc2df497189e2 0x33861ad86a099bf 0x2aea578caf11851)) (q (w 0xc545ea4ce38972 0x47436b4bd58972 0xd741b64ce58232 0xb1c34f4ce7861e) (w 0x1b42674c35d06da 0x1b52675c2470496 0x2f72676c11b023e 0xc341b64bdd89e6)))) (q (q (q (w 0x92c0b74cef869e 0x4b41a44cf1848e 0x11ac230863c99e7 0x33de04b824099eb) (w 0xd22137c26f047d 0x14bc67a4cf983e6 0x33f6131823e99f7 0x90a67fc05315b1)) (q (w 0x2662506c241141a 0x6442ae499981da 0x2d7e2308b5e9a03 0xf62681c2ab0689) (w 0x34162df85b907ea 0x130626083850985 0xdea261cca51779 0xacc1a34bbd84e2))) (q (q (w 0x341e3648804994b 0x23ae128856911d5 0x2dc0e583c30039 0x342e10c86aa9a13) (w 0x2dfa686c1bf034d 0xe225bfcbb90a5e 0x198431f4bb9877e 0x64411e4d0f8556)) (q (w 0xd2406b83449a23 0x345635d8aba9a27 0x11a68bc11502bd 0x287452d4d19838e) (w 0x138a4f4c35b13d2 0x5e41164d1b934a 0x347e2e0859c9a3b 0xada68ec72b1a39))))) (q (q (q (q (w 0x336424e4d2185a2 0x11a42714cd9892e 0x185c10a823e9a47 0x98c4ea46178bda) (w 0x7644934d2582e2 0x348c1c4492794ca 0x12641d98d2394d6 0x284c1b74d27893e)) (q (w 0x34a6653849c9427 0xad2695c0d30011 0x34b6322863d05a2 0x2982697c5cb0d39) (w 0x10fc3224d318882 0x18f416886449a67 0x8145014d35887e 0x34d415a86449a6f))) (q (q (w 0x17d435a4d39887e 0x34f60cd82f89a77 0x68269fc2150c35 0x35062ad8565037e) (w 0x32062df8c810b6d 0x60c50b872505d1 0x285e1ca83888e4b 0x5cc0dd82b905ed)) (q (w 0x280a6a1cc17034a 0x144a6a2c18502fa 0x1aa43538d4787fa 0x352e27f89e89a93) (w 0x18c21c0c3810721 0x1cac1144d4d8fae 0x354614b82e29a9f 0x2cf26a9c2d10d4d)))) (q (q (q (w 0x9cc1bb4b3d84a2 0xefc1da849c9aab 0x1b3c37380709aaf 0x85410d806e80e3) (w 0x12640148a5e8dcf 0xa42b24a5f893e 0xe546914d59804e 0x167a691c49f0932)) (q (w 0x8642f54a499492 0x32e26adc3770d4e 0x1b84114833902f2 0x10f468d4cb98e56) (w 0x15e42ae4d5d8712 0xa341ab83389abf 0x358e2f486aa9ac3 0x29c263ec9df18f9))) (q (q (w 0x14a43174a7182f2 0x359e32e879e9acb 0x1a426b4c5830c31 0x1a9a5dcc95f1772) (w 0x137c35a4d6b8bba 0x28f43544d6d8b4a 0x1ad426b86a8947b 0x257c3538a3d0b4e)) (q (w 0x30741df87c90d22 0x18f406d8d6b0712 0x135e67a865d0c7e 0xb3451ec62d02ed) (w 0x18fc26b8693154e 0xfd42df44d78cba 0x2344084d6b8b72 0x225c3bb888a9adf))))))) (q (q (q (q (q (q (w 0x35ce07589d89ae3 0x8ba6bac25110ed 0x60c4cf499d933a 0x2cf63638b3c9aef) (w 0x35e61df8cf5097d 0x135c6bc843f1ae1 0x2e026bcc63d0942 0x214444480ef15ba)) (q (w 0x2936526883c95bb 0x1084145843f15b9 0x18f46bc869105fa 0x1b144004b818c7e) (w 0x223452686db1122 0x120c35a85f910a2 0x1a4417e8b810f92 0x18fc31e828b1af2))) (q (q (w 0x44c4144a4d99ea 0x44c4194b8190ca 0x31a45bf4d7990de 0x17dc24187c909be) (w 0x33d431e84d7162e 0x7043484a4d949a 0xe242c489df16ff 0x16fc68781ed02ee)) (q (w 0x1f245e484df1772 0x293458385f10906 0x18fc31e80db19ea 0x17c42ed85b889bf) (w 0x2d065a08348949b 0x35ac1c4843d0b7e 0x2a9c166817703da 0x18fc06d869312be)))) (q (q (q (w 0x2b125dcc63d09be 0x35b43e44c6981f2 0x1b1c46347c98c7a 0x1f2421f8b409adb) (w 0x16fc2dc8bb9070a 0x5dc4af81ed1ad6 0x137c5538693059a 0x1f2631f863d01b6)) (q (w 0x21425dcc6b90c11 0x940588d6f158a 0x39417e883d01fe 0xeec1e185f90516) (w 0x29342fb8a811aae 0xb340bb895f03da 0x18f406d8aa70d26 0x1acc26f868f0c7e))) (q (q (w 0x2d042de4d7b8f92 0xf625a0c1ed0432 0x35ec10d85bd00c2 0x2a041c1843f1682) (w 0x7b452687c90bee 0x1a4c166817712be 0x18fc31e80db154e 0x35d430547c989be)) (q (w 0x2b7617e8adc9683 0x35d604380b11add 0x137c34987c915b9 0x18fc31e84210516) (w 0x1f2652586b089bf 0x17e45424a4b86aa 0x77c36a871c950b 0x8f40318b8295bb))))) (q (q (q (q (w 0xd246898b83847e 0x112a6bec1e51af7 0x19ba6bfc4db08c6 0x1aac6c0c6a708de) (w 0x36160f281769b07 0x361e2fa82631705 0x362631f8b4d128d 0x1a026c5c5f50479)) (q (w 0x2f641ce47e78fce 0x36362978564873b 0x8f26c7c52f0ab9 0x30c26c8c1c10376) (w 0x111a6c0c5df1b02 0x29443374d9388c6 0xff42fa85ea94a3 0x258435486a703f6))) (q (q (w 0x17ac2fa81fa9b2b 0xe1c23786ab042a 0x17d46924d979b2a 0x16e26ccc5e51a4b) (w 0x366e2fc81e90bbe 0x19b26cec2cd0689 0x1044448466d94a2 0x13c4279883894a3)) (q (w 0x3686500863e9b3f 0x22ba6d1c4b9106d 0x355c2c84da58972 0x36a62fd86b49b4f) (w 0x24526d5c41111e5 0x175c30d4dad883e 0x1b643d4852a9b5f 0x36ce2218a609b63)))) (q (q (q (w 0x34626dac19905f5 0x17e46824d198782 0x36e62fb85629b6f 0x2caa6ddc2b7068d) (w 0x2cae1c183870896 0x36ea6dec1eb0691 0x13fc4584dbb93f6 0x224a6dfcd9f105a)) (q (w 0x1fd445d4dc194a6 0x20726e1c6490c9a 0x1aa26e2c8210c92 0x17cc2984dc788d2) (w 0x1e0c6584dc98be2 0x372e29488568f07 0x17aa6e6c06714c5 0x1a9c0f98dcf87fa))) (q (q (w 0xb4c6ce8dd18d52 0x37560dd82409ba7 0x24726dbc1f31b6d 0x191c5b0491d8bf2) (w 0x375e191837c96c3 0x376665280d90c81 0x373e3538dcf0d51 0x374c1bc4ddb85a6)) (q (w 0x126457e80fe9ba7 0x377e0c78cf69bbb 0x10626f0c0970475 0x184e1fd83bb0c26) (w 0x378e012802b0481 0xbd46958de58d66 0x26942894de785f2 0x11bc5d383f91bd3)))))) (q (q (q (q (q (w 0x29360f48a4c9bd7 0x1a4434983bf1649 0xe1459286949bdb 0x37be6f6867108d6) (w 0x6c416283e70fdd 0x1a7434d86090412 0x13923f7c6b90c16 0x107a6f8c3d50256)) (q (w 0x106a20ec41d0706 0x1a41a3441f870e 0x8f26f9c2d115a6 0x37d635982150432) (w 0x37de120806503f9 0x7040dd81711b22 0x37ee2b4860a9bf3 0x18dc2994dfd84a2))) (q (q (w 0x38062eb86aa9bff 0x37ae3538deb0d55 0x380e2bc85f30c35 0x1642702c06b0265) (w 0x381e30f86230be6 0x2aea704c6690d4d 0xc8c1bb4e0b8d92 0x383e24582f89c1b)) (q (w 0x164a708c4170711 0x384e34681c9077e 0x23ba70ac1d90b39 0x348a477c3bf0766) (w 0x72417c4d238a36 0x386627586aa9c2f 0x233270dc06b0275 0x1aba70ec6bb0d82)))) (q (q (q (w 0xc7417a4e1f974e 0x1b241828b5a9c43 0x14a4484842c9c47 0x389618e86949213) (w 0xb4431c80db0571 0x38a62fc86b49c4f 0x38ae25584b91145 0xbd2716c4ab1111)) (q (w 0x17ec4e74e2f85a2 0x38c611986b4939f 0x38ce24b83b50fa1 0xdda71ac9ab06ed) (w 0x19411e4e3784be 0xbd406982b89c73 0x38c417a4e3b85f2 0x38fe2f586ae9c7b))) (q (q (w 0x9024aac1f512a9 0x10040414e399c72 0x5440ab86ab00ba 0x1a442358c7c9c83) (w 0x90263ec69513e2 0x27c2721c1c5037e 0xed434a4e458b0a 0x1a547154e47892e)) (q (w 0x9cc0bb4e498942 0x393603080849c97 0x393e138827702ed 0x374145864705ad) (w 0x269c0a1833b0d3e 0x1bde1ad86f712fa 0xe22728c0ed10a5 0x121c5af466b8cd6))))) (q (q (q (q (w 0x35fe06c8d7e96bf 0x2f22467c51b119d 0x17e44dd4bc98be2 0x2cee2f98b3a9377) (w 0x30a2566c5f31599 0x17cc4e54c298d7a 0x299635c8a649397 0x296a3a1c6b70e85)) (q (w 0x17ec6884a5b8d72 0x36be2f88dae9a23 0x2fe26dac0fd1b69 0x1adc6734bf98772) (w 0x394e0ba8d8099cf 0x25526fec6bf1bf9 0x1b241b649558bf2 0x391e25e8e469cab))) (q (q (w 0x352a4f4c6b913d1 0x5d46e94d4b8d8a 0x385e0df8e169ba7 0x243a722c1711c89) (w 0x1adc55c490f8d7e 0x27d635e89f49573 0x32125eac6c117a9 0x1af46744c858d8a)) (q (w 0x2d063628b4099d3 0x370a598c6c11661 0x1ae453d4dc38c96 0x2d762f98b5c94f7) (w 0x27604e8003013d 0x27e08180050209 0x3762081c6c50ad5 0x141c61b41058566)))) (q (q (q (w 0x2f8e2fb8be28ad7 0x2e624b8c6c912e1 0x1af45254b998d7a 0x23ae36388ea9497) (w 0x2462493c6b9124d 0x1b245ae49198d7e 0x376610a85ea96bb 0x395e36786e90125)) (q (w 0x18fa72cc32b06ed 0x2e8a72dcb4d0ce6 0x66460b4ba3804a 0xc00281329cbb) (w 0x27d61b189f49cbf 0x1502730c4eb09c5 0xc5c1bb4e638a52 0x38e410a81fc9ccb))) (q (q (w 0x39940bb4e67847a 0xc6c18b81769cd3 0x17b61c185ec9cd7 0x1272736c3f107b1) (w 0x6344ea4e6f873e 0xbe2738c5f50336 0x17b42c84e73804a 0x17b60cd8dec8b23)) (q (w 0xbe273ac1e70011 0x1a45c14e778bda 0x15745ec85929cf3 0x22ec2b488cc9cf7) (w 0x16dc03681f89cfb 0x2f3c2ba4e7f8b72 0x108e1c68422979f 0x3a0634882d105ed))))))))) (q (q (q (q (q (q (q (q (w 0x17ba71ec2a71c79 0x2322741c5b91ad6 0x26aa45bc8b70ad2 0xe742b24e85862e) (w 0x228432488a4873b 0x3a2623284989d0f 0x112745c0d10269 0x51c0b24e8d8786)) (q (w 0x3a4617583449d1f 0xd1a749c2731821 0x1ff41a34e9581a2 0x3a660ba89dd1d2f) (w 0x362274dc279148d 0x17943554e9d855e 0x396c0ca85309d3f 0x31c2750c2af1812))) (q (q (w 0xd12751c5e50cda 0x6e46044ea5842a 0x3a4411d4ea798ea 0x3aa60e783449d23) (w 0x19c2755c2a302ed 0x19244614ead88ca 0x13d44574eaf918e 0x8c41bb4eb1906e)) (q (w 0x1c343a34eb393ba 0x3ad613283768e8f 0x1ac09a4eb78646 0x19fa75ccd130692) (w 0x17e46bd4ebb8ad2 0x10fc31e4ebd83e6 0x3b0621f8afc9d7f 0x446088810f0dad)))) (q (q (q (w 0x1392761c0e90dad 0x191c75f4ec5825a 0x9be2fa826e9d8f 0x3aaa53aca750b75) (w 0xbda764c27104ee 0x3b2e1578c090056 0xac0c98eab05ed 0x3b3e64687629d9b)) (q (w 0x376a768c1630505 0x35fc3544ddb82ea 0xecc5344ed38e96 0x111a534c499093e) (w 0x32ac3374ed589b6 0x158a655cdcf1b06 0x3b5e2988a010732 0x1a4a76cc4dd1d71))) (q (q (w 0x39ca76dc66708d2 0xee434a4e73804e 0xa8c3384edd8776 0x6641214edf855e) (w 0x24742fc8a229dc3 0x32ac10c8d829dc7 0x3a0c10c85b89dcb 0x16462c889f09dcf)) (q (w 0xbd2774c0fb05ed 0x10847304eeb8336 0xbe40ca8eaa9cc3 0x122c0804eed85ee) (w 0x1adc3f987429ddf 0x13445b0869e8e87 0x23f43c687f116c3 0x333c7124ef1900a))))) (q (q (q (q (w 0x1a52779c585199f 0x23fa77ac691199a 0x3be18584af01de 0x26a47fc29705c9) (w 0x179430b837b0152 0x1c30d83fb0bb6 0x68407f82730c42 0xbbc0158177064a)) (q (w 0x2c6c2b182d30376 0x17cc24584950d2a 0xc7c0bb46178af2 0x2bf277cc3191def) (w 0x3bee666867108ca 0x8542fd85a703f5 0x1a40368a629dfb 0x3c0619286929dff))) (q (q (w 0x5da781c1e51a25 0x146c4454f058636 0x22340c188509e0f 0x3c2e15282f49e13) (w 0x24e4786c1131059 0x18543484f0f82be 0x285462883770d4e 0x1a4230ac37704e6)) (q (w 0x4847864c518cba 0xc842f281769e1b 0x304a788c6150646 0x17c45134f138be6) (w 0x3c565ba8614944f 0x31c2789c5791e25 0x9cc30a861b0d12 0x20f278bcf111e2a)))) (q (q (q (w 0x3c5e78b8f198bea 0x265a78dccbd10a5 0x31a442a8f1d8956 0x3c7c634885c9e3f) (w 0x35bc5fc828b1e36 0x58c0a3841b068e 0x31ac18e82fd0a26 0x1acc39b86671e2e)) (q (w 0x1a2431183f90c36 0x3c5413986150d4e 0x105c4d24bf99e22 0x1a24311873702ca) (w 0x9cc78886150d4e 0x2fe65fc850b1e2a 0x217442a8f1d10a5 0x21ac6a282e690a7))) (q (q (w 0xa5c14c828f0db6 0x224c0b08ac50e02 0x7fc024885301d6 0x142c0a58baf043a) (w 0x106c0b28d6f0762 0xfe410f8c6b0402 0x58c20b8de88297 0x17cc1fc837b0296)) (q (w 0x186c6d786230d66 0x1a9c344868b0cce 0x9cc30a831d05fa 0x2fe478b8f111e2a) (w 0x1fea0a5cf110d56 0x1b0467146158d82 0x54402e808290a7 0x1b04482485d82ae)))))) (q (q (q (q (q (w 0x2fe608a8824958b 0x24e26f4c0eb1ca1 0x1c9a728c22b126a 0x21ac075808d0306) (w 0xf1c2cf4f11901a 0x2347284f158b82 0x353e6a786b09e2f 0x3c6e42f81831171)) (q (w 0x157278bc1d91e2d 0x10fc6934f1d8be6 0xefc4674d278a36 0xee44674f1f876a) (w 0x15247194f218762 0xe2464c8aa1119e 0x138c5358a631e3e 0x10b278fc43f0a36))) (q (q (w 0x14469b4f238d72 0x2a3a792c22d0452 0x19fc4a285410c8e 0x2a3e47486db0f56) (w 0xdba793c2ab1781 0x1540f04f2984a2 0x17ba0f0c3390676 0xb1c0b74f2b8802)) (q (w 0x16046624f2d835a 0x37cc74a8008998b 0xb4c17a82f70056 0x1e245ce4f2f85a2) (w 0x53403e85109e63 0x23c36a4f3382a2 0x93c04688e49e6b 0x14843238c189e6f)))) (q (q (q (w 0x20244404c198d3e 0x60c459480994b2 0x2966116893b10b2 0x385279cc1c10501) (w 0x70c1404f3b8b86 0x2d6a79ec0b3015e 0xbac11e4f3f860e 0x7ac4954f41868a)) (q (w 0x3d1615786409e87 0x1cd618287351679 0x29ca7a3c0d30931 0x66c6fa4a7382ea) (w 0x3d2e0bc8e7a9e93 0x57a7a6c18f0481 0x1d827a7c121011a 0xc5472a4f5189ee))) (q (q (w 0x2d5e1ae8b569ea7 0x38e412080971281 0x3d5e64687e09eab 0x1d8a7acc4fb0fe9) (w 0x195a7adc4fb09ee 0x16fa32bc2c71eae 0x13ec7a84f5787aa 0x3d763128e3a9ea3)) (q (w 0x62a551caa30711 0x62e114822b0026 0x1b627afc0170311 0x2402184c3090602) (w 0x6340bb4f619c56 0x3d960f883449ec7 0x62a7b3c1250011 0xe220c5c6d10e2a))))) (q (q (q (q (w 0x60c2a04f69887a 0x3db60fa823e9ed7 0x1ef42ce4f6f9446 0x3dce27885229ee3) (w 0x2e327bac6d71eb5 0x1d8a7bbc4b1096a 0x3a5417b43098612 0x3dee08e86ca9ef3)) (q (w 0x17427bec5790d21 0x98c0bb45d18e16 0x16ea7bfc2690e17 0x134a7c0c5d9079e) (w 0x2d827c1c6a10b32 0xf325b0c9a71386 0xc8434943cd8756 0x10447b94f858cc2))) (q (q (w 0x3d43654f738d72 0x441d5875a9f0f 0xfac025845f0176 0x57429085230d3e) (w 0x1fc40a2814302be 0x1cf437c86df12da 0x44c27f833b0e82 0x2f1a025c6bb06b6)) (q (w 0x13c45f540bb84d6 0x26f20a1c6bb0242 0x15f46d743eb859a 0x1aac5db8ba688bf) (w 0x170470c46f98bca 0x25b43068523178f 0x3e263a9875513c2 0x3b3a7c5c2170299)))) (q (q (q (w 0x9c6864ecf880e 0x3e362798cd49a1b 0x1b4232dc4530cb5 0x104430647158e2a) (w 0x3e4632e86a89f1f 0x37e27c9c2d30d51 0x37e60e485f51b5e 0x2e627cac6bf1d75)) (q (w 0xea42bb4f9784a2 0x38527ccc5410a8a 0x5d41924f9b8b82 0x277c1fe83889f3b) (w 0x34243114f9f8c3e 0x46414a8af69f43 0x8bc0ac82e89f47 0x6040bd8a029f4b))) (q (q (w 0xce408e83591f4a 0x1cac6b08fa315ee 0x5ee35886e10e76 0x1b440c0c1191ef5) (w 0x3dee0788f869ac3 0x1ea43db852d1f31 0x1ea619083788a5b 0x13c434f4f8782ee)) (q (w 0x1f260ec87c89f47 0x2dda4c7c0e5131d 0x196c3194fa78d92 0x14bc26b465b8c5e) (w 0x3eae122822c9f53 0x3cd27d6c9a50d51 0x36c15a4f358122 0x14ac79a87a69f5f))))))) (q (q (q (q (q (q (w 0x182c1d685748f4f 0x15d6104820d0c1a 0x175c7d8c5f10c3d 0x3ed679a816e9f67) (w 0x318a7cfc4691f3d 0x3ede17387390dbe 0x3ee66dc85350ac1 0x2d827ddc9350455)) (q (w 0x4844c884f10242 0x3ef62c281769323 0x3efe10882190b75 0x187c31085e71835) (w 0x384620a8e109837 0x9d40bb4fc19836 0x3146484fc384f6 0x782648c33d0672))) (q (q (w 0x78638f8c8d0522 0xbd471c8de31a55 0x37ba38fc19b1a7a 0x37e27e2cded05a2) (w 0xb4c3534df984d2 0x379e71c8de69f8f 0x37aa7e4c5290c65 0x31ea7e5c61f176e)) (q (w 0x31ee4d88c51077e 0x31447c883bf174d 0xefc3494fcd9362 0x30b661686690b1e) (w 0x19627e7c2a71781 0x196633f868308b2 0x17525d5cbab0ba9 0x94446a4fd187ca)))) (q (q (q (w 0x3f563348dce9fa7 0x183a7ebc7b71f31 0x72430d4a7d94fa 0x3f6e79a8cf09fb3) (w 0x38ea7eec18d1c75 0x39417c4fdf8cd2 0x2fd27f0c16102f2 0x3efa7f1c6670b4a)) (q (w 0x31f430d4fe580ce 0x134107807098fb 0x1a8407380e907de 0x269c56a8145067a) (w 0x1e6438386fb0dc2 0x136089835b0f46 0xc742bc826d1605 0x20d4324883880e3))) (q (q (w 0x83e5a382a0828b 0xa8646684f1115d 0x379a1f7c8fb0a49 0x7c45f846fb8332) (w 0x14842548894968f 0x1b3c37a812297e3 0x58449a822e8247 0x24d636a8cf08deb)) (q (w 0x30627f3c2150691 0x20ec3cb86ff134e 0x3fa6120883c9833 0x2c62107c0c5041d) (w 0x9641b84b198942 0x3e44cd8b089fd7 0xd963a383649337 0x16ea3a3c52f1ad5))))) (q (q (q (q (w 0xd8c4144fed8bc2 0x3fc62c28c7c9fdf 0x1a527f9c2ff0da1 0x3fb27fac3890b12) (w 0x13fc44b4ff783da 0x2fc65f88ff99052 0x20427f8c2791fe1 0x15e44f84ffb94a2)) (q (w 0x3ffe10883489ffb 0x37cc0bb500186ee 0x2be60868af89be7 0x158a801c115155d) (w 0x24467650058b02 0x40260a38346a00f 0x16da805c46f1dbd 0x13c4445500d8802))) (q (q (w 0x12fa808c521201f 0x1a4c3488469077e 0x40562c48388a027 0x79480bc261047d) (w 0x406e1828850a033 0x297266ec30519b9 0x11d46f44a5d860a 0x99c0c68240a03b)) (q (w 0x6345878240a03f 0x408e0888762a043 0x40963c6847709a1 0x206a813caa702ed) (w 0x6e46095029811a 0x40b67bd89aca057 0x2aec402902515bd 0x3cbe79786a6a04b)))) (q (q (q (w 0x11f2801c4f32005 0x2aec56f87850992 0x3a5c1a244c9900a 0x1aac26c83469d2f) (w 0x161413d861aa05f 0xc1c40550318d66 0x16b40fd5033903e 0x1d2c7f384e700da)) (q (w 0x4b435483470d56 0x2aea81accf30a16 0x40de4808a3f947e 0x2f1281cc5870c41) (w 0x21ea2d6c06d0b5a 0x13c440a4bc58efa 0xd8c463503b9042 0x18c09a503d9066))) (q (q (w 0x410636587c0a07f 0x1d8a821c76119e1 0xbe227ec4fd09f2 0x5e41174d1d9a3a) (w 0x411e3838d16a08b 0x4092824c3630e85 0x39468e50258242 0x1cfa68ec9d90d62)) (q (w 0x71413f504b8516 0x41360ca8e3a84ff 0x24e25e1c3a51785 0x2e6457286df0446) (w 0x413e0908355100a 0xbe2828c1b90c35 0x41560bc905385fa 0xdc282bc3350455)))))) (q (q (q (q (q (w 0xcf282ac22d20aa 0x1d543a0836f0446 0x416e2bc8694a0b3 0x1a6c34f83e91715) (w 0x128428f8a7c9717 0xf8426947d58faa 0x13bc3ff87fb1386 0x41767558b0294fb)) (q (w 0x417e00180050269 0x41861b6892d2079 0x5da831ceab068d 0x4196624834903d6) (w 0x419e098812f0011 0x41a61a482130299 0x5da835cb571eb5 0x1409d506d85a2))) (q (q (w 0x484426506f8006 0x187c13f8618a0e3 0x143c6b1427f8d66 0x240949064a0e7) (w 0x187c7f38eaaa0eb 0x1b0c1288f3ea0ef 0x26d459f8008a0f3 0x1dae359876aa0f7)) (q (w 0x413a4ffc9ff05d1 0x1b1c7e9504f8d7a 0x7b42ed821c9fa7 0x3b7c349507d80f6) (w 0x177c1ec85baa0ff 0x146c359907303da 0x7240dd855ca0e7 0x1acc68250818d66)))) (q (q (q (w 0x354e6a98d829a0b 0xd1a841c6610d25 0x170c44850858556 0x142c3555087911e) (w 0x1e960de87a4a113 0x422e46084f11151 0x18f431f80db12bd 0x18f47d7863ea11b)) (q (w 0x3fd66418ff49f5f 0x1a42847c28b05d1 0x423c1a250918cc2 0x42565798d6aa127) (w 0x2c12212c4250eb5 0xa2c157886303b2 0x425e31b8690960b 0x108e23e842308fd))) (q (q (w 0x209a590c1d91641 0xf2426a509989e6 0x144c355509b823e 0x427e1088176a13b) (w 0x60c73150a1838a 0x42965a48caaa147 0x2042853c11302bd 0x1bf468b50a99e9e)) (q (w 0x5d46e746fd89e6 0x42b668b888aa157 0x42be36286bb118d 0x42c6432893b111d) (w 0x206441089271035 0x24e443a50b3901a 0x5cc0ba8282a16b 0x22441298810a16f))))) (q (q (q (q (w 0x3c3c8568824a173 0x225c0258828a15b 0x2cfc8338346a177 0x42fe1ea8008a17b) (w 0x43061a389b50269 0x2c4a861d0130d51 0x132262ac6b318aa 0x2762264c4ab01da)) (q (w 0x2412862c813011a 0x314471d50c78822 0xbda864c1950b02 0x3b241a389b51d16) (w 0x432e1bb837902ca 0xde41bb827d02c9 0x433e5c08adea19b 0x42f2868c88901da))) (q (q (w 0x434485ec3771d92 0x434628e837902ca 0xbf481bd0371129 0x4346868831d1c56) (w 0x3c1a869c4b91129 0x434c868882915c2 0x1a9c25d8d4695c3 0x5dc3348b430d52)) (q (w 0xddc0b2827104ee 0x2b8418e851b06f2 0x434c81b4ae1a1a2 0x2ef26a3c31d05fa) (w 0x12e4439503782c6 0x43560a386aaa1a3 0x1cac3838fe10459 0x435e86985209fc3)))) (q (q (q (w 0x58c1228d6f1a39 0x351c68ec37906ee 0x1bac0524ae195c2 0x2b8443b40a58e0e) (w 0x2b8618c8cba8dd7 0x24126a3cffb0ff5 0x8545dd50d99ff6 0x13c444b4bbb99be)) (q (w 0x1e5c86dc52119bf 0x40dc43290a91076 0x12e446650dd82ee 0x438648190d6a1bf) (w 0x4374871d0df09e2 0x2aea86ec31d062e 0x434c26390e59b7e 0x222286ec31d21ba))) (q (q (w 0x35bc4ec4f079e0e 0x5dc076903721cf 0x43a686e83171e0e 0x43ae715851b1b49) (w 0x20da876cb811565 0x3fe429050ef89fe 0x43a4879c90321e3 0x437618e90dd21d6)) (q (w 0x582874c90321b5 0x438c87450f5811a 0x9cc8368070a1c7 0x1f52038cb431c4a) (w 0x148c27888c71fc2 0x436c25080711ff6 0x3472038c2451ade 0x38b487847d5a1ba)))))))) (q (q (q (q (q (q (q (w 0x34764818f0708ea 0x225c1ad8c1911b5 0x3946cf88651052 0x2d0c0bb82d105ee) (w 0x367c29084a121a6 0x20a402688969833 0x367e6cf906d90ca 0x28c1388d1d1832)) (q (w 0xde41bb87d502ca 0x438c87547d5a1ba 0x149260cc4a11c4a 0x306486c4d1d9ff6) (w 0xddc13b8279038a 0x418a3eac7d50636 0x3c1c23a851d025a 0x11d428e4c1984e6))) (q (q (w 0xa0c800812d1e0e 0x306610f81651832 0x30640b190bd2195 0x30661bb83790faa) (w 0x418e86b84f121bd 0x432a038d0db00e2 0x3064263807102c6 0x1c61bb83790faa)) (q (w 0x41da60cc4ab1149 0x4b41a38e4b0d66 0x3c1c23a8bf10a3a 0x101418e83171a3a) (w 0x40dc0bb4bf18a4a 0x41de87788cc9a3b 0x14845f88d1d1ff1 0xc7418b87d521d6)))) (q (q (q (w 0x418c86d4bf180e2 0x1c418e8bf11a3b 0x2fc655c88ac80e3 0x2482038c90300e1) (w 0x1c1c831c22b18fe 0x43ac29287a30e56 0x34747f087a2a17b 0x333c6b78ffb217a)) (q (w 0x9e40dc81c51812 0xc6c1bb824504ee 0x1c63ea807102e6 0x1f5613b81631bad) (w 0x9dc1bec16306f9 0x42f67e282f89fc3 0x225a865c1151051 0x25ca86ec9a70d3e))) (q (q (w 0x421c44b49738636 0x22446d5888ca1c7 0x1a826d5c8951022 0x1a7a874c897210e) (w 0x43be45288a31d0e 0x1bdc17b86ff18a5 0x11c40714c538226 0x236a0a9c14d02a6)) (q (w 0x21da556c4f1155a 0x5da038c6eb00e2 0x3fea375cdc9162a 0x3dd287bc27104e6) (w 0x102c04780910232 0x43e644889d915be 0x43ee0b1827106e9 0x43f655d84eb16dd))))) (q (q (q (q (w 0x2ab64328aad1115 0xfbe6b78ffb07dd 0x26c467a8589097d 0x3445b850ff98a2) (w 0xabc76582f70202 0x19748098f90a203 0x441664990cea207 0x12ac87e510787de)) (q (w 0x1324445836900e2 0x8648448164a1fb 0x44261bc837704e2 0xf9c474845b0985) (w 0x20042b4890f0816 0x265a261cac51576 0x5d47514997811a 0x17c42eb8e7e9d47))) (q (q (w 0x44367648b02a217 0x38041bc81472199 0xd1c0bb83171d32 0x43360a58ea31d56) (w 0xa9c887cd5502ed 0x444e5a791119606 0x1e5c0228e4721ad 0x574202883b0162)) (q (w 0x18c53080e517d6 0x4cc72f827100ea 0x434275814702ca 0x2cba099c4e909c2) (w 0x4cc1ea800901fa 0x4ce21f817706f2 0xbe424f802f14c1 0x445647c90d6965f)))) (q (q (q (w 0x138408684eb02ba 0x44662aa8644a22f 0x151c84b511b9c42 0x38942a688cea23b) (w 0xbe42ac849ea23f 0x448e2468560a243 0x3afc88f868705e2 0x446e21f911b223a)) (q (w 0x13a288cd11905e9 0x11a428c5117a22e 0x447e25083ef02c6 0x233c1ca85531545) (w 0xf440358ac1223e 0x44646958379222e 0x2dcc89080e52236 0x1ad42fe8889087e))) (q (q (w 0x2a8e1b48071043e 0x1f4288fcb8102b9 0x1382892c38508d6 0x19042d7894708de) (w 0x16bc27051279b12 0xe5c262850919ea 0x127c24c8a611cbe 0x2c5c89382ed1a4e)) (q (w 0x1312893c43f0d6a 0x12641ca855319ea 0x251a894c2ed093e 0x11bc5605125a24a) (w 0x2222895c947070e 0x2c0c15382b10266 0x43f48898aa3162e 0x4ce10f836900e2)))))) (q (q (q (q (q (w 0x1312551c31d224d 0x241ca806b1666 0x2dcc693849f0932 0x190429882b105da) (w 0x10fc551912b0c7a 0x1c4099831d1112 0x2222099d0fd06d2 0x2c644674aa3a1fa)) (q (w 0x391c0ae839f1076 0x138488b810d09d6 0x3f407d90bf14c6 0x10fc58b8b2f01ca) (w 0x2e0258cc31b14c7 0x5840ae8d6f1fc2 0x13ac86b87a30e0e 0x445c695806b09c6))) (q (q (w 0x448488c80e52236 0x87c35a85fd16e6 0x1c458c843f0636 0x4cc74d8aa306d2) (w 0x104412989268267 0x9dc0b24927811a 0x2c661bc83771547 0x2d0c34884bd0b1d)) (q (w 0x236c4454b33863a 0x1e8c383911390ca 0x58c6df8521224f 0x39471284a107de) (w 0x389c7238b2f0b1e 0xc7458183791666 0x1c458b85f1043e 0x8641bb512d86d2)))) (q (q (q (w 0x240bb81ef0b7a 0xddc10b8154a25f 0x44ce1388376a263 0x144489ad13102c9) (w 0xe0c0bb83792266 0xbe4017849d098a 0x435a89bd06f01fa 0x44c4893cdbf224e)) (q (w 0x386c072851102ee 0x2489782f907a6 0x18ec0719137034a 0x2c5c10f8b03054e) (w 0xda403886b5225a 0x55a897c43b0886 0x44c603b821d06e6 0x43dc0a6810d17d5))) (q (q (w 0x44c410e84eb06e6 0x24072912700ee 0x222a87bc21f1512 0x1c1c3c390ad18ee) (w 0x449c86b87a30f2e 0x58c7994c779b7e 0x168c87b906f1b56 0x17c46c48f050b62)) (q (w 0x3cce18b80e305fa 0x1e5c2928d1d1b49 0x35bc7fd815f1076 0x5540ab810d02c6) (w 0x14441fe8b1ca1ef 0x2c7603b81ef21ee 0x20410d83d90b79 0x58c6d551318426))))) (q (q (q (q (w 0x4ec898814d2273 0x3ccc31d8177163a 0xbf418b80e318ee 0x1084221843b225e) (w 0x1ad48968b170be2 0xda403890fd1112 0x50c6d2414d8266 0x3fec1f790d121be)) (q (w 0x3941bc912702c6 0x2c761b48071165e 0x1ec6df906d21ad 0x36ac05182710162) (w 0xedc26283870832 0x297c24f8499072e 0x19040bb82ed14c2 0x2c7417e8317224a))) (q (q (w 0x17c458b912d029a 0x1ad487e81331112 0x1baa0a6c36900e2 0xede18e86b51aaa) (w 0x38845af854f1c49 0xbe2375c31d05ee 0x2d0c34884870a9e 0xedc2fe86eb1c4e)) (q (w 0x125a375c31d0d6a 0x448a2a6ce250a9a 0x447431e854d0d0e 0x17f4890911905e2) (w 0x1ad418e86eb076e 0x1bae10f9110876f 0x20ec3cb9011112d 0xf5c373810d02be)))) (q (q (q (w 0xc41c186230012 0x346424284c511da 0x369480843d78942 0x552242cd1d1162) (w 0xe7c03b83830a22 0x20410e46e78012 0xe5c0ff83890bce 0x57c08686e70006)) (q (w 0x127424287a30e0e 0x58c6b7809d07ae 0x7fe139821f06f6 0x1e8c04387072159) (w 0x12841e085210162 0x3994768837887af 0xbd42aa8e5b02ea 0xfcc03746e78be6))) (q (q (w 0x2741088511028e 0x1dc0b1837721ee 0x44dc004817706f2 0x110c37382a701c6) (w 0xedc2108c770876 0x53410f90fd1112 0x1c435a85f30266 0x9c4555406f86d2)) (q (w 0x434c0b083ef010e 0xe0c3d180450e0e 0x43dc275851121ae 0x39407e800900ee) (w 0x3624782855505f6 0x1b9e18b80e30be6 0x3e2a52fd0b51161 0x42e41154b1d86e6))))))) (q (q (q (q (q (q (w 0x14441fe821d039e 0x1e8c3958d6f21ee 0x355c2b04d19890a 0x1dc1c487951a3b) (w 0x43458e47958102 0x1c1c6b78d1902be 0x43dc27590d70f46 0x9c40b1801c963b)) (q (w 0x14441fc8383163a 0xbb40bb879521ee 0x38c373863b05d6 0x1ad42f9806f062e) (w 0x108463b843b0886 0x1c487e8889076e 0x4cc0a6821f06d2 0x38c6d381fe80df))) (q (q (w 0xc5c17582ed02ee 0x17f429886eb1b12 0x110c21d8c7700de 0x5341db86b50842) (w 0x1c409990fd1112 0x42ca037c21f06d2 0xfbc12287a3014a 0xddc6b78ffb090a)) (q (w 0x394893837902c6 0x22240a683b72242 0x1bc10f813321fa 0xda403886b50be6) (w 0x19cc2358496814b 0x44a46c486410aa6 0xedc35a80a5062e 0x4cc87e8889029a)))) (q (q (q (w 0x1bc10f836900e2 0xe1467a87d0814b 0x1bc0528531165a 0x222410f814d076e) (w 0xda403890fd0266 0x35bc47d848480df 0x225c8698aac814b 0x35bc6658726829b)) (q (w 0x12843ea83ee83ff 0x449a1dbccc51632 0x2d3c1db80a51fc2 0xbe4072836900e2) (w 0x2921dbc31b032a 0x1912052cb191fc2 0x128424383ef1b92 0xc6c0b88b110e0a))) (q (q (w 0x3941b480710d6a 0x389c5af8b428dcf 0x9e42c281cc8dd7 0x10c24b84a107de) (w 0xbc43758e47073e 0x1c407280fd0dce 0x1a42373c31b06d2 0x2cbc0df86eb9c4e)) (q (w 0x1f5437382f705f2 0xc6c1b480711632 0xdf458c43b7876e 0x394052437d84ee) (w 0xdda052c3b70636 0x29417c83b78372 0x43f4444806f0636 0x12dc21a406f8266))))) (q (q (q (q (w 0x134429080c90966 0x25f44e187971642 0x50c37f883b07c2 0x48427888db156e) (w 0x21d409088b0814b 0x22fc493881e8267 0x434486f84b911b2 0x434456a8da28dcf)) (q (w 0x23ee1fc85108f2b 0xdda493c07702a9 0x31647358b171d4e 0x2407e8888955b) (w 0x5dc7a1834701a2 0x2ade1578aad1d32 0xc7474e85550a61 0x2adc15782f70fa6))) (q (q (w 0x2d7a55bcaad0d6a 0x389455a9101087e 0x6fc75082f70a62 0x2adc18d8b11032a) (w 0x1bc1578aad1d32 0x43f41b48071043e 0x5d41418e6480df 0xda40388b16955b)) (q (w 0x3fe46298828956f 0x2ab46498865112e 0x1ad45a7854f199e 0x87c581836900e2) (w 0x2c660378e21063a 0x20ac0b18b071559 0x87c45288670096 0x2c5c5838b32963b)))) (q (q (q (w 0x2c761b48071163a 0x12c41581632189 0x2ac2590c8a510ce 0x222a1e8ca6b07a2) (w 0xf446df85211b3e 0x28c0b18009183a 0x1c410f8f7d155a 0x128464a831d06d2)) (q (w 0x262c8584ab19686 0x314e6b781610e06 0x121c5588b3304fa 0x91458e8b2101fa) (w 0xb446088c951686 0x2c6414580d30572 0x2ac6072806f21fa 0x2c661b48071169d))) (q (q (w 0x5e4072910503fd 0x4ac49341ff85ea 0x225c27f88290012 0x434c084817701ba) (w 0x1bc43cb90d709d6 0x3f40b087011076 0x22240a68d6f01f6 0xbf455880e521fa)) (q (w 0x433a06ec1ff062e 0x3740728177206e 0x435a06ec1ff062e 0x20ec3cb814d9ff2) (w 0x2c1c5568163223e 0x3941b48071043e 0x34c15c83791562 0x7fe06e82ed00de)))))) (q (q (q (q (q (w 0x91413e80e518a5 0x1bc06982b91cca 0x2ab40b190ce9563 0xae41bc81ff1562) (w 0x39406e80d305da 0x333a06ec06f043e 0x267a0ffc31d1d02 0x3044122827d1ade)) (q (w 0x33247e24ab182f2 0xbdc17c81ff1562 0x7fe1b48071063a 0x1c1c43290a91115) (w 0x9144cf4ab18f46 0x35bc17c81791cca 0xdda4cfc0dd221e 0x22824cfc99f04fa))) (q (q (w 0x22944518e2b1572 0x36c5a78a60963b 0x2c8660b82fb000a 0x225c4498ab91129) (w 0xbc24e84a11667 0x2c745908b19034a 0x1c410f899f05fa 0x1bc06e81ff06d2)) (q (w 0x12c41b499fa1fa 0x2c72025c873119a 0x36c17e8b1714c2 0x305c17c82fb000a) (w 0x3740ff836900e2 0x5da590d0fd00de 0x3a1c4874c53a266 0x228c715889f1136)))) (q (q (q (w 0x231c55c88c298ef 0x58c85d88649993 0x2ab417b828b06f2 0x20da556c21f062e) (w 0x21cc4669077009a 0x224c55c8896809b 0x28c81b90f1009a 0x5dc17b82fd21b2)) (q (w 0x12742508aad0572 0x694002802f18ee 0x1c410f8b21156e 0x1bc06e81ff06d2) (w 0x348a026c99f21fa 0x2ade60b82fb01b6 0x267c02686e721b1 0x13603780dd03fe))) (q (q (w 0x3744cf8aad18a5 0xbec06b8ab68dcf 0x240c0a6499f982e 0x1b9c18b8177206e) (w 0x13403780dd03fe 0x51427f8e7c809b 0x200447489010d06 0x21d40ec88c081bb)) (q (w 0x41dc06e8cc8828b 0x43e444b40dd8a42 0x240c290852510ca 0x102c2598762829b) (w 0x3dd444b41ff880e 0x57a373c8910816 0x1b7c395822f00aa 0x240e04788050d62))))) (q (q (q (q (w 0x21d443882fd1571 0x57c0bc811d05f2 0x1b7c373808f1206 0x241455d80e701d2) (w 0x53644a814d100a 0x201c60b802f1a85 0x2ab60b9904c90e3 0x439a55bce9b0099)) (q (w 0xdf46f7814d01ca 0x5cc71d8aad156e 0x536026831b00de 0x3946a188070931) (w 0x389440f808d13b2 0x38ec0c981bf1c92 0xc6c5568173043e 0x12e418d837d0942))) (q (q (w 0xda4038804d029a 0x3a4c82e404d80de 0x3554755414d863a 0x240255bc21f1606) (w 0x31de17e8b219b82 0x87c0a68895156e 0x33d681b8ff8956f 0x1bc0268b19156d)) (q (w 0x34661518e98956f 0x333a691cec91821 0xc7435a8d190a9e 0x348c7108d89962e) (w 0x1c410f80e507de 0x362417c4d9f86d2 0x1c410f8d9f063a 0x3b241bb4d8986d2)))) (q (q (q (w 0x367c4d981769b3f 0x3a6610f8d191d03 0x40dc1a38af921e1 0x3a6418b82ed02ee) (w 0x2c5c55b80e507de 0x2be61b48071009a 0x1e8c3958fab06ed 0x3a666b78ffb0a4a)) (q (w 0x3a8617c81791b3e 0x384c2b04ed185ee 0x241cc8be51e67 0xd2415682eb03d6) (w 0x1c1c0af810d068e 0x35bc7fd85250f46 0x2c7429a836900e2 0x40dc8794b1d85fa))) (q (q (w 0x3b4418b8177163a 0xda40388b1715f2 0x43f4037804d1b12 0x33244624af9956e) (w 0x348e6918e20963b 0x31dc10f8d9f1605 0x3f40d28d23112a 0x43f407283ef1112)) (q (w 0x2adc57c806f009a 0x42f45814c77843e 0x3a845814d89863a 0xbf45994ea1843e) (w 0x1340378d891d42 0x31dc10f8ab715f2 0xe141df8c22956f 0x2c0c1518ccf0b1e)))))))))) (q (q (q (q (q (q (w 0x371447a4af9863a 0x2cce40f89071036 0x308e18d81731de5 0x39463bc37d07dd) (w 0x1b9a667ce9b0636 0x241455d80e701d2 0xab4004804918ee 0x333c17c82f70326)) (q (w 0x13455b8e9b0636 0x2c640a690d28dcf 0x2ade373804d043e 0x19c4232854d1c59) (w 0x1a4c10f86b51a32 0xda40388b17063a 0x13403790d30942 0x2be4869454d8dce))) (q (q (w 0x1bc10f8ab70a9a 0x2252026c6e7009a 0x38b22a6c4a1198a 0x19c423284a11c66) (w 0xda40388e250d26 0x434c18d81730942 0x1b9c25c804d0a9a 0x52c44a404d80de)) (q (w 0xbb4603863e80df 0x3f3c037910f05fa 0xda403886b51b92 0x188c4a78dea80df) (w 0x369c2a6c5e504e6 0x19c60a588a302ee 0x5dc7b0864718e1 0x15340bb46e78296)))) (q (q (q (w 0x52c6d38dc91f9e 0xbf437386b50be6 0x17cc0378671221e 0x1c435a8dc91f9e) (w 0xae2037ce9b06d2 0x19c6069854d9476 0x1b9e10f8a151605 0x1bbc01b816d01bd)) (q (w 0x2f420987750dca 0x4241d7845d027e 0x19c437382fd0216 0x2b7c4ec808d0122) (w 0xf9c27585ff01ca 0x69201bc8050de6 0x28ec15c8005142a 0x5da09fc2f705f2))) (q (q (w 0x2c2a0b6c14b1d46 0xc6c0b643af8ace 0x13ac01b813f062e 0x87c58c8abb120a) (w 0xde87e804d00de 0x1bc01b8e9b2199 0xde02690fd043e 0x13401b814b21a5)) (q (w 0x18f488d8b5e806f 0x153c2a3910305f2 0x1be32e8c511362 0x445c271806b1a55) (w 0x3f4072843f2232 0x222c8018828827f 0x1484275813f02db 0x324c88f883b0f2e))))) (q (q (q (q (w 0x1bc072888907de 0x4fe1b480710d6a 0x389c26283831ab5 0x222424e9121177e) (w 0xbdc17c85590aaa 0x2c5c35a806f027e 0x2c2037c36900e2 0x19c6ae8a6f1e42)) (q (w 0x1904138807500d6 0x5dc88b83d1092e 0x34cc21f855316d6 0x223a09fc0e50d6a) (w 0x13ac35588651f36 0x20ec3dd87970a42 0x5dc81b911f0dfe 0x222a1e8c3ef0a4e))) (q (q (w 0x30aa22ec8650242 0x121c24986850ace 0xf4435486450c8e 0x23a417e8b17043e) (w 0x1e5c29084eb0e02 0x4fc07291131076 0x394176888907de 0xc7418b836900e2)) (q (w 0x131209fc06f0636 0x127c1d98553177e 0x43448b43d18932 0x35bc29289270f46) (w 0x20a22a3cffb02ca 0xf5c445867189e6 0xdcc10d8547206e 0x2ac21ebc9850d56)))) (q (q (q (w 0x13ac2898521206e 0x23b41c1817707ae 0x67c0048959098a 0x38c21f831b05f6) (w 0xf4422183170876 0xda403886b5063a 0xe241ca8d1c87af 0x389c35486a707fa)) (q (w 0x10ec1eb82eb0c76 0x225409f888907a2 0xdc87e806f063a 0x1341b480710d6a) (w 0x1ad453185fc80df 0x22241f78c9302da 0x3941b48071043e 0xf466638dce827f))) (q (q (w 0x10fc69985af222d 0x151e2d186aa87af 0x121c24983c51911 0x10142a38645169a) (w 0x1484292803309d6 0x20ec37887970216 0x22241eb91130e02 0x1634072821f0bfa)) (q (w 0xbf418e831b05da 0x1ad401b90fd027e 0x1bc026836900e2 0x4fe49991128067) (w 0x389c31683b702ed 0x87c2fe8889165e 0x1c435a803721fa 0xbe4037804d06d2)))))) (q (q (q (q (w 0xf5e01982f7054e 0x151e24c8bcd093d 0x5dc1d989a51861 0x16be21f8499093e) (w 0x5dc2ef90372139 0x36ac66c84c50706 0xbec5448003005e 0x1c435a85fd0b5e)) (q (w 0x18b22d7c21f06d2 0x10ec2d781771c4e 0x17f418d83170066 0xda403886b5043e) (w 0xbf418e8889009a 0x43f401b806f07ae 0xecc2ef8bac8b5f 0x16bc24c849f02ee))) (q (q (w 0x43f410f85fd1112 0xda403886b5006e 0xc5c019806f009a 0xce1eb831b063a) (w 0x434a037c31d21a5 0xf5e03784a11362 0xede17a83b71605 0xce02683d70065)) (q (w 0x3894349854f1fbd 0x16be072910687af 0x124c24383af1855 0x3cca1d7c2fd043e) (w 0x1ac68d4487891a 0x121c24b83950012 0x17dc29a83af222e 0x39444486b5112a)))) (q (q (q (w 0x16bc18e82ef027e 0x1c444480fd01f6 0xdc02690fd06d2 0x5b2177c0e50066) (w 0x1baa0b6c3ef1926 0x222435a91210a9e 0xbdc87e836900e2 0x1aba1d7c2ef05f2)) (q (w 0x112c0ba85eb08c6 0x36c71382b91656 0x16be0ba8e3e890f 0x314c06b913506f1) (w 0x11a42d782b902ee 0x151c1c3846b08da 0xbdc5568b170932 0xae41e88e648b5f))) (q (q (w 0xebc2d780db1c4e 0x2224177803305ee 0xda4038804d162e 0x1ad21d7d0fd006e) (w 0x1aa22d7c36900e2 0x10e4337868595c6 0x127c2ac899e8dcb 0x15661b480710dca)) (q (w 0xbec4ac8a390d09 0x371a243cb17090e 0x121c24c85471472 0xc5c18e85af0ab2) (w 0xdc87e8889075e 0xda4038804d0066 0x2ef85de 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(14,62871522110316105037914252),(25,8965986916817787945007),(27,1085473625350340655),(31,954875282531164297),(37,9298276008122253246514),(38,1135013221251416111),(55,106115288719449),(56,1004403330808021039),(78,11678122127),(79,14362787991),(82,2596457948735569031457527319355414),(93,106114617417873),(110,58491143595847826981822715840072187960),(119,4722911475605000609830),(129,1657386792527913033),(130,134156727574675),(131,11806492736650255753272),(136,224852074258438),(145,27202970889757340920266758),(153,1135026965348057115),(155,119859250954395),(156,3383607),(159,119859250724886),(161,562999986569568278),(162,9298212957725321977899),(165,139104932995265),(166,616566985831122729758635704488),(169,6641548528797816602764),(182,594277112435423474399574351894),(183,222104838832168),(189,38690238179429178918953002),(191,13208413748962376736809),(192,213858971246598),(197,6125540256393235927987932551790632),(215,891425031574052344718489616454),(240,556754126814246795081845493647221792817196),(255,224307956097105),(263,34456525915544701768908806),(311,1085463728873414798),(319,596758433787095266784433242256),(322,1080969475564880016),(323,8634112159971199967296),(336,1135043460169924701),(353,921139219441970303187357958226),(375,69822587363727431321714735),(388,36573105438660073663946796),(403,136352328261814),(405,136351858475181),(422,1058448728716075162),(434,37478951172067865624117276),(446,106115221495953),(448,3173218324833016274950),(462,8781690634858845749382),(475,8486371569801828384942),(486,32039818118579697450835978),(488,1139544862251368625),(491,42041886285924494601733133979981643959),(497,1630361895557636173),(501,1085473625216540847),(503,8855085744101576269846),(526,16107839632),(527,117112015749264),(529,6936839127603273488371326264623110),(530,284752506234715910802440798214),(534,3473536),(538,34457559077345613054541842),(558,14631256091),(559,9335137998015349260457),(578,1585405623944298624),(594,1824024375511933004),(598,116560246251666),(608,16644776150),(609,38690201565196648218157144),(612,8590680151),(619,9335174031210683580598),(623,9187577560622870315190),(638,224306613780509),(644,121510733349021),(650,138553297944732),(651,3023201),(662,8276109519629990815796426610901030),(675,9150584977888942637206),(678,9335142493365619548306),(693,139103993290957),(698,7464818089662154145019176805572648),(712,41875712501565594377366083961204605096),(726,15906463915),(744,33853944816841031007174696),(758,75264635363083714307678375),(771,4722911480552870125624),(777,15906709713),(778,8120926288),(779,9187564043226113040535),(782,8892402627796626964589),(790,139104597401773),(811,297140974715081595626671513649),(812,7627107077052457967525339045756980),(813,921139219441970303187357696050),(821,1139545409590984885),(822,1117027414004564148),(824,10469744731),(828,940873120095347681622732800057),(856,3539072),(869,213856219643910),(870,13651153631026661179442),(871,218254266155014),(872,213308745809960),(873,34456525915544702910005266),(874,222652312666118),(875,224851335921670),(876,224853617901608),(877,3449143),(878,3023169),(879,3514655),(880,3547451),(881,10589007627788848300124),(888,3449113),(889,3514649),(890,211692274780913678),(891,8458220421365819853772541380501530),(892,9335137999660925690013),(893,71939314343690258917744775),(894,576510785451433998),(898,9187573042176412975271),(899,3547423),(900,216057524879400),(901,1085466478122492072),(902,220455571390504),(903,3187043),(904,3187015),(905,1004405532986228875),(906,162181455118376),(907,162179173138438),(908,3186987),(911,8781690611767021273263),(912,3383599),(914,31131869222130632009891854),(915,216198623187353614),(917,3547439),(918,3186995),(921,207996898847108949220239237138),(922,4169256924874063339542),(923,132504104575136),(925,3547447),(926,3383611),(927,576493741612089370),(929,563016481593065532),(931,8966189605742276354218),(933,136355885244595),(939,3547457),(940,3219787),(941,3099395317538511470598),(942,218258695880776),(943,3285329),(944,222656742391880),(945,224306009833544),(946,3318099),(947,995415378108162204),(949,8892389112049942503569),(950,8929296118144344219787),(955,8389353560),(956,179771359182854),(958,8389353552),(960,2892119),(961,38689869393186286190911510),(962,3514711),(963,3383643),(964,2842911),(966,3514715),(968,37480131907821365445066780),(970,10552654605134502502422),(975,1099011914909311159),(976,837771247530205330),(978,126455515504777),(979,4206317070396749398031),(980,136902151151776),(981,3449191),(982,3481959),(988,3383659),(989,3416427),(990,3481963),(994,33853944816845430664527916),(996,4722848401019082522671),(998,3088753),(999,576522881958805552),(1000,8486502191785355919560),(1001,1094477526070509718),(1002,1121502421430018193),(1003,3416435),(1004,3449203),(1009,11806492703664504242205),(1011,4722911482202406191160),(1012,2842752),(1014,8892402621749313249456),(1015,63145794036037720617211347521329856569),(1017,3121280),(1018,36573880323514957748928556),(1021,8590688336),(1022,1053937981860438171),(1023,3408000),(1024,3440768),(1025,76171219038350535756062928),(1026,3506304),(1027,1035943925054292115),(1028,8855301942176215605295),(1031,14832836817),(1053,3383583),(1061,9298028305192797995054),(1065,991324),(1070,66498447125093785481150608),(1080,599232500034174211926862971030),(1115,9150675058121249792105),(1127,1094495120471548102),(1128,2629919),(1129,21542158358),(1130,70373106745392),(1131,1292603466162077744),(1132,136355548889177),(1133,157236270161942),(1134,10552654622728702066710),(1135,783720353071489158),(1136,1589841041568497712),(1137,136354877718617),(1138,4722659247634971279374),(1139,12550815771),(1140,3449209),(1141,36574175471422335386845231),(1143,1094503917571219657),(1144,23690141722),(1145,544997684231667768),(1146,13872496542763753201752),(1147,1035947773545725979),(1148,2892063),(1149,1135028616763703505),(1150,3383424),(1151,11437499272096421175318),(1152,576527280542253112),(1153,70371898605579),(1154,8590655568),(1155,1080990364070625361),(1156,4722884455657577693222),(1157,824256599686439062),(1158,3088512),(1159,544999334170386520),(1160,100617260548153),(1161,74962256325246109491986630),(1162,71334740879533037279838348),(1163,29058351118),(1164,61147003124512628533347499552801423432),(1165,37480722275684918531293224),(1166,1058448728514674830),(1167,11142297321521979711530),(1168,12550619179),(1169,11142675620042320863246),(1170,76473524293741835720483018),(1171,8117346601489736564875),(1172,12550750235),(1173,133603213631658),(1174,11806492730053185962031),(1175,1080983767806247005),(1176,74960485190089013101658262),(1177,2351232),(1178,19646963250823611354791942),(1179,193521630511121),(1180,157236270161934),(1181,11142315338119512449038),(1182,911162559004888571988586995760),(1183,15200662114419358572592),(1184,1094477525801844870),(1185,34456378341592113233592338),(1186,11437526296992653131814),(1187,1135043461982617785),(1188,14020088512500382261301),(1189,13577348635934796931113),(1190,13423141001),(1192,72846562326922064265871494),(1193,8892402629997260824749),(1194,1062978716488294539),(1195,1085496714558021771),(1197,20334198798),(1198,19193585678),(1199,837771247731761298),(1200,139104596893867),(1201,2629947),(1202,1139543212648366288),(1203,8781695141208057634991),(1204,1139547611231568050),(1205,1121530463808848073),(1206,3514721),(1207,2892097),(1208,4612095889978306289712),(1209,1085473625350676640),(1210,3121473),(1211,120407060603014),(1212,4722780864069048614938),(1213,1562782060006162458),(1214,3416379),(1215,1292566082363932698),(1216,102814874558598),(1217,3099395317540793450536),(1219,8781690611216795689130),(1220,414379548592275504),(1221,3481903),(1222,38688024574640084908032014),(1223,1396217599444312102),(1224,1032536902406541046956813680699),(1225,2810167),(1226,3449175),(1227,4243161012903638065169),(1228,48384350666766),(1229,391843957598208026),(1230,576486593645559822),(1232,106114617548960),(1233,1040432131183337622),(1234,139103053766856),(1235,3416445),(1236,1121530459983323305),(1237,106114953126063),(1238,213310893555784),(1239,71937986182620551390273670),(1240,1139547611231617208),(1241,869297544769192109),(1242,12550815883),(1243,842269349062525062),(1244,8781708627814328426662),(1245,1062978718233223343),(1246,132504104665263),(1247,1139547611231699122),(1248,1094504467595583658),(1249,3416411),(1250,9298280537558256320614),(1251,1139547611231748312),(1252,16644571265),(1253,1085494517078286505),(1254,1044962120432017583),(1255,1040432130981970062),(1256,1134992872366907451),(1257,8781492448434473517195),(1258,74962293218737005958398120),(1259,1035930179346415643),(1260,8590114830),(1261,16644964481),(1262,102816619602090),(1263,1085498366644265136),(1264,3481969),(1265,14161502355),(1266,1117010367009726510),(1267,1135039063399211180),(1268,309519165923766777377276010522),(1269,11806492703664302841873),(1270,986391133537132688),(1271,6494024117452704669832),(1272,76171219038350535755694252),(1273,8634076146023963771018),(1274,4612208486566060294173),(1275,8486484158686758821927),(1276,4722911480553876947000),(1277,102816753819802),(1278,38688024574646132423393306),(1279,16624574905800796888285198),(1280,16040878255),(1281,1918659564040838266886),(1282,32340684347767820887670790),(1283,113643749955256794804297784),(1284,206716307144759),(1285,11142315338119445266446),(1286,71939720181062681064751242),(1287,1441222253865304119),(1288,1135028616293875868),(1289,38688024574646132289126426),(1291,1040449725651321031),(1292,13208332681418425950255),(1293,105561505374267),(1294,3121467),(1295,1715904447336824858),(1296,1071985919098314891),(1297,1071985919098216587),(1298,13023977843318680387640),(1299,1139543212648317098),(1300,111834973357709642949214290),(1301,1071952929722843179),(1302,16980344949),(1303,13577380161131920097297),(1304,1139544862318485724),(1305,1360165705768886314),(1306,9335052420824927125704),(1307,8191340775256492564627),(1308,1117027414004408500),(1309,139102986346675),(1310,1139544861915381928),(1311,139096811806808),(1312,1071952929991499918),(1313,11585073225236054728730),(1314,1103514963975757970),(1315,106115154444457),(1316,13356582241024900415530),(1317,562985691509047338),(1318,1085496717980590253),(1319,1085498367650955313),(1320,16106790929),(1321,138546586230899),(1322,13577871088677286715472),(1323,1080959577744744497),(1324,747786514375139103323181146126),(1325,14020088508102268911676),(1326,136352327213111),(1327,10552672637127211581454),(1328,8486502191235264069766),(1330,13577366650333239574576),(1331,999917328870465671),(1332,8191349782456284315798),(1333,999919527894032538),(1334,74962293209729256948105416),(1335,134704738697353),(1336,100615380688935),(1337,136352328261805),(1338,1090000867967975594),(1339,9298280542512233455817),(1340,61484137663793644405439341881795108962),(1341,874060931337305936670510252112),(1342,70374851715098),(1343,864792845495984296),(1344,9187577558973267247304),(1345,1121515066820534441),(1346,1058442130840731787),(1347,69519986937908557633470598),(1348,8486326530506415587462),(1349,17833685210871661313736710),(1350,1116998822675251360),(1351,69955552220664109067963232467118645286),(1352,7261870236196289693586831184281622),(1353,8966176068551893532811),(1354,69520355895311878990446726),(1355,1139543212648243404),(1356,1139547611231781084),(1357,16913006721),(1358,119311374540934),(1359,8966117539351138853014),(1360,133605831188693),(1361,869292046204280988),(1362,1121530462063894697),(1363,136905573990569),(1364,999917328870744214),(1365,8154384215269987958920),(1367,576511335744094230),(1369,19193847834),(1370,1094498968359362743),(1372,563016481593032760),(1373,8590688344),(1374,576511335945879578),(1375,68725584314442),(1376,8634076146574324023500),(1377,20871036942),(1378,8120893520),(1379,2629760),(1380,72846562326914918312706221),(1381,13873055053439984148568),(1382,1085497268072095913),(1383,13356005721448725102666),(1384,9187564047074940551344),(1385,134702725243050),(1386,157234122432534),(1387,1558314196654440474),(1388,3911052058430999183366),(1389,9335124487216131956941),(1390,17531121683048928624328710),(1391,8590147606),(1392,1139547609419407541),(1393,14832107608),(1394,576493741612023834),(1395,70374851567638),(1396,70377133506589),(1397,69521204589670402100478086),(1398,38689795678261536532955184),(1399,576529479565672540),(1400,316950432973831394361021521968),(1401,8966176068551625236614),(1402,56221766037669437796352171),(1403,576493191252230170),(1405,576491542320398358),(1406,999917878962176135),(1407,1121523865061089449),(1408,623996742240588306150480822446),(1409,8486331036855090659496),(1410,4929100957977402257311998371430447),(1411,16175161566),(1412,157236001693722),(1413,576527279736946744),(1414,13208413754460270772294),(1415,824256049930616982),(1416,869295345343209638),(1417,9187550532427432263849),(1418,1121529913046130869),(1419,15772475614),(1421,1121530463808970968),(1422,76171477310785256679997496),(1423,75264598406563314047271062),(1424,9298248954636302745656),(1425,972895731106103367),(1426,1080992019110232231),(1427,1121529911972389045),(1428,1558296054712582203),(1430,9298276039463033012434),(1431,69521425950599285541626006),(1432,544999333566283856),(1433,62478827583202574600534130421159043088),(1434,1396163716999209010),(1435,8781713157805590659276),(1436,128106058088617),(1437,1121528814205984976),(1438,1441214007528054831),(1439,101167352135815),(1440,13577668391508340703279),(1441,1121530462130938039),(1442,193519952724033),(1443,102816082534539),(1444,1085473625149415596),(1445,132504104632497),(1446,133605831123122),(1447,16175128798),(1448,8523418201229513908434),(1449,224855966539786),(1450,1842129483595890698),(1451,1842040971433844776),(1452,9187573055923462799573),(1453,70373106712624),(1454,75264524642054433703206972),(1455,119861331779735),(1456,8458366497383761163934009743867930),(1457,5030639290387257434695406313685142),(1458,76171514199766513923891408),(1459,100615380738099),(1460,4722929494952654798896),(1461,118209782145162),(1462,828762948696940713),(1463,8191345281050176323671),(1464,133603213631642),(1465,8523395679382683443335),(1466,136902151184556),(1467,70373106745400),(1468,567652471836961082712777695863899983405138),(1469,940873120095320660024565923891),(1470,10134487066),(1471,1121530463204548777),(1472,12483526683),(1473,8781442908838840983698),(1474,1666466560019808338),(1475,66526292623374),(1476,76473450493254742402875596),(1477,63140926257732844179407098236942032968),(1478,37783101318056363772248104),(1479,1666430276203339874),(1480,3763460089243790032902),(1481,1139547609688015048),(1482,999917878961684563),(1483,940909693458729988909940834361),(1484,68723839295536),(1485,38689795660247138023440432),(1486,1558314196654506013),(1487,12550619187),(1488,12549775387),(1489,999917328870269063),(1490,8781713157805590683853),(1491,139103053611165),(1492,16644776141),(1493,37480832969660159670714408),(1495,73148203422957272563351750),(1496,1085494518957662409),(1497,9187550532427432255689),(1498,1085498367919333575),(1499,1085498367919333552),(1500,13577366650333306880080),(1501,8966189605742276329645),(1502,106114483224721),(1503,1139544311555875029),(1504,1139544311555596466),(1505,6937420966373134871370592548429897),(1506,981890280272298048),(1507,16979435613),(1508,1085496717980950733),(1509,15973703895),(1511,36271648864101102147436584),(1512,8523395679932775022793),(1513,176480206946392),(1514,66526628028476),(1515,8966104026352293486731),(1516,1071983720075436198),(1517,120409074057373),(1518,3357703773920434716701),(1519,1585337445967921181),(1520,1085498367919587409),(1521,8966180598543021744346),(1522,8523395679932774531207),(1523,968390481809039495),(1524,76473450479736795956920521),(1525,576511335207223318),(1526,1139543212648243401),(1527,626471110903657165626373988556),(1528,73148055430117682349539384),(1529,129205166907531),(1530,73148203431966121018425546),(1531,129205167038618),(1532,837755298705260571),(1533,73148535482366097423524041),(1534,999917878961135639),(1535,139102986576077),(1536,139104395952333),(1537,70730351792736861997449354),(1538,599233709365916789913845137612),(1540,1094477526137757862),(1541,9335043363591919697976),(1542,8191327264457543041159),(1543,13651113095329265180691),(1544,136902151168176),(1545,71939646596776408078729384),(1546,1139544862318362829),(1547,8929061901822569136274),(1548,138552827412569),(1549,75264524673627467636146349),(1550,136903762043084),(1551,8523395679932774801543),(1552,9298280542513911234761),(1553,76171514204273959291510953),(1554,1139541013624946888),(1555,8966117539901095518355),(1556,1441220604597854256),(1558,626472924366146514227314466984),(1559,5050894465311299362994449282572462),(1560,139103993299117),(1561,139104932823221),(1562,100066766545042),(1563,139103993299149),(1564,1089973926376145066),(1565,7674638247921580048399),(1566,17531343052985563827470346),(1567,576524531696156754),(1568,842273746773524627),(1569,968376736504135827),(1570,1121529912375042229),(1571,972895730300797011),(1572,102816619602074),(1573,10402922518),(1574,1121523315305275561),(1575,9335174030111171870889),(1576,1139547611231748280),(1578,75264192600716641060970665),(1579,129205167079597),(1580,1094503914618151085),(1581,1094498968963268755),(1582,9335174031210750632136),(1583,8892393620597372199057),(1584,1080992568866226350),(1585,19193585690),(1586,1067475172176052429),(1587,9335174031209609765079),(1588,391843957598208014),(1589,139104933011692),(1590,66498742309026112384155788),(1591,1121529911972421813),(1592,139104597450925),(1593,76473745663681218024734920),(1594,73450729886136926427529384),(1596,100065692762251),(1597,76473745663680668939780273),(1598,623997044324505297010300420268),(1599,19194404878),(1600,71939757254709658328088714),(1601,9335174029561080512725),(1602,508966137426739217),(1603,103375185313602399407587400),(1605,9335169523761758757043),(1606,1842034374364004401),(1607,157236001693710),(1608,6368958884011645846577117779017768),(1609,106115221397649),(1610,136902151168160),(1611,63140926257734053179022696360545189960),(1612,121510599155912),(1613,8966117537701804040339),(1614,1121529913046393045),(1615,1094477525197996179),(1616,14757656497436332810258),(1617,1666430276136091730),(1618,133603213394067),(1619,1089990971155439762),(1620,74962256325246109492125894),(1621,76473708765688922161709228),(1622,13023977838920633810992),(1623,4722875446808048697361),(1624,12618090910408166268950),(1625,12618090910408166268998),(1626,1094477524124123270),(1627,1396163716999208998),(1628,1072111691360620170398830813226),(1629,1139547609419415733),(1630,30790016974862),(1631,9335174027911947329752),(1632,139104530170037),(1633,1950089428668301334),(1634,1121523315305357481),(1636,76171255940783751968784440),(1637,12953518129),(1638,1135041812513890484),(1640,4722875446808048959536),(1641,1630397080600928354),(1642,12765561280206010277917),(1643,15680781871742624333872),(1644,8191327264457341853834),(1645,102816082509963),(1646,136351656190009),(1647,16912195675),(1648,114852675792881974466011165),(1649,8590925916),(1650,224854087524358),(1651,1441220608355999797),(1652,14020966716625669070901),(1653,1747432393037717551),(1654,222657211752454),(1655,1441222253865295925),(1656,1819489987075645487),(1657,120409073991837),(1658,1135013220580466781),(1659,8781442908838572466311),(1660,129205167055002),(1661,1094503917571219669),(1662,8892402596458196713614),(1663,3911052058430999224326),(1664,8781695141208057569449),(1665,133603213615274),(1666,8670987650769452613770),(1667,3506241),(1668,8597119583838905966732),(1669,139102986313901),(1670,1049465169229701263),(1671,1121529913046163637),(1672,1040428282691272873),(1673,12550750355),(1674,8389361752),(1675,157236269916174),(1676,1053945129424298158),(1677,9335052420824927109274),(1679,1630433364417462314),(1680,1103514961828012178),(1681,9187347846252058689681),(1682,9150670557827942441133),(1683,1094495120403939478),(1684,599230082440861471039386992786),(1685,98416425255046),(1686,8966135548799832473746),(1687,114852675792886373519163437),(1688,69521425968616430548181126),(1689,1094498968963571890),(1690,1094498968963571893),(1691,18438037404183536125165574),(1692,73450582456316567458594962),(1693,16175055023),(1694,1040432681274695830),(1695,8892402627794479456427),(1696,71939609680754869359984774),(1697,599232499111764944048062873734),(1698,31131758528153741401669642),(1699,131951060058204),(1700,1139544860774793372),(1701,37783101309035418944249882),(1702,1878064824006098994),(1703,576487143736950822),(1704,11437499272096421175334),(1705,1139547061408858291),(1706,132504104665261),(1707,1049460773398061206),(1708,1071983720074961031),(1711,9187564047074940698790),(1712,2176950012070290743302),(1713,139102986543277),(1714,13651113095330943262770),(1715,9335174031210079281335),(1716,9187564047075276095689),(1717,1071985919098724522),(1718,1135039056150757441),(1719,9664061455),(1720,16913219672),(1721,8590385166),(1722,7674638245172531814415),(1723,4722830383871055749134),(1724,1080966175620202523),(1725,1071959527463968938),(1726,1071959527463968941),(1727,133055739748507),(1728,9335169527061300019373),(1729,1139547061408858292),(1730,842272098110234792),(1731,8892118868581959295122),(1733,1085464278964977830),(1734,8966189605742276296870),(1735,8966189605742343676070),(1736,1071958427885191337),(1737,995415378779332754),(1738,9335151511013455913098),(1739,9335128990265130705034),(1740,9335169526511208620205),(1741,1139539913509036205),(1742,102816753819818),(1743,7121285486749557350545),(1744,1099011915781652655),(1745,136349911556124),(1746,136354072313945),(1748,15503966383),(1749,1117024664419434552),(1750,594282553597862061690189906060),(1751,1139543212648366256),(1752,4206317070397085155368),(1753,73450730043779953600913542),(1754,968374537145409671),(1755,8670987648018593210506),(1756,1058473471284658342),(1757,8929066406522781909138),(1758,102815948292235),(1759,138553096110173),(1760,138554706436213),(1761,623991297499098549949783703596),(1762,9298248963432396005392),(1764,16175194339),(1765,8486321992267675230262),(1766,8966104026349072146571),(1767,1139544862251368620),(1768,76473561182699992212930731),(1769,76473413397078220452782240),(1770,8781483441785578791054),(1771,1121502421899878560),(1772,1080994218401956011),(1773,1139542662825058485),(1774,8191327264458147283090),(1775,8781442908838773792903),(1776,6494042137350181625991),(1777,1071953480082710663),(1778,1004399485672153223),(1779,71939314343690258917744806),(1780,14362787863),(1781,139104060317896),(1782,9187577558973266985127),(1783,623997044361407791257462669479),(1784,8670969634721742692491),(1785,1103484724587069579),(1786,1067475718978773158),(1787,589330187723269991831885406374),(1788,9335137971074227364009),(1789,111225898316026438285582384),(1790,111225640025577860217970735),(1791,134705611301043),(1792,139104396075228),(1793,1121528814205984944),(1794,914332989407846546),(1795,74962293209714411527602344),(1796,139104932954293),(1797,6174736449),(1798,136902151110825),(1799,8228225256203448934566),(1800,132505379938449),(1801,131957033476281),(1802,13355929156955920621615),(1803,128105386942614),(1804,16980475997),(1805,981896331680506002),(1806,16913465473),(1807,1139544861982654621),(1808,1121502422369714342),(1809,4362526768),(1810,1121523865061171383),(1811,134704335896755),(1812,15772401839),(1813,16644751449),(1814,1753177),(1815,1103483076057931942),(1816,122057670385831),(1817,8597218688323234226386),(1818,106115221586095),(1819,106115221545133),(1820,1071953480082833547),(1821,8929061902373466046630),(1822,73450434724720398302585007),(1824,76472675432724834878128272),(1825,1071984816164249742),(1826,76171514199768713148104873),(1827,9187478466036227449016),(1828,127557711626329),(1829,1085473625149415592),(1830,918845935957803149),(1831,106114953126033),(1832,3357573160184586780686),(1833,1139547061408850093),(1834,175926223011896),(1835,1697181528371671154694),(1836,1116998822675218605),(1837,9298276039463032750258),(1838,73146875099735434166681735),(1839,102265051635847),(1840,999919524135018579),(1841,13208386729564038815782),(1842,106115154485424),(1843,71939831077705953421156518),(1844,869295345209016488),(1845,106115288719532),(1846,119860794843274),(1847,69521425955105635021537414),(1848,74962293209700666021634215),(1849,101167351849095),(1850,788225054022451334),(1851,75264635363083714307678358),(1852,8781442908837834277003),(1853,74962256325246109491724454),(1854,9298276032309361516649),(1855,71939794188743396533059756),(1856,58337570707452373882962065),(1857,76171182144862937689718954),(1858,869296445190447279),(1859,9298249001915302977622),(1860,9039904513996642492566),(1861,981870491076845706),(1862,128104380047494),(1863,121506840666256),(1864,56524108186546687029100686),(1865,1121528811319910573),(1866,102816283811987),(1867,1053945129088696492),(1868,594269556316829345655365689382),(1869,132504104657065),(1870,76171477315281164759933111),(1871,139104395952301),(1873,1139547061408899245),(1874,130304678707373),(1875,73450729886136926427553966),(1876,12550815787),(1877,842273747646120104),(1878,1135041812513841332),(1879,9298249016208954138736),(1880,9150566931049000927325),(1881,58337570707452373950128295),(1882,106115221545129),(1883,136902151102633),(1884,981896331747737756),(1885,113643749955257346237980728),(1886,129205167063215),(1887,1099011914909573335),(1888,8966117539351138852999),(1889,224851671531530),(1890,8191345281055143190685),(1891,1094498968963571829),(1892,7121285486199533084817),(1893,1094477526137757831),(1894,6899911046515666509959),(1895,34155253821948813988233265),(1897,9335169527059689398427),(1898,8154424767462272884882),(1899,70730720759141332610760839),(1900,8154375214119725007003),(1901,1139547609755197624),(1902,136903225057464),(1903,9298262511619103187123),(1904,8781474434036232470663),(1905,8670987630975357599883),(1906,76473708765688922161709233),(1907,76171182144862937689759914),(1908,968375087236792467),(1909,1040432681274720431),(1910,8523238036351483216022),(1911,1004422024049868934),(1912,601692661014597148005957599258),(1914,9298280542513306992820),(1915,1121498024323219628),(1916,136901614297260),(1917,76171366630310925731004551),(1918,1076490618572988554),(1919,1094495120404078731),(1920,75264635255001721230229672),(1921,102816082665619),(1922,869296445190471852),(1923,14966014038),(1924,126456051392551),(1925,828762948898177171),(1926,119857236893723),(1927,1288149350664855566),(1928,69520097465186833368743983),(1929,75264524642109965081100456),(1930,1630433370859986986),(1931,3948013091778749390865),(1932,16175194158),(1933,9150620988537844391975),(1934,1085495069049110694),(1935,1094502817254269082),(1937,28455182449),(1938,6125438744705404038538038238920710),(1939,1139544311555645621),(1940,11806492730053185994799),(1941,1135039063398908045),(1942,1819518574713471015),(1943,1139540460647669941),(1944,1292601818639646749),(1946,222654258888719),(1947,4722659247634904170513),(1948,8855301948225745174700),(1949,109412398870107956040917039),(1950,4868293345967603203088656224075916),(1951,576527277119430704),(1952,71937986182620551457398954),(1954,1099011913835569335),(1955,8191327264458147258515),(1956,8744797145060078903469),(1957,74962256325246109491724327),(1958,8781442908838773768327),(1959,1288079525166833681),(1960,222659493994568),(1961,175929981149244),(1962,601710797078850408706309669009),(1963,8781708649257690808459),(1964,309521583701668588630869180460),(1965,224308761436232),(1966,6863017558368784269427),(1967,10847144907794660253719),(1968,9150548901257060188216),(1969,824257699600760999),(1970,102816284008587),(1971,842259452384067718),(1972,1094495120135913672),(1973,13208337187768711438383),(1974,8781708621766947094667),(1975,8781708649254805168267),(1976,1914089222441812010),(1977,1585335795895197713),(1979,37783396483989686670753832),(1980,842274297670418579),(1981,213858702778378),(1982,1121530463808970936),(1983,132503232192687),(1984,8892402629446632841386),(1985,63145347830456800377835441619514777626),(1986,1121529912375124149),(1987,1121502421631434912),(1988,11843949176403585007664),(1990,1558295504352665629),(1991,13577380161132188532753),(1992,139104933011676),(1993,139102986379445),(1994,13872496542763753201720),(1995,563012080190840879),(1996,891425031574052344718489354278),(1998,864792845495935144),(1999,8892402621749917253808),(2000,72846488431829688939323532),(2001,14020102025498824761404),(2002,767614100285683728870908674075),(2003,4362567736),(2004,9335174031210683621558),(2006,139104597270728),(2007,9003105606937009897652),(2008,1085497268340654256),(2009,1139543212648169648),(2010,1918673077040220094479),(2011,252231818252861462),(2012,1089998668676251814),(2013,1292559484488859662),(2014,1121528814004240556),(2015,1071985917487882413),(2016,75264524673627465488638097),(2017,132503232192657),(2018,623997044361407791257462661287),(2019,139104060121269),(2020,13651108587333000773682),(2021,1139543212849725616),(2022,1139547611231355037),(2023,1139544311555612853),(2024,13429788193594314154028),(2025,62126769537071),(2026,9335174029561348661420),(2027,1010267275345448851108805279782),(2028,8892402629994106716329),(2029,2398310943704054120463),(2030,73146875104243433854066857),(2033,344407132515148118647215148768832901570774),(2034,8781708622316568699019),(2035,130304678666394),(2036,1071953479478657070),(2037,11806492703664302792721),(2038,8781708637711677890730),(2039,85770296107069),(2040,623997044324505275569823645865),(2041,14314966166514163875880),(2042,626472924366146531820909822121),(2043,8781708637711678005421),(2044,16912711773),(2045,16107307089),(2046,623997044324505298112966164652),(2047,102816216883354),(2048,869297544769151130),(2049,576510785988304918),(2050,9187550532425552830630),(2051,1824007880018452495),(2052,995398333932773533),(2053,9298262516566905512115),(2054,8781708649256751546509),(2055,14630756445),(2057,1121530462466654392),(2058,1121524414548639913),(2059,8781438404139701903502),(2060,8781492448434943303822),(2061,12214345785),(2062,12214525975),(2063,8781474434036165386382),(2064,8781474434036165427342),(2065,3099395317539249807366),(2066,576511335945920571),(2067,1121530462130831532),(2068,1080943082922696719),(2069,589329584920792334981152489639),(2070,3099395317540994605066),(2071,9335115473419337425074),(2072,9187564045974891733137),(2073,9150404794861318774800),(2074,9335169514413695025309),(2075,106114483200145),(2076,8892402614602017669289),(2077,1135026962529230864),(2078,9298239962829606625341),(2079,981870491076804751),(2080,200662080110598),(2081,25390246441301327309316143),(2082,1360178899841269774),(2083,238050374557710),(2084,4612231017210392879133),(2085,806214706070511642),(2087,562999985562935343),(2088,8892402629997260775591),(2089,100616455241785),(2090,6491118844266153752437046743785486),(2091,91276150149420264703877134),(2092,1059715361652860161445872222223),(2093,1121528813870317752),(2095,119857237680263),(2096,792357796324418884869007278127),(2097,11143121552821555945486),(2098,842273746907775115),(2099,120409073868934),(2100,6899861494274374975636),(2101,4612104892779514535976),(2103,119859250946183),(2104,837769592356388891),(2105,626468692498521012173263839370),(2106,6899906534668695126150),(2107,1135043456009175133),(2108,544997681681326127),(2109,842274297670418578),(2110,72846451443765950217953425),(2111,623997043402050974995499638963),(2112,1040455773703315625),(2113,1121529912375050421),(2114,133603213615258),(2115,131957099831405),(2116,139104060399773),(2117,1135035763588415581),(2118,9003105606937009922230),(2119,1396214294466838550),(2120,1121529913448792245),(2121,11437823592292419944470),(2122,601710798849949524908637053062),(2123,9187573050975391776947),(2124,864776896603971648),(2125,1558304301049856011),(2127,98967926169768),(2128,128105185681579),(2129,108203104088588605979025455),(2130,626472622208496606210969444524),(2131,157234122432526),(2133,1139544862251368629),(2134,1288149352678916110),(2135,16913399937),(2139,1080963428250927248),(2140,131951059410991),(2143,1058466322579603590),(2144,981887535050621074),(2145,1139547611298709688),(2147,70376328200209),(2148,626472924033906962516938227881),(2149,10469728283),(2151,102265051414550),(2152,136351924822074),(2153,2031705),(2154,1139540458902626459),(2155,193530690535516),(2156,131951060058200),(2157,1585405615890194520),(2158,15385719534956392972348),(2159,138555109113945),(2160,16644046940),(2161,138554573144173),(2162,1135026963334824024),(2163,79173427519510),(2164,114857251103395483231158332),(2165,136354407858265),(2166,157242646298711),(2167,7707939646129764596837884078243900),(2169,138548935131224),(2170,157233317068817),(2173,869295894763380881),(2174,869295341987094575),(2175,76473745663672971284644009),(2180,1139531115201495213),(2181,76473450479738993033724076),(2182,4665432110219119647353068156420241),(2185,157244794028054),(2186,157796562632796),(2191,157242646298646),(2192,591805162435817274344616681622),(2197,623996742240606326048964624569),(2204,74962256289196417389666360)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2541410,get4 s2541410 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2541410 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x434c25083d70d69 0xda403882ef00de 0x2c2037c033009a 0x42fc272806300ba) (w 0x2c0c0de81b90012 0x13ac202854d05ea 0x20ec3cb85210a4a 0xfbc0b68c93223e)) (q (w 0x87c07280fd01f6 0x15320b6c36900e2 0xbdc597880715c6 0x87c1b4807102da) (w 0xda4038821f18c2 0x5dc6c08c6082db 0x5b418b831d0636 0x87c1b480711112))) (q (q (w 0x2c0c00282b882db 0x19a471d81bf034a 0x434c18e8e250d26 0x43f410f816d0942) (w 0x1bc0198037009a 0x28e4744866e8067 0x244f1854680df 0x3943e98889033e)) (q (w 0x14843d1870702ba 0x365c3558c6b09d6 0x1c435a8b171dfa 0xd1c034810d06d2) (w 0x220b6c92b055e 0x5dc403831b1d96 0x31642d88fcf156a 0xabc1a380690bfa)))) (q (q (q (w 0x307c00442b99256 0x31ac2508e2b1936 0x87c15c8efd02da 0x1a41b480710d6a) (w 0x43f449582af068e 0x5b60268033006e 0x3941f782771d01 0xda40388b171a32)) (q (w 0xab422542ef843e 0x3bb417b91212212 0xf44333888905de 0x1ad458b831d1822) (w 0x1aa2177c36900e2 0x3b4c444806f14d2 0x8541a2834905da 0x32ac6c183770bd2))) (q (q (w 0x2c5c68c82ef1dca 0x1be10f836900e2 0x84410c90d50691 0x38846918eab02ca) (w 0x32546628e250a9e 0x3b4c24c42ef9822 0x8541a2834905da 0x32ac6c18e2b06ee)) (q (w 0x1bc25082ef1dca 0x87c58b86b51a32 0x3a62037c36900e2 0xbdc17c8ec902f2) (w 0x3b2454a8e8085df 0x22241f780fd04ee 0xc7460882ef01ca 0x9dc88643af843e))))) (q (q (q (q (w 0xddc17780e507de 0x17f47298e6b043e 0xda4038821f0d6a 0x2fda177c06f075e) (w 0x3aac0b28c31028e 0x38940e28b031d92 0xebe18e8c11192a 0xbdc17c81b91d55)) (q (w 0xebc86943d786ee 0xbbc25086b50bfa 0xda4038821f00de 0x134019803721fa) (w 0x15f44f8403382da 0x1360b88279006f 0x1be016848d1539 0x21a20b6c2190505))) (q (q (w 0xbbe4128283822a 0x206440d85c31bf5 0x3abc6b243af9042 0x20b21f7c8c3117a) (w 0x29e2243cad511b6 0x170c577448d8a52 0x48e21781228a9b 0x222acc95b0455)) (q (w 0x241c53245af83ee 0x207c7c788c48d0b 0x1b9e255889e8dcb 0x231a375ca5b1155) (w 0x112377c821218e 0x2ce05680b3077a 0x3caa1dec1cb1d19 0x146c76047758436)))) (q (q (q (w 0x202610f880891db 0x2eea4a7c1291b79 0x17ec4b349598bee 0x259e359902092b7) (w 0x315237dc6b30df5 0x52c75149858b02 0x28560698e94933f 0x1c7a496c6c71259)) (q (w 0x1afc6fd471f8bf6 0x29e63598de694c7 0x41f254ac94f20e5 0x52c6114a9d84ea) (w 0x2ac618f90c8955b 0x15d255bc6c5195d 0x3b641a4416b82d6 0x2be60a58ff08aeb))) (q (q (w 0x3e8a58cc6c51f11 0xee453b4b2b8d76 0x2ac60b98ab094ef 0x3cfa597c3171d65) (w 0x1ae45b44bad8d86 0x2eee13a8fc096d3 0x5da4c8c6bb1321 0xe1420f4bcd93ba)) (q (w 0x23141f788b4883f 0x2cce2088b3287df 0x112423183871805 0x170c40c4c0393e6) (w 0x301e307860b0822 0x308e5d180291a51 0x3992615c21502ed 0x8440fd4c53a16e)))))) (q (q (q (q (q (w 0x318618b837898ab 0xf5a534cd7f14d1 0x1f5c5bc4c779e0a 0x18ac2d04b799386) (w 0x8548528a469913 0x291e6c183491856 0x138c27082b11c09 0x3b456a4caf8c8a)) (q (w 0x333e6308176998f 0x34765858ab91cf9 0x20e4691c08d1a2d 0x36c2694c8211162) (w 0x170c79d894b1292 0x252e10f85fc9293 0x3184495909f06f5 0xddc132883c9ab7))) (q (q (w 0x23d26aec31b0066 0x26e23e6ca630f9a 0x224dcc18d0bf2 0x24dc4554d7f855a) (w 0x1bbc3bb87972076 0x9ac71588fd1576 0x36266df88529b03 0x228c45780ed0f05)) (q (w 0x38ac6df8d891192 0x1bbc3bb8bf09b13 0x23343bb88ae8ddf 0x38ac6c481630dde) (w 0x20f46c0837705fa 0x2dbc44f46ef8066 0x24143f284eb1666 0x9ac71588fd1576)))) (q (q (q (w 0xcc41e83770dde 0x33243f28b328ddf 0x38ac17e88fd120a 0x23f43cb80dc96df) (w 0x38ac17e8b6f02c6 0x41dc0b18b3281bb 0x23f455d89050fca 0x1bbc71580dd118a)) (q (w 0x66c2fd8e7a81bb 0x357429a80dd0ddf 0x2f3206ec033107a 0x12a44334b3383e6) (w 0x20f471480dc90cf 0x465040dd8066 0x2c2c68e88b696df 0x2fc6257889a979b))) (q (q (w 0x32860198e291079 0x20f2664ccc71065 0x16444ea4d1d8e3e 0x357669d883c8b23) (w 0x37606e8d818066 0x333e12f8265199d 0x20f26c4c5f90b71 0x333c41e4d978066)) (q (w 0x2c72667c0dd0066 0x333c1bd4b1d979a 0x26ac41e40dd81ba 0xdcc71e89aa979b) (w 0x37601980dd107a 0x2ba44838163105d 0x15a473e8ccf920a 0x2aea6d3ce2b1616))))) (q (q (q (q (w 0x195432982011eb2 0x369c46388b502ee 0x194e7158b0b1202 0x24dc83b8163103d) (w 0x1e5c32988c51576 0x20ba329ce2b11fa 0x369e44d886b198e 0x332644f8cc910dd)) (q (w 0x228c4398cc7106d 0xbf418d8652998f 0x37606e83771cca 0x194e43a8ae91049) (w 0x2292667cccf1175 0x36a406e48a58952 0xdea06ec033107a 0x20f46d8c3791d0a))) (q (q (w 0x360406e8dbd8066 0x150400d838081bb 0x8c462583429b8f 0xa8c17b82f501ca) (w 0x312a1a1c3771356 0xd0c6cb4de781ca 0xbf425c8b1c8687 0x1b3a6fdc343163b)) (q (w 0x57c0b080bf01d2 0x1640ef80870e36 0x794567859d1d22 0x5dc29485c30402) (w 0x231445c88bf1d0a 0xc6c6fd88c9119a 0x1c1c3dd8343062e 0x87c19786b10ffe)))) (q (q (q (w 0x277472d41df9b2e 0x1ad41578c09046e 0x38a429881df1d3a 0x238c66741df9b2e) (w 0xd0c2b48c068687 0xe02471c8fd0f96 0x171420780130c96 0x27643178b0d0a82)) (q (w 0x20842948a630c1e 0x232c46088bb1cfa 0x1f2c23a80e511c6 0xfbc40087ab11fa) (w 0x398a1c0c7ff0fae 0x232c46088bb1cfa 0xe047188c16881f 0x91406e828b054a))) (q (q (w 0xe060ef89ab04d6 0x15041d487690721 0x14a4484808b19ca 0x22f445a881b10de) (w 0x276440087ab1186 0x238c207482195be 0xbd407281791042 0x9ac23a838105ee)) (q (w 0x91440087ab1b2e 0x22541bc81df01ba 0xe0644a8b1d06ee 0x103e2e18ccb14c5) (w 0x22c4410c0e511b5 0x26ac1538d3505ee 0x1c1c1bb88750a62 0x208445448c18d62))))))) (q (q (q (q (q (q (w 0x26ac1538d3505ee 0x103c1bb886d0a62 0x1f2c019883d1182 0x37435888fd0e0e) (w 0x32e2207c38103be 0x23060ec894906b2 0x34d417b8821114d 0x230441e89ab054e)) (q (w 0xddc3838625048a 0x23f44f087bd0fe2 0x21ac4598f230d62 0x14c406e840f1176) (w 0x22aa207c38103be 0xa9c69a82f71042 0x365c43785311356 0x103c1bb86b10e0e))) (q (q (w 0x103e1c081df01ba 0x103c18b89ab1b2d 0xbf425c89f89043 0xd0c1bd48c1881e) (w 0x44aa1a1c8211182 0x2b92410cebf087e 0x22ac27a81171f06 0x22f4463835b1042)) (q (w 0x1ffc4e188fd0fe2 0x40dc46c90d8822f 0x21bc0bb81171066 0x103c18b831b0686) (w 0xe040ef853101ba 0x1a747638eb0822f 0xd0e41b835b19c2 0xde40b18ccb0dc9)))) (q (q (q (w 0x231479189e10b86 0x3dcc41088ae881f 0x40dc40f88cd01ba 0x103c18b831b02ee) (w 0x23f43cb87f10686 0x22fc2e1887301ba 0xe0408b88cd118a 0x1f4206ec1df0a62)) (q (w 0x5cc7ee41178876 0xd0e5c687ee83bf 0x365a06ecca101b9 0x37606e83819b52) (w 0xcea207c4f516c1 0x1b961ad84f58226 0x2e523f7cbd10711 0x429c41c48218942))) (q (q (w 0x348c406483390ea 0x372406c869104a 0xc6c0ef40dd9b02 0x2306873883c9073) (w 0xdcc5978de705e5 0x97c7558ee5068e 0x238e06e8d9704ca 0xbf400480971b55)) (q (w 0x30ac74880631e06 0xc6c6c18177148e 0x37447183771cca 0x9944dc48e39b2e) (w 0x3b924a4ce531666 0x2524471837b18c2 0x39a2471c0dd1b2e 0x252674d826d1b32))))) (q (q (q (q (w 0x8dc0f28b1102ed 0xabc49585311782 0x25244718e290d6a 0x2c0a471c0dd1b2e) (w 0x37dc11e494996da 0x8cc7178dce948f 0x2c4671590d88467 0x365c588826b06ed)) (q (w 0x331c4fc8da69623 0x24dc40b4b1d9992 0x38ac402896d13f2 0x24142048982965f) (w 0x15bc2b88a070c9a 0x2cbc45a88c31036 0x20044748f611616 0x24dc40f4b339c56))) (q (q (w 0x58c59988c516c3 0x38ac0bb8201163a 0x2c76402896d0dbe 0x2c723bcc7790721) (w 0x2c4417e83170636 0xbf471a4b1191c6 0x43b40b18b61165e 0x2c76402896d0dbe)) (q (w 0x2c7445184c31135 0x14c47e786250d32 0x1b7c0b18cc89147 0x228c48288051ff6) (w 0x219e43388729147 0x2c447148e2b1145 0x36f406e88e31b2e 0x193432589829147)))) (q (q (q (w 0x2c2c4808573116e 0x5dc1008e3705fa 0x2aec48283e70816 0x399411986b48ae7) (w 0x22542b9831702ea 0x3746cb88e31072 0x281c32687f48467 0x38dc17e8b0b1202)) (q (w 0x9ac86c45738402 0xf9c2b981771cca 0x23f455d89050fca 0x8cc46288b51186) (w 0x365c71488e31072 0x15ce18d8eb48467 0x1a6444a84c31119 0x37606e82330c4a))) (q (q (w 0x58c497843f195d 0x2aec48284eb1ff6 0x14c4471823301ba 0x36c46cb88a31c52) (w 0x3766c090d31b2e 0xde4772831b1ab5 0x372119cc6106f6 0xab477440dd8702)) (q (w 0x20e636f8f4e8703 0x228e17a82310689 0x28bc1d748b79d56 0x1a1445943af8ad2) (w 0x38e21d7c3af1176 0xac47744685831a 0x8fc5c18dcc91c7 0x2547b6492f9dfe)))))) (q (q (q (q (q (w 0x23ae18a88ea940f 0x2d4058807302cd 0x14c46248e5a945f 0x1f4a588c2af1526) (w 0x43ca543c2af150e 0x3ec544412b8256 0x33c446a4b1d855a 0x2aec7ad8f5116ae)) (q (w 0x2cce5ab8762965f 0x2d8617d80db182d 0x229a5b6cd7f068d 0x22225c6c86b15ce) (w 0x2f0625084a90932 0x1b6446a820d14c5 0xc3c22d8763191a 0x1f2c4fc890f0626))) (q (q (w 0x3943ca4bd191fa 0x434446d8da48f2b 0x2f444464c0781ca 0x2b1455d84070816) (w 0x2f4606e88770972 0x32862fc81f51ead 0x21ea657c43b0c81 0x331e55d8cb9a132)) (q (w 0x24a664c50b09c5 0x1b3c3b186e9081a 0x332e00880f30dae 0x33bc58583510fe9) (w 0x23f43a683151ea6 0x2242670c4ed199f 0x10d25e8c89517a2 0xac462d4d238186)))) (q (q (q (w 0x2aec41084d098b7 0x281a410c8050f1a 0x3944104a078bf2 0x35c544482195be) (w 0x11cc0aa4d8181a2 0xb44337805f08e7 0x13ac3548349068e 0x23f43cb8abb21b6)) (q (w 0x2b1e56389ea8cdf 0x112c1c284611cdd 0x3cc1c6875a9b33 0x369e6588cb301ee) (w 0x1cca68fc1cf1a3d 0x2bbc317843107d2 0x2294743835d16f2 0x20043ec87ff21de))) (q (q (w 0x1cce45088fd0fe2 0x9ba338c67119c5 0x12e4337426f812a 0x19be4458b710ce2) (w 0x22c44168dbf2091 0x22742948732914b 0x12a425884b51136 0x1cce6df8abb0ff6)) (q (w 0x3f2244ecb1d0011 0x19bc5b64db18856 0x220c55c88868cdf 0xdc4104836c9b7b) (w 0x1d3427788cb1b86 0x2aec3bb8b0b1202 0x2cba6decdbd11fa 0x339c33e83130ade))))) (q (q (q (q (w 0x200447486491572 0x2b926e1c8fd0e9a 0x16845d5820d0996 0xc3c18985291c2a) (w 0x36f484588871176 0x1eec43a81451196 0x2aec27787770ffe 0x3736072813e9b7b)) (q (w 0x29825c6c0e51719 0x2c1c5e84d999b32 0x37de1898fea9bcf 0x2922582cb0510fd) (w 0x13ac0ec8af70996 0x13b466788868997 0x333c43f4a4989de 0x3734544828b0996))) (q (q (w 0x13b427788651492 0x1ffc3dd87771576 0x292606e866f107a 0x22ec544828b0995) (w 0x292443588b3171a 0x1eec25c87771576 0x34ec337883d0ffe 0x2b2c4b244cb97a2)) (q (w 0x23a427584051462 0x19be4008abb158a 0x1a12265cde70995 0x3a8c885468584d2) (w 0x9a40c6823c9493 0x176c6924acb8bea 0x132e265888a971b 0x33c459787651785)))) (q (q (q (w 0x2e6427b8ce70496 0x1d3425489051576 0x2cbe402878511fa 0x1fd44c183a50a85) (w 0x91c1258c910442 0x2e6467384f706da 0x1eac47e874d06aa 0xf9c35886e11002)) (q (w 0x302a2a1cabb120a 0x150c4588bc3862a 0x21ec16c8abb09d6 0x3694453862501ba) (w 0x2db22a1c869107a 0x159c30e4b6d99b6 0x21fa30ec67d0d3a 0x13ac3ec87bb091a))) (q (q (w 0x2aec40087ff0cde 0x22246c87d1106 0x11ec1ea88890882 0x30fc294853910fe) (w 0x13ac27184e50842 0x1f943248abb0cfa 0x12e4402878511fa 0x110643e8883110e)) (q (w 0x132c22083151641 0x2192220c4b901ba 0x1b411f82451732 0x350a337c5f500ce) (w 0x13ac5e14807900e 0x1104265848d1576 0x1e52220c0dd17a2 0x12362718bc10a16)))))))) (q (q (q (q (q (q (q (w 0x1e42220c4b90881 0x2c4400447958226 0x21dc59788649623 0x20f444484c7112e) (w 0x225c33788769643 0x3745e88b110012 0x111421f8b111642 0x189406e84e309ca)) (q (w 0x338a337c4cb0882 0x19be3378b1189d6 0xbdc3a5c74b0d51 0x39460582fd09c6) (w 0x20143c2888908fa 0x12a42718421087e 0x19bc271843f1112 0x1232590c4cb0882))) (q (q (w 0x1b7c2548889087e 0x2c8427588051576 0x132c220866f16e2 0x161c01f83c48883) (w 0x2409290e4807f 0x226439988a0824b 0x494254898110f2 0x110406e82d9113a)) (q (w 0x22944564125865e 0x494094867110f6 0x2f02092c44101ba 0x370c458448d980e) (w 0x36f443d88a7115a 0x123460388068997 0x20f440286df0996 0x2f442ff80dd024a)))) (q (q (q (w 0x221a092cbd11a76 0x13fc413448d8eee 0x2ba441844cb910e 0x274457281d9028a) (w 0x5163298abb0996 0x21c41986490c39 0x73c101823f1286 0xdb415e82450362)) (q (w 0x274439f88d515ca 0x1fc436f84cb080a 0x2aec482874d0fca 0x17d447e88050ca6) (w 0x2e40938145107a 0x43416c812b0012 0x37409284b920ce 0x2e66f3844117a2))) (q (q (w 0x20d44158da7105d 0x1682092c4ed09e6 0x1b3c502876f0796 0x13e407b80f31996) (w 0x22642948adf02be 0x229c45688a9105a 0x20143c286df024a 0x24141f387ff0f76)) (q (w 0x2df46cc41259576 0x302c189830f024a 0x4a46638abb09d6 0x374004810d0092) (w 0x22092c0b90882 0x2f4409285f11442 0x302a092c5330882 0x34455d84eb1222))))) (q (q (q (q (w 0x2e4220812501ae 0x2e622090670972 0x2172092c5f51511 0x2df46a1412782d2) (w 0x11046c08d3b021a 0x2e65e88d3b0172 0x240a2c0691255 0x2e42208ab501b2)) (q (w 0x338445d44f98a62 0x1ddc55d848d10ea 0x2c12246c10d14fa 0x13ac5be8a891786) (w 0x123441e810d1576 0x37422084f90a86 0x2f4469d84b90172 0x35c06c8644891b))) (q (q (w 0x12a4095800889f3 0x3943a581248257 0x1ac270842108fa 0x2aec4ca84eb0012) (w 0x123409584a91002 0x222435a8bd10882 0x1ac58884e0824b 0x13e4092843f0012)) (q (w 0x110405c8531091a 0x2a8428840b99bce 0x4ae2178424824b 0x2642212c0b91129) (w 0xcea217c97d06aa 0x1d543a0836d16ce 0x90c0e08d848883 0xbc24e448d8482)))) (q (q (q (w 0x187609681548a87 0x194e0f685e114e9 0x32ba337c0051845 0x110c32246718cc6) (w 0xbe23a5c2b10e67 0x3ec698476f94e6 0xe1c1fa8bf4900f 0x20a437288649057)) (q (w 0x20ce10b80848dcb 0x18fa42eca17119d 0x22763498aa714fe 0x15e478e81b91c89) (w 0x11bc32148a19e26 0x33c07148a588c6 0x233e5ba8378819f 0x216a488ca5d109d))) (q (q (w 0x218442c882313d2 0x1afc35b88c69047 0x1bae37588a893d3 0x269c4e1889709a2) (w 0x2976733861e942f 0x29fe01480250939 0x1d3a544c35b1051 0x1ae44624b05942e)) (q (w 0x1ae44484b118d6e 0x2cbe09084d09643 0x2cba3c4c8db0f12 0x107c47d47e98fd2) (w 0x222c78b881096cf 0x3044a14b7d911e 0x2f068258ef09287 0x234a5e1c3151129)))))) (q (q (q (q (q (w 0x1442469ca0f01d6 0x2f02603c383070a 0x269c33c4c238242 0x19e63ff8abb1f4e) (w 0x224cec1831339 0x492657c0970562 0x4965f1852f07fa 0xd5454d84eb1845)) (q (w 0x269c5cb4c2390ee 0x1fb25cbc7ff1f4e 0x2e5c45747ed87f2 0x308c43d83550cf2) (w 0x2cba611ca9b09d6 0x23ea4bdc12112f6 0x2cba47dcb6516b2 0x3c41d584b1086a))) (q (q (w 0x1df43bb8a7d1386 0x2d6609087ff15ce 0x39ac20f80a90e6d 0x1c7c52e82410a22) (w 0x20f4136819b0fda 0x22545ac88510066 0xcbc2f9862508ea 0x10843f44a5d89d6)) (q (w 0x14c45508b2d16b3 0x20f252ec4eb14ba 0x91413e826d16fa 0x1fb4359882096fb) (w 0x144409084eb16fa 0x297447d85311542 0x29b252ec6bb1846 0xf325bec3f907fa)))) (q (q (q (w 0x1643be877714fa 0x2ca4320828b15ee 0x270c226846308de 0x13ac5be87ff0a22) (w 0x4940908595180e 0x3efc3f6405994ba 0x113c3e243cd87e6 0xd641d58b2f192e)) (q (w 0x1ddc53e89c3134e 0x18943ff8bc10efa 0x16433a85ff0242 0x16652e859509d6) (w 0x9cc1b9908302ed 0x11362f887ed04f2 0x2baa02cc6bb00b1 0x2aea3e2c00501a6))) (q (q (w 0x58c7d04a5d9b4a 0xffc1fe83f904fa 0x16602c888a95d7 0x225a5bec58515fd) (w 0x1f144af405980b2 0x11bc3208b430d26 0x286c5e0495f88c6 0xad250dc4eb0242)) (q (w 0x13ac86b4bc18886 0x2c44611c80512da 0x34c3d04cc780b2 0x1ae435e88809997) (w 0x286e02c8a1b199f 0x1bfc4c8c97d1321 0x1a3c2a4863c99c3 0x191c843869a99c7))))) (q (q (q (q (w 0x2cbc210849719c6 0x24e437f89c3134e 0x36a441e81631ade 0x214407580a49a63) (w 0x350e31280a5911e 0x20f46988c950149 0x189427584751b52 0x1c1c49c40a58a2a)) (q (w 0x3fec29187a31a63 0x97c81b8241010e 0x423441e81770a96 0x1a4c3478d430642) (w 0x331419784751686 0x25b47b9454b8d66 0x1a6c81b87f71022 0x1fde448908702ee))) (q (q (w 0x2942a586470cc2 0x13ac6628515024a 0x2966638a1b00b2 0x18f431f83211781) (w 0x3dca2a5cb430d26 0x421c4088ffb14f6 0x2d643e84a7b9122 0x1fdc3ea8a7a9783)) (q (w 0xc8c5418dd68fef 0x2a0432387f69507 0x33160b18d468fef 0x2a0c0bb8fbf06f5) (w 0x2f0435987f7198a 0x257c1c4866107e6 0x29428a8c071502 0x286c02c832f09d6)))) (q (q (q (w 0x16602c8b21198e 0x222a052cce3092d 0x27a4466405980b2 0x16602c88968fef) (w 0x34524afc4a115c5 0x225c02c84a109d6 0x21ec6d28e0a80b3 0x222c7c6882893d3)) (q (w 0x34b406986449437 0x30c56a4ae38932 0xeac2278829086a 0x2cbc291852114fa) (w 0x20144e186df12da 0x13ac56ac1210ffe 0x2c8623a89c90c4a 0x270c2588d23165d))) (q (q (w 0x1ffc09f8abb14fa 0x22545d381210746 0x16431284eb08ea 0x297459089c9065e) (w 0x2eda590c4eb1392 0x144a5dbc5d70be2 0x2f8c29783fd177e 0x1d9e1c187669783)) (q (w 0x30325f1c30f0da1 0x311c5974c0d81fa 0x2014573878d01ca 0x33163328176988f) (w 0x286e402878d1435 0x294663c4631a91 0x29602c8b210cba 0x34562988bbf1a91))))))) (q (q (q (q (q (q (w 0x164590865d014a 0x18fc22187a0814b 0x15fc6ab85311c66 0x26c419780a5174e) (w 0x164590865d0d1e 0x118c32e8d48814b 0x1b1436488808f43 0x222c07287889a47)) (q (w 0x10843d08ba71aae 0x13ac0528b171c66 0x164590865d0d1e 0x12446658968814b) (w 0x1e86671849a8f13 0x26c43c4865d198e 0x25a632e8d15065e 0x1b7649686dd1681))) (q (q (w 0x20f469180711122 0x1a9c1e8823d0b82 0xbac166817712c2 0x15fc298863f211a) (w 0xcbc4b48ba70b06 0x159c4d882fd154e 0x164590865d0d1e 0x31aa052c0a50d66)) (q (w 0x1d9c5e08a810bae 0x311c44549698cba 0x2e9c2c183b51a46 0x197434780a512d2) (w 0x29602c84eb1642 0x3744b4c6c11129 0x1645a78d149643 0x190406980fe988f)))) (q (q (q (w 0x222a57ec49915fa 0x10844ed8cc78fd2 0x14c257ecafd1a2b 0xe0c31e87ef8fde) (w 0x276c06e4d23870a 0x2942758c4715fa 0x311e4b48cc695fb 0x2e9c691842109d6)) (q (w 0x188a57ecafd00b2 0x186259cce071672 0x1f4457185490aa6 0x10846234553892e) (w 0x13ac6f58553188f 0xcbc02c8afd0d46 0x392c59c45538ece 0x3a6c33286a31bd6))) (q (q (w 0x154c02c80a515fa 0xcbc86745538ece 0x331e24c80e513b6 0x276c66384211435) (w 0x1fbc57145538aa6 0x198c19784eb188e 0x2bf402c85530a1e 0x35022a9c0a51642)) (q (w 0xe545ec849d0056 0x286a3f7c5f70a5e 0x2f043e8842113b6 0x1642a98b070ece) (w 0x2fbc5f483889437 0x223257ec5d70be2 0x1eac44a8891161a 0x2b8c1c585271002))))) (q (q (q (q (w 0x2bf44ed832f092e 0x143c28683890fde 0x154c02c8e291436 0x143c2868afd1a2a) (w 0x1642a984eb1436 0x37458389da8fdf 0x154e05285530fde 0x11d44b48ad51115)) (q (w 0x2cba3f7c62509d6 0x19043cb84210f0e 0x5dc33283eb21ae 0x9b44de86f91bf2) (w 0x1fbc2a986b309d6 0x286e1978059014a 0x34c56686a30c81 0x158c01580ff0342))) (q (q (w 0x1acc2bd83950936 0x34c5da849a959b 0x18f469686450d46 0x1acc5d38acd0a62) (w 0x1642758a1b16b2 0xcbc3f78553014a 0x1b0452e4a1b92d2 0x286e2758a1b115e)) (q (w 0x23f43cb89db21ad 0x2b564ed90e0959b 0x331250dc4eb1436 0x2edc353827904e6) (w 0x13ac5664ae38bae 0x1645d38ae313b6 0x286e05287ef1436 0x5da566c0711079)))) (q (q (q (w 0x3a6c1368e650df2 0x20f41b4807095c7 0x1fbc3598a1b15c6 0x25a402c8553014a) (w 0x13ac05d8d4695c7 0x1fbc1b48acd13b6 0x2b8c4ed80a51436 0x1e2424d45538aa6)) (q (w 0x15241c48463092e 0x31ac29883fd0afe 0x152c19081770c5a 0x19744d8868f154e) (w 0x16419780a50aa6 0x152e7058876814b 0x257a2a9ccdd06e1 0x22423c4c0a512d2))) (q (q (w 0x11a46a447ef8d8a 0x2943c480590cba 0x1e2425e8059174e 0x9dc6eb4059814a) (w 0x1e267f78896814b 0x2a1a4afc05910c9 0x20a22a1c7d30a86 0x2c443fb4a1b973a)) (q (w 0x22c435e887a8fef 0x2094798880c959b 0x20a2406c86910ea 0x51409a4ae39a2e) (w 0x25d64ba8f2895fb 0x421c44886b90d35 0x2c863c387f11623 0x2d6640b81831015)))))) (q (q (q (q (q (w 0x301c2348b650989 0x2e761558d8496cb 0x2ed60a390090692 0x2d9c401857d10ca) (w 0x3d1c6ee4b678be6 0x17cc0b8803697d3 0x2fbe5a38cb4806f 0x311e27590d30a95)) (q (w 0x11a428883f916c9 0xd245ce834696cb 0x33160ce8cf6973b 0x10d2591c4211645) (w 0x3f43e944358962 0x1a47b34cc7833e 0x23ea67bc92b16e2 0x2d9662388fb96ca))) (q (q (w 0x343c2888f7f0fd9 0x14c455085f512be 0x83a68acc4716ca 0x15144ce8fa5002a) (w 0x108455f85970b32 0xeac64b8ce90fa2 0x1b6c3d5898b0942 0x2aec3fd89a70e9a)) (q (w 0x23f4400842d1042 0x214478489030ffe 0x225c43b888f111a 0x20f433a86251536) (w 0x166671188508b2f 0x187c122882190ee 0x16427585970d66 0xff41fc83df180e)))) (q (q (q (w 0x14c45508c470a22 0x2c7a2cbcd1516ca 0x3f467b490396be 0x1a2440186b30a86) (w 0x1e7c4818b7d18ea 0xfe42cb82af156a 0x311c68a895f0a22 0x2d942988aa10a2a)) (q (w 0x200e27589e88b2f 0x18643f685850e15 0x27a61fe83f90bea 0x12dc2598ce92085) (w 0x1d3443d8e231c16 0x2afe3ff88fd134e 0x1a241a282110c45 0x240c5be817718ea))) (q (q (w 0x21541578ab50f3e 0xff44f48841157e 0x343c28883df07f2 0x22c44348acd1006) (w 0x2d942988aa10b2e 0x26822cbc05909d6 0x1340bb903716ce 0x2a84320853107d6)) (q (w 0x1fb4288846308de 0x200e02c826d0bea 0x27a674b82ab02ed 0xddc0a38b710655) (w 0x1344f482730e6e 0x248c26849e98be6 0x1ffc21689c31316 0x91413e883d1ade))))) (q (q (q (q (w 0x14441fc83fd1672 0x2cb42108c071c3a 0x257c4f485311542 0x14542cb880309d6) (w 0x27a66b988509247 0x1aec44b4abf9ade 0x2bac41e8abf159b 0x23ec2988aa10a22)) (q (w 0x165c28a89231006 0x2bac74d814c95d7 0x200c49188fb10ca 0x165e2cb851500b2) (w 0x222a401cbb506f5 0x331c67b45978b2e 0x2d1c7b38bee91f7 0x2bae24887d29247))) (q (q (w 0xd8412d83c91879 0xdb41b88acf0b3a 0x1d5c3dc89a719d2 0x14843d187970f32) (w 0x421c4488851060a 0x2a6c44b8877111e 0x16046c28242959f 0x67424d8563004a)) (q (w 0x31bc49185fb0732 0x223c843859c963f 0x1e2c3de8b39912e 0xd1408681cf09a2) (w 0x108431d8527068e 0x40123c5c4eb163e 0x2b3a58fc5fb0322 0x2c7c0bb81e51256)))) (q (q (q (w 0x1284241848918de 0x87c2938da90f16 0x15923c5c4eb10ca 0x2b3e2fd8399033a) (w 0x164432878b1246 0x1e2e28a8c470b2e 0x22444288bd31679 0x2d9e41e8b6590ee)) (q (w 0x128454d84eb19ee 0x2f4c6638b6697a7 0x219454d8b510942 0x1642cb85150f16) (w 0x26041a34b5189d6 0x1d3c4d38c9696cf 0x21445b28b3d096e 0x225c43b90871122))) (q (q (w 0x35bc48b4bd39536 0x51c26880af0f1e 0x1a4a3c7c4eb021a 0xd1a5f7caa71f3a) (w 0x2f9453f801f0f1e 0x12845b2478f907a 0x331c41e878f14ff 0x14441fc83ff16ce)) (q (w 0x2d4421084630c76 0x14543c588651536 0x1e3e27580590b2e 0x18ec31b8a7f0f41) (w 0x2604652834701fe 0x15625a8ca9b19ee 0x73c5b2c8091ade 0xfe41ff80af021a))))))))) (q (q (q (q (q (q (q (q (w 0x14448048347068a 0xc94349846f0c6e 0x9401585630b02 0x1acc637849b003e) (w 0x1644328cc70732 0x2fbc74b43ff907a 0x331c1ff863b0c6a 0x331c53f805910ca)) (q (w 0x2a6c3c7883d16a2 0x1454623878b10ca 0xffe27580590b2e 0x2f4a3c7c97514b5) (w 0x23ec41e86750c4a 0x23ee43283df09d6 0x2ad24bac94f02ed 0x1442481c2af1206))) (q (q (w 0x1e2c1ff8aa111f6 0x165c28a8059188e 0x1fdc87043ff9116 0x233a3c5c4eb0b2e) (w 0x3adc5ce81471342 0x42e42508c8491f7 0x421c448881114f6 0x2ef446749a1912e)) (q (w 0x13ac4d08163119f 0x219447d89a1907a 0x1641ff878b1116 0x21421ffc5970a2a) (w 0x221a47dcf091f4a 0x152a53dcccf1ada 0x269c3e58103192e 0x224444687ff11fa)))) (q (q (q (w 0x29ee53d8897210e 0x2d463e886391501 0x19d431284eb14f5 0x2a8428883df0f16) (w 0x29ee2cb83ff0a62 0x200a550c14706f5 0x29ec4d08eb71356 0x145402c88651a1e)) (q (w 0x1e2c1ff85310b2e 0x9146bd43ff9116 0xff41f989ba8b2f 0x200e1838a8e8f17) (w 0x268623184690fa1 0x308a4ddcd6f0455 0x11bc7a24a7b9c3a 0x9446a74a8f88c6))) (q (q (w 0x73c43b88911e12 0x2a0431a85bd16cf 0x216a5ceca9b0fa2 0x2e725dec8b50306) (w 0x20f454d84eb14fe 0x1f4431a8a8094ff 0x29ec5838a7e8fa3 0x257c3c583f307fa)) (q (w 0x301c09289a10a22 0x2a0c0bb4a7f87fe 0xd141a381ed028e 0x2c1c5408b510cc2) (w 0x12848578aba96a3 0x29fc4af8b0716a2 0x301c53d851509d6 0x41a253fc3ff024a))))) (q (q (q (q (w 0xacc5da81771b0e 0x11bc6378641154e 0x144460e846308e2 0x330a5a8c1f30f16) (w 0x1ac45cb836b01d6 0x21dc4288f091042 0x3c02410ca9b112e 0x118c2378c6f154e)) (q (w 0x20862758820972f 0x31bc13f903102ed 0x203c2418ff707fa 0x20843598c99183a) (w 0x301c28a8b51107a 0x29ec0928a7f10ca 0x2a0213fc05907fe 0x301c2888c1d08de))) (q (q (w 0x16ec5b3883c9043 0x20841fe83f30f16 0x16454d886504fe 0x1acc1ff812514f6) (w 0x9e47c3405994fe 0xfcc3f68ff7089a 0x2fdc0a3873684ff 0x11bc6379026889b)) (q (w 0x9fe13f851108c6 0x120c7cf8c6f1691 0x1acc226827f101e 0x5dc8048a8284ff) (w 0x128454086611bfe 0xfcc2db8ff71576 0x9fc857882107fa 0x29fc359805912be)))) (q (q (q (w 0x301c53d851509d6 0xf3202cc3ff024a 0x3be4753427f8be2 0x1e2c2f887ed04fe) (w 0x3f42d785bc84ff 0xf362a187d11936 0x240c226c5b11255 0xff460386b5079a)) (q (w 0x144413f878b07e6 0x29ec0928059151e 0xe042d7412587fe 0x16ec7fb8ef91d96) (w 0xff41f981250d66 0x29ec4af8a8f0a22 0xdc202cc05907fe 0xf4472c41258b2e))) (q (q (w 0x18e4860427f9b9e 0x25a487043cd8886 0x29b2288c4eb07ff 0x3f1a28ac5d71bd6) (w 0x31ea2a1cf270b56 0x11a45cb45978382 0x144432e895f1a92 0x411c413446980b2)) (q (w 0x16c663881768b5f 0x118c3d0905f01fd 0x344c3b38d491502 0x2a9c1908c2b0692) (w 0x1a9c1fe8c1d1362 0x19744af84690296 0x2272234c0590a22 0x3074347857f0a62)))))) (q (q (q (q (q (w 0x36740bb45bd8cba 0x135c2ef85ab0e6f 0x143c7e68aa50b7a 0xd222decba70cba) (w 0x28f461583d11542 0x1a3c2c185bd0642 0x2e9c60e8fcd154a 0x1974234850f18d6)) (q (w 0x11a602c895f0a22 0x16f60fd8a731d95 0x435c128831511c1 0x272443b88951122) (w 0x5160a28b708f43 0x223d0c7a11079 0xabc5b147d1828a 0x1fb407d81348fdb))) (q (q (w 0x331c7978145196a 0x1fb6547851307fa 0x14c43a58afd16e1 0x11a44af80590fda) (w 0x5146da85bc8fdb 0xabc3f68cf71256 0x1e820a2c46912be 0x2a3c27585130f16)) (q (w 0x11a44af8145160e 0x9c0568b648b7b 0x20f43e98f390042 0x52407e8ecb039e) (w 0x33dc495810d028e 0x2c1c2de8e2916e2 0x11a40a2895f18b2 0x1f4c0c98a868293)))) (q (q (q (w 0x3cbc0fb817716d6 0xff41f9878b0b76 0x31645478bc10a26 0x16f6359805908d2) (w 0x1f4c0c985430659 0x33dc49580fd1d96 0x5144af81490b7a 0x126a0a2c46900b2)) (q (w 0x31042988557098a 0x43041e680fb0e96 0x2a3c1578d490ece 0x8cc4b98d5a8293) (w 0x1640a281492012 0x526234895f055e 0x1ad45838b170571 0x8ce157834503e6))) (q (q (w 0x33dc63080fd18ed 0x316411985bd2012 0x5144af82af0292 0x1f420a2c46900b2) (w 0x19747a28443198e 0x8ce5af82f68293 0x14c462c8ef91362 0x359c1578f450292)) (q (w 0x11a40a2895f0cba 0x370444a405980b2 0x36d407d8008828b 0x367417b414985f6) (w 0xbe215cc1771d56 0x1acc15c818d1b22 0xf360128ee08573 0x1aec461814b1195))))) (q (q (q (q (w 0x1e1423f44698d8a 0x8ce11986428a87 0xba22abcf111099 0x197c55345bd9e12) (w 0x222463488508c87 0x226c63488568f17 0x1fb601381a68f43 0x69c71c809b0481)) (q (w 0x362c686823e901f 0x57446d8bf89043 0x3b3450a81009187 0x2ab475582f71c42) (w 0x30e2470c31d1d26 0xdda481c3770642 0x5e47cc495f96ea 0x240c0f2895e92e7))) (q (q (w 0x257e6d4858e9207 0x3642337c0250cdd 0x12dc3b149b18b56 0xb4c19249c98966) (w 0xbf41228d1c947b 0x29b61b78f2906da 0x29ee18c8e2f0d25 0x8f41ce81e90a69)) (q (w 0x29fe2fd8261198a 0x3ba2541c8d102bd 0x1ec0b342a5854a 0xfb43064a8f8162) (w 0x101c3cb87cb0a46 0x10661f884189537 0xdc2550cd570b1d 0x39c36b4afd9632)))) (q (q (q (w 0x201e28d88069633 0x5825a4c5f519f9 0x178c60e4b519f76 0xc7c5be861b18fa) (w 0x4025afc1710b0a 0x1d6a5b1c003000e 0x8a25b3c451018e 0x6b469b4b97835a)) (q (w 0x8ac05f8055002e 0x1cac0b0815f045a 0x2b4200bc2c50e0e 0x2a3c05a4ad18be6) (w 0x2a3e3338b1a816b 0x2e7659d821915a1 0x174e0ec8c290ba5 0x62a5dac1b7179d))) (q (q (w 0x5c1b7418b972e 0x57200bc75706e2 0x2f60738109017a 0x2e5e3ab872b20a9) (w 0x29d20adc93302b5 0x1c73c4bc187f6 0x17e40f98a40979f 0x55423684ac9483)) (q (w 0x1c1a4834700be 0x76457b44ad8252 0x2f963618c0a97a7 0x13221b1c3631e51) (w 0x11a44644bef8d8a 0x15d453a48c98d82 0x2fe61e681008aeb 0x302e38982eb1ec9))))))) (q (q (q (q (q (q (w 0x308e15683411805 0x35609780d513e5 0x3aac11e8fe50485 0x31062fc81f105e2) (w 0xbe417b81991afd 0x318618f82f6988f 0x2af2634c19b0ac9 0x1b2443b4c718856)) (q (w 0x31de6698c3898eb 0x1acc2c28b7f0c41 0xb944c9847e96ff 0x264e2b1828b0716) (w 0x135263dc7851965 0x14a445f4c858856 0x326e134883c9933 0xf62652d0410ba9))) (q (q (w 0x34fc5a44cb587e6 0x10ac4554cc384c6 0x367461c4cc5913e 0x244666e8910999f) (w 0x2c6c669ce330d1d 0x32fe65f862299d3 0x17cc5898c4f0a69 0x148a589c585138e)) (q (w 0x27ac3aa896d1c32 0x10144088263107a 0x17945ce8bbb1c06 0x2a3c63a887702ee) (w 0x2c6c3348b130be6 0x21324f5d05b05fa 0x296652c886b1aee 0x2762547c42b09a1)))) (q (q (q (w 0x10143fd4c4f98ea 0x121c461886899ef 0x230e2eb8dea890f 0x33f62db83f1166d) (w 0x16c65be8ae10b61 0x20f4686cac71021 0x29362f88a4d1776 0x2eac125817d1a9d)) (q (w 0x76470a85a107ca 0x20a20bec7ff0f76 0x17d413186f90fc6 0x18bc148817d107a) (w 0x1f64526888f0a52 0x1a6447e88010e9a 0x35f20bec2010bfe 0x2c0a687c5f504c6))) (q (q (w 0x18bc65f828b0d12 0x20443ec82751c22 0x223c2948ac71002 0x20f42f286ab149a) (w 0x224c0be88651a1e 0x191c333865d0a66 0x2b840bb888d0b62 0x2724705417d96fa)) (q (w 0x1b642f286ab09d6 0x5dc100830d0622 0xe241ef8b7d15c2 0xbf434a85830cce) (w 0x27ac43b85b102fa 0x1f64400417d98ea 0x126c44445b18c5e 0x2bec1c580e508f2))))) (q (q (q (q (w 0x1a4c2b382fd0a7e 0x108440087ab0d1e 0xa5c31786330c8e 0x214440087d9111a) (w 0x11e663a89eb02fa 0xbf42028a4f16b5 0x26942c186970ff6 0x1a5e43b8c7509d6)) (q (w 0x13ac3518be10ff5 0x1aac2e08c76949b 0x11e443287ff0f76 0x224c0be8c750cd2) (w 0x5dc2c28a4c949f 0x29363348c751a1e 0xe2c34a898f0935 0x3c242a089090ace))) (q (q (w 0x22344448a4d107a 0x219440087ab0db6 0x191c61f842108f2 0x5f442889eb18ea) (w 0x35a24c7ca4f1126 0x222c4d28a4d99ee 0x191c61f898f0856 0x1a8c275889318ea)) (q (w 0x14c49a498f949e 0x16841148909002a 0x20f40e78f09133a 0xa3c4c785f51872) (w 0x191c334862f0532 0x1eec40087d9111a 0x31d4216898b0ffe 0x27ac0be887710a2)))) (q (q (q (w 0x263e449847910ca 0x17d40928d1f0d4d 0xbf42a08f09107a 0x263c34786930ace) (w 0x2234449847910ca 0x1ffc3dd88010f56 0x5f443b88fd0e9a 0x227223ccc7513d6)) (q (w 0x11e244ec17d0cba 0x14c444e88930a52 0x11e64f5888d0b2a 0x1b451886971969) (w 0x289c2f885d70b6e 0xe22036c479111e 0x31d427583f3149a 0x16dc03686670d56))) (q (q (w 0x11e444785f10bae 0x1b4635853280db 0x27ac23c888f0bae 0x11e65ad887680db) (w 0x1a5e18f818d14f1 0x2e6a44ec31510ed 0x21c0af498f84a2 0x29360e2858c93d7)) (q (w 0x10b45ad89e11279 0x222c3f48864927b 0x293e36f815c8fd3 0x405a563c29710a1) (w 0x26ac1204be183d2 0x27048434c778d66 0x1acc3a349c18b82 0x2ace55988888e8f)))))) (q (q (q (q (q (w 0x1efe3df8ea91671 0x31d265fc7850901 0x28846824d1586f2 0x1fcc34e4d178692) (w 0x347e6b181769a3b 0x2d6a691cc751009 0x245c3584d3784a2 0xee01d80b69a7f)) (q (w 0xdda6a1cd4d0ffd 0x22de71b8573116e 0x318a6a3cf7920f5 0x3ac56f4d4d822a) (w 0x356e27885209aaf 0x359e2be85f30c41 0x35a60f2825f1af5 0x1a526b6c3212121))) (q (q (w 0xdda51ec68f147a 0x1ef42164d818642 0x170c35c8d1c9b0b 0x369610c8ebc9a3b) (w 0x1fb611f87ed0479 0xada6d3c11515bd 0x10442914dbd81b6 0x370e3638d369b83)) (q (w 0x31ac6674dcd85fa 0x1b4a6ebc2110432 0xb8c17382bf0182 0x95c3ab873b06da) (w 0x1b4e5ad86b104b6 0x4960f985f90249 0x2b7c36d8ba105d1 0x5da5d0c6b91002)))) (q (q (q (w 0xb446558de79d6e 0x3f526fcc1e51b9e 0x2b4c3534dfb82ea 0x381e7e38d829bff) (w 0x240216dc2db1f31 0x333482d4e0b8616 0x175c3fe4ccd9efa 0x1ff67e38d9d13f6)) (q (w 0x3b5270ace110c41 0x38661a3864509f2 0x118c26d80d9088d 0x5d42f88e96888f) (w 0x1fcc35044638556 0x113c029875a8d43 0x29f466a8b290186 0x1b7c0af80110f1a))) (q (q (w 0xeac0898adf100a 0xf2a3f9c7fb1576 0x7545014cd587c2 0x57c19e80510022) (w 0x25f440286df15be 0x129c3b14e258ffe 0x70484f4e2f8946 0x38fe1bd83791c7b)) (q (w 0x12ac29287811961 0x1aec27f87fa8f03 0x394e2a1880489ff 0x3410482c91405) (w 0xdc405e81090366 0x1a82006c1610216 0x192457740bd86aa 0x95412c8be28367))))) (q (q (q (q (w 0x341212cc36f06da 0x381427142c98a5e 0x60c7db44e189c2 0xc743fb46a181d6) (w 0x376c65547f798ea 0x1d34006836c97c7 0x2b7c02786f30dbe 0x31d44ec880511fa)) (q (w 0x254144400d9102 0x2b7a144ce390486 0xc5400646f398ea 0x31d43ff400d9102) (w 0x36166c285a09bb7 0x3816439830710c5 0x20964168b291049 0x16bc416c0170d61))) (q (q (w 0x20b443d8c750d62 0x48443745af98ea 0x267c4ed482d9156 0xdda594cc751c3a) (w 0xa5c57b4e698652 0x39e612882289cdf 0x34426cac5a71b29 0xc5c45b4d1184d2)) (q (w 0x97c0f28f409d03 0x1b2742c6b31c6e 0x113c21b4e87952e 0x1b4221bc47f0902) (w 0x5647bd833b069e 0x2bec0c08ff2889f 0x1b84545844f15be 0x113e1b48c750d62)))) (q (q (q (w 0x1c09789e313e5 0x315460882b693c7 0x2b9a744c349068e 0x7144b24e8d81d6) (w 0xe405b49659f66 0x1aa45698c388073 0x2b4e4b68522816f 0x38fa06bc0d7207d)) (q (w 0x1cd2748c379059a 0x2844274473581d6 0x18c1a44a1189ca 0x3b2404cc0991d2b) (w 0x5dc1bb8e370422 0x3a6617680250546 0x383476488df0131 0x3a6475a80251d32))) (q (q (w 0x3944ec409985da 0xe141df907e91bf 0xa8c1578ef50b1e 0x2b2c3858d8a9d33) (w 0x14a42d8470b8546 0x536556814c8b63 0x376435584eb0a95 0x128423584bf0706)) (q (w 0x9a434a86911dea 0x31dc1e6909f038a 0xa8c157891d0df6 0x35fc07e8e7305e2) (w 0x5421e6c2ed0d66 0x2bc419850b025a 0x2ac285861c8a97 0x2ae13b854b02ce)))))))) (q (q (q (q (q (q (w 0x2fb456f81fb1251 0x18c22a5cc75050a 0x33cc23486c5198a 0x2d4437f81cf0fae) (w 0xcc0a58d6f02c2 0x152c64a8165107a 0xd22234c2450c8e 0x2ac28e454b9896)) (q (w 0x39cc0b881cd08d2 0xefc3488edd0706 0x2bc0a381668157 0x86410b83490d56) (w 0xa8c6cf80b5213e 0x5b486a816488d3 0x52c800837706f2 0x1bee26c851c8c3b))) (q (q (w 0x2302419c10d0de5 0x5dc234861d18ea 0xefc77a80ab1183 0xbc407282af0516) (w 0xf3400f80fd1ce6 0xe1407182ed1dba 0x2ae15182ad1afe 0x1a5476f85891181)) (q (w 0x39cc07280ab0d26 0xbb476e83cd003e 0x2ae1518d7f070a 0x33f2460c8091375) (w 0x2222494c6b313ce 0x224c447888d1b62 0x376c3eb89bb9116 0x325476489ec93cf)))) (q (q (q (w 0xab415783771d12 0xe345b349ed8546 0xf8c047863308fe 0x2b7c3dd87d7132a) (w 0x376c4008abb13b2 0x38b429489ed18ea 0x3c1c449888d111e 0x2c072828b098e)) (q (w 0x35fc07e82ed079a 0x35fc07e851d055e 0x23c091847c93db 0x20044ec8adf132a) (w 0x3eb2091c6bb15d2 0x2b6c1c48aad8cce 0x224c7168123112e 0x39419784c71e0e))) (q (q (w 0x14cc05586b30016 0x27b46bf82af01fa 0x27b66bf80fd0a3a 0x226e45384c91135) (w 0x48e44c84ab0245 0xf361e689ed1079 0x2fdc4d28ba70269 0x402c80948999862)) (q (w 0x2b6e07e851c93db 0x191c34984a121e5 0x20043ec88930c5e 0x22648578adb19e6) (w 0x14d40bb857903da 0x15947dc85810a4e 0xa2c35980ab079a 0xbb415182ad055e))))) (q (q (q (q (w 0x2ae6bf802d05e2 0x3ab422484610d25 0x3948578ade879b 0xa8c1e684e3021a) (w 0x3f44f682af055a 0x118605582ed1afe 0x43423088e10de5 0xabc4f683cd09c6)) (q (w 0x3f407282a3055a 0xf3605582ed1afe 0x2c1c47088331805 0x29142d286a488c3) (w 0x13a22d2c4e309ca 0x3b6c22483490b66 0x137453a45a58b4a 0x1aa226ed0130d46))) (q (q (w 0xd0426e86ab1fc6 0x20ac35544dd8b4a 0x15842bf89a51726 0x118426e894b0a6a) (w 0xab415786b5079a 0x3f417682f101ca 0xf366bf80ab005a 0x265455d8e6108f9)) (q (w 0x308c11d44619002 0xa8c157891d1356 0xbb473982f1107a 0xf340558d7f01fa) (w 0xabc6258c0289bb 0x2ac07e80e5055a 0x137441e891d18ea 0x35fc73982f1079a)))) (q (q (q (w 0x48c45643cd85da 0x356c5f786e68247 0x31d4402896d0246 0x22c460c8cb08247) (w 0x20044ca81231196 0x1e0443c412398ea 0x183c128888310f6 0x149472486e70ace)) (q (w 0x1f644dd44dd98ea 0x101c21145a59002 0x38b44458889011e 0x2c1c26e89d91122) (w 0x27844ca896d13ce 0x226c2168801100a 0x48c444442398ea 0xcbc2028ffb08d2))) (q (q (w 0x39cc00580e5055e 0xa8c0bb801f01fa 0x1e04444412385da 0x1604091888b1126) (w 0x2c2118b4f1f72 0xb405583cd18ea 0xbb41788d7f01fa 0x48e14582af01ca)) (q (w 0x247435a85fb0b49 0xa2c63a8123107a 0x3f41768e7305e2 0xabc1e680ab1afe) (w 0x1b9c4cb881a8157 0x232436288ab113e 0x20f41bb8ec90066 0x3f415788e1079a)))))) (q (q (q (q (q (w 0xbb46bf80ab1c6a 0x1ae435840ab8546 0xfdc72641239122 0x108e1f88bc0879b) (w 0x224226ec78911a9 0x21dc26e85a584a2 0x1e062d2887689bb 0x4194086814b0de5)) (q (w 0x16c440b483382e2 0x313c0468819103a 0x20760a58c7504f6 0x10c2f184150c45) (w 0x10e0e683c114de 0x10c134881d1079 0x16145be86910c8e 0xabc145883302ee))) (q (q (w 0xc17880e50546 0x1c2a021c2ed0156 0x17cc6af441583e2 0xabc29a80430e17) (w 0x2a5c82d404385e2 0x175c53a853307a6 0xabc02181f7144e 0x402021c2ed0156)) (q (w 0x31d42a5481d983a 0x5dc0f5814d01ca 0x10c6668ef50b0a 0xbb420a82af0546) (w 0x22a2021c2f10156 0x20c20a6c8ad1aca 0x53408a88351aca 0x20bc08a88a6829b)))) (q (q (q (w 0x376c56f87d7029a 0x11cc76f414d98ea 0x4c45b64473a016 0x532418c0ab0006) (w 0x71434888338c8e 0x3a6441983d0906b 0x273c11d8b47106a 0x394151828b1c6a)) (q (w 0x2ac0f882ed05e2 0x20c602182af1062 0x20c40438099189d 0x2c7c299409981ca) (w 0x38a46208ee3092a 0x26405582f1055e 0xab405580030202 0x2e9c6364099907a))) (q (q (w 0x12b2418c6950b12 0x199c418881d0a1e 0xd240b8805f1b9e 0xc5f9812920ca) (w 0x17f40fb8a74895b 0xff46a486871f72 0xfce1c3850707e6 0x1a1c2ee8fb90bf9)) (q (w 0x1ad41f986a90d56 0xc40e806f1dde 0x40428d814c87e7 0x7142fe83770d6a) (w 0xa2c2f48177189a 0x39415182ad055e 0x26410f80ab0006 0x1a5434986470086))))) (q (q (q (q (w 0x30440a6450f85da 0xd2410c857f0262 0x143c6ec85eb0712 0x199c32380e50516) (w 0x12b41f986950d26 0x10c04c821f0546 0xabc15682f10156 0x40540bb450f85da)) (q (w 0x1aac2878c310bba 0xfcc34986670d2a 0x26410f82a3095a 0xab417880ab0086) (w 0x15d2287c2ed055e 0xddc0a6457583ee 0x191c34a8c4d038a 0xef4234414d8d26))) (q (q (w 0xbb414282a302ee 0x20c6362803288d3 0x5dc10e889108d2 0x17428983f9029a) (w 0xa2c1a480630262 0x1a54333800301ca 0xfcc34986a30aea 0x87c256850f05e2)) (q (w 0xa8c17680430132 0x53615780ab055a 0xe245558c7521cd 0x7142c481cb06ee) (w 0x534032834120ca 0x1a4c34a86670a1e 0xab415784ad07e6 0x2ac17880e50546)))) (q (q (q (w 0x10c04c821f05da 0xfce0f5821c829b 0x402c34984a11575 0x10c85782ed09d6) (w 0x11b407143f9829a 0xab423981550d26 0x17c1a444698546 0x2ac1fc812908d2)) (q (w 0x1a4a094c2ed029a 0x40428d848b1066 0x17f41bb81290d6a 0xab41458581038a) (w 0x87c055800301ca 0xbb477a80430132 0x4a6157814d0546 0xe741fcc4950ac9))) (q (w 0x27845a0439d8d66 0x57484380330e06 0x11a68578891112e 0x159c0728349021a) (w 0x4a40bb8ef503d6 0x10c05582a3055e 0x2660a6809905da 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(6,8855301913037010305046),(11,15975456864322124636174),(14,62871522110316105037914252),(25,106115154051119),(27,9298244509318174343337),(28,62870636635070970534658183),(29,62871559003799853403832455),(31,4888595568657767060404891605606545),(33,9187564019034172579991),(37,9298276008122253246514),(38,76171219038350535688724649),(44,133605495619799),(54,1139547611097399488),(55,14564253847),(56,1004403330808021039),(76,9187532493836780986519),(78,11678122127),(79,14362787991),(82,1121502421430042769),(85,9187320822455002652810),(89,53198934889708114599313542),(90,62871226962413673457500296),(91,9335142493365686681770),(92,74961887318280646809354361),(93,106114617417873),(94,4722929492202868973627),(103,116562393989269),(106,70730351788215666627207306),(107,981883135527706767),(110,1117014766332076160),(119,4722911475605000609830),(129,1657386792527913033),(130,134156727574675),(131,11806492736650255753272),(136,224852074258438),(139,73450730043780507719344328),(145,28992995453),(146,96722736381154323641933880),(147,66498447215172375098327184),(149,34759827421229969580310534),(153,1135026965348057115),(155,119859250954395),(156,3383607),(159,119859250724886),(161,562999986569568278),(162,138555110080629),(164,7932924208295196278922),(165,139104932995265),(166,9335174000420867956887),(169,6641548528797816602764),(173,70370489188366),(181,911232676960712175905661231149),(182,8855504605810728960144),(183,222104838832168),(189,38690238179429178918953002),(190,9335174030109896605879),(191,13208413748962376736809),(192,213858971246598),(197,6125540257300004097690147737665578),(215,891425031574052344718489616454),(217,4722929499351238410332),(239,8929061902373466005673),(240,556754126814246795081845493647221792817196),(255,224307956097105),(263,34456525915544701768908806),(281,604188189753717388217981264050),(300,117277610995353481179004945),(311,1085463728873414795),(319,76473708774696121416556726),(321,981886977240703003),(322,1080969475564880016),(323,8634112159971199967296),(324,4868367622369997219398796692471947),(336,1135043460169924701),(338,968375087236817043),(348,67404514350054094482522262),(353,921139219441970303187357958226),(356,73450914551757489952866442),(365,59822521210098784730594229708680224808),(375,981886983817609243),(388,36573105438660073663946796),(403,136352328261814),(405,136351858475181),(417,4237642504136466491769222900821201007961079848),(422,1058448728716075162),(433,96718788498665283812450333),(434,37478951172067865624117276),(446,106115221495953),(448,968376736571383955),(462,8523413698176286384262),(471,61149599567608199878102809868120236080),(475,8486371569801828384942),(478,15637487750),(486,111611974221965),(488,1139544862251368625),(491,7121285486749557293206),(497,1630361895557636173),(501,1085473625216540847),(503,7505115550093248009750285254524978),(505,8707705472689860870283),(508,71939609680768615469858967),(511,2031708),(519,8458366497383761163933457907425306),(522,72844680538322124993249419),(524,131955422748872),(526,16107839632),(527,14295900304),(529,1090000316467355818),(530,9150621010532305518720),(534,3473536),(535,15385679000908801253435),(538,299615947176828843780154654738),(539,846853145309220564801958363154),(544,1059731987519132603201716969498),(547,121510397894811),(550,8966194109341635141815),(551,160950038792278780000107315206),(558,14631256091),(559,9335137998015349260457),(560,67103463356140921245327382),(561,8966203118737228734638),(564,623994323982908978705278910486),(572,105561706659888),(578,1585405623944298624),(579,1288149352678916118),(582,71937986182618902122774670),(594,1824024375511933004),(608,16644776150),(609,38690201565196648218157144),(612,8590680151),(613,1135012669683376192),(619,9335174031210683580598),(622,9298239982623769231407),(623,9187577560622870315190),(624,67103500542408130997485714),(634,1414163272303001629),(636,133605830647955),(638,224306613780509),(639,8389263389),(644,121510733349021),(648,2031837),(650,9335169526511544615112),(651,3023201),(662,8276109519629990815796426610901030),(673,1932092624492609558),(675,9150584977888942637206),(677,102815746752534),(678,4722929496602325114972),(681,11807033199945849511984),(683,69520097636370898410143791),(684,216198623455821838),(693,139103993290957),(697,106115154436265),(712,5111781311226268831380319266767016),(715,76473745663680668939722921),(716,12214345776),(722,131945757810735),(726,15906463915),(727,8043645193030948216846),(728,4722888963655520280626),(734,93700237342093039540494358),(744,33853944816841031007174696),(745,60486364449180741304786930597185814571),(758,75264635363083714307678375),(771,4722911480552870125624),(777,15906709713),(778,8120926288),(779,9187564043226113040535),(782,5132066182201007444082979950100624),(790,139104597401773),(801,1121529912375287977),(809,8929282590301354418349),(811,297140974715081595626671513649),(812,7627107077052457967525339045756980),(813,921139219441970303187357696050),(821,1139545409590984885),(822,1117027414004564148),(823,8929224050653896237191),(824,1139544310817661106),(828,4722929499349694554172),(834,8892402600856377434251),(843,9187482952041386860713),(848,463901551636111386),(856,3539072),(869,213856219643910),(870,13651153631026661179442),(871,218254266155014),(872,213308745809960),(873,316947108612173293829388427302),(874,222652312666118),(875,224851335921670),(876,224853617901608),(877,3449143),(878,58032608792108797467754543),(879,3514655),(880,3547451),(881,10589007627788848300124),(882,1414232548045725746),(883,131955757547609),(885,940906974040123966614305194044),(887,74962256293718160435437736),(888,3449113),(889,12885114902),(890,211692274780913678),(891,8458220421365819853772541380501530),(892,9335137999660925690013),(893,122610379309211),(894,576510785451433998),(898,9187573042176412975271),(899,3547423),(900,216057524879400),(901,1121528813870399654),(902,220455571390504),(903,3187043),(904,3187015),(905,1004405532986228875),(906,162181455118376),(907,162179173138438),(908,3186987),(911,1040432681274704047),(912,3383599),(914,31131869222130632009891854),(915,216198623187353614),(917,3547439),(918,3186995),(921,1094498968694833299),(922,508942495712165935),(923,842274846687969448),(925,3547447),(926,3383611),(927,576493741612089370),(929,563016481593065532),(931,8966176092743834116266),(933,1094498968694874259),(939,3547457),(940,3219787),(941,3099395317538511470598),(942,218258695880776),(943,3285329),(944,222656742391880),(945,224306009833544),(946,3318099),(947,121510666248348),(949,8892389112049942503569),(950,8929296118144344219787),(951,9150449852305317871766),(954,138554573168781),(955,8389353560),(956,3173164278885084381190),(958,8389353552),(960,131954280636463),(961,38689869393186286190911510),(962,3514711),(963,3383643),(964,138548934615101),(965,963870379573919758),(966,3514715),(967,316950433158366403936270123055),(968,37480131907821365445066780),(970,307037240588872625725987315739),(975,1099011914909311159),(976,69521130654015936266649614),(978,126455515504777),(979,4206317070396749398031),(980,136902151151776),(981,3449191),(982,3481959),(988,3383659),(989,3416427),(990,3481963),(991,130573286758385666462466146),(994,69521204589670402100715667),(996,4722848401019082522671),(998,36574286196933771584536624),(999,576522881958805552),(1000,1094477526070345862),(1001,1094477526070509718),(1002,1121502421430018193),(1003,3416435),(1004,3449203),(1009,11806492703664504242205),(1011,4722911482202406191160),(1012,981886981938839634),(1014,71939572589096243238879400),(1015,1966209),(1017,576511335945691165),(1018,36573880323514957748928556),(1019,1135039059909337217),(1021,8590688336),(1022,76473450263543670596026540),(1023,3408000),(1024,3440768),(1025,8539496120686536751460355525763110),(1026,3506304),(1027,8486488680434569994374),(1028,1080969473349263407),(1030,623987673119892091971343695919),(1031,589328978649876424612765630598),(1038,9187455941986816770182),(1040,596759038619039029267589882026),(1041,41875550224940676663520618621694238746),(1042,104580127014836859749089308),(1045,73148756843296081651089613),(1046,1080983769819512859),(1048,106115153928239),(1052,1932094271880814609),(1053,3383583),(1061,9298028305192797995054),(1065,991324),(1070,73450766923757856256327884),(1075,1117010367815032890),(1080,599232500034174211926862971030),(1102,12885893177),(1104,5111783787106347402141422176354478),(1105,6899911046516069245103),(1106,1094498969097773234),(1115,869297544769233071),(1120,11142914389993918423082),(1121,1139543212648177864),(1127,136902150979729),(1128,2629919),(1129,576496490458308634),(1130,70373106745392),(1131,1292603466162077744),(1132,136355548889177),(1133,157236270161942),(1134,10552654622728702066710),(1135,10134487054),(1137,1094492919300546707),(1138,4722659247634971279374),(1139,12550815771),(1140,3449209),(1141,4464621029226359300143),(1142,1094495120471548039),(1143,1094503917571219657),(1144,23690141722),(1145,544997684231667768),(1146,13872496542763753201752),(1147,1035947773545725979),(1148,2892063),(1149,767614106742638631469667663899),(1150,3383424),(1151,11437499272096421175318),(1152,576527280542253112),(1153,75264561364439886183399599),(1154,8590655568),(1155,1080990364070625361),(1156,4722884455657577693222),(1157,824256599686439062),(1158,3088512),(1159,544999334170386520),(1160,136352328237113),(1161,74962256325246109491986630),(1162,71334740879533037279838348),(1163,29058351118),(1164,61147003124512628533347499552801423432),(1165,37480722275684918531293224),(1167,11142297321521979711530),(1168,12550619179),(1169,1094477525533565062),(1170,76473524293741835720483018),(1171,8117346601489736564875),(1172,623994324019996187069093912748),(1173,133603213631658),(1174,1441214007528063023),(1175,601710798259604159010306146443),(1176,74960485190089013101658262),(1177,2351232),(1178,19646963250823611354791942),(1179,193521630511121),(1180,157236270161934),(1181,11142315338119512449038),(1182,38690090848689662831632432),(1183,15200662114419358572592),(1184,1094477525801844870),(1185,34456378341592113233592343),(1186,11437526296992653131814),(1187,1135043461982617785),(1188,8486331036855090684078),(1189,1080995317913796655),(1190,13423141001),(1191,102815948316811),(1192,72846562326922064265871494),(1193,8892402629997260824749),(1194,1062978716488294539),(1195,1085496714558021771),(1196,1094503917571096749),(1197,1044962122311065775),(1198,19193585678),(1199,8855486616152975990952),(1200,139104596893867),(1201,2629947),(1202,1139543212648169641),(1203,8228072111824878878862),(1204,2031745),(1205,1121530463808848073),(1206,3514721),(1207,2892097),(1208,4612095889978306289712),(1209,891425033308082321392344514600),(1210,842272097640358027),(1211,120407060603014),(1212,4722780864069048614938),(1213,3394610782212651966506),(1214,3416379),(1215,1292566082363932698),(1216,102814874558598),(1217,3099395317540793450536),(1218,9187519004481060266153),(1219,8781690611216795689130),(1220,414379548592275504),(1221,3481903),(1222,38688024574640084908032014),(1223,38689795660247138023440431),(1224,15385679000908801212475),(1225,39549238965611698111415454535896195094),(1226,3449175),(1227,4243161012903638065169),(1228,48384350666766),(1229,391843957598208026),(1230,4722830383870988599310),(1231,1139543762806513837),(1232,8486502194534135013576),(1233,1040432131183337622),(1234,139103053766856),(1235,3416445),(1236,1121530459983323305),(1237,106114953126063),(1238,213310893555784),(1239,71937986182620551390273670),(1240,71939831082232093640876201),(1241,869297544769192109),(1242,12550815883),(1243,842269349062525062),(1244,8670811988390934077609),(1245,111834567592453645356679218),(1246,132504104665263),(1247,1139547611231699122),(1248,8966198610738413543533),(1249,3416411),(1250,9298280537558256320614),(1251,1139547611231748312),(1252,27381145676),(1253,1085494517078286505),(1254,1044962120432017583),(1255,1040432130981970062),(1256,1134992872366907451),(1257,8781492448434473517195),(1258,74962293218737005958398120),(1259,1035930179346415643),(1260,8590114830),(1261,16644964481),(1262,102816619602090),(1263,1085498366644265136),(1264,3481969),(1265,1053964373293752467),(1266,1117010367009726510),(1268,12214861838),(1269,19194306586),(1271,6494024117452704669832),(1272,76171219038350535755694252),(1273,8634076146023963771018),(1274,4612208486566060294173),(1275,8486484158686758821927),(1276,4722911480553876947000),(1277,102816753819802),(1278,38688024574646132423393306),(1279,16624574905800796888285198),(1280,16040878255),(1281,1918659564040838266886),(1282,32340684347767820887670790),(1283,1058442681200550027),(1284,206716307144759),(1285,11142315338119445266446),(1286,71939720181062681064751242),(1287,1441222253865304119),(1288,76170517976490847184847002),(1289,38688024574646132289126426),(1290,12550594707),(1291,8458388799046729633384101302468634),(1292,13208332681418425950255),(1293,1558331241366511698),(1294,3121467),(1295,1715904447336824858),(1296,1071985919098314891),(1297,1071985919098216587),(1298,13023977843318680387640),(1299,1139543212648317098),(1300,111834973357709642949214290),(1301,1071952929722843179),(1302,16980344949),(1303,62871226962398280093360264),(1304,1139544862318485724),(1305,1360165705768886314),(1306,9335052420824927125704),(1307,8191340775256492564627),(1308,1117027414004408500),(1309,139102986346675),(1310,9187523502581048852648),(1311,139096811806808),(1312,1058448728514699406),(1313,11585073225236054728730),(1315,71939720181063231424790694),(1316,626472622208528154501192302766),(1317,562985691509047338),(1318,1117024664621465777),(1319,28789915670),(1320,16106790929),(1321,138546586230899),(1322,13577871088677286715472),(1323,1080959577744744497),(1324,6125867125761287662362824324538382),(1325,14020088508102268911676),(1326,1117012562945998938),(1327,10552672637127211581454),(1328,8486502191235264069766),(1329,13577348635934797389872),(1330,13577366650333239574576),(1331,999917328870465671),(1332,73148203436467520950984854),(1333,999919527894032538),(1334,96722588789161495926153276),(1335,134704738697353),(1336,100615380688935),(1337,136352328261805),(1338,1090000867967975594),(1339,1135044011537080521),(1340,8228076619823022727334),(1341,1121515066753458342),(1342,70374851715098),(1343,73148535446313658018480273),(1344,9187577558973267247304),(1345,21542158350),(1346,1058442130840731787),(1347,73450729886136376067539078),(1348,85770296074299),(1349,17833685210871661313736710),(1350,1116998822675251360),(1351,12765664863547799822362),(1352,7261870236196289693586831184281622),(1353,8966176068551893532811),(1354,76473229064760865743806621),(1356,1139547611231781084),(1357,1855553422804754480),(1358,8892389092256384262289),(1359,8966117539351138853014),(1360,72544146395566073649102998),(1361,869292046204280988),(1362,1121530462063894697),(1363,136905573990569),(1364,999917328870744214),(1366,1139547609620979912),(1367,576511335744094230),(1368,9335174024610325127337),(1369,19194888218),(1370,1094498968359362743),(1371,508963938403483665),(1372,563016481593032760),(1373,8590688344),(1374,576511335945879578),(1375,100065222852655),(1376,8634076146574324023500),(1377,20871036942),(1378,8120893520),(1379,100063276130355),(1380,72846562326914918312706221),(1381,1085468127255675049),(1382,2064513),(1383,1040455773166362759),(1384,1121528813870252208),(1385,235853834846288),(1386,16644964444),(1387,1558314196654440474),(1388,3911052058430999183366),(1390,17531121683048928624328710),(1391,8590147606),(1392,1139547609419407541),(1393,157240632500238),(1394,576493741612023834),(1395,70374851567638),(1396,70377133506589),(1397,73450471757835527735664806),(1398,38689795678261536532955184),(1399,576529479565672540),(1400,316950432973831394361021521968),(1401,8966176068551625236614),(1402,56221766037669437796352171),(1403,576493191252230170),(1404,75264524673617020665036969),(1405,576491542320398358),(1406,76469280966058907665891376),(1407,1121523865061089449),(1408,623996742240588306150480822446),(1409,8486331036855090659496),(1410,6511277477096169272685165179011098),(1411,16175161566),(1412,157236001693722),(1413,576527279736946744),(1414,13208413754460270772294),(1415,824256049930616982),(1416,14020606488581078155356),(1417,9335174030110903435433),(1418,1121529913046130869),(1419,15772475614),(1420,224851671465990),(1421,1121530463808970968),(1422,69521167570066619963170950),(1423,1121523314097250473),(1424,12803121379716247748700),(1425,972895727079022663),(1426,1080992019110232231),(1427,1121529911972389045),(1428,136355683606657),(1429,1711436585662898236),(1430,9298276039463033012434),(1431,1558296054712647739),(1432,544999333566283856),(1433,37782031258274703375573032),(1434,1396163716999209010),(1435,8781713157805590659276),(1436,13356577748428912345130),(1437,1121528814205984976),(1438,1441214007528054831),(1439,101167352135815),(1440,13577668391508340703279),(1441,1121530462130938039),(1442,193519952724033),(1444,1085463729074946190),(1445,132504104632497),(1446,133605831123122),(1447,16175128798),(1448,216198623455789070),(1449,224855966539786),(1450,1842129483595890698),(1451,1842040971433844776),(1452,8486322008206566809616),(1453,70373106712624),(1454,75264524642054433703206972),(1455,75264524673629115225866409),(1456,8929174493463661822102),(1457,14362534027),(1458,8855301925677031571482),(1459,28110587807869520008265734),(1460,563012083009585200),(1461,118209782145162),(1462,842273747377537158),(1463,17531416866987303042629638),(1464,133603213631642),(1465,8523395679382683443335),(1466,136902151184556),(1467,70373106745400),(1468,8458081755156015649691427482067026),(1469,940873120095320660024565923891),(1470,1121528812863414441),(1471,9187577559522553233577),(1472,12483526683),(1473,8781442908838840983698),(1474,1666466560019808338),(1475,66526292623374),(1476,76473450493254742402875596),(1477,63140926257732844179407098236942032968),(1478,9150670557278186627245),(1479,1666430276203339874),(1480,3763460089243790032902),(1481,1139547609688015048),(1482,999917878961684563),(1483,1072111387911986405949902807054),(1484,68723839295536),(1485,38689795660247138023440432),(1486,1121528813870252205),(1487,12550619187),(1488,6899645295646891884566),(1489,999917328870269063),(1490,8781713157805590683853),(1491,139103053611165),(1492,16644776141),(1493,37480832969660159670714408),(1494,66524816007216),(1495,73148203422957272563351750),(1496,1085494518957662409),(1497,9187550532427432255689),(1498,36271648864101102483046444),(1499,1139543212648112304),(1500,13577366650333306880080),(1501,9187564047073665196177),(1502,8855473083357954695207),(1503,1139544311555875029),(1505,16643530809),(1506,981890280272298048),(1507,16979435613),(1508,1085496717980950733),(1509,15973703895),(1510,106114953125934),(1511,1071953480082743435),(1512,9150666050929243381888),(1513,4722848400468722704410),(1514,66526628028476),(1515,8966104026352293486731),(1516,1071983720075436198),(1517,120409074057373),(1518,3357703773920434716701),(1519,1585337445967921181),(1520,8781708621217057087630),(1521,76473708765688922161750188),(1522,9335043359741414219832),(1523,968390481809039495),(1524,8191327264458147283123),(1525,576511335207223318),(1526,1139543212648243401),(1528,1035945570160394329),(1529,129205166907531),(1530,73148203431966121018425546),(1532,71938982297788934069084306),(1533,73148535482366097423524041),(1534,999917878961135639),(1535,139102986576077),(1536,139104395952333),(1538,599233709365916789913845137612),(1539,138553297944777),(1540,1094477526137757862),(1541,8228090131721886228619),(1542,8191327264457543311495),(1543,13651113095329265180691),(1544,136902151168176),(1545,71939646596776408078729384),(1546,1139544862318362829),(1547,8929061901822569136274),(1548,138552827412569),(1549,75264524673627467636146349),(1550,136903762043084),(1551,8523395679932774801543),(1552,9298280542513911234761),(1554,1139541013624946888),(1555,8966117539901095518355),(1556,1441220604597854256),(1557,130304208887976),(1558,626472924366146514227314466984),(1559,5050894465311299362994449282572462),(1560,139103993299117),(1561,139104932823221),(1562,100066766545042),(1563,139103993299149),(1564,1089973926376145066),(1565,7674638247921580048399),(1566,17531343052985563827470346),(1567,576524531696156754),(1569,968376736504135827),(1570,1121529912375042229),(1571,6899911046515867697290),(1572,102816619602074),(1573,10402922518),(1574,1121523315305275561),(1576,1139547611231748280),(1577,8855306450726129352848),(1578,1053939631262097546),(1579,129205167079597),(1580,1094503914618151085),(1581,1094498968963309715),(1582,9335174031210750632136),(1583,8892393620597372199057),(1584,1121496924475957398),(1585,19193585690),(1586,1067475172176052429),(1587,9335174031209609765079),(1588,8781690634857772146863),(1589,139104933011692),(1590,66498742309026112384155788),(1591,1121529911972421813),(1592,4722884447410435317786),(1593,76473745663681218024734920),(1594,1572993),(1595,8228117150570334437518),(1596,100065692762251),(1597,15827824379233628250182),(1598,623997044324505297010300420268),(1599,19194404878),(1600,71939757254709658328088714),(1601,9335174029561080512725),(1602,12765664862997775466522),(1603,103375185313602399407587400),(1604,109412029908191688335450154),(1605,9335169523761758757043),(1606,1842034374364004401),(1607,157236001693710),(1608,6368958884011645846577117779017768),(1609,106115221397649),(1611,63140926257734053179022696360545189960),(1612,9150638968851158327395),(1613,132503030800430),(1614,1121529913046393045),(1615,1094477525197996179),(1616,1058470171944280203),(1617,1666430276136091730),(1618,307042983687456023622700843014),(1619,1089990971155439762),(1620,74962256325246109492125894),(1621,76473708765688922161709228),(1622,13023977838920633810992),(1623,73448995856160250357997706),(1624,12618090910408166268950),(1625,12618090910408166268998),(1626,121510666264714),(1627,1396163716999208998),(1628,981890282352779328),(1629,1139547609419415733),(1630,30790016974862),(1631,1932092074401251350),(1632,139104530170037),(1633,8892402627794412347534),(1635,8966158069546815512711),(1636,9335052420824926757018),(1637,102266997989527),(1638,76171514204273961841655988),(1639,1089973926577488042),(1640,4722875446808048959536),(1641,75264635318068610969821394),(1642,1486237360491945994),(1643,15680781871742624333872),(1644,8191327264457341853834),(1645,102816082509963),(1646,136351656190009),(1647,16912195675),(1648,10589525541744317792315),(1649,75264635376620353927921863),(1650,224854087524358),(1651,1441220608355999797),(1652,75264635367608206870896850),(1653,1747432393037717551),(1654,222657211752454),(1655,1441222253865295925),(1656,1819489987075645487),(1657,120409073991837),(1658,1135013220580466781),(1659,14026801244),(1660,129205167055002),(1661,1094503917571219669),(1662,8781713157805590659281),(1663,3911052058430999224326),(1664,8781695141208057569449),(1665,133603213615274),(1666,8670987650769452613770),(1667,3506241),(1668,8597119583838905966732),(1669,139102986313901),(1670,648588719448064047),(1671,132503701938349),(1672,1085494515534741673),(1673,12550750355),(1674,12349341825),(1675,71939757254721205347770538),(1676,1053945129424298158),(1677,9335052420824927109274),(1678,563013732679901244),(1679,1139531665762582696),(1680,1103514961828012178),(1681,3506368),(1682,9150670557827942441133),(1683,1094495120403939478),(1684,86447494243329625943932975),(1685,98416425255046),(1686,8966135548799832473746),(1687,114852675792886373519163437),(1688,238050374803470),(1689,1094498968963571890),(1690,1094498968963571893),(1691,576522879072927791),(1692,73450582456316567458594962),(1693,16175055023),(1694,1040432681274695830),(1695,8590147598),(1696,71939609680754869359984774),(1697,576524531696025650),(1698,31131758528153741401669642),(1699,102816686727346),(1701,37783101309035418944249882),(1702,157236270129181),(1703,576487143736950822),(1704,11437499272096421175334),(1705,1139547061408858291),(1706,132504104665261),(1707,8590385178),(1708,1071983720074961031),(1709,1585337445967945816),(1710,16175054894),(1712,2176950012070290743302),(1713,139102986543277),(1714,13651113095330943262770),(1715,1085494517749383337),(1716,1071962826737049773),(1717,1071985919098724522),(1718,1121529913448865973),(1719,9664061455),(1720,16913219672),(1721,8590385166),(1722,7674638245172531814415),(1723,4722830383871055749134),(1724,1080966175620202523),(1725,1071959527463968938),(1726,1071959527463968941),(1727,842273747645841542),(1728,136902151151792),(1729,1139547061408858292),(1730,576519582752784426),(1731,8892118868581959295122),(1732,1062978719843737770),(1733,1085464278964977830),(1734,8966189605742276296870),(1735,8966189605742343676070),(1736,1071958427885191337),(1737,995415378779332754),(1738,9335151511013657239690),(1739,106115154428032),(1740,599232500440088165882096926854),(1741,1139539913509036205),(1742,102816753819818),(1744,1099011915781652655),(1745,136349911556124),(1746,1067482316853862573),(1747,70374851321878),(1748,15503966383),(1749,1117024664419434552),(1750,594282553597862061690189906060),(1751,1139543212648366256),(1753,73450730043779953600913542),(1754,968374537145409671),(1755,8670987648018593210506),(1756,1058473471284658342),(1757,8929066406522781909138),(1758,1089987120515678387),(1759,138553096110173),(1760,1585337445162647569),(1761,62126769504303),(1762,9298248963432396005392),(1763,7261360160768925175141195842125895),(1764,16175194339),(1765,8486321992267675230262),(1766,101712409403439),(1767,1139544862251368620),(1768,76473561182699992212930731),(1769,76473413397078220452782240),(1770,8781483441785578791054),(1771,76473745411448850015985837),(1773,3408064),(1774,8191327264458147283090),(1775,8781442908838773792903),(1776,6494042137350181625991),(1777,1071953480082710663),(1778,1004399485672153223),(1779,1121502422168363180),(1780,14362787863),(1781,139104060317896),(1782,9187577558973266985127),(1783,623997044361407791257462669479),(1784,8670969634721742692491),(1785,1103484724587069579),(1786,1067475718978773158),(1787,11806492734451232350225),(1788,5132048865247069863713496737636523),(1789,1139547611030438069),(1790,111225640025577860217970735),(1791,1139540460647653546),(1792,139104396075228),(1793,1121528814205984944),(1794,9150449853946866901047),(1795,1139547061408858297),(1796,139104932954293),(1797,576527280542253111),(1798,136902151110825),(1799,8228225256203448934566),(1800,132505379938449),(1801,131957033476281),(1802,8892402627796895400081),(1803,128105386942614),(1804,73450582465323218702393522),(1805,981896331680506002),(1806,16913465473),(1807,1139544861982654621),(1808,1121502422369714342),(1809,4362526768),(1810,316944991036607071517747134482),(1811,134704335896755),(1812,15772401839),(1813,16644751449),(1814,1753177),(1815,224306345467980),(1816,122057670385831),(1817,8597218688323234226386),(1818,106115221586095),(1819,106115221545133),(1820,1071953480082833547),(1821,8929061902373466046630),(1822,101716906614955),(1823,106114953076896),(1824,76472675432724834878128272),(1825,1071984816164249742),(1826,76171514199768713148104873),(1827,9187478466036227449016),(1828,127557711626329),(1829,1085473625149415592),(1831,106114953126033),(1832,3357573160184586780686),(1833,576509136654090262),(1834,175926223011896),(1835,1697181528371671154694),(1836,1116998822675218605),(1837,9298276039463032750258),(1838,73146875099735434166681735),(1839,102265051635847),(1841,13208386729564038815782),(1842,106115154485424),(1843,71939831077705953421156518),(1844,9150454355355659272360),(1845,106115288719532),(1846,119860794843274),(1847,4722884429266077171738),(1848,74962293209700666021634215),(1849,101167351849095),(1850,788225054022451334),(1851,75264635363083714307678358),(1852,11142342363015744405542),(1853,74962256325246109491724454),(1854,9298276032309361516649),(1855,71939794188743396533059756),(1856,869297544702107823),(1857,76171182144862937689718954),(1858,8228117154419162079405),(1859,9335174030111171772608),(1861,981870491076845706),(1862,70374851567671),(1863,121506840666256),(1864,106114885968032),(1865,1121528811319910573),(1866,102815746875531),(1867,1053945129088696492),(1869,132504104657065),(1870,76171477315281164759933111),(1871,139104395952301),(1873,1139547061408899245),(1874,130304678707373),(1877,842273747646120104),(1878,1135041812513841332),(1879,9298249016208954138736),(1884,981896331747737756),(1885,113643749955257346237980728),(1886,129205167063215),(1887,1099011914909573335),(1889,224851671531530),(1890,8191345281055143190685),(1892,7121285486199533084817),(1894,6899911046515666509959),(1895,34155253821948813988233265),(1899,70730720759141332610760839),(1901,1139547609755197624),(1902,136903225057464),(1903,9298262511619103187123),(1907,76171182144862937689759914),(1909,1040432681274720431),(1910,8523238036351483216022),(1914,9298280542513306992820),(1915,1121498024323219628),(1916,136901614297260),(1917,76171366630310925731004551),(1919,1094495120404078731),(1921,102816082665619),(1922,869296445190471852),(1923,14966014038),(1924,126456051392551),(1925,828762948898177171),(1926,119857236893723),(1927,1288149350664855566),(1929,75264524642109965081100456),(1930,1630433370859986986),(1932,16175194158),(1933,9150620988537844391975),(1935,1094502817254269082),(1937,28455182449),(1938,6125438744705404038538038238920710),(1939,1139544311555645621),(1940,11806492730053185994799),(1942,1819518574713471015),(1946,222654258888719),(1947,4722659247634904170513),(1949,109412398870107956040917039),(1950,4868293345967603203088656224075916),(1956,8744797145060078903469),(1957,74962256325246109491724327),(1958,8781442908838773768327),(1960,222659493994568),(1962,601710797078850408706309669009),(1965,224308761436232),(1966,6863017558368784269427),(1967,10847144907794660253719),(1969,824257699600760999),(1970,102816284008587),(1972,1094495120135913672),(1973,13208337187768711438383),(1975,8781708649254805168267),(1976,1914089222441812010),(1977,1585335795895197713),(1979,37783396483989686670753832),(1981,213858702778378),(1982,1121530463808970936),(1984,8892402629446632841386),(1986,1121529912375124149),(1990,1558295504352665629),(1992,139104933011676),(1993,139102986379445),(1994,13872496542763753201720),(1995,563012080190840879),(1996,891425031574052344718489354278),(2002,767614100285683728870908674075),(2003,4362567736),(2004,9335174031210683621558),(2007,9003105606937009897652),(2008,1085497268340654256),(2009,1139543212648169648),(2010,1918673077040220094479),(2011,252231818252861462),(2012,1089998668676251814),(2014,1121528814004240556),(2015,1071985917487882413),(2017,132503232192657),(2018,623997044361407791257462661287),(2019,139104060121269),(2021,1139543212849725616),(2022,1139547611231355037),(2024,13429788193594314154028),(2025,62126769537071),(2027,1010267275345448851108805279782),(2028,8892402629994106716329),(2029,2398310943704054120463),(2035,130304678666394),(2036,1071953479478657070),(2038,8781708637711677890730),(2042,626472924366146531820909822121),(2043,8781708637711678005421),(2044,16912711773),(2045,16107307089),(2046,623997044324505298112966164652),(2047,102816216883354),(2048,869297544769151130),(2049,576510785988304918),(2051,1824007880018452495),(2054,8781708649256751546509),(2055,14630756445),(2057,1121530462466654392),(2060,8781492448434943303822),(2061,12214345785),(2062,12214525975),(2063,8781474434036165386382),(2065,3099395317539249807366),(2066,576511335945920571),(2068,1080943082922696719),(2069,589329584920792334981152489639),(2070,3099395317540994605066),(2071,9335115473419337425074),(2073,9150404794861318774800),(2074,9335169514413695025309),(2075,106114483200145),(2076,8892402614602017669289),(2078,9298239962829606625341),(2082,1360178899841269774),(2085,806214706070511642),(2087,562999985562935343),(2088,8892402629997260775591),(2089,100616455241785),(2091,91276150149420264703877134),(2092,1059715361652860161445872222223),(2093,1121528813870317752),(2095,119857237680263),(2096,792357796324418884869007278127),(2097,11143121552821555945486),(2098,842273746907775115),(2100,6899861494274374975636),(2101,4612104892779514535976),(2103,119859250946183),(2104,837769592356388891),(2106,6899906534668695126150),(2108,544997681681326127),(2109,842274297670418578),(2112,1040455773703315625),(2114,133603213615258),(2115,131957099831405),(2116,139104060399773),(2117,1135035763588415581),(2119,1396214294466838550),(2121,11437823592292419944470),(2122,601710798849949524908637053062),(2123,9187573050975391776947),(2125,1558304301049856011),(2127,98967926169768),(2128,128105185681579),(2129,108203104088588605979025455),(2133,1139544862251368629),(2134,1288149352678916110),(2135,16913399937),(2144,981887535050621074),(2145,1139547611298709688),(2149,10469728283),(2151,102265051414550),(2152,136351924822074),(2153,2031705),(2155,193530690535516),(2156,131951060058200),(2158,15385719534956392972348),(2159,138555109113945),(2160,16644046940),(2161,138554573144173),(2163,79173427519510),(2164,114857251103395483231158332),(2165,136354407858265),(2170,157233317068817),(2173,869295894763380881),(2175,76473745663672971284644009),(2181,76473450479738993033724076),(2185,157244794028054),(2186,157796562632796),(2204,74962256289196417389666360)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2541410 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x278434d860b118d 0x4a637f8703134e 0x42bc04c81f70a95 0x10c05580e5029a) (w 0x220481e836e8087 0x20ec4f0874d0c16 0xd8c43b40998e06 0x2ae4488829112e)) (q (w 0xd220a6c3bb0831 0xd8e35981f71442 0x1d600180750165 0x106617c8ccd0349) (w 0x11b618f85851de9 0x1c2032c0651d29 0x16ba239cc7516b6 0x9d46b783490262))) (q (q (w 0x143e0f584ad848a 0xfca2a5c10d1a7d 0x1d420d85e700f2 0x19453b850f02ce) (w 0xc7441e897502ee 0x10c001846d0832 0x2042287c2a3055e 0x31d40388473049e)) (q (w 0x187c1de821b0162 0xbf400186b30c42 0x7ac28784ad063a 0x20f4032817712ea) (w 0xc0218419063a 0x19615782a308da 0x128425f851b1ae1 0x187c20f8edf0d26)))) (q (q (q (w 0x98c77a8fe70b06 0x105415c82eb1b0e 0xabc03281f104de 0x1acc02182a3055a) (w 0x302c0cd8dee80cb 0x9be15182af0e26 0x10c1518ef705f1 0xae67768fc4855b)) (q (w 0x10c15782ad05d6 0x20f463a84dc855b 0x1b7c0918d28882b 0x35bc11689170e52) (w 0x3b240868131107a 0x10541bb8349048a 0x253c0f5817905d6 0x48e032826f055a))) (q (q (w 0x20f44a787f709b9 0xab409182f9063a 0x196021806504de 0xc7c23682b905f1) (w 0x10c15182af02ee 0x9be3268a048247 0x3a1418e8b291b2d 0x18746c142ad855e)) (q (w 0xab41bb82191d92 0x3a140b882a3055e 0x35548578d96855b 0x3a146cb42b99d0a) (w 0xab415c831d1c3a 0x21143e68842855b 0x39247dc80331092 0x191c69580fd005a))))) (q (q (q (q (w 0x27943c142b993b6 0x211c5b58841107e 0xae435484eb0066 0x276c81a85c117e6) (w 0x10c0b28d531956 0x6e40e28ec901ca 0xde41bb83d7048a 0x5dc2b9831b1d36)) (q (w 0xae615682a3055e 0xf5e15c8e1d0065 0xf5e1eb88b71079 0xf5a20ac1f31b11) (w 0x48c15682a31e0a 0x3d8a091c2ad0572 0x285400442ad9d02 0x5dc4ee8d1903ee))) (q (q (w 0x6541db42b9855a 0xab417b8b3f0572 0xc740918e211366 0xae60918d46855b) (w 0xc6c18b8e8502ed 0x276c7e58e1c876f 0x84410a86b30066 0xae40918e6b068a)) (q (w 0xae41db883d055a 0x9ac7fd86148247 0x13ac7e38e65137a 0x38dc0bb42ad8d56) (w 0x1acc5e580588573 0xf5e36087e6876f 0x38ac15c82fd0c8e 0x13ac156866d076e)))) (q (q (q (w 0xab62b986a70d56 0x9940c6831b14f1 0x1f3a18dc1770573 0x9ac12286c11ff6) (w 0x5dc18b89bd1cca 0x106615685c10ae6 0x2242236c5170a45 0x5dc18b89bd0832)) (q (w 0x34c487544198ae6 0x1b0456286b121a2 0xeb422d879488e7 0xf9c340893902be) (w 0x1c1c8698b0b1576 0x2004358847311d2 0x8fc04388650d82 0x38dc12f821505fa))) (q (q (w 0x48c35982ad0832 0x4382156c8950d32 0x337c41e82ad1c3a 0x24e220cc83d055a) (w 0x2aea256c8050dbe 0x13761568e1d21d6 0x251c273838707b5 0xac417d864101a2)) (q (w 0x187c7fd42b1888a 0x23a43cd8525080a 0xa44e685670d06 0x1acc53c82fd012e) (w 0xac453f43db8336 0x26c81b8dbf0a36 0x3d2427583db0012 0x8f40f48a791c72)))))) (q (q (q (q (q (w 0x66c63b825f0d66 0x139a158d0eb02ea 0x19c1e285e11ed2 0x10740208bcf12aa) (w 0x130467a86b30136 0x2e342c6853309d6 0x8f40cc83a10572 0x97c359853103d2)) (q (w 0x225426e82b10a36 0x4362020c2ad1c3a 0x119c22443a193aa 0xbac0b28e5b124e) (w 0x19c273837706f6 0x1acc0038e39179e 0x146c275825f02ea 0x37d41d043db855a))) (q (q (w 0x1acc1ed809b0332 0x104875825f0572 0x387444a84dd0562 0x38744024041855a) (w 0xc7471b42b1855a 0xe8670e84848573 0x31dc11f82151ce1 0x5d435980411ff6)) (q (w 0xe84875852504be 0x1064158896d1c3a 0x33d415c82ad043e 0x87c20c82ad09ba) (w 0x14d437740418572 0x3bac53d8a85054e 0xfba158c3170336 0x20044f087d9075e)))) (q (q (q (w 0x9ac1188e83085a 0xab444a89db048a 0xa9c73b8e650a66 0x34f414583eb05a2) (w 0x10435982f905ee 0x3fec30743a1862e 0x10b44f088910ad2 0x91444a89db111a)) (q (w 0x3c8a1d7c26b04da 0x30643738e4919ae 0x146c7fd8905215e 0x42bc1358245062e) (w 0x42bc09f43db84da 0x394136812307b6 0x122c86143db8742 0xebc1ed8ae10cd2))) (q (q (w 0xc5c1bb83a1062e 0x371455b8eae875f 0x22547158ffb1662 0xcfc43243db8ace) (w 0x43429287a30dc2 0xe1c04181551ff6 0x404c2bf84a1097e 0x1a9c85783db1686)) (q (w 0x73c4e685650b56 0x2fe4739802d141a 0x104091810116c6 0xa2c13682451e16) (w 0x3bac15382cf05a2 0x1c7c13583a102ca 0xc5c1d7819b0d66 0x301c02d8154805b))))) (q (q (q (q (w 0xab42c982b100c6 0x3f44e68a7b0012 0xb428d84950916 0x9b413582cf02ca) (w 0x66c38f8eeb1e16 0xc5c0b983a1075e 0xc6a016c31706f2 0xca016c02d0082)) (q (w 0x20f43598af9215e 0x10618e802d02ee 0x2ac40dc85971c75 0x5dc020814b06ee) (w 0x3a4c020c31d0246 0x22ac41c872880b7 0x2342858179045a 0x1aac40d81651c76))) (q (q (w 0x91410c827118d6 0x16c857886f1822 0x20f40198d151062 0x10418e8123005a) (w 0x39482582f68083 0x20f44b4803280b7 0x365a020c041005a 0x52c5664101805a)) (q (w 0x404156c9690247 0x3b6c28d85128203 0x1aa464985dd2026 0x19a46fd8c530d4e) (w 0xc5c01689db215e 0x4092020c1010082 0x3d94745410189e2 0xc947be42b19346)))) (q (q (q (w 0x5d42f98bbb0cbe 0xeb45da431782e2 0x6ec4fd81768637 0xc643308f7c870f) (w 0x19841198c448743 0x12fa119c319054e 0x3df482d846b13be 0x11b453243ad8be6)) (q (w 0x3721d7c8971ff2 0x38c473242b98572 0xae615c818d02ee 0xb4434883bf12bd) (w 0xc7413289ab14f6 0xae41bb80dd1c42 0x291a06ec0dd063a 0x225a15cc177031a))) (q (q (w 0x3746cb431d8dca 0xd6c45840dd8fde 0x270c19d84d3104a 0x3c3478786ff12fa) (w 0x20f4156803286b7 0x18a4595403381ba 0x16c56f43bf965e 0x37469d803280b7)) (q (w 0xb40208d968067 0x10c17c402d8066 0x386426d80588067 0x2ad42f286ab16e2) (w 0x343206ec2af169a 0x85484f86231c22 0x21dc41e8c751256 0x1a2417e8b4d005a))))))) (q (q (q (q (q (q (w 0x372406e8e5b0c7e 0xabc0b88b0308c6 0x37635a8b4f1a76 0x34ec06e8b071d2d) (w 0x103c37f40dd855e 0x209c43d888702be 0xf6e63a8a8306da 0x13e45008555150d)) (q (w 0x1450a82fb16e2 0x1134298440f855e 0xabc17d86b50aaa 0x5dc62c85fc8833) (w 0xbec0dd86b5033e 0xabc17b863f05a6 0x1ad420780dd0fa2 0x8dc49540dd8832))) (q (q (w 0x1ad415782fb01ba 0x39401686f281bb 0x37606e8b71021a 0x21fc43e85b11105) (w 0x5d461c423798ea 0x10662fa8620881f 0x1482222c3851559 0xcc17a44498952)) (q (w 0xe1421c8d1a8067 0x10662c28418889b 0x3032233c50714d1 0xca236c389183a) (w 0x31d2260c193063e 0x17d434240418082 0x137632e863c89b7 0x363a036c14b00d9)))) (q (q (q (w 0x17d423144e78bee 0xab61568c7488c7 0x132287c6bb17bd 0x1458e404d8be6) (w 0x141e2838c008a27 0x41a2aac005100d 0x1b1c79441078d7a 0x15d63628dc08ae7)) (q (w 0x3e022c4c6bb1ab5 0x104038458d8be2 0x16be2fd8d0080e3 0x20aa05cc6c10171) (w 0x1b1454d45b187fa 0x35600380d48bc3 0x10522fec6c31bed 0x5c403a44159b4a))) (q (q (w 0x18761918af880eb 0x2682311c6c519a1 0x1ae43c74629870a 0x1a162fa88208cdb) (w 0x1ff206dc0db0f89 0x52c74346a382ea 0x1b9e85790e88dcb 0x2ba22a6c6b90a99)) (q (w 0x1b1c5cd46b98d76 0xfe1c2803e8ddf 0x29b236ec3690db9 0x229470c46f38d8e) (w 0x2ae85780aa8e07 0x181a233c4d908cd 0x81c2e946078d92 0x174e363898e840f))))) (q (q (q (q (w 0x200a33cc6c90cf1 0x7cc6fc46c38d86 0x1b263648afc8d8f 0xdbe1b48c7506dd) (w 0xbe42b0806f15fd 0x1be2c08195063e 0x1ca60f985f9047d 0x113205cc6750171)) (q (w 0x5c430e444d8a36 0x1e0e35f89f88c3b 0x6ca3c7c5f11711 0x1af405e41b38d6e) (w 0x1ade18c8c2c817b 0xfa35ec007125d 0x17cc450403f882e 0x93c46b815e8f2b))) (q (q (w 0xe0c2c5479b811a 0x1f162c085308b17 0xd1c35484470c81 0x1aa41fe8c6a8f9b) (w 0xff632e857f0712 0x34ba3e7c09d0061 0x3c3414147d186b2 0x1f9e0c6883c8507)) (q (w 0x444a2a7c54f0d29 0x31d448247f78dbe 0x200e03180748ffb 0x1902403c16902a1) (w 0x197c67148219996 0x3c3c36f8d22904f 0x20ae016851b10ca 0x225c4458a891321)))) (q (q (q (w 0x20c64328f0f0dfe 0x5da419ca231481 0x20cc6db48359476 0x5dc2be85ae9067) (w 0x20e64d8861a8b5f 0x98c30f8e6d0b75 0x20fe2ed81e912ae 0x178c4a086710711)) (q (w 0xe541cc8e671c72 0x272c0c8861b006e 0x19c6359857d04d2 0x1d3a420ca250b11) (w 0x210e1aa8c291322 0x21161aa8ce11271 0x2cda423c3631b6d 0x3b9c11f45ef8bde))) (q (q (w 0x186243cca231093 0x176467e861f2142 0x3ac42a48839ad6 0x226e07588609133) (w 0x218244fc6b31a2d 0x2152450c8cd1412 0x229627888af1412 0x2282454c0eb15f5)) (q (w 0x387447e87e5114a 0x387447e879721ae 0x10ec31e8647193a 0x2402450cbbf0a36) (w 0x43ac43d88a5862a 0x437c4528886915b 0x435c15088ad09e2 0xb470e88fd0f2e)))))) (q (q (q (q (q (w 0x18f43238c9d1142 0x22865df851b0876 0x4ec09b805d02ad 0x1c44fa8828826f) (w 0x21ca452c897107a 0x146c41848ad862a 0x1594015849a916f 0x286c44b48c98732)) (q (w 0x297486b87970f0e 0x35040c889751b7e 0x2504210848f0aca 0x146c3598b2d1c3a) (w 0x4252465c2af1142 0x41442ae48d78d66 0x3a7c2f181770afa 0x32a424d48e18d66))) (q (q (w 0x1aa41c48639072a 0x214248bc3b70d66 0x247644a84b91c16 0x244c247863d0c8e) (w 0x1acc4ed89170706 0x244e15982af01fe 0x244c5d888e10711 0x232e46588a1076e)) (q (w 0x238631e86870935 0x238424186390d25 0x156c6a08d69064a 0x3fc4c281770d66) (w 0x57a489c2b3055e 0x35bc40485c10252 0x4a6086880307e6 0x2bc4478405075d)))) (q (q (q (w 0x35c0948245050a 0x42bc6df81eb0692 0x4a60b3883d1122 0xddc1bc8e4f02c9) (w 0x154434487130252 0x4a632385670af2 0x4a46098d691479 0x1224247863d09ba)) (q (w 0x25d446b80791226 0x5dc02289410712 0x1acc46589851766 0x1e615788a10a36) (w 0x434094c07b02a9 0x35340ae8d6f1052 0x423c39c86df12ba 0xedc28d80eb1116))) (q (q (w 0x2144359856502f2 0xacc45080e3055e 0xe642b2819702ee 0x1e4567883d0d66) (w 0x13c459084d080f3 0x1aaa0cbc88b112e 0x191c0cb43af9d4a 0x10841a3810d0c7e)) (q (w 0x123c2ad85790a36 0xedc1d786b30c8a 0x28840f682c887e7 0xebc33983f30d66) (w 0x15940df8177068e 0x191431f848f0ab6 0xedc28d86b300f2 0x107420140799142))))) (q (q (q (q (w 0x1745c182610432 0x386c09d8d4103ce 0x15e40cb43f3a0de 0x191c210845d137e) (w 0x1914247855b0c7e 0x200e359851b00f2 0x35bc4458e511019 0x21dc05a815514ae)) (q (w 0xddc6ac802101c6 0x7a41088009107a 0xfc41fb83d3039e 0x108440189590e8e) (w 0x1a2417b83f3137e 0x2ecc1c484910c7e 0x6fc0bb85791142 0x110c24785650ab6))) (q (q (w 0x146c1db80790c8a 0xb449843d38d66 0x13bc276830887e7 0x214444a87e90cfe) (w 0x276c40088e91116 0xc262b383a30af6 0x8041848d630711 0x15942ad81bf02ee)) (q (w 0x146c210848f0d66 0x156c2b281bf07e6 0x396c24886b3091e 0x191431f864707a6) (w 0xc2603c88a1076e 0xf4e4068d6f06b5 0x55c03180b102d1 0x36fc33c43f382aa)))) (q (q (q (w 0x225c1f9804b0f12 0xedc10c821b0c26 0x146c016883d00e2 0x225c3c4867887e7) (w 0x20f40388dbf0096 0x210c432404b8a36 0x87444b82451116 0x146c1f9815500d2)) (q (w 0x1dc41e8071076e 0xef424186930096 0xbac00488a101c6 0x389c0ca8177033e) (w 0x110c15a85650336 0xc24145848f0ab6 0x389c35486b300f2 0x12e1848079076e))) (q (q (w 0x17a473d82f1122d 0x1aac0b886b30bca 0xbe215ac3b70cba 0x15742b28689092a) (w 0x154434a43f38d66 0x23842ad457b8912 0xbc4175857b0e8f 0xfce31e86b307e6)) (q (w 0x42040ca83f905f1 0xfcc33982b502ee 0x18f418488a10d66 0x276c48e42b58096) (w 0x3c344bf8f0e87e7 0x200e600838887f3 0xedc32e83f31762 0xad431e86471142)))))))) (q (q (q (q (q (q (q (w 0x1acc3a348438096 0x232e04388b68e8f 0x26c11a80a70439 0x8d65698740814f) (w 0xce685788650672 0x21947868235067d 0x100c0aa84051b7e 0x29c11f81cf0426)) (q (w 0xf7485783b70d66 0x55446540a78a36 0x29c615821b047e 0x1acc192825f06f6) (w 0xb22053c1a1076e 0x179c4a9423583d2 0x15442bd8235014e 0x29e28d86b30342))) (q (q (w 0xce443289d110ed 0x73c71f814f1b7e 0x100c11e84050152 0x283404d807f04c2) (w 0xf741db86b31bea 0x352c414407f8a36 0x2244786888f112e 0x5520a7c51b10ca)) (q (w 0x1fc41e814f0102 0xd6c177407f876e 0x36fc4048d6f0ab2 0xddc0aa8045016a) (w 0x73c108883d0142 0x8d41e3814d07ee 0x1a2403f89590592 0x1d1c053855d0af2)))) (q (q (q (w 0x26145d981770712 0x3340698843165a 0x34b4002800709f2 0xa2c025863d056a) (w 0x146c35980790612 0x3c3a025c8a1076e 0x20246b785570132 0x288c51780e302aa)) (q (w 0x341400383631442 0x864615821b06ee 0x3b741e18b370b82 0x1acc0b8858f0706) (w 0x1e641e8567215e 0x2d442ac90cb1131 0x21203fc8091ade 0x34244f783cd201a))) (q (q (w 0x72c0e7816700fe 0x24a441e8377038a 0x5dc0e286b31d06 0x12c26f868900f2) (w 0x1fe28d83b71142 0x2cda040d0af13d1 0x2c404cc07d0eea 0x1fc04080871ade)) (q (w 0x24a40bb81cb038a 0x146c359883d00f2 0x1a2402588a1076e 0x7a43f6407989be) (w 0x4284773407f82ee 0x1acc03f40a78d66 0x222c3be889680ff 0x390c0438080829b))))) (q (q (q (q (w 0x12c03c80a700fe 0xfdc2db40798d66 0x4362053c6b30802 0x43620a7c0870162) (w 0x24a4053814f04ce 0x30746b581e902ee 0x42bc35986950942 0x38f4773414f8a36)) (q (w 0x375403f41a18d66 0x5da03fc6b30342 0x35ac12081e90386 0x53c60e84bd129a) (w 0x1acc043807f0d2a 0x53e25090d880ff 0x36e22180db0c89 0x2020e5cdbf0ff5))) (q (q (w 0x20203fc04b00fe 0x24a40e381a11aea 0x146c0b885ef014e 0xe446040818d66) (w 0x59c29087a30e56 0x1cac519403986ee 0x6e40e187a30062 0x36fc01c8521048a)) (q (w 0x2bcc1a080e302aa 0x12243228af50566 0x1a5425084830916 0x17bc0e780a70102) (w 0x1acc0b88e831252 0x42bc45083b70a36 0x1fa201cc07f107a 0x34b40aa84211b7e)))) (q (q (q (w 0x14837808181c6 0x42bc45083b70a36 0x2c40a780da8343 0x68405080450012) (w 0x85467e8b370706 0x7b410881ef0426 0x5dc857804b0d66 0x18404040db8a36)) (q (w 0x16fc00383631442 0x1fc01c80db1a0a 0x146c45083b700f2 0x438201cd0af0d66) (w 0x29c03cc1551b7e 0x7b41a080e30bde 0x3ebc22183631a0a 0xe472d8673165a))) (q (q (w 0x22841db851b0d66 0x13040bb4039a15e 0x2458081ed00ff 0xd8c157879f1a0a) (w 0x269c34d81328103 0x230440487230ab2 0x36fc0b38f3d1ade 0x17045108a2302aa)) (q (w 0x17bc73f81f9014e 0x42bc1db86b31252 0x204071802d107a 0x228402580390e96) (w 0x20920a7c1cf0a36 0x1c8c2ac89c30506 0x746b788c11012 0xf1c6df81670706)))))) (q (q (q (q (q (w 0x4ec0aa8cfd166e 0x7bc10982151902 0x73c0a781710422 0xb441e83b70d66) (w 0xe43a5808101c6 0x53e28d88a10096 0x11740af86e3112d 0x36fc0b380b31ade)) (q (w 0x288c03085c102aa 0x3b9c0b880031442 0x3a0c68285bf0b72 0x20f40718081029e) (w 0x22841db851b0d66 0xb43a590af0096 0x42bc49940818072 0x5dc0f48848829f))) (q (q (w 0x42b4072808712ce 0xe4359814f090e 0x53e28d8081108e 0x5520d0ca210275) (w 0x2660a881690132 0x22841db80e3029e 0x211c359874b0342 0xe401680810a36)) (q (w 0x1acc43c8d048073 0x21c88a90ac8103 0x7a40bb8967154e 0xb404c8dbf0102) (w 0x1acc4238faf0342 0x38c24183b7215e 0x110c450851b0922 0x53e01c86470c7a)))) (q (q (q (w 0x146c0fc834100f1 0x230203cd0af076e 0x435c79e87a30e56 0xb404c8dbf02ce) (w 0xd8c5108a231f5e 0x73c55380a700f2 0x3a0c49481770bde 0x120c31f90af0d66)) (q (w 0x110c450851b01c6 0x191c0a7883d0c7a 0x42b203cc3b70072 0x1d3403a883b1ade) (w 0xbf404c906102ce 0x3b9c17c802d00e2 0x288c0f781a51f5e 0x1acc00183631442))) (q (q (w 0x124407190af0096 0x18f422188a10a36 0xe4323814f107a 0x26603c8171076e) (w 0x36fc0b3801d07a5 0x2cdc0aa83c70706 0x41bc640802d19fa 0x36c10a82110426)) (q (w 0x264682800903da 0x53c41e807902e2 0xa2c210844301c6 0xe4323863f0c7a) (w 0x22841db851b0d66 0x242608672803b 0x2afa01cc74b0f3e 0x307463a8397007e))))) (q (q (q (q (w 0xe441e861d0712 0x5dc4508d0503f2 0x1acc4418b370bb6 0x191201cc51b003a) (w 0x411203cc4430566 0x35bc3d180310e56 0x124401f8485013a 0x387401e83970906)) (q (w 0x2401c8389165a 0x34140fc81cf00f2 0x2cdc2ed81771142 0x20f428d86b31106) (w 0x27441fc4039803a 0x21dc01ecd6f101a 0x123c30e803f024e 0x34b433984210906))) (q (q (w 0x176c0bb83b71f5e 0x220c1c4883d166e 0x1c07186b3003a 0xe40fb81cf1142) (w 0xfc01e40998a36 0x146c2108483091e 0x29e60e8afe807b 0x1c40aa803d165a)) (q (w 0x73c0fb805f0132 0x38c510883d076e 0xe41c48587000e 0x2cdc2ed81771142) (w 0x7428d86b31106 0x123c01f83d2807b 0x2cb414584210906 0x5546df80a71cb6)))) (q (q (q (w 0x288441e83b71526 0xe242c3800701c6 0x2cdc2ed81771142 0xf1c00e851b1106) (w 0x1acc01e85bf00c2 0x38744f4403d8072 0x31d44f4405f9ade 0xfc6b7805f0c3a)) (q (w 0xe2441e8483091e 0x2cdc2ed81771142 0x1acc00e851b1106 0x7044a8405f807a) (w 0x2cb460e86950936 0x161c01e80ff00be 0xe400180070712 0x176c0bb804b1142))) (q (q (w 0x743598883166e 0x23e485640398a36 0x54c6df8523007b 0x5a4043800520de) (w 0x7d4120809b0106 0x36440dd84051c22 0x187434a841918ea 0xe24339858713be)) (q (w 0x20cc13488a11f5e 0x2cdc2ed81770072 0x1acc28d801d1106 0x49c01e848480bf) (w 0x2d7c004809701c6 0x1d2c02088a1076e 0x21c419802d09b6 0x9a402f818d0482))))))) (q (q (q (q (q (q (w 0x2cdc2ed81770072 0x1acc00e851b1106 0x2df40dc8e0e803b 0x1acc7228039863e) (w 0x17e0dc8b0e807b 0x124402f8e1713e1 0x5c4359803d165a 0x18622e8468807b)) (q (w 0x20f459686950ace 0xae4072848b0922 0x146c3598c0905f2 0x228400e803d02e2) (w 0x222c82788968107 0xae441e807110ca 0x5c4359831f1d3a 0x225c7cb88908133))) (q (q (w 0x1c406dc865014f 0x1244543414f907a 0x64c0c6814f156a 0x228400e803d0096) (w 0x54e5758ab4807b 0xbb434a81c50105 0x122c2488645165a 0xbe2041c03d1142)) (q (w 0xf4041805f0132 0x20aa01ec01d0a36 0x4ec0438097100e 0x1acc71c82410012) (w 0x53c01683b70a36 0x54c3a588a101c6 0x2661e289148107 0x21c10981551061)))) (q (q (q (w 0x38e4120823d0276 0x68609b81508327 0x2eec0b48d6f1056 0xcb40718193107a) (w 0x146c359808302ee 0xb43a588a1076e 0x20e17c8153007a 0x35bc0c9c1571055)) (q (w 0x85c13a883d02d2 0x38c01683b704c6 0x21c0b4819283df 0x38c0a7824304c2) (w 0x85c01683b70d66 0x4ea0a7c1ef0422 0x53c0bb406380c6 0xf43a588a10106))) (q (q (w 0x18441e408382a6 0x18c0b482431776 0x5540ab813b00d2 0x542030c02d0d66) (w 0x1ec03b81690276 0x741db8061029f 0x3940a9802d0a36 0xf40bb874b01c6)) (q (w 0x191417686950ace 0x22842488b2d0916 0x79c12140618106 0x25f418e4193941a) (w 0xa2c03084870dfe 0x20c07284910c8a 0x1912030c51b02a6 0x2c12041c2f10922))))) (q (q (q (q (w 0x21dc786837113a2 0x2d2411f8865048a 0xb40cc800903ce 0x108432382fd114a) (w 0x191431f82f702ee 0xf43a580410d66 0x146c6df80610106 0x54e00e882b010e)) (q (w 0x120c713869321c1 0xbac28d8dbf0082 0x3c344e889fc83f3 0x8fc432824510ee) (w 0x8d601681991cea 0x1c46b78bbb01b5 0x2cb40bb8235107a 0x21c0a9828b03f2))) (q (q (w 0x10445086b31056 0x146c030803d0e96 0x5540f3813a82a7 0x254004413b847e) (w 0x53c130813a83cf 0x6640ab816903ce 0x5520f3c02d029e 0x53c0f381a520de)) (q (w 0x38c0bb802d0d66 0x12c45083b702a6 0x18401e874b0a36 0x84430d8196829f) (w 0x5dc359892b042a 0xbdc210810d0d12 0x2ad45b886470ce6 0x20c0a7879f055e)))) (q (q (q (w 0x228428d803d00c2 0xbf423c403d803a 0x307424d86390d26 0x120c1e2406198ea) (w 0xe240308b2d149a 0x8641a2841d0806 0x40646878245042e 0xedc6b48d7d03ca)) (q (w 0x107404c40618d66 0x20e10b821904c2 0x28f20a7c6b31985 0x40dc0e5415382e2) (w 0x264202841d02a6 0x20c3f682150426 0xedc359814f215e 0x285a041c1710a36))) (q (q (w 0x1e64786887713a2 0x3fec6df852310ca 0x42bc1db80e30276 0x84c05886891c6e) (w 0x2c941dd86b30fda 0x34b421084830106 0x1847d78673000a 0x146c00183dd0056)) (q (w 0x228400e81a3005e 0xf40d38021004e 0x72a04cc1710096 0x98407181551ff6) (w 0xedc8578099042e 0xf74030800520de 0xac010802f0006 0x9c450851b003a)))))) (q (q (q (q (q (w 0x12c01e81a3034e 0x4ec0e5409982e2 0x38dc63a83b701c6 0x34b424180830d12) (w 0x10145a48213000a 0x19cc04c82631836 0xc1ee80611f5e 0xac0108027005e)) (q (w 0x740b881a3034e 0x228401e804b0a36 0x1acc0c940218d66 0x35bc030c83d004f) (w 0x22644ec4083810e 0x21d474688608133 0x18a0a7c8b10277 0x437437f406389f2))) (q (q (w 0x21c06d806082a7 0x21dc4e88153215a 0x18663a8dbf10ca 0x54e5dd80831061) (w 0x7428d86b300c2 0x3ebc33986470042 0x54a030c8a1007a 0x3a3444541538d66)) (q (w 0x21c63b883d1046 0x42bc45b88651e1a 0x146c6df806102a6 0x3ebc3398021003a) (w 0x1a82030c8a1007a 0x1aec45d88610266 0x42bc139837705fa 0x20c28d804b13d2)))) (q (q (q (w 0xf40309037003a 0x1463640838042 0x8f440780630426 0x20c41e802704be) (w 0xedc28d86b3206e 0x840b8801d0096 0x8603088a1007a 0x9e00280070135)) (q (w 0x20e07180cd0e65 0x5a40a884f9026d 0x8403083b70a36 0x65a010c8a10106) (w 0x43427c8d2d0842 0x2eec323851b003a 0x1acc4508faf0ce6 0x1ec0aa8021007a))) (q (q (w 0xedc03080830042 0x4a40b340219142 0x3ac5d0406182d2 0x22444288f09112e) (w 0x20f40aa81651776 0x40040f282130652 0xedc35980610692 0x840b8803d0096)) (q (w 0xd22030c8a10106 0xec1c4407b9c7e 0x101430f84031ff6 0x7ac00483dd0ff6) (w 0x36fc1a482110426 0x184834807b18ea 0x741db86b31fce 0x20c01080790a36))))) (q (q (q (q (w 0x355c42840219142 0x840868acd0077 0x1df44454021807a 0x12c408f902c80c3) (w 0x21c44a815f02c2 0x1ddc1208e450dbe 0x184402840d0812 0x225c566881104d2)) (q (w 0x1acc445885102ee 0x1ee35d8d7280c3 0x90471c80970011 0xaf4107412984ce) (w 0x54e17482e7026f 0x23c04880eb15be 0x1aec358873b00f6 0x387203dc1830c4a))) (q (q (w 0x64e63a90af0c3a 0x1ee44b807b1119 0xcbc094883d10a2 0xf4010817700f2) (w 0x532094c6b30096 0x20f403081979ff6 0x12c094885100f6 0x8401e851b003a)) (q (w 0x1acc0c94061865e 0x4a64d386e680f7 0x64e0dc81bb06ed 0x2cca0d3d00f112d) (w 0x21dc203840b08b2 0x2aec44b8b110dce 0x1ffc4d381a70a46 0x64c448880512da)))) (q (q (q (w 0x6fc0dc89f1215e 0x1840bb86b30352 0x186010801d0a36 0xd5c4c18103114d) (w 0x170c68e886906b2 0x422c27884f709f6 0x23f44d387cb1622 0x22440d4814f0ffe)) (q (w 0x53e857851b02ee 0x1cac41e8d6f14b1 0x1ac4122826904f6 0x5dc359807b1c8a) (w 0x3ebc3238673029e 0x7401e802100c2 0x9a00ec04b1142 0x9a411f86851c2a))) (q (q (w 0x20044748a088043 0xf64288969112a 0x18600e8faf0cba 0x17940f78a9913a9) (w 0x22841db86b302e2 0x53e3a5801d0096 0x38446b7847311b9 0xb441e8d230dbe)) (q (w 0x72417c80e5080a 0x187c30d89d5037e 0x384481c41938d66 0x20aa0e5c6b30712) (w 0xb41db8d6f024e 0x64c2f181770396 0x1acc15c883d0106 0x146c00e804b1142))))))))) (q (q (q (q (q (q (q (q (w 0x20aa0c9c061029e 0x5a46b780831c82 0xedc134827b107a 0x53c016801d1142) (w 0x1840a7819302ee 0x31cc55281768327 0x1840a781930cba 0x28b400e88a1076e)) (q (w 0x2c2030c01d076e 0x21c6b782f9037a 0x17c5ad8b9705fa 0x20f403885a50d62) (w 0x104359805f0572 0x1fdc691414f82e2 0x6f6072802d0327 0x17ac1fd8401029e))) (q (q (w 0x146c00e83b70d56 0x35ba0a7c17100c2 0x5544158167015a 0x6943d2808320de) (w 0x2284359823f107a 0x86c615802d0096 0xedc0bb86ab0432 0x2b628d801d029e)) (q (w 0x228404181551055 0xedc0bb86ab0436 0x18c043801d029e 0x2b43b740638a36) (w 0x3e440bb802d00c6 0x6f400e814f076e 0x12e448040638a36 0x53e702884c815b)))) (q (q (q (w 0x216c44083071189 0x1aac52a8376834b 0x191c32e83f2837b 0x1840318faf0397) (w 0x13cc3f94061803a 0x2254869890e80c7 0x3ebc323888d1122 0x220c3c741e78096)) (q (w 0x1c46fe889083d7 0x3943e58967107a 0x12b457388fd010e 0x22b486889f883df) (w 0x222c0f7886f10c6 0x23ca0f7c02d13b6 0x7bc44641f9862a 0x17042ef8177112a))) (q (q (w 0x1acc28d81eb166e 0x12c1db81e7186e 0x146c00e806103d6 0x741db8f910d66) (w 0x79e1db8f9080c3 0x1cd444241ef803a 0x1aa211ac85f118a 0x4302141c01d076e)) (q (w 0xad603080790a36 0x244463a80ad1129 0xe2401f81268593 0x1f3a01fc1710bc6) (w 0x49e13281b90386 0x57c36f82ad1009 0xc40438dab0387 0xddc17e81bb038e))))) (q (q (q (q (w 0xb245468163024e 0xd1c4da810d0012 0x18403c804b056a 0x191c247849103de) (w 0x1f4a093c2830c72 0xa0c31c81271216 0x106a093c0610922 0x18842f18e110762)) (q (w 0x2ffc1c442838c36 0x1acc7aa42ad8762 0x17ac0fb889e856b 0xb26001839f0706) (w 0xedc15680b11b55 0xbf40f7804b1142 0xa41c48401003a 0xa0c1648941072e))) (q (q (w 0x146c02588a10d66 0xab600e80610c8a 0x2252176d1391d15 0x1014446889111e6) (w 0x7ec2ee8389078a 0x7445082ed0692 0xbf402580610a36 0xbb60f78327151a)) (q (w 0xd246b7810d0385 0x7ac31081fb1c22 0x1acc6f1883d05da 0x18455a851b1142) (w 0x3fc156849b003a 0x126c0308ab500f2 0xab424d8c79055a 0x7040e481c70d56)))) (q (q (q (w 0x5c403c801d076e 0xab60308127156a 0x3a2c01f858b0bd5 0xfe0b881fb0692) (w 0x7ac43b86dd1121 0x159c35585c1007e 0x9040e68911107a 0x741db86b306ee)) (q (w 0xab402581ef0a36 0xc4508083092a 0x3fc00f80250056 0x18403c8127156a) (w 0x31d44888478803f 0x20e12281ef007f 0x9e413b89db21cd 0x2ad407281ef0106))) (q (q (w 0x49c41e801f00c2 0x20c63b803e8107 0xac012801f048a 0x49c55a807901fe) (w 0x11e200fc1ef00c2 0x25040148f4d048a 0x1aac35981710592 0xa0a015c91118ea)) (q (w 0x178c13483890b0e 0xfc71a802a807f 0x741db86b30d56 0x18455a86450a36) (w 0x126c156804b03de 0xae4508127003e 0x244445480ad10bd 0x2f9c579403f98ea)))))) (q (q (q (q (q (w 0x146c450889f0bba 0xedc00e86ab00c2 0x31542a583488107 0x9dc4ed82c91ade) (w 0x20c01f837704f2 0x146c015883d0d56 0xa2c0b8801d076e 0x2ad431e86470c8a)) (q (w 0xab402581ef00c2 0x7e093801f0936 0xe0c2f5826913bd 0x146c3598833098a) (w 0x5c40f780611142 0xedc00e86ab003e 0x276c48082348057 0x57a041c83d1222))) (q (q (w 0x1cac383873b11f6 0x1c92056c6810fd6 0x2b442f88b901d6 0xbf40dd8031010e) (w 0x73c579808306ee 0x277c4ed85eb113e 0x12840b8851b0d66 0x191c14584890916)) (q (w 0x12c0308ab50c7a 0x20f41db801d0d56 0xf041c184830c8a 0x7bc450802b098a) (w 0x154c43b404b803e 0x8ac13b87210e9a 0x2bcc0188087013a 0x276c2f5889f039e)))) (q (q (q (w 0x6e4122883d02e2 0x20c13c803e8107 0x13141c183c10096 0xa2c32386ab0056) (w 0x1224322863d156a 0xedc00f84830916 0x18428d801d1142 0xebc0bb401f83de)) (q (w 0x12e68581768057 0xddc3548647007d 0xac14582af0652 0x1840f7801f0096) (w 0x55a00ec3b7003a 0x121200fc0e302d2 0x3874015c8fd0f2e 0x1aa4025c51b007f))) (q (q (w 0x1861db801d0c6e 0x343c0bb8261032d 0x5dc28d86b31afa 0xedc00e86370d52) (w 0x3ae43b5801e8107 0x3fb41f8858f07ee 0x1a4460e84bb097a 0x146c35983250d26)) (q (w 0x16ec02e8e6c803f 0x9cc2ed821d0c3e 0x16ec1fb83d8815b 0xc202ec21b00ba) (w 0x274023848b0912 0x241c190371502 0x146c03583d91d72 0x2c455f40478692))))) (q (q (q (q (w 0xed424d80ff004a 0x1a3c54083c30c26 0x3fdc7df85bb183a 0x2b4857805d008e) (w 0x1acc29781a3003e 0xacc31d81770a36 0x1841a486a9055e 0x7431b8083107a)) (q (w 0x325c2c4401f876e 0x1bfc41d89a70f2e 0x2fac0ae840b080e 0x270444884f101d6) (w 0x18944458851112e 0x9628d90af0cea 0x12ec19282731591 0x9458d8f7d0af2))) (q (q (w 0x434030801f0a62 0xabc0bb86b30692 0xedc00e86370d52 0x964548860803f) (w 0x11e482877d21d5 0x10141bb8911004a 0x380c30f8e1d0652 0x1eec59c40258d66)) (q (w 0x9485787ff00bb 0x7b410a909f0a62 0x5dc293801f039e 0x18dc35482af0516) (w 0x315c00fc3b7003a 0x2cc5b2402582ee 0x2840e78213213e 0x20f40b389b5068a)))) (q (q (q (w 0xd1c28d905f021a 0xd12030c177003e 0x5dc00f806103ca 0x427c5648a3c80c3) (w 0x2e7418b8345083e 0x1efa035c6b30af2 0x126c072815d0e0e 0x20e29386930c6a)) (q (w 0x2763cb87b91671 0x307420184050a4a 0x84c19280830942 0xd141cc81cf042a) (w 0x1844a7898107ba 0x4342938c7500d6 0x7c1d7851b068e 0x9429883b702ee))) (q (q (w 0x120c3204061803a 0x40dc6d6406b8d16 0x1a3c09a843b0afe 0xd1c1db81050c82) (w 0x146c4da83dd0a62 0x1ac1a28213042a 0x285461a40839366 0x286359849b0ac6)) (q (w 0x36fc202809d0a45 0xe641c489810806 0x197c34480a1072a 0x42bc03580830c6a) (w 0x854109909f1c06 0x26d41a283dd039e 0xd1c29380611366 0x5dc00f83af0a36))))))) (q (q (q (q (q (q (w 0x740128531076e 0x1ae075885080c3 0x4340308e1d0075 0x5dc00f83af068e) (w 0x2d74448403b876e 0x1e245ea866d112a 0x20f4038888f112e 0x331c4c08dbf0562)) (q (w 0xebc28d83470076 0x14c41db8177003e 0x1bfa00fc01d004a 0x2b34746402580ba) (w 0x222c432802d10a2 0x1b7c4ae884c8077 0x219202ec805095a 0x146c01d40619d1a))) (q (q (w 0x864734403b803e 0xb401d86ab1f22 0x21da01dc177076e 0x20e44b8865085e) (w 0x219443b835511a5 0x225c63a885108ba 0x2142050c51b013b 0x31d4030c88b00c2)) (q (w 0x146c00f803b015b 0x39428d81928167 0x29cc354863705ee 0x222a071c3b71f22) (w 0x146c0718ddb0106 0x5dc00f803b0166 0x32bc17d401f803a 0x1acc0c6901f16d6)))) (q (q (q (w 0x1acc6ef403b803e 0x24cc856408384ce 0x327a059cc751d7a 0x262071c1f31302) (w 0x21a204ccc75095a 0x146c63a809900ba 0xec28d80b301c6 0x99c50380830012)) (q (w 0x146c056405d803e 0x17404387290107 0x7c1338a070076 0x18842d586848077) (w 0x190a02ec6b31f62 0x15a437740998976 0x2645528c24815b 0x7c1db865d1532))) (q (q (w 0xdb436187508167 0x205c81981790ad2 0x97411e880b103e 0x3e9a071caed048a) (w 0x38e63a80e3034a 0x21bc0a7825d0d91 0x224227885081ff 0x22609f84ad0022)) (q (w 0x22bc12e83070159 0x22442a88a71156 0x21dc63a80ff06a2 0x40cc4868eba8113) (w 0x22440f88171036 0x16ac1a2887701c6 0x191c2978c750b82 0x2cc35486ab0c6e))))) (q (q (q (q (w 0x6a41db851b0d66 0x22601d801d003e 0x532056cbc5110d 0x3022044c51b0112) (w 0x38e0c689b90382 0x2cc07fd0d31209 0x97463a8971112e 0xbd40e29096820b)) (q (w 0x6340b88ef90d2e 0x229c0fc88ae824f 0x207c0fc8816826b 0x14bc28d8135020a) (w 0x23645624105803a 0x4167fd8105118a 0x22b443588f310dd 0x49c43b810510e6))) (q (q (w 0x7c7fd808901c6 0x22601d801d0a5e 0x2b2c53c85ab1fb1 0x38e13486b3031a) (w 0xc1c3be810710d1 0x249442882a114be 0x1d3436f84a10936 0x23f440289050ff6)) (q (w 0x41663a83b70a36 0x21dc6f2802903e6 0x9042da809b010e 0xa63598d8b1c72) (w 0x126c0728ac305d1 0x412093c28b0c76 0x49c1a686410922 0x2e0c04383b910a2)))) (q (q (q (w 0x1764010823f0836 0x2b433985ab0b52 0x63c6d7861b12a2 0x1acc0148179037e) (w 0x38c02e841f0a36 0x14bc00f808904d2 0x31f2010c03b003a 0x1acc2c280b31072)) (q (w 0x7c1348171003a 0xa420280208053 0x22413480e300ba 0x8600e852f003e) (w 0xa6482804721bd 0x11e6d7803b98ea 0x17644c877d1135 0x11c2c385150075))) (q (q (w 0xee00e852f003e 0x252431b8a310051 0x11e0e0852f18ea 0x31d4056805d11c9) (w 0x35bc02389111c02 0x146c01d824504f6 0x20f400e801f076e 0x9ec55f403b8042)) (q (w 0x237c24d4047803e 0xe2455383b10c6a 0x38442ec8d6f183a 0x1acc02386210c36) (w 0x8441e801d18ea 0xec00f80990b0a 0x11c01c8b5e808f 0xe600f86b30076)))))) (q (q (q (q (q (w 0x1acc30f81c50c31 0x25942c2804a8077 0x11e00f8039080a 0x1a52015cc750055) (w 0x18840e0802b183a 0x259401d85d9008e 0x146c3598039080a 0xc14369402b803e)) (q (w 0x31d442888911e12 0x189404e832f10ee 0x434c47540398a36 0xee4468891112a) (w 0x231446c80eb0019 0x244443b8d3710b6 0x14bc63a80390166 0xac010883d003a))) (q (q (w 0x2a9c6f68e0e801b 0xbd424587048073 0x3be401c863718c2 0xe600f8171003a) (w 0x8441e803b00e1 0x14bc015800d0072 0x1aa406d400d803a 0x8435480368043)) (q (w 0x18dc15c883d00e2 0x1acc02f82fb0fa6 0x14c40ca8171076e 0x8600f801d001a) (w 0x17044488bc30db9 0x18dc03880db0d4a 0x38e417a8c09107a 0x159c2be81c50392)))) (q (q (q (w 0x12545b58c4d0ac6 0x1acc0ca80210916 0x34298801f076e 0x122434a4021803a) (w 0xde2c0802b963e 0x1ff201cc0210105 0x2d6c65c403b9ff6 0x248c4888c7515aa)) (q (w 0x146c12281c51dae 0x14c40c880390042 0x11e00e801f001a 0x126c31a86a90051) (w 0x90404d83991bca 0x1acc7fd80471c72 0x14c40c88c75076e 0x11e00e801f001a))) (q (q (w 0x201436f8c7f068d 0x99c15a8241010e 0x64401c8c750d66 0x7400f800d0a62) (w 0x11c250803a80bb 0x1e241ed403b80ba 0x146c1a38877021a 0x21c2c089c705fa)) (q (w 0x1acc0c88037091a 0x122455386370072 0x7c0068531163e 0xe4491801d0076) (w 0x64401d85811dae 0x740068531003e 0x21dc1288598806f 0x8401b883d1122))))) (q (q (q (q (w 0x384404c80fe806f 0x204413d8621080a 0x21dc07583051e6e 0x15f4338883d10a2) (w 0x342988021006e 0x7c00e86b318ea 0x10144b480fe801b 0x187413c85311ace)) (q (w 0x34359801d003e 0x865db88c2803b 0xa201bc27912ca 0xddc0e48621080a) (w 0x7c30e827900f6 0x7c01b800d0d66 0x1aa200ec01d001a 0x3401683b70396))) (q (q (w 0xdf47fd4029803a 0x438419184f10ff6 0x1ec006801d09e2 0x222c44b801f0052) (w 0x212a006c0290a36 0x18f41bb85271ed6 0x21842418567138a 0x340f38f851ada)) (q (w 0x233200ec6c50d76 0x1ebc00e401f8d52 0x3ac46d87070642 0x7c0f3886110ea) (w 0x1b0435d800d076e 0x198433288cc803b 0x31bc00e88b08053 0x7c0f38f850906)))) (q (q (q (w 0x146c35d86c10052 0x225a00ec00d076e 0x225a00fc3b70d52 0x7e006801f0cca) (w 0x4fa014c699007d 0x120c63787771132 0x146c0148f850942 0x7600f801d001a)) (q (w 0xaac1db8cc10142 0x3c421a401f801a 0x214444a8a7d157a 0x1fec1d58adf1116) (w 0x69c23a80299576 0x146c00e8c750c4a 0xd1c1db8cc1021a 0x134201bc01f001a))) (q (q (w 0x270c44c8039834e 0x31bc2108ddb15be 0x31d41a3810d006e 0x741db8cc1003e) (w 0x4ea01bc51b001a 0x7463a803709e2 0xee1db800d1982 0x22c44348355141d)) (q (w 0x330463a885510f6 0x146c006801d076e 0x10843f44047806e 0x484014405d8c82) (w 0x31d4312866110ca 0x1d34023803b00ba 0x7c63a847511fa 0xdc28d800d003a)))))))) (q (q (q (q (q (w 0x120c622804a803b 0x124417b82d30d52 0xedc006801d054e 0x1e8c3838486803f) (w 0xa60b484850342 0x434486f81150ded 0x1e5c2908da321d6 0x36fc24386ff1076)) (q (w 0x1cc6258154806f 0x3945b58029006e 0x199447182f720f6 0x190459382d305aa) (w 0xb402082a7003e 0x146c1db800d003a 0x76871860a801b 0x1ec200fc35515e1))) (q (q (w 0x30ac2df40298e22 0xe2c2a140378b6e 0x2f5a020c7390077 0x9a420c404787aa) (w 0x1760fa82888097 0x222202fcba71005 0x1ce25084a911da 0x1ee44a8bad10a1)) (q (w 0x32d2041c5c31771 0x3c34177408980ce 0x20a41a988768133 0x2760ec8ae48137) (w 0x2a32050c30b1129 0x41c442a40ad805a 0x36e36f90f48167 0xa12071c2510c19)))) (q (q (q (w 0x1bb2057c217015e 0xd406f83930e22 0x42408584550582 0x2e1c38080c90de2) (w 0x42a01ac4af02c2 0xd4380800f0de2 0x12bc0758cbd02c2 0x12842c4400f8616)) (q (w 0x37e6e3853e806b 0x3fe002800d1b65 0x166a082c6251841 0x1502084c3e107d2) (w 0x2b42085c1b7035a 0x220a093ce0307f6 0x13472541359792 0x4ee35d8aee809b))) (q (q (w 0x4fe436852910d5 0x24120a6cdcb10b1 0x76448f41578952 0x63e3db857682d3) (w 0x78a0c9c5f71b19 0x10fc5d141a18e3a 0x2e943c741a38a36 0x3c4a0dfc5f10bae)) (q (w 0x72e3858e030372 0x340c0bb85971c19 0x33ec4778388839b 0x10ac09084d483cf) (w 0x93c046801683d7 0x204c264881483df 0x1ac206dc80501b6 0x1472e41ef83de))))) (q (q (q (w 0x84e128862283f3 0x6640f282631b15 0x1fec30280bc842f 0x24f456240bd9732) (w 0x72473d421d84a2 0x19ec1a142358aba 0x3a0a11ec30f0626 0x247c3d34267882a)) (q (w 0x14aa139c1d91276 0x5bc3878f35133a 0x9cc124824d0da2 0x1ad2139c1d91e76) (w 0x2084349427b801a 0x3421d865f0932 0xe1425d81168507 0x209c24b4117801a))) (q (w 0xa160068c1d0712 0x27c2144c5fb18d1 0x2602150c5f51a1e 0x57c0438241033a) (w 0x164470e8933021a 0xd1c2fa81c90656 0x724016832907d6 0x67634c82a1137a))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,220453289410566),(6,16309280983),(7,299612320325515454206997307406),(11,15975456864322124636174),(14,911200040096166672033479721008),(15,38690238400125902631952432),(16,1139543212648177840),(18,10589566137372479602730),(19,9866182799),(20,2957639),(21,616564265785057208372462739625),(22,1581239),(25,1121499123901980838),(26,193528610136155),(27,8781708649256550039720),(28,12766281925965982089242),(29,1932153647455199254),(30,16644489332),(31,16913465562),(32,1400728891425480726),(33,1121499123834839191),(35,8966176086146227085451),(37,1121528812326477993),(38,76171219020334485361557681),(44,133605495619799),(45,6789226048229694988314),(46,4868367635366576983066464839057547),(47,1139543211104600221),(48,119859251167360),(49,70374851567645),(50,76171514118675878886400139),(53,1490967),(54,139104932995288),(55,1121523315976364201),(56,122607827943471),(57,1094495115034959961),(58,6494033124651959435403),(60,1094498968694907027),(61,136351656190000),(63,9187320822455069933703),(64,623994324019996187069093634218),(65,13577366650333239771216),(68,121510666264719),(76,119859250954267),(77,105563585749051),(78,4722848401019082498074),(79,14362787991),(80,16643465271),(82,1121502421430042769),(83,1135039051855257647),(85,11807051246234491912239),(86,136352395329696),(87,4868293345967713892567445568340104),(89,981886985562406939),(90,62871226962413673457500296),(91,9335142493365686681770),(92,1035949972367917177),(93,106114617417873),(94,4722929494951648043067),(103,116562393989269),(106,8634076146022420242579),(107,981883135527706767),(109,8043744265631049310230),(110,133605562474679),(111,886396504000112936418603008072),(113,111225898279994890608189487),(119,4722911475605000609830),(127,1094501167717859475),(128,576529477887778875),(129,1657386792527913033),(130,9298280541962477576307),(131,1441220604597854264),(132,1630361895557537869),(133,1612345298024603689),(136,224852074258438),(139,1121529913314828501),(145,136905372475521),(146,96722736381154323641933880),(147,1121528813870227632),(148,15385719596536962973756),(149,34759827421229969580310534),(153,1135026965348057115),(154,8892402629447102603444),(155,34456525938062699905761286),(156,3383607),(157,68727262249052),(159,8634112156672665083962),(161,562999986569568278),(162,138555110080629),(164,7932924208295196278922),(165,139104932995265),(166,8634112154473641828406),(167,9150449853955188408377),(169,6287829244992428595538186706436102),(171,70376865062992),(173,70370489188366),(180,91277847448039477437923375),(181,911232676960712175905661231149),(182,8855504605810728960144),(183,222104838832168),(189,38690238179429178918953002),(190,9335174030109896605879),(191,13208413748962376736809),(192,213858971246598),(197,6125540257300004097690147737665578),(199,15053083657681976754216),(201,1094503917571063974),(203,138554573013136),(206,5030634339533831551369577390907517),(208,14905446625006609326090),(209,1094495120403849351),(210,9150666030035837517881),(211,16913219677),(215,891425031574052344718489616454),(217,563016481593196636),(222,911200341589567195945001427024),(223,9335137998015014084826),(225,16173449230),(229,75264524664630714949877934),(230,5132066197314535751313687005462698),(239,8929061902373466005673),(240,556754126814246795081845493647221792817196),(243,1094503917571219660),(245,12765664862997775466555),(247,70373106638865),(252,8929061901823173116039),(255,224307956097105),(259,7383589410300383460056998363914283),(263,34456525915544701768908806),(265,4169432583403486060591),(267,8892172917275381571719),(270,4722911480552333254703),(281,9187573047676252905653),(282,74962256325246109491863718),(283,73148646198845036336513074),(286,517290344743233387603466977292448157933625),(300,117277610995353481179004945),(307,623994324130717185555184345258),(311,2454461274771610029127131088437254),(313,4036845963303466798325424248478827722582646802),(317,16309403863),(319,76473708774696121416556726),(321,9187573042178493685946),(322,75264598429080214484648136),(323,8634112159971199967296),(324,1040455772025577647),(336,76171219020335034714685615),(338,968375087236817043),(353,921139219441970303187357958226),(365,59822521210098784730594229708680224808),(397,36271648864106050285371436),(405,136351858475181),(434,37478951172067865624117276),(439,175926223011888),(448,968376736571383955),(451,842274846687944858),(462,8523413698176286384262),(464,9187573055923462529205),(470,9187564043225508806832),(478,15637487750),(479,7708172341677995272725498113253427),(488,1139544862251368625),(491,544999332760977464),(497,1630361895557636173),(503,7505115550093248009750285254524978),(510,9335174031210549403860),(511,2031708),(519,1089973926376087722),(529,1090000316467355818),(530,9150621010532305518720),(534,3473536),(539,846853145309220564801958363154),(544,1059731987519132603201716969498),(546,139104932815061),(547,121510397894811),(548,1585337445699518551),(550,1139531116678127770),(551,160950038792278780000107315206),(558,14631256091),(559,9335137998015349260457),(560,67103463356140921245327382),(561,1094507216642728117),(563,76473487310172899324944534),(566,75263823593769874975285383),(579,1288149352678916118),(594,1824024375511933004),(598,70374851567630),(608,1121499123834757255),(609,38690201565196648218157144),(612,8590680151),(613,1135012669683376192),(619,9335174031210683580598),(622,1139547611231699154),(624,67103500542408130997485714),(627,1094503917638443174),(634,1414163272303001629),(636,133605830647955),(638,224306613780509),(639,8389263389),(643,139104395944141),(644,121510733349021),(647,193522435817501),(648,2031837),(649,8486470650642897944723),(651,3023201),(662,8276109519629990815796426610901030),(675,9150584977888942637206),(678,563013732679901276),(679,9187555036026388283559),(682,1035948325248360595),(684,216198623455821838),(693,139103993290957),(697,1441214007528095791),(698,193521630543889),(708,193522435842136),(710,1085496717511073962),(726,15906463915),(727,8892371099298821431468),(728,8929291606847599067341),(734,93700237342093039540494358),(744,33853944816841031007174696),(745,4169432579004432842799),(752,226506979254320),(758,75264635363083714307678375),(766,1441218405574451217),(771,544997683224911928),(778,8120926288),(779,9187564043226113040535),(788,1035949974918717653),(790,139104597401773),(809,8929282590301354418349),(811,297140974715081595626671513649),(812,7627107077052457967525339045756980),(813,921139219441970303187357696050),(821,1139545409590984885),(823,8929224050653896237191),(828,563016480049340476),(834,72846377850447738093035690),(849,9335137971623983227054),(856,3539072),(859,76473745650164369345388712),(860,8389328925),(862,73451025178174335816687755),(867,626470808745795557089044979883),(869,213856219643910),(870,13651153631026661179442),(871,218254266155014),(872,213308745809960),(874,222652312666118),(875,224851335921670),(876,224853617901608),(877,3449143),(879,3514655),(880,3547451),(882,1139547611097555148),(883,14020660535082456154172),(885,940906974040123966614305194044),(889,11806956639300933394492),(890,211692274780913678),(892,9335137999660925690013),(893,122610379309211),(894,576510785451433998),(897,8966135554849025515698),(899,3547423),(900,216057524879400),(902,220455571390504),(904,3187015),(905,1004405532986228875),(906,162181455118376),(907,162179173138438),(908,3186987),(911,1040432681274704047),(912,3383599),(915,216198623187353614),(917,3547439),(918,3186995),(923,842274846687969448),(925,3547447),(926,3383611),(927,576493741612089370),(929,563016481593065532),(939,3547457),(940,3219787),(941,3099395317538511470598),(942,218258695880776),(943,3285329),(944,222656742391880),(945,224306009833544),(946,3318099),(947,121510666248348),(950,8929296118144344219787),(955,8389353560),(956,3173164278885084381190),(958,8389353552),(960,131954280636463),(961,544997684231733304),(962,3514711),(963,3383643),(964,138548934615101),(965,963870379573919758),(966,3514715),(968,37480131907821365445066780),(970,623997044324487282064853745838),(973,4722659249833927458833),(976,69521130654015936266649614),(980,136902151151776),(981,3449191),(982,3481959),(989,3416427),(990,3481963),(994,1121524965713928361),(996,4722848401019082522671),(998,9335151513211137122482),(1000,114852675792886373519155245),(1002,1121502421430018193),(1003,3416435),(1004,3449203),(1009,11806492703664504242205),(1011,100616656707630),(1014,71939572589096243238879400),(1015,1966209),(1018,36573880323514957748928556),(1021,8590688336),(1023,3408000),(1024,3440768),(1026,3506304),(1038,9187455941986816770182),(1043,75264598429080764441837767),(1046,1080983769819512859),(1050,1139531664017686696),(1053,3383583),(1055,8892402629446565486765),(1056,38690238458679296602603576),(1058,8965680619808405020686),(1065,991324),(1070,73450766923757856256327884),(1075,1117010367815032890),(1080,599232500034174211926862971030),(1100,119858981978135),(1101,138550679928855),(1102,12885893177),(1105,6899911046516069245103),(1124,71939609680764767179522183),(1127,136902150979729),(1128,2629919),(1130,70373106745392),(1133,157236270161942),(1134,10552654622728702066710),(1139,12550815771),(1140,3449209),(1142,1094495120471548039),(1144,23690141722),(1146,13872496542763753201752),(1147,1035947773545725979),(1150,3383424),(1151,11437499272096421175318),(1152,576527280542253112),(1153,75264561364439886183399599),(1154,8590655568),(1155,1080990364070625361),(1156,4722884455657577693222),(1159,544999334170386520),(1160,136352328237113),(1164,61147003124512628533347499552801423432),(1165,37480722275684918531293224),(1167,11142297321521979711530),(1168,12550619179),(1174,1441214007528063023),(1178,19646963250823611354791942),(1179,193521630511121),(1180,157236270161934),(1183,15200662114419358572592),(1184,1094477525801844870),(1185,34456378341592113233592343),(1186,11437526296992653131814),(1189,1080995317913796655),(1190,13423141001),(1197,1044962122311065775),(1198,19193585678),(1200,139104596893867),(1201,2629947),(1203,8228072111824878878862),(1204,2031745),(1205,1121530463808848073),(1206,3514721),(1207,2892097),(1209,891425033308082321392344514600),(1210,842272097640358027),(1211,120407060603014),(1212,4722780864069048614938),(1213,3394610782212651966506),(1214,3416379),(1216,102814874558598),(1217,3099395317540793450536),(1219,8781690611216795689130),(1220,414379548592275504),(1221,3481903),(1222,38688024574640084908032014),(1224,15385679000908801212475),(1225,39549238965611698111415454535896195094),(1226,3449175),(1227,4243161012903638065169),(1228,48384350666766),(1229,391843957598208026),(1230,4722830383870988599310),(1231,1139543762806513837),(1233,1040432131183337622),(1234,139103053766856),(1235,3416445),(1236,1121530459983323305),(1238,213310893555784),(1239,71937986182620551390273670),(1243,842269349062525062),(1245,111834567592453645356679218),(1246,132504104665263),(1247,1139547611231699122),(1251,1139547611231748312),(1252,27381145676),(1255,1040432130981970062),(1257,8781492448434473517195),(1259,1035930179346415643),(1260,8590114830),(1261,16644964481),(1264,3481969),(1265,1053964373293752467),(1269,19194306586),(1273,8634076146023963771018),(1275,8486484158686758821927),(1277,102816753819802),(1279,16624574905800796888285198),(1280,16040878255),(1281,1918659564040838266886),(1282,32340684347767820887670790),(1285,11142315338119445266446),(1287,1441222253865304119),(1288,76170517976490847184847002),(1289,38688024574646132289126426),(1292,13208332681418425950255),(1294,3121467),(1295,1715904447336824858),(1299,1139543212648317098),(1300,111834973357709642949214290),(1301,1071952929722843179),(1302,16980344949),(1306,9335052420824927125704),(1307,8191340775256492564627),(1308,1117027414004408500),(1311,139096811806808),(1313,11585073225236054728730),(1315,71939720181063231424790694),(1316,626472622208528154501192302766),(1317,562985691509047338),(1319,28789915670),(1320,16106790929),(1321,138546586230899),(1325,14020088508102268911676),(1328,8486502191235264069766),(1329,13577348635934797389872),(1330,13577366650333239574576),(1331,999917328870465671),(1333,999919527894032538),(1335,134704738697353),(1336,100615380688935),(1338,1090000867967975594),(1342,70374851715098),(1344,9187577558973267247304),(1349,17833685210871661313736710),(1350,1116998822675251360),(1351,12765664863547799822362),(1352,7261870236196289693586831184281622),(1354,76473229064760865743806621),(1358,8892389092256384262289),(1359,8966117539351138853014),(1360,72544146395566073649102998),(1361,869292046204280988),(1363,136905573990569),(1364,999917328870744214),(1367,576511335744094230),(1369,19194888218),(1372,563016481593032760),(1373,8590688344),(1374,576511335945879578),(1376,8634076146574324023500),(1378,8120893520),(1379,100063276130355),(1381,1085468127255675049),(1383,1040455773166362759),(1384,1121528813870252208),(1387,1558314196654440474),(1388,3911052058430999183366),(1390,17531121683048928624328710),(1391,8590147606),(1392,1139547609419407541),(1393,157240632500238),(1394,576493741612023834),(1395,70374851567638),(1403,576493191252230170),(1405,576491542320398358),(1411,16175161566),(1412,157236001693722),(1413,576527279736946744),(1414,13208413754460270772294),(1417,9335174030110903435433),(1418,1121529913046130869),(1419,15772475614),(1420,224851671465990),(1421,1121530463808970968),(1425,972895727079022663),(1427,1121529911972389045),(1431,1558296054712647739),(1432,544999333566283856),(1434,1396163716999209010),(1436,13356577748428912345130),(1437,1121528814205984976),(1438,1441214007528054831),(1440,13577668391508340703279),(1442,193519952724033),(1445,132504104632497),(1447,16175128798),(1448,216198623455789070),(1449,224855966539786),(1450,1842129483595890698),(1451,1842040971433844776),(1452,8486322008206566809616),(1453,70373106712624),(1456,8929174493463661822102),(1459,28110587807869520008265734),(1460,563012083009585200),(1461,118209782145162),(1462,842273747377537158),(1463,17531416866987303042629638),(1465,8523395679382683443335),(1466,136902151184556),(1467,70373106745400),(1468,8458081755156015649691427482067026),(1469,940873120095320660024565923891),(1471,9187577559522553233577),(1472,12483526683),(1474,1666466560019808338),(1477,63140926257732844179407098236942032968),(1479,1666430276203339874),(1480,3763460089243790032902),(1481,1139547609688015048),(1482,999917878961684563),(1484,68723839295536),(1487,12550619187),(1491,139103053611165),(1492,16644776141),(1493,37480832969660159670714408),(1494,66524816007216),(1495,73148203422957272563351750),(1496,1085494518957662409),(1497,9187550532427432255689),(1502,8855473083357954695207),(1503,1139544311555875029),(1505,16643530809),(1507,16979435613),(1508,1085496717980950733),(1510,106114953125934),(1512,9150666050929243381888),(1513,4722848400468722704410),(1516,1071983720075436198),(1517,120409074057373),(1518,3357703773920434716701),(1520,8781708621217057087630),(1521,76473708765688922161750188),(1522,9335043359741414219832),(1524,8191327264458147283123),(1525,576511335207223318),(1526,1139543212648243401),(1528,1035945570160394329),(1530,73148203431966121018425546),(1533,73148535482366097423524041),(1534,999917878961135639),(1538,599233709365916789913845137612),(1543,13651113095329265180691),(1545,71939646596776408078729384),(1546,1139544862318362829),(1547,8929061901822569136274),(1549,75264524673627467636146349),(1550,136903762043084),(1551,8523395679932774801543),(1555,8966117539901095518355),(1556,1441220604597854256),(1557,130304208887976),(1559,5050894465311299362994449282572462),(1560,139103993299117),(1561,139104932823221),(1564,1089973926376145066),(1565,7674638247921580048399),(1566,17531343052985563827470346),(1567,576524531696156754),(1569,968376736504135827),(1571,6899911046515867697290),(1572,102816619602074),(1573,10402922518),(1574,1121523315305275561),(1576,1139547611231748280),(1578,1053939631262097546),(1581,1094498968963309715),(1582,9335174031210750632136),(1583,8892393620597372199057),(1585,19193585690),(1586,1067475172176052429),(1587,9335174031209609765079),(1589,139104933011692),(1590,66498742309026112384155788),(1592,4722884447410435317786),(1594,1572993),(1596,100065692762251),(1597,15827824379233628250182),(1601,9335174029561080512725),(1602,12765664862997775466522),(1603,103375185313602399407587400),(1604,109412029908191688335450154),(1605,9335169523761758757043),(1606,1842034374364004401),(1607,157236001693710),(1608,6368958884011645846577117779017768),(1611,63140926257734053179022696360545189960),(1612,9150638968851158327395),(1613,132503030800430),(1616,1058470171944280203),(1617,1666430276136091730),(1618,307042983687456023622700843014),(1619,1089990971155439762),(1621,76473708765688922161709228),(1622,13023977838920633810992),(1624,12618090910408166268950),(1625,12618090910408166268998),(1626,121510666264714),(1627,1396163716999208998),(1629,1139547609419415733),(1631,1932092074401251350),(1636,9335052420824926757018),(1637,102266997989527),(1639,1089973926577488042),(1641,75264635318068610969821394),(1642,1486237360491945994),(1644,8191327264457341853834),(1645,102816082509963),(1646,136351656190009),(1650,224854087524358),(1651,1441220608355999797),(1652,75264635367608206870896850),(1653,1747432393037717551),(1654,222657211752454),(1655,1441222253865295925),(1656,1819489987075645487),(1657,120409073991837),(1659,14026801244),(1660,129205167055002),(1663,3911052058430999224326),(1665,133603213615274),(1667,3506241),(1671,132503701938349),(1672,1085494515534741673),(1673,12550750355),(1677,9335052420824927109274),(1678,563013732679901244),(1679,1139531665762582696),(1680,1103514961828012178),(1681,3506368),(1682,9150670557827942441133),(1683,1094495120403939478),(1685,98416425255046),(1689,1094498968963571890),(1690,1094498968963571893),(1692,73450582456316567458594962),(1693,16175055023),(1694,1040432681274695830),(1697,576524531696025650),(1698,31131758528153741401669642),(1702,157236270129181),(1703,576487143736950822),(1704,11437499272096421175334),(1706,132504104665261),(1710,16175054894),(1712,2176950012070290743302),(1714,13651113095330943262770),(1716,1071962826737049773),(1718,1121529913448865973),(1719,9664061455),(1723,4722830383871055749134),(1724,1080966175620202523),(1725,1071959527463968938),(1726,1071959527463968941),(1727,842273747645841542),(1728,136902151151792),(1729,1139547061408858292),(1730,576519582752784426),(1737,995415378779332754),(1738,9335151511013657239690),(1740,599232500440088165882096926854),(1741,1139539913509036205),(1742,102816753819818),(1744,1099011915781652655),(1747,70374851321878),(1748,15503966383),(1754,968374537145409671),(1755,8670987648018593210506),(1756,1058473471284658342),(1757,8929066406522781909138),(1758,1089987120515678387),(1759,138553096110173),(1761,62126769504303),(1766,101712409403439),(1767,1139544862251368620),(1768,76473561182699992212930731),(1769,76473413397078220452782240),(1771,76473745411448850015985837),(1773,3408064),(1774,8191327264458147283090),(1776,6494042137350181625991),(1779,1121502422168363180),(1780,14362787863),(1781,139104060317896),(1783,623997044361407791257462669479),(1784,8670969634721742692491),(1785,1103484724587069579),(1786,1067475718978773158),(1789,1139547611030438069),(1790,111225640025577860217970735),(1791,1139540460647653546),(1792,139104396075228),(1793,1121528814205984944),(1795,1139547061408858297),(1796,139104932954293),(1797,576527280542253111),(1798,136902151110825),(1800,132505379938449),(1801,131957033476281),(1806,16913465473),(1807,1139544861982654621),(1809,4362526768),(1810,316944991036607071517747134482),(1811,134704335896755),(1812,15772401839),(1813,16644751449),(1814,1753177),(1815,224306345467980),(1817,8597218688323234226386),(1819,106115221545133),(1820,1071953480082833547),(1822,101716906614955),(1823,106114953076896),(1826,76171514199768713148104873),(1827,9187478466036227449016),(1831,106114953126033),(1833,576509136654090262),(1834,175926223011896),(1835,1697181528371671154694),(1836,1116998822675218605),(1839,102265051635847),(1841,13208386729564038815782),(1847,4722884429266077171738),(1849,101167351849095),(1852,11142342363015744405542),(1854,9298276032309361516649),(1862,70374851567671),(1863,121506840666256),(1864,106114885968032),(1867,1053945129088696492),(1871,139104395952301),(1873,1139547061408899245),(1877,842273747646120104),(1878,1135041812513841332),(1885,113643749955257346237980728),(1886,129205167063215),(1887,1099011914909573335),(1889,224851671531530),(1890,8191345281055143190685),(1894,6899911046515666509959),(1895,34155253821948813988233265),(1910,8523238036351483216022),(1916,136901614297260),(1917,76171366630310925731004551),(1919,1094495120404078731),(1921,102816082665619),(1923,14966014038),(1924,126456051392551),(1929,75264524642109965081100456),(1930,1630433370859986986),(1932,16175194158),(1933,9150620988537844391975),(1935,1094502817254269082),(1938,6125438744705404038538038238920710),(1939,1139544311555645621),(1942,1819518574713471015),(1946,222654258888719),(1957,74962256325246109491724327),(1960,222659493994568),(1965,224308761436232),(1966,6863017558368784269427),(1967,10847144907794660253719),(1975,8781708649254805168267),(1976,1914089222441812010),(1977,1585335795895197713),(1979,37783396483989686670753832),(1981,213858702778378),(1990,1558295504352665629),(1992,139104933011676),(1993,139102986379445),(1994,13872496542763753201720),(1995,563012080190840879),(1996,891425031574052344718489354278),(2002,767614100285683728870908674075),(2003,4362567736),(2004,9335174031210683621558),(2008,1085497268340654256),(2009,1139543212648169648),(2010,1918673077040220094479),(2011,252231818252861462),(2012,1089998668676251814),(2014,1121528814004240556),(2017,132503232192657),(2019,139104060121269),(2022,1139547611231355037),(2024,13429788193594314154028),(2025,62126769537071),(2027,1010267275345448851108805279782),(2029,2398310943704054120463),(2035,130304678666394),(2036,1071953479478657070),(2042,626472924366146531820909822121),(2044,16912711773),(2045,16107307089),(2046,623997044324505298112966164652),(2047,102816216883354),(2049,576510785988304918),(2051,1824007880018452495),(2057,1121530462466654392),(2061,12214345785),(2062,12214525975),(2063,8781474434036165386382),(2065,3099395317539249807366),(2066,576511335945920571),(2068,1080943082922696719),(2069,589329584920792334981152489639),(2071,9335115473419337425074),(2074,9335169514413695025309),(2089,100616455241785),(2091,91276150149420264703877134),(2092,1059715361652860161445872222223),(2093,1121528813870317752),(2095,119857237680263),(2097,11143121552821555945486),(2098,842273746907775115),(2101,4612104892779514535976),(2106,6899906534668695126150),(2108,544997681681326127),(2109,842274297670418578),(2112,1040455773703315625),(2114,133603213615258),(2115,131957099831405),(2116,139104060399773),(2121,11437823592292419944470),(2125,1558304301049856011),(2129,108203104088588605979025455),(2133,1139544862251368629),(2151,102265051414550),(2153,2031705),(2159,138555109113945),(2161,138554573144173),(2173,869295894763380881),(2175,76473745663672971284644009),(2181,76473450479738993033724076),(2185,157244794028054)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2541410 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x592156c4b91081 0x7945ba419d833a 0x39142bc87ed137a 0xa842fa802d033a) (w 0x3ac6d3419d8d32 0x3874156885f106e 0x2ec2b3802d16ea 0xa841bd82fd033a)) (q (w 0x15e4342419d8d32 0xb40ce81e50656 0x6764de86990542 0x2cc2150ccad0a45) (w 0xab630186051eee 0x99a157ccef1ac1 0x38fa133c1f30bf2 0x142c76242b18f52))) (q (q (w 0x92c1888b5a856b 0xb061f4891a8573 0xb92164c5ad0d55 0x1cec0758adf0666) (w 0x9b40ce42d58d62 0x2cec1188422833b 0x2f92118c5d9024e 0xb344d142ed89d6)) (q (w 0xbc60e7823a85df 0x2dda184cb191391 0x32345ab8d1d058e 0x12c41658982858f) (w 0x2c2c33f82090756 0x1d3440088e906da 0x12c455d431791fa 0x10240b78f510ec2)))) (q (q (q (w 0x339c2fe8255081a 0x2e212ac8fd0e9a 0x3eca18ec1990336 0x6e46dc40218042) (w 0xccc57d41b9838a 0xda463a8adf16ee 0xc9e0168876864b 0xcb62a48e130935)) (q (w 0x167201dc03b1009 0x18ca19cc5c31242 0x1b2c3ae82930852 0x17545d587c10f86) (w 0x5410581b50c06 0x8bc6a783a900a6 0x1eb4358872b1cc6 0xf943ff87d7085a))) (q (q (w 0x9fa149c5291b0a 0x192468e427f805a 0xd0e12e8b98867f 0x224a1a6cccb0d29) (w 0x13bc4d641938326 0xa0c1c4435789da 0x7640bd4283983a 0xa3414a827282f7)) (q (w 0x5ec39587bd052e 0x224a139c6b1085a 0x264444942959a66 0x43404381c286b3) (w 0x21c4ed815a8387 0x35a45ba81c3021a 0x9ec0168de906ee 0x70e145878a82b7))))) (q (q (q (q (w 0xbf4043815b068e 0x56e13d802d06ee 0xd040bb86650f99 0x9021adc3870376) (w 0x35ec13d835b02b6 0xd120adc3771ad2 0x70e04382390386 0xc42f583830735)) (q (w 0x13e438180090d56 0x3aec5f842398682 0x11fc44a88910d7e 0x1ce409c87850fca) (w 0x37a44448851166a 0x2504018838b005a 0x27c11c83470516 0x1974323802d05fa))) (q (q (w 0x5dc0e381bb1b9e 0x8ec0f883771e4e 0xbf40bb81bb0386 0x3c9c2fa8ebd06ee) (w 0xc601685fb1402 0x27e7c8844709b9 0x4e622386390d51 0x7941a4809f0655)) (q (w 0xddc0168a010062 0x19946e8403182b6 0x99412f81771a06 0x33e2018c03104da) (w 0x9ac3548dcf1d1e 0x9b413281771ba6 0x37a44ed8ade813f 0x434334826d005a)))) (q (q (q (w 0x5dc04f82d1068e 0x1bec7c9409f84ca 0x4b46dd415b93f6 0x2a428e8165004e) (w 0x7240dd86210482 0x17d469d815b02ee 0x240c66781f317c6 0xb404f837706f6)) (q (w 0x79420740278062 0x9e0168031004e 0x13ac71687ef1575 0x216c5de89fe8063) (w 0x27e41e86c52052 0xc2054c6c510b5 0x103c10a86ab133e 0x266c0544031805a))) (q (q (w 0x84432e8e588153 0x2a320adc02d12c2 0xb41bc837b1bae 0x5b472c41c382ea) (w 0x5c401686ab1f22 0xddc6aa82711d1e 0x56c1a481c3004e 0x33dc058416d8062)) (q (w 0x1d9c82f80d7008a 0x31ac10d84eb06e6 0x3e44054814702ca 0x5c40ba83290296) (w 0x5b417e8349021a 0x56c1a2828b0386 0x11601688890062 0x1a3c25088f10a41)))))) (q (q (q (q (q (w 0x13ac022850307fa 0x197431685310152 0x52c7c8813909ba 0x4340b881750652) (w 0xa2c0b682fd0692 0x2224018815b068a 0x16ac0e64031805a 0x31ac6e78fa909ae)) (q (w 0x52c018802d0cba 0xa2c04f8aba808b 0xecc0a381b9068e 0x1a5425084bf02ca) (w 0x9c6f484eb0296 0x73c0e281c108de 0xc40bb8e0d04ee 0x1140168c391c7e))) (q (q (w 0x1c15b409f8cd2 0x30e404f8e9703f6 0xc4013802d0cd2 0x7044d4409f808a) (w 0xc404f81771c1a 0x2a416690128153 0x32c07040a9813e 0xc8416b40cb88e2)) (q (w 0x5dc5518e0c81af 0xac40a380cb01ae 0x27c0548347068a 0x35bc5a8409f8062) (w 0x91413b883d1bd2 0x5dc61c8e0d039e 0xb4022809f1866 0x2142022c031004e)))) (q (q (q (w 0x1b6c849409f805a 0x58437a8701039e 0x1e0c45740a98306 0x1ad426c88a71156) (w 0x434275889318e2 0x1aa46e785a70f9a 0x367416689fb13b6 0xbf435182d31f8e)) (q (w 0xb44448379151a 0x1147158031004e 0x199415587cc8197 0x3860168de881af) (w 0x4444b684fd0a41 0x15bc1738fb70e72 0x3bc18580911052 0x223444a80a902c6))) (q (q (w 0x20f4784881112d2 0x22240228e2b0196 0x4e60708027005a 0x2662054c08d0151) (w 0x22e4007c08d001e 0x28c0b2813d0152 0x38ac065883d0272 0x3840138889008a)) (q (w 0x373a051c02d10a2 0x2a674b8cab05a2 0x17cc22f89931d2d 0xb9402085608197) (w 0x373c5f1828b0c6e 0x157a020c2fd1d2e 0x333c70385ab0076 0x276c02085f709ce))))) (q (q (q (q (w 0xbf40dd81c90196 0xee016827706ee 0x2f640bc80ef1129 0x2da020c5f70b56) (w 0x1474020834909b2 0x35c05489db162e 0xec2c9856702ee 0x28c04f8e2b1bd2)) (q (w 0x22240138031008a 0x40bc58b4041805a 0x1aac353876705a2 0x2a40b185930082) (w 0x37a401d817701ae 0xb4444809f1c56 0x28c0138031008a 0xd1c0868aae8083))) (q (q (w 0x1aac35384eb05a2 0xd242d58c12816f 0x312c2fb8027005a 0x2a44ed8e2b016e) (w 0xc4022817701ae 0xec02080a3004e 0x28c04f8e2b1bd2 0xb44448027008a)) (q (w 0x1a8c1bb40418062 0xec0bb804104fa 0x9c4448e2b1bd2 0x28c01680450062) (w 0x3c40a403b813e 0x265c457400f8992 0x3e0078041903e 0x40d400786c10081)))) (q (q (q (w 0x22240b2883d027a 0x27c0518537004e 0x224c0228e2b0076 0x6ec065400f81ae) (w 0x9e42be837705fa 0x9c444800f02ee 0x38ac051809f0062 0x3e0168de9008a)) (q (w 0x20f46f489db01b5 0x9c0168045001e 0xec0b290350076 0x20f2007c045004e) (w 0x3d2c1bd82451a9e 0x73c0e080a313b6 0x9c62a85ab0d46 0x27ec0348d9506f6))) (q (q (w 0x2a341698fc71b3a 0x3c1bc8045005a 0xa641478a04801f 0x1e546b68534804f) (w 0x224a018c02d0af2 0x18946c1403b8c8a 0x149c315803a8083 0x94c5de40458842)) (q (w 0x1a6117822b16b2 0x42aa051d02b0ab9 0x48c63a40a98cca 0x32e60e8ff4816f) (w 0x2de4b480b70fdd 0x32ea06bcde71079 0x293c3a040db983a 0x2dc35840e1867a))))))) (q (q (q (q (q (q (w 0x3fe07f889281df 0x2dea091c0b713b1 0x23f439f8abd0fe2 0x7a40404139816e) (w 0x51e35989d28103 0x20120adc6b3130d 0x82c2e8416d816e 0x4841aa833a8387)) (q (w 0x7267278d6e838f 0x382400785dd01b5 0x408a06dc3211bf6 0x2b7c25984b70bc2) (w 0x73605b86b911fa 0x73444b80db219d 0x244448882901d6 0x9f442887a902c6))) (q (q (w 0x35bc05b8245005a 0x12e451f8e0a839b 0x3fe41eb4215816e 0x434c1858215028a) (w 0x58c0168851112a 0x224a10dcd6f039a 0xa9c4494239887e 0x99631e889284bf)) (q (w 0x224a138c6411125 0x250444942778a5e 0xa9e312853484f3 0xada155c0b706e1) (w 0x189422542b18c4a 0xb3605b8524856f 0x224a16bc0b70a41 0x198c449430b8cba)))) (q (q (q (w 0xd6e05b86808643 0x19f21b1c0b70d05 0x2dc33f436d816e 0xdce21e889286e3) (w 0x18321bdc6391125 0x2dc304437d816e 0xe2e05b860a870f 0x148a1c9c0b70d39)) (q (w 0x2dc34f4395816e 0xace1598892872f 0x1db21cdc0b70c1d 0x1894299439f8c4a) (w 0xec63128a38875f 0x2bea1d9c0b71575 0x2c9c44943b5816e 0xee605b8978876f))) (q (q (w 0x224a1ddc625175d 0x2dc47e43c1977e 0xf1605b89008787 0x1ffa1e6c0b71001) (w 0x2dc21643d3816e 0xf6605b8af687af 0x2fea1edc0b715bd 0x2dc64b43dd8c4a)) (q (w 0xfc63128c0487d7 0x2fd21f9cc671125 0x2dc67743f78c4a 0xfee613889287f3) (w 0x224a1fecd391125 0x189460b44019a6a 0x102605b89048807 0x37ba206c0b71211))))) (q (q (q (q (w 0x2dc61f44158c4a 0x106e4df88928833 0x224a20ecda11125 0x3afc449441f91da) (w 0x10a605b87fa8847 0x3a8a216c0b717d5 0x189477d442f8c4a 0x10ee3128caa886b)) (q (w 0x224a21ecc511125 0x3174449443f9dfe 0x112e05b873e8887 0x224a22ac0b7141d) (w 0x349c44944599e3e 0x11a63128a7488bf 0x2352237c0b70f91 0x3e444494471816e))) (q (q (w 0x11e67e6889288e7 0x1962241cb151125 0x2dc0b54485816e 0x123605b8d4e82d7) (w 0x4162247c0b72049 0x2dc8014491816e 0x12be05b8d76892f 0x29f225cc0b71715)) (q (w 0x2dc57244bb816e 0x131605b898c897f 0x30e2264c0b70991 0x2dc37e44d18c4a) (w 0x130e05b84c289ab 0x267a26bc62510e1 0x18941f744d98c4a 0x136e87f889287df)))) (q (q (q (w 0x77a26fc0b716f1 0x2dc5e841df8c4a 0x13f662d889289cf 0x2922220c0b70881) (w 0x2dc57345038c4a 0x148631285b08a2b 0x2d82291c6250cdd 0x18946cc45258c4a)) (q (w 0x14be35e88928a57 0x194a212c0b70849 0x13e444945338c4a 0x16602c889289f3) (w 0x224a29ac0b71339 0x2dc55e454390ba 0x51631281448a93 0x3ee200bc0b7002d))) (q (q (w 0x2dc5ad454b8c4a 0x137626e88928aa7 0x34822abc9c71125 0x1894756455f8c4a) (w 0x15de05b87e28ac3 0x38922bdc0b71cdd 0x2dc746457d816e 0x96605b82588b0f)) (q (w 0x224a2c5c0b71b09 0x2dc092446388c6 0x18e05b8062824b 0x11222c7c6250d8d) (w 0x2dc2304449816e 0x164605b8e5288c3 0x224a080c0b70201 0xe8444940dd81ba)))))) (q (q (q (q (q (w 0x16e05b805a8743 0x8da2c9c6251375 0x189465342378c4a 0x166605b8d428b2f) (w 0x1f422d2c0b70f35 0x8cc44945ab816e 0x119e31284668467 0x103a2d8c8271125)) (q (w 0x2dc00f440f8c4a 0x16d605b8bd2803f 0x224a256c0b70959 0x2dc030400d801a) (w 0x1ce039889280c3 0x224a023c0471125 0x2dc00e407980f2 0x6f605b81bc803b))) (q (q (w 0x224a2dbc8451125 0x2dc15c427b84f6 0x7be05b81ee8573 0x2722dfd0851125) (w 0x79c449409d816e 0xa8605b82a083cf 0x224a05ec0b70179 0x2dc10e4285850a)) (q (w 0x7e631281f8843b 0x38a2eaca9f1125 0x2dc15740e3816e 0x176e3128dbc855f) (w 0x8c208bc1171125 0x2dc16a42318c4a 0x68e0d1889285ab 0xb1a2eec0b71425)))) (q (q (q (w 0x2dc18b42c7816e 0x95605b8254862f 0xa4a0abc0b702ad 0xa0c4494293816e) (w 0x5ee05b817a8507 0x2f8a05bc0b704e5 0x2a444942738c4a 0x86e312821a8153)) (q (w 0x1fc22f3c1cf0af5 0x8e44f945ef8786 0x1aa42f1866a8bfb 0x14a47b846098d56) (w 0x2234447860b87ae 0x183e25488ae8c1b 0x8ca309ca1d0725 0x20da119c3a10a62))) (q (q (w 0x15a473143a19f1a 0xdf418d838a8c33 0x5ce0b986b68637 0x13b41bec40b1d9d) (w 0x17a62f48e1e8c37 0x10241d9834f0c35 0x213a30dc5531f4e 0x187643e887f2146)) (q (w 0x20f2311c2970b69 0x12841d94125824a 0x18ae6f483da8c4b 0x18b665889950799) (w 0x47c0af80531909 0xecc1d283570d96 0x18b407980f7158a 0x18d60b6878d0dbe))))) (q (q (q (q (w 0xb5a31bc4ad10a9 0x1e5c275806d0942 0x105c62f46398786 0x179431c86aa882f) (w 0x105e2c184168c73 0x179420b8ba71d3d 0x18ee312806c882f 0x85631c82151129)) (q (w 0x22ba31cc7ad07ad 0xb6c32d43a18742 0x1c3436c87dd0f6e 0x6f216dc2ff0606) (w 0xf5c21489e109d6 0xb947af82e28c7b 0x18de31b884c8c7f 0xa5427c80d308bd))) (q (q (w 0x2fb44b543fd87fa 0x110e2eb84430616 0xec227cc42b190d 0x33415843b18d16) (w 0x3361a38151059e 0x416c58d82d302ed 0x39520a8c26904c6 0x32fc0b642cf860e)) (q (w 0x17be2f78a5a8c83 0x1aba321c5c30c15 0xbf402d464589d6 0x194e17e8fa680b7) (w 0x181a32cc96f0555 0x7e232ec3070952 0xdf4214465f81fa 0x198e7cb883c8cc3)))) (q (q (q (w 0xe2a067c0cf02a9 0x145c7b941558b82 0xe84439438b94ca 0xe2e208838a8743) (w 0x222209ac5f10269 0x3ac091451784f6 0x11c422d86568ccb 0x17be68e85ef1f4e)) (q (w 0x5d418c8ecd0065 0x380c018804c8caf 0x13668881768063 0xc1c15582450041) (w 0x19b613482408cd7 0x1fa27ac35309e9 0x39c761407f8cae 0x17ec0c8866c8cdf))) (q (q (w 0x19b602c84728323 0x1436235850d0d59 0x1472338c0eb07b5 0x1b7c559400d801a) (w 0x9846f0451d82da 0x19ee12e85528ce7 0x19f629f8b230c65 0x19fe0af88d10555)) (q (w 0x33ac368835f0989 0xc4418680e90d96 0x10e431484e286bf 0x1316075885a8873) (w 0x4da340cb6708f9 0x323c1748cb7009e 0x4de383873b1612 0x10f2070c12101c1)))))))) (q (q (q (q (q (q (q (w 0x15d221ec4db0f8a 0x401c0ae44db8cb2 0x545c8465982c2 0x1904253804f0236) (w 0x10ac316812307b6 0x3d40c38a908c5b 0x14fc1d3836c8d07 0x6fc70043a78ade)) (q (w 0x14fe1318c1a837f 0x3e9a2b7c1571129 0x34407f405b80b6 0x39540d88c9081a3) (w 0x1a163ab86e106de 0xba479681870da9 0x123234bc0f9166a 0xf5c4c58a0b1fb6))) (q (q (w 0x25b401a84988d37 0xec616983b0806b 0x5f22eac51b0ba9 0x17e45f0417d805a) (w 0x1a7e28d8a368d3b 0x10e22fec51b0bf9 0x17e402e44398a36 0x1a862fa883e80bb)) (q (w 0x2d141ca84ef1391 0x1a9682b836e8d47 0x1b7c3ab872b02be 0xba2356cd2301de) (w 0x8e427146af8532 0x1ade03c83fc8d63 0x1b4231cc6391cc5 0x11c42a983610626)))) (q (q (q (w 0x1aee1e1874d19ce 0x351235ec0e514e1 0x16d423780bf069e 0xb741ed46bd8d7a) (w 0x27242c446bf8896 0xa4e149860a8d83 0x2c6a266c4cd1945 0x3dba361c127183a)) (q (w 0x307482d46c58d66 0xb4c3614127824e 0x71401542d3824e 0x8c4153402b8382) (w 0x122460e854b0ab6 0x146c00686b302a2 0xbbc69e41518af2 0x7160cd839d0383))) (q (q (w 0xb3a118c05d16d5 0x1ea177ca4312c6 0x21dc7c98c331146 0x9a41368177106a) (w 0x69c2758e9f048a 0x18242d7407b8a36 0x35ec0e7860d1762 0x3a7c35585c100f6)) (q (w 0xa9c35984eb034e 0xffa03dc51b001a 0x3ff2136c07b0c76 0x5463598d0f02a2) (w 0x159c09d864f01bd 0x1eac30f86210b82 0x109c26f4489879a 0x1a4c5ab86470ec6))))) (q (q (q (q (w 0x11c42a982fd0216 0x1ef40848489048a 0x101425083ab0f56 0xecc1e683d707a6) (w 0x54444685290efa 0x223c28d800d0d66 0x225c0ce887700f6 0xfc23a8f0704da)) (q (w 0x152203dc51b04da 0x12e42138cf9021a 0x5461e187f10b2a 0x5145bf87370d25) (w 0x12841d581510c8e 0x69c3be8777080a 0x1a840f985ff112e 0xebc6ff804c82a3))) (q (q (w 0x1a840f98a270bae 0x146c006807b02a2 0x2142026c4751e0e 0x145407281c10b0e) (w 0x13443284751e0e 0x14c2188ad880f7 0x225c0d38ad70a92 0x5da0a8c16d0f1a)) (q (w 0x6fc1d7819100f6 0x12ec043801102a2 0x165435084ad0a2a 0x219423a8f07001a) (w 0x1ee28d804d08ba 0x18ba0c8cba70c11 0x3e4c32382f7158e 0x6760bb86a9106a)))) (q (q (q (w 0x13ac1ff84bd00d9 0x2ec44468529033a 0x3415381770322 0x1f6403d888f0a36) (w 0x3940318829079a 0x219423a8f070a2a 0x179c4284191809a 0x1acc1348967047e)) (q (w 0x109c218875a833b 0x2b5c2a483ab0792 0x225c0d3877d0eee 0x7060b6878d0976) (w 0x7040c882630df1 0x21c0728011033a 0x18c25685151052 0x11d4783800d0d66))) (q (q (w 0x146c026845d10ca 0x1a9a026c07b111e 0x136a03dc19b1bea 0x204469e81a705fa) (w 0x9141308b6b0d56 0x56c2dd808900ce 0x1acc0f48df5139e 0x19e193819b0a36)) (q (w 0x1c7c69e802b0461 0x66c153802d1df2 0xae28d800d075e 0x12545b581b900b9) (w 0xa9c016871f1a7a 0x146c00683af0336 0x226869860680bb 0xac44a805d05fa)))))) (q (q (q (q (q (w 0x341d782a700ce 0x21dc02688910a36 0x2f4432402b805a 0x26bc44b81a700bb) (w 0x8d4344817700f6 0x7141ce8d3d2102 0x1acc0cd8acf12b6 0x21dc02688910a36)) (q (w 0x2722033c02b005a 0x186c1a784bb191a 0x9146be886508ba 0x1acc17e85531f4e) (w 0x224423a8f070a36 0x1ee0168877009a 0xa2c34a848b05ed 0x14a431c862f0ace))) (q (q (w 0x10543238d9b111e 0x146c00681790bda 0x5d444683cd0fb2 0x56c0198f5c82b7) (w 0x56e0ba851b001a 0xbe47ae871316d5 0x6460ba851b001a 0x18644478d9b0101)) (q (w 0x56c44a819102f2 0x224428d800d00f6 0xac02683cd0f56 0x55203dc067111a) (w 0x7d436285b9048a 0x1acc2b48619111e 0x69c6f9805c8103 0x22540b985ed112e)))) (q (q (q (w 0x5dc15280090102 0x340bc818d0332 0xf0c3e588910a36 0x21dc02683cd0f56) (w 0x19c446802b005a 0x51c22e402b80f6 0x34ac09183db010e 0xbe417a80e501fa)) (q (w 0x2192015c51b0056 0x25c0a48d7f095a 0x1acc1208e39010e 0x19ec40884751e0e) (w 0xbf42a982451122 0xb443b804d0056 0xc64044889480bb 0xbf402e818d02ee))) (q (q (w 0xb443b807b0056 0xf6a015c04d1122 0x219202ec0eb11ce 0x14c72b40678b0e) (w 0x214402e806680f7 0x17623a8f070056 0x17414580eb05d1 0x2144077873b02f2)) (q (w 0x163c0cb405d8056 0x388c43b80bb068e 0x4341208243048a 0x35341ed80871052) (w 0x3435980eb12ba 0x1b7c23a8f070a36 0xac428804d02da 0x21c515404d80ba))))) (q (q (q (q (w 0x219422e89390af6 0xac428805d009a 0x34359816d0dbe 0xae23a8f070a36) (w 0xfe41a882b902dd 0x214436a807100b6 0x1d34048808f01ce 0xf0c25685150b0e)) (q (w 0x9445688890809b 0x1014351405d848a 0x92c123805d0db2 0x219422e804c8103) (w 0x20f423a8f070a36 0xd7c1b2404d8056 0x19407382010d32 0x41ec3938eab0092))) (q (q (w 0x5e40cf81950012 0xc3418880330702 0xcbc1b782ab05fa 0xac41e8071009a) (w 0xd241cc898080cb 0xc7c61588290936 0x1b0c26a846508d6 0x185c16981271c06)) (q (w 0x204444884051c22 0x914127825100ba 0x22603884751e0e 0x1d3441d872120c5) (w 0xac41e808900ca 0x108401c4065809a 0xa9c2bc832d152a 0xbac1cc85650ac6)))) (q (q (q (w 0xd241a2810d1302 0x3c1c28d800d0d66 0xc7c0bb897516d6 0x2201cc4750632) (w 0x5e42b28c430732 0x73c0f68229054e 0x3435989750072 0x1e1c390883d0a36)) (q (w 0x22618c831f02ee 0x134c0ae83e10611 0x13cc08a82d7072a 0x25b43a687871076) (w 0x260449040978eaa 0xcc0bc819f0452 0x226390883d0112 0x380c18f8c2b0071))) (q (q (w 0x20444882bb024e 0x20a4044824504a2 0x1d543c3896d012e 0x13423a8f070e9a) (w 0x194047809100e2 0x260201cc02b107a 0x15842358fe71192 0x384470186c3054e)) (q (w 0x1744488a9d082e 0xaac4968177048a 0x1acc17e831f0632 0x1c4026851b001a) (w 0xac41e80651ade 0x65483a40818072 0x2040198381033e 0x37ac0574081809a))))))) (q (q (q (q (q (q (w 0x2ac1cf8bb3129a 0x1d410c82751ffe 0x20f428d800d0d66 0x1d60158167009a) (w 0x3bb46f9848b0d25 0x67c0ca800900ea 0xb402680330702 0x20f40328d6f010e)) (q (w 0x19604080390056 0x1e2444885e51c05 0x39544968177048a 0xbf418f83190556) (w 0x1c401c808100ca 0xc2201cc02b107a 0x23c1d983db0976 0x2b8c27981150122))) (q (q (w 0x1960b686df1052 0x102c333805f1121 0x17e1ab86a90746 0x1a8c1d9889709d6) (w 0x19bc18486cb0d82 0x1d61ed84bb01ce 0x17e275805f034d 0x189c29484b9112d)) (q (w 0x22440d784cf00da 0x27241c8840707c2 0xecc25084b3096e 0x1ed43b486a300be) (w 0x46c67686cb0dae 0x19d4048808f00ea 0x1e341e187f10f2e 0x17e1e687ab02da)))) (q (q (q (w 0x187c3108fe71f79 0x224462486a3080a 0x944086811f0dae 0x57c07480e7048a) (w 0x19402f8123002e 0x5b407787970dbe 0x1acc01c888d0786 0x11d4783851b001a)) (q (w 0xac41e8071009a 0xe61768852801b 0x225401f90d3062a 0x20f428d8071001a) (w 0x2e7c1da400d8056 0xd1c0b18e9080bf 0x17c18288770692 0x48c1ed8d6f021a))) (q (q (w 0x3442880eb00ca 0x3c1c015883d009a 0x39c36a400d88ea 0x13636583568057) (w 0x90a02fc01701dd 0xe22032c2411c7a 0xada038c00d1552 0x8ec41e407581b2)) (q (w 0x17e128805e8103 0x341ed8bfd0a91 0x11fc1d282cc8113 0x25e27d8f5b1c5e) (w 0x143a055c00d0d69 0x1032057c83b0f2e 0x162a06cc013002a 0x222202bc05500ae))))) (q (q (q (q (w 0x79441e40e9801a 0x360068e2c824f 0x41920a3c2171079 0x15fc4d241498262) (w 0x1120aac4730aae 0x62a022c6410516 0x18d463d415b86a2 0xf9c34041679a0e)) (q (w 0x1e141d28015009e 0x16441ed81230766 0x3b40c6c40902da 0x3600680e90323) (w 0x395a074c4eb08e5 0x1c441ab4195802a 0x1e1465983a509f2 0x65e0b683b30812))) (q (q (w 0x1b2a0cec4c91111 0x1c5c0c441b9a136 0x321467f815e8313 0x5b43c686df0976) (w 0x12ec5a98e2e8383 0x426a0e2c1970c5a 0x7160b681c50f1a 0xd5c07980f70371)) (q (w 0x237445f842b091e 0x129c25488670c1e 0x40740c641b99112 0x7a6205840883cb) (w 0x217a0facb0910a1 0x17ba10bc8570986 0x112444a422986aa 0x8d638a863e8463)))) (q (q (q (w 0x38a211dc00d169d 0x3469d4241801a 0x2c5a127c83d0487 0x7742274261801a) (w 0x354407a83510356 0x12b41778bad0af6 0x223c42889110a2a 0x21dc432845d112a)) (q (w 0x21d20eec0ef0e76 0x53e439814f1572 0x1cc2131c00d160d 0xafc060829f1e6a) (w 0x56e187815a84d3 0x22440d380bd112d 0x974208893e84db 0xa7e11d889084eb))) (q (q (w 0xade0b784ed0ec1 0x20f2166c9110aa5 0x192c60742d38482 0x1b2c3b183db0186) (w 0x1f5c36886d90302 0x102c048808f06a2 0x376c1878313080e 0x370c10e805f1fa6)) (q (w 0xbae00686b4843b 0xd441a7825b0469 0xbb62498524846b 0x16d211ac235059d) (w 0x28d408683c71912 0x3421081d91a36 0xbd60068da885df 0x44c1a986bf0aed)))))) (q (q (q (q (q (w 0x1ac218cc3c30e9a 0xecc1ed84eb021a 0x56c6e1432d801a 0x1cac0ec82511fa6) (w 0x20f4077888f1122 0x2254130853705ea 0x56e11d886505b2 0x22221a9c2f51079)) (q (w 0x434230435f88be 0x33aa1b2c00d07b6 0x57c35283818302 0x56e0ad88768733) (w 0x214466e80eb0649 0x56e43b815b10ca 0x2e21cec09b0139 0x34212439f8cbe))) (q (q (w 0xf240fc84d68793 0x7e6006849d0932 0x142cb8a670805 0x3940fc800d0792) (w 0x7e60b686df2226 0x1b7c0c688db0c1d 0xe9402643e182da 0x1e142568cb3011e)) (q (w 0x222c20483b302da 0xbca201c83d009b 0x2b2c0bb88351f26 0xc0fe84030332) (w 0xecc2758e9f0792 0x5b43c686df0372 0xf8407980f701ca 0x56c1d781bf1112)))) (q (q (q (w 0x2194428815b03f2 0xebc71485028373 0xe720fcc00d02b6 0x35740fec88f1702) (w 0xbce00681f910ca 0x7642948a290c15 0xf343ec888f111a 0x20f40068ac10842)) (q (w 0x2194179850b0486 0x56c0dc850703f2 0x8412282cc8373 0x222a0fcc1b905b2) (w 0x18c20eec2d903ba 0x1f645608421145a 0x20a2166c00d079a 0xa5c18c82cd0a16))) (q (q (w 0x7e40ee850710ca 0x341cf41b98372 0x7e6277876283bb 0x642166c00d09cd) (w 0x6460ee88890952 0x12d4330837d1231 0xb3c303834f0962 0x22344288911175a)) (q (w 0x224410e883d0322 0x6e444a85950d32 0x21941e187cb0e9a 0x56c273419182b6) (w 0x19f210ec00d0372 0x394250888f0a52 0x197417286071112 0x15a44288297060e))))) (q (q (q (q (w 0x219444a8891111a 0x1f643d586db043a 0x56c0dc8191079a 0xc1c83c82348323) (w 0x22d442b8297175a 0xf3436d83c30e9a 0x87612282f08373 0x70a11ac1c30725)) (q (w 0xe5c1c9831309f6 0xd540838b9919ce 0x165444a8897028a 0xf0c3f8874d0bfe) (w 0x71a0e1c19110ca 0x1cf43c389a7077e 0xbc61aa874d0e9e 0x12c425a823d06e1))) (q (q (w 0x243c3e587e50fe2 0x21ac2b486490786 0xbce439886f10ea 0x774302856f1111) (w 0x3e5c3f8883d0726 0xd5444883c31732 0xbcc44b88950c92 0x7760c881c302b6)) (q (w 0x69448784b50479 0x6e43e587f109ee 0xd541e186791f4e 0x225c44a81dd0c92) (w 0x70c0c8815b05e6 0x172412a84128373 0x3d4435d81b30852 0x1cbc398872d0ebe)))) (q (q (q (w 0x1fd408484288387 0xdc41b0906b0962 0xc1c167817f029e 0x3240e1829d05b2) (w 0x1eec67383a70c5e 0x1d5c3f287ab0fb2 0xf0c1e68ddb0bfe 0xbcc07786490832)) (q (w 0x21b443a886b027e 0x64444b413f90e6 0x7542e5859c829f 0x7766a2869a8387) (w 0x13ec18783130469 0x2e6433c8fa70fe2 0x291a11ac3550786 0x342fa831d1a4a))) (q (q (w 0x20f46b0809c847b 0x17041058235047a 0x91418783130726 0xf0c5cc8fa70fe2) (w 0xd542ff80b90016 0xe9c4c1423d801a 0xc4c2d5814d10ae 0x13ec27b8307061e)) (q (w 0x8d43f287f10f56 0xf0c1e686791f4e 0x192411e864906aa 0x4fc2ff814f112a) (w 0x53e0ad81910372 0x233486f831506c5 0xf0c3f288c71cfa 0x170c0818f5a846b))))))))) (q (q (q (q (q (q (q (q (w 0x22fc4628a5b058e 0xf0c3f887cb1172 0x95615688bc847b 0x22d44c18529074d) (w 0x13dc1058255067e 0x339c33c839309f6 0x41c0d8823d0c92 0x1eac11a83551732)) (q (w 0xf343a687e50fe2 0x56c09f814f0786 0x162a09fc1b90322 0x196c198859d1fa2) (w 0xd4436c87c70fc2 0x53e1e687d9069e 0x53c0da81ab0c71 0x6462948fa70aa6))) (q (q (w 0x162c00880530da9 0xccc19883db02be 0x5bc3f0865b0536 0x1b7c1a783510db2) (w 0x6ae1e687d902da 0x298c1cd820d0581 0x15a4187831306d6 0x4242e283868363)) (q (w 0x4fe09f88768213 0x112c06082910af9 0x11f444441b987b6 0x138c35881590842) (w 0xb5c18784eb0732 0x20f400580730072 0x1d3408682430172 0x1e1436f83c30f2e)))) (q (q (q (w 0x34077872b02da 0x1ac40ac87a08017 0xb3c28583250666 0x43442b89d7060e) (w 0x1ce00683c30e9a 0x21441fe866b0a61 0xe3412c8412846b 0x1dcc368847b06a2)) (q (w 0xc4c27181810842 0x13ac1f380f7061e 0x55c22484610072 0x1cc11a88890952) (w 0x1e5c3a6810d0016 0x17fc0b687850786 0x225c09f815b001a 0x2e22e8865112a))) (q (q (w 0x3411c8cc91051 0x3418e82f88073 0x1cc10b81a480e7 0xbf41878399107a) (w 0xe943c8845b078a 0x3dc271842108f6 0xf9c072815901f2 0x55c224846109d6)) (q (w 0x131c01c88890952 0xf0c3cb874d0226 0x1cac0b687850dbe 0x434432889501de) (w 0x2c0ad813f08ba 0x437c2614039801a 0x2c01c88c71176 0x2e09f815b112a))))) (q (q (q (q (w 0xe607280f906bd 0x36d417c825f00c9 0x55e07e85f90332 0x7720d2c0591c01) (w 0x23c1a783510182 0x57c0ec809d0b6a 0xf6c36f888d111e 0x69428e41dd82da)) (q (w 0x3469d883d03ba 0x22320d2c15b027e 0x22442b9892d0362 0xb4c1e187cb0e9a) (w 0x8741ec42178b2a 0x36d417e828b0aa6 0x3405c8073063a 0x1b7c072815f010e))) (q (q (w 0x77441e816d07b6 0x22540d2815b042e 0x2c28e800b10ca 0x1cc338885080e7) (w 0x2f92039c8970016 0x12844d2802f20a6 0x17545548a61093e 0x2254559800d0472)) (q (w 0x5b41ed86df01ca 0x2c09f815b112e 0x143403841a580e6 0x28d427083cf0b52) (w 0x2aa40688531134a 0x8e41fe845f0baa 0x4fc0398de9001a 0x56c0d283db01ca)))) (q (q (q (w 0x6941ed889b0016 0x68c0ab400b8016 0x34636f844080e7 0x13c43bb84a10111) (w 0x1b2c67886ba8113 0x1d34673808f1e6a 0x2f0c7d3413f8786 0x2e005886506aa)) (q (w 0x13842c686290a31 0x8e4003843f008e 0x2c43b4157801a 0x17141f383868017) (w 0xe6c12e881082b7 0x6962b383c30f96 0x17ec570819b00c9 0x6960d2889083bb))) (q (q (w 0x1a5417e867b1021 0x8ec7fd8891034a 0x128420441a58016 0x69611d8ffb034a) (w 0xbb404a8b6b0931 0x3d7414481dd012b 0x2b84714819b054e 0x19c44541dd801a)) (q (w 0xeec2a88f5c80cf 0x86470f86670d12 0x1774043809b016a 0x5dc44781d90ab2) (w 0x1014128886508ba 0xef4130883d0afe 0x2b842c081dd183e 0x2c0d2806710a2)))))) (q (q (q (q (q (w 0x19e11d8891001a 0x2194247851f032d 0x2d644485371116 0x30ec2ac406780ce) (w 0x223c5b981d9077a 0x5dc1528b170b2e 0x20a42f4807d0502 0x117402e8c1d17ba)) (q (w 0x15fc202888b10ca 0x1a3434384a10b02 0x3400582f5107a 0x18403381a50476) (w 0x20f4026886480bb 0x3dc07988511a7a 0x22240c680e501f2 0x19c250868d00ba))) (q (q (w 0xd5c16b404d8016 0x236c07383090d96 0x23c048883b12da 0x117433f874d0eaa) (w 0x102c128892d10ca 0x77441e889100bb 0x69411d800b1116 0xe241ef869505fa)) (q (w 0x134347866707ba 0x136030800d0016 0x17744c481d1056d 0x109c27683b880cf) (w 0x19c1a886d90ec6 0x117402e8311061a 0x101c205825110ca 0x20f4250888b1122)))) (q (q (q (w 0x2d4026823b05ea 0x19404a8564809b 0x38a40cd82a71eba 0x7e202ec00d0bf6) (w 0xc4418682a10db2 0x94410084b70966 0x22440bb82130ba6 0x1965708c4d1116)) (q (w 0x25b488983091689 0x1d5404780911076 0x944496867f0e9a 0xe241ef889108ba) (w 0x1a5434782fd0cce 0x341ee80650ace 0x176570805d107a 0x19bc0c587c7040d))) (q (q (w 0x83400b8865011e 0x24b42b980e3058a 0x30741ef889104a2 0x1cac38389e12226) (w 0x2d143d1879d0eae 0x17417a883d0942 0x70202ec2d90a6e 0x11dc445845d038a)) (q (w 0x444c07980f70812 0x174444816d0dbe 0x69402680610a6e 0x1bca026c00b0476) (w 0x225c0d3835505e2 0x176445889110ca 0x71a032c25b0555 0x1b844328897052e))))) (q (q (q (q (w 0x174428888b01de 0x123a026c23b009a 0x2194336888901d2 0x2192033c88b00bb) (w 0xc0c032409584da 0x134033809480cb 0x6e2026c00b0476 0x1eec0c8810b029e)) (q (w 0xf346ed85290f56 0x2c33a888d111e 0x6fc432812100cf 0x2561d785ff0d32) (w 0x225c1aa84f10271 0x25604a88650242 0x2cba02ec05d112d 0x1e3407284a1172a))) (q (q (w 0x1e6424888db0b12 0x16dc1ac883d0dfe 0x13c41aa81211c52 0x14fc0bb40b5801a) (w 0xd2025c5f50096 0x3843a0842101ca 0x20f40ec833d12f6 0xd54090888f0096)) (q (w 0x222405a823309e2 0x25b42204035801a 0x10140a1839501ca 0x13c44448117006a) (w 0x48402e83550202 0x2c026809510ca 0x17642c18282806b 0x12e2f88fb10c42)))) (q (q (q (w 0x17608e81191a89 0x222a04ac0fb01fd 0xd447da4035806a 0x15cc1fc80e70572) (w 0x12b43a68241107a 0x219444883c30a2a 0x96c0858552816b 0x16c29487ab0356)) (q (w 0x224444783cd0112 0x21940908675111a 0x14a40d540e18016 0x13405a80e081c7) (w 0xe3465940b5806a 0x1b5c3b18e2f111a 0x13b4029801101e6 0x7ac28a84ad0976))) (q (q (w 0x1e344328121091e 0x2d4444816d0f0a 0x1d3a05ac88b009a 0x225c1aa8c2906b2) (w 0x20f4448825108e6 0x21940ce80590482 0x38605a80350016 0x236c0e382bd1285)) (q (w 0x1d5c38386e1020e 0x7c3fc825b04ae 0x69c1aa908714b6 0x11cc4478891112e) (w 0x7e43282d900b2 0x123c2758473112d 0x219400f88890202 0x2d401a800b01c2))))))) (q (q (q (q (q (q (w 0x1a7480f8176803f 0x7e00f888a806b 0x48400884bb02a1 0x21944458515095a) (w 0x2d61d78595037e 0xd3c1a880511405 0x194521857b01e2 0x484008889110a2)) (q (w 0xf0c3a68515095a 0x222c05a80ef0dc2 0x2d600f804d10ca 0x1642398089112d) (w 0x407428a40e18242 0x222c43280e11112 0x7c00580b501c3 0x22240448066816b))) (q (q (w 0x5b436f812103ea 0x39e44588650bfe 0x223c03280e31485 0x224446889110a2) (w 0x19d409081f51112 0x5b436f83c30e9a 0x219444580ef0dc2 0x7c026800b01ce)) (q (w 0x7c00580e1016a 0x3425e8c2e803f 0x2d66fd8d1e809b 0xa9c03789a51726) (w 0x3842bf804c81c3 0x13600682a71b52 0x7427b865106f9 0x159c37383930106)))) (q (q (q (w 0x1d4c4ad89a713c2 0x170c379883d0e9e 0x13444b83551f2e 0x224413082a7111e) (w 0x16a40378176809b 0x19a429083f11862 0x111435486ab07ee 0xd5404d88970a16)) (q (w 0x1341e1874d0de6 0x7c005823b1122 0x552026c00d10ca 0x12f42a1408387e6) (w 0x16c2070c383070a 0x64c5ec838906e6 0xf540f38009033e 0x13f42418037079e))) (q (q (w 0xde2fb827700de 0x13ac285809b1311 0x128441e825108e6 0x225a071c15505ea) (w 0x8ec44880e30452 0x21940268037111e 0xde00f800b0cea 0x10e460e81050711)) (q (w 0x82026c3af1792 0x38e513910b0422 0x282a073c31f03bd 0x2194071888f0d7a) (w 0x3a641e80ef0e56 0x11bc505829100b9 0x225c0268355111e 0x91c086811d01d2))))) (q (q (q (q (w 0xebc09186ad02be 0x1cac0b686df10ca 0x2234121883d01de 0xbbc5c2404d8016) (w 0x223c4d28c150a52 0x1b407184bd183a 0xe0202ec83d10ca 0x88c52584bf0522)) (q (w 0x3a644b83551732 0x20f4026809100ba 0x219444683af0486 0x376c3dd83cd0fb2) (w 0x3b4091404d8016 0x19c0ac818c80bb 0x1a6403680e30942 0x17fc43283af0016))) (q (q (w 0x20f402e809101d2 0x7c02688890486 0x194c17b404d90ca 0x1084319828b0666) (w 0x48c0af80e514c2 0xf343ec816d0dbe 0x1dc0674067801a 0x2e04664844d0a16)) (q (w 0x1b60068177021a 0x25dc285807718d9 0x1b402d809b088a 0x39c432817302ee) (w 0x155432f80090016 0x16c08c8e5680db 0x1b444b83550686 0x223c294806701b2)))) (q (q (q (w 0x197c00480491942 0x219444683af043e 0xf6a024c5551122 0xd44157816f0056) (w 0x2440478311069e 0x20f402f8dc31fa6 0xf0c3a6801f0092 0xae026889110ca)) (q (w 0x1f6c21084a30585 0x5640c08cc9031a 0x1f64432810d1702 0x1260068699079a) (w 0x111428580b507e1 0x364024805b0136 0x19d4120888f0a52 0x1740738865111a))) (q (q (w 0xdc026802b1112 0x126006800b003e 0x395c04b80d903c1 0x95c08e811902b2) (w 0x2e641a180bd00b6 0x174024889706aa 0x22341e18797043e 0x1b840b6878510ca)) (q (w 0x2224026889101de 0x280a024c0370056 0x4ac2b685990536 0x170432381031682) (w 0x26c28586ab0d52 0x23c2f0834f06a2 0x9447e980a70122 0x2224024883d00be)))))) (q (q (q (q (q (w 0x1f2c02688910056 0x7c44688650786 0x904298402b806e 0x17e401a404989ba) (w 0x1360238008806b 0x14c414a8ccb1c8d 0x146428480fd009a 0x254271845f14d6)) (q (w 0x3411c8049022e 0x434309833a8093 0x994271828b0c8e 0xd3202dc00d0076) (w 0x116453580fd103a 0x19e006823908be 0x1b6533868b05f1 0x8e418583f319d1))) (q (q (w 0x55c2984077801a 0x19c07e82950012 0x19e03b809508be 0x764122804b111d) (w 0x25f43a6833d06de 0x12e43286ff1076 0x8c03e8fc30161 0x298424f80711cbe)) (q (w 0x5740af80e5010e 0x16944088e110096 0x225c1aa8067021a 0x21941218077107a) (w 0x3411c83b7022e 0xc2c1f98cd28047 0x4a2025c00d0472 0x58400486ff008e)))) (q (q (q (w 0x1ac407280fd09d6 0x340868b8108be 0xa54500852e808f 0x241458245107a) (w 0x3f419d836f0ae6 0x20ec068897d0e9a 0x2244023815f0dfe 0x11e432889706aa)) (q (w 0x219408680490cc5 0x10b2024c04b112e 0x1347fd80e51ff2 0x8e4039803514c2) (w 0xd60068087012a 0xa2c2758a1f072d 0x108c01d805b0c8e 0x225c11c8531210e))) (q (q (w 0x1b4138404d8096 0x3941458a610932 0x1b7c39e815d0676 0x20f42b984910e9a) (w 0x11c024804d006a 0x2244025889706aa 0x8e404a83b70046 0x8e00688650016)) (q (w 0x105c0bb831f0879 0x110c29881fd0906 0x2c121883d10ca 0x8845aa852c806b) (w 0x1a140ec81d70446 0xd545cc824b048e 0x7bc4088035112e 0x19d42ff8243107a))))) (q (q (q (q (w 0x1b7c077886505b2 0x22241e687ab02da 0x223400f802b0046 0x11ca011c00b006e) (w 0xa2c27a88290a16 0x3418586b5083a 0xbf423c809a806b 0xd441e8dc31fa6)) (q (w 0xd644888650016 0x240e78e73047d 0x37c434283fb0bf2 0x13ac7fc883d05fa) (w 0x41c447824504ae 0x8a45cc80bd1f2e 0x224401a889706aa 0x3bc3a686e10046))) (q (q (w 0x19d401588650786 0x3400582d9003e 0x7e01680608017 0xed2011c1ad0311) (w 0x1624445402b8142 0x121c05d8814806b 0x3ac015403791b6 0xd92015c865052e)) (q (w 0x14142a140478952 0xcb43588a6b0942 0x2e0402388890472 0x225400683db021a) (w 0xae00f802b01d6 0x23fc08c802305d1 0x7340bb4023852e 0x43ec0b18375014a)))) (q (q (q (w 0xbf400980231ade 0x23fc174804f1702 0xa5c075812307b6 0x14dc1e686db10ca) (w 0x940ae40498056 0x223c086803103b2 0x149c13b8a6b18ca 0xff404180e1050a)) (q (w 0x36a441e802d0472 0xd92012c00d10ca 0x94018c8891c5a 0x7c015804901d6) (w 0x3e9200fc02d10a2 0x27c14b86231e12 0x1cac1e686db03b2 0xb400f888f01de))) (q (q (w 0xae086862a804b 0x12607c84ab08c1 0x5b436f8b09021a 0x3c54272404d801a) (w 0x16e006850b2112 0x18612682491515 0xff4444804d013d 0xb4298883d004a)) (q (w 0x9a404e404d803e 0x215431b85150b6a 0x94447802d0166 0x4ca033c04d107a) (w 0x1232036c82d016e 0x22aa038c1d900c2 0x23c03888c70112 0x57c44480f505c2)))))))) (q (q (q (q (q (q (w 0x1b458483db0b6a 0x182036c16d0dbe 0x60c29a8fa50122 0x23dc08e882d02d2) (w 0x1cac1e686db03b2 0x6d4545407181de 0xd9c09e83a1090a 0x1d243ef84210412)) (q (w 0x3cd420d803b091a 0xa3417082dd011e 0x57c07880f50516 0x1c41ed85b5013a) (w 0x1b7c3c6806d0d32 0x19c1e1816d0fca 0x76400f853106d2 0x13441e8025111e))) (q (q (w 0x171c0ea860a804b 0x8c294862f1e5a 0x23fc17480130daa 0x1b6c10f80eb0246) (w 0x46408e83cd0fb2 0x1a0c0004013852e 0x191c22984330ef6 0x70c319862f0d2e)) (q (w 0x22d446383ef0a52 0x1eac36d82970026 0xf4c3dd83cd0fb2 0x46408e8121003e) (w 0x4e20383ea8003 0x41fe80491111 0x944478531005a 0x34086801f013e)))) (q (q (q (w 0xcd466a859e8003 0x1dc47ad86eb0852 0xf4c3dd83c30fe2 0x22c01b40238b86) (w 0x8c67280f50246 0x20b409985c30206 0x48408e800111ee 0xf0c3e58025111e)) (q (w 0x7c04f816d0dbe 0x229c04488ba8003 0x3d6c2ba80928047 0xde36786d70dd2) (w 0xdc02980510b3d 0x1f2c3cb85c30206 0x57c1e987bb0786 0x19c201dc16d0dbe))) (q (q (w 0xcaa000c09f0002 0x17ac0de85990836 0xfd448386471c4e 0x108405d84e50d52) (w 0x33242859089066e 0xb445a89d700b6 0x1eec1e187cb0a62 0x34086801f07a6)) (q (w 0x180434b80de8093 0x166c21481d507d2 0xe8c1e384eb0b42 0x114c68d84e909c6) (w 0x14a4319862f0842 0x1f643d586db052e 0x341e987bb079a 0xf8c29c815a809b))))) (q (q (q (q (w 0x1e4c2ba84370a02 0x1e5c6728e570efe 0x5b43c283c30f96 0x47408983d30f76) (w 0x1512033c1210232 0x61c1c782e9008a 0x1161e687ab0db6 0x118402284a300cd)) (q (w 0xff444480f9191e 0x5b436f802d009a 0x43408c811d0d32 0x106c1944045801a) (w 0x5d40b88e370b32 0xfd42f586471c4e 0xcdc21086a909ca 0x16c664850b2112))) (q (q (w 0xb402480451af2 0xf4c3dd821f0a62 0x116006810d003e 0x22bc1f1852908e5) (w 0xbf40818f950f22 0x1aac0de86470b82 0x24dc27584570d52 0x2ec40a84110aea)) (q (w 0x11447b882d0132 0x1f2c3cb81130242 0xf4c3dd83c30fca 0x43388699003e) (w 0x904012888f013e 0xa5c07585bc8003 0x441e83cd0db6 0x247a012c02d003e)))) (q (q (q (w 0x2244022c33700c2 0x48c04885bd111a 0x1b6c086811d0072 0x19c4077872b079a) (w 0x48401688988093 0xba40488044809b 0x20b44fb804d0246 0xb4090811d11ee)) (q (w 0x3bc39583cd0db6 0x940248671003e 0x7c000883d005a 0x9625a81e88003) (w 0x34ec000c001013d 0x16c45d4045801a 0x27dc0c189d702f6 0xa5c08681211f4a))) (q (q (w 0x1b6c0ec802d0c46 0x1eec077872b079a 0x229a024c01f07a6 0x4340ac80390a6a) (w 0x11741fe80308073 0x1240908039005a 0xd9a01cc01f03b2 0x82444580630112)) (q (w 0x3dec24683fd0e8a 0xa341708889011e 0x2741ed8b0902be 0x1b7c02480390b6a) (w 0x14c4016836902da 0x27c41e81d9003e 0x4583888f008a 0x3c43bc4001801a)))))) (q (q (q (q (q (w 0x9a00fc0f901ea 0x1b6c09182e90122 0x2440a94027879a 0x68201cc04f0306) (w 0x12bc02a82030daa 0x3c407a81590a6a 0x60008864808b 0x1cec0ae803902c1)) (q (w 0x94c1c540398e0e 0x1360d382308093 0x223444a8a531ac9 0x16e00684e8809f) (w 0x299a030c00d0931 0x341fb4063801a 0x1b60068cd880cf 0x2982038c00d1bb9))) (q (q (w 0x347194073801a 0x1f600689f280ef 0x151a045c00d0869 0x3405c4093801a) (w 0x25e0068522812b 0x332204cc00d0a55 0x345f4409b801a 0x27e0068aa0813b)) (q (w 0x278a052c00d01a9 0x3450840a7801a 0x2d600680dc8167 0xad205bc00d08d9) (w 0x9ac41e400d801a 0x2ee2fc883c8173 0x20f205ec1f31079 0x87c0fd40cf8332)))) (q (q (q (w 0x3560f8883c81a3 0x20f206eccdb1079 0x36d441e40e19b6e 0x39e781883c81c7) (w 0x144a074c21f1e25 0x2db441e40ed843e 0x3ee623883c81ef 0x72a07fc21f1d2d)) (q (w 0x99c41e4101843e 0x28e10f80a2820b 0x20f2083c9b71079 0x12c02c41138ce6) (w 0x443b411788e6 0xf0c3a68b3c8233 0xc1416a8454823b 0x443b83c30e9a))) (q (q (w 0xd8418d412190ca 0x1f2c18d41298b86 0x3f4c1e182ff06c2 0x4ae83c82511b86) (w 0x4ce0e98247123d 0x2c4c0dd8c1d0759 0x40407480a30bc6 0x28e2bc85f30aba)) (q (w 0x11ca074c2c50251 0x48442841019b26 0x48400581188243 0x1ae444b40018002) (w 0xcbc000400b9052 0x413d800e8233 0x3fec31e88908243 0x49c13983770172))))) (q (w 0x157c6e740b98002 0x103c1a28d130253 0x1aaa05cc0010172 0x73c30585c10a22) (w 0x322a09cc88f111a 0x2f6c285809b0b5a 0x26e000812d001a 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,186),(5,16912711768),(6,1139531115805499549),(7,139102583791803),(9,63140865398124028405534711678618968136),(11,1950094376000937998),(14,111230473644551594700505136),(15,324298209524637706),(16,139104396075184),(17,9298194960925105897498),(18,8121098313),(19,284758549830665695489943715862),(20,2957639),(21,14362787995),(22,1581239),(24,14698594326),(25,1121499123901980838),(26,193528677245016),(27,7139717699650020276733525065023494),(28,130870426294835065087451158),(29,309519165923816309824942129158),(30,16644489332),(31,16913465562),(32,1139547061005746291),(33,1121499123834839191),(34,32040334510305875408936983),(35,120404644126742),(36,4612194984015260147729),(37,9335174024062784168050),(38,1585405623944298583),(39,111834936590385507417808946),(43,58830448975883),(44,121510666362994),(45,120410617757850),(46,712718),(47,62126769430542),(48,118761685926038),(49,118211594215559),(50,1441214007528054825),(51,8117553798412569755763),(52,747788327763868571996120236046),(53,1490967),(54,972895730300936330),(55,1121523315976364201),(56,972895731106365586),(57,1035946125889290374),(58,981901281160552563),(59,1049465171511795922),(60,1017931725836279922),(61,2767218786535970299910),(62,1053962723422060682),(63,1121499123834781831),(64,792727004046802990),(65,9335174024612539981938),(68,118205889339418),(69,9298262513267900473459),(73,1117010919316668566),(74,126456119214201),(75,981902925864427635),(76,69521278376613707965841523),(77,1139547059864821917),(78,972895731106365619),(79,8855486620552029077654),(80,16643465271),(81,76473745654668521614262319),(82,1053962721878532243),(83,128657558823059),(84,1139542662825025650),(85,1949911),(86,136352395329696),(87,157788307914781),(89,9298145413631751454874),(90,12550856818),(91,9187446939189165613191),(92,626472622134709629916264947758),(93,16040943662),(94,129205167022126),(101,626472924366146531271154008233),(102,66497819980831275630149747),(103,100616522227758),(104,1053936882281431087),(106,102815813951534),(107,1121502422168338478),(108,517972787932028935),(109,9335174029558597247157),(110,102814673100846),(111,886396504000112936418603008072),(112,8670987648018592907310),(113,968374537145081902),(115,102815948234798),(116,61147023404446352143336132103339712560),(118,8486470650642897723439),(119,432),(123,842273745968087086),(125,6899911046514189877294),(127,1053945129088679983),(128,76473745551076383328977010),(129,1657386792527913033),(130,9298240006267967332398),(131,842267148361449518),(132,111234531356220838533414989),(133,1612345298024603689),(136,224852074258438),(137,6383339152709354840110),(139,1139547610359193714),(140,59),(142,62126769496111),(144,139104194404466),(145,180238),(146,11806974655895244832814),(147,102815948431406),(148,626470204061475276895525421171),(149,37783101313562659279790127),(153,91277847448042775972798509),(154,1085496717980836020),(155,1072090531616993042837090254854),(156,9335169522662917890163),(157,68727262249052),(159,37783396267782814931476486),(162,138555109056627),(163,8892172917275247042606),(164,986391135013634187),(165,139104932995265),(166,8634112154473641828406),(179,4464630029828544454721),(181,111234457600773039487164461),(182,428),(183,222104838832168),(185,9335174029561080242357),(190,1139547611097399479),(191,13208413748962376736809),(198,5906292758),(199,15053083657681976754216),(202,2619644833946293886986),(206,1753179),(209,986406525491798130),(211,16913219677),(215,891425031574052344718489616454),(216,7464233779847732975262144062267449),(217,563016481593196636),(228,869293696007659535),(242,12214534231),(250,157242377297946),(255,224307956097105),(263,34456525915544701768908806),(266,139104395567159),(269,58337349314986192985776143),(283,70730646814484620961644594),(284,120410953375858),(285,1974503),(295,1974318),(304,1925351),(305,1974507),(311,2454461274771610029127131088437254),(314,1855549574513958929),(316,842271545871089778),(319,9335169528161147633857),(323,8634112159971199967296),(329,307043890308155370335036063782),(330,1017933926738837618),(335,1892464),(339,15705333875),(341,175926222979120),(344,819754100241612915),(345,102816350888050),(356,139102986526891),(358,136355549855927),(361,1925166),(365,4126125166683064173642484422395012804478689324),(373,238),(389,139104933027954),(395,299612924567086856134644342824),(397,7464223873909382567510261274902572),(400,139104664330354),(403,1499200),(412,109414686451030577359183970),(425,1892398),(429,1693419988130136120),(438,1693419988130267224),(439,175926223011888),(440,1693419988130267192),(445,134704335839346),(451,1657386792527921232),(457,1711436585663037500),(467,113652235457531251960594505),(471,15436898419),(472,134704738541683),(473,753752),(474,30790016974870),(480,1139534964968824946),(481,413),(486,420),(488,1139544862251368625),(491,424),(493,213014),(501,7707625170669437038695704552898632),(511,2031708),(512,1017933926738862194),(518,517972787932479526),(519,842273197487636595),(524,63779392733266),(525,1139547610090455154),(527,986407080079450226),(529,1099002568590942322),(532,753744),(534,50582903799830),(535,1139547061341233267),(541,76473708756678420748140659),(546,139104932815061),(547,121510397894811),(559,986406526230118514),(561,1085498914386649202),(563,76472712537912401219207283),(564,1062978718233084019),(568,4362567728),(569,139104932823154),(582,26391433527334),(587,50033684881430),(594,1824024375511933004),(599,463901001410535438),(608,1121499123834757255),(610,131953610063895),(613,1135012669683376192),(614,111832242766699426004688923),(616,842273197957398643),(620,1139543209829310579),(622,1139547610090717298),(639,8389263389),(651,15972843606),(665,8670893063630325391475),(666,463901001343385614),(678,563013732679901276),(679,9187555036026388283559),(681,4362534960),(688,1135041810433212531),(693,139103993290957),(708,193522435842136),(709,58830449360938),(713,111834272426527470155358258),(715,981904029939548275),(716,63779392602162),(735,102816485163122),(744,33853944816841031007174696),(749,950359589014364275),(752,226506979254320),(766,8634062633022300176498),(773,517973337956999210),(774,1053968764360294442),(778,8120926288),(780,108203325485551235583762470),(782,7261682063566002567025611843829807),(786,1777756),(796,517972787999858726),(800,47834259308566),(801,4612203994514123972650),(802,139104597409885),(811,1121499123834855559),(812,1824115085355114518),(818,450574),(822,1139547609553887346),(824,450586),(847,986406529451647123),(855,11437499269896189689875),(859,8338914727844826472562),(870,13651153631026661179442),(871,218254266155014),(874,222652312666118),(875,224851335921670),(877,3449143),(879,3514655),(882,1139547611097555148),(883,14020660535082456154172),(899,3547423),(900,216057524879400),(908,3186987),(917,3547439),(918,3186995),(925,3547447),(929,563016481593065532),(939,3547457),(940,3219787),(944,222656742391880),(945,224306009833544),(946,3318099),(958,8389353552),(960,131954280636463),(962,3514711),(966,3514715),(981,3449191),(982,3481959),(990,3481963),(1002,1121502421430018193),(1004,3449203),(1011,100616656707630),(1101,138550679928855),(1102,12885893177),(1127,136902150979729),(1146,13872496542763753201752),(1160,136352328237113),(1167,11142297321521979711530),(1174,1441214007528063023),(1178,19646963250823611354791942),(1186,11437526296992653131814),(1189,1080995317913796655),(1209,891425033308082321392344514600),(1221,3481903),(1235,3416445),(1269,19194306586),(1277,102816753819802),(1281,1918659564040838266886),(1282,32340684347767820887670790),(1292,13208332681418425950255),(1320,16106790929),(1329,13577348635934797389872),(1335,134704738697353),(1344,9187577558973267247304),(1351,12765664863547799822362),(1363,136905573990569),(1390,17531121683048928624328710),(1412,157236001693722),(1414,13208413754460270772294),(1436,13356577748428912345130),(1445,132504104632497),(1451,1842040971433844776),(1459,28110587807869520008265734),(1460,563012083009585200),(1463,17531416866987303042629638),(1479,1666430276203339874),(1492,16644776141),(1494,66524816007216),(1507,16979435613),(1510,106114953125934),(1550,136903762043084),(1560,139103993299117),(1561,139104932823221),(1566,17531343052985563827470346),(1585,19193585690),(1596,100065692762251),(1601,9335174029561080512725),(1607,157236001693710),(1612,9150638968851158327395),(1613,132503030800430),(1618,307042983687456023622700843014),(1626,121510666264714),(1627,1396163716999208998),(1651,1441220608355999797),(1653,1747432393037717551),(1656,1819489987075645487),(1657,120409073991837),(1678,563013732679901244),(1698,31131758528153741401669642),(1702,157236270129181),(1719,9664061455),(1727,842273747645841542),(1728,136902151151792),(1759,138553096110173),(1761,62126769504303),(1766,101712409403439),(1767,1139544862251368620),(1780,14362787863),(1789,1139547611030438069),(1790,111225640025577860217970735),(1791,1139540460647653546),(1796,139104932954293),(1800,132505379938449),(1823,106114953076896),(1841,13208386729564038815782),(1852,11142342363015744405542),(1871,139104395952301),(1877,842273747646120104),(1924,126456051392551),(1932,16175194158),(1933,9150620988537844391975),(1938,6125438744705404038538038238920710),(1946,222654258888719),(1981,213858702778378),(1994,13872496542763753201720),(1996,891425031574052344718489354278),(2010,1918673077040220094479),(2017,132503232192657),(2025,62126769537071),(2027,1010267275345448851108805279782),(2036,1071953479478657070),(2044,16912711773),(2045,16107307089),(2061,12214345785),(2101,4612104892779514535976),(2108,544997681681326127),(2129,108203104088588605979025455),(2133,1139544862251368629),(2161,138554573144173)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2541410 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x134209cc2d30271 0x4f600085c11bfe 0x298c12d8911062d 0x15a4084813d070e) (w 0xf5c3de83c30f96 0x224444a888d0a52 0x2e409c888f10ee 0x14a459c40b985a6)) (q (w 0x42644683d70f7a 0x4f60e78139911e 0x2b720a1ccf30001 0x57c09180bf00ae) (w 0x9141018081010e 0x2c3400e81790036 0x1f2c29485690c32 0x1eb407787070786))) (q (q (w 0x424446811907ae 0x4f444788951122 0x35a00dc2d30172 0x223200ec00101b6) (w 0x73c043c8970c86 0x223c093801d1122 0x2e6000801b05a6 0x76000840f0039)) (q (w 0xda06bc3490001 0xde008885101e2 0x40c20584ff105d 0x21c02885c3006e) (w 0x13141e187cb0f2e 0x4340af83db1136 0x2e40a1801d01ae 0xb4c0778707111e)))) (q (q (q (w 0xa8c000401d8036 0x2e61548000806f 0x206dc1ed0001 0x2f4000410983ee) (w 0x4f613c8000817b 0x2098c1310001 0x4b4000412f825e 0x53e1a08000825b)) (q (w 0x20a8c3450001 0xd1c00041538696 0x55e08c81e282ab 0x20adc1190539) (w 0x3540004127824e 0x586159800081ab 0x20b4c9fb0001 0x46456e40dd81ba))) (q (q (w 0x386070800082e3 0x30f20bdceab0001 0x39c00041818232 0x61e08c820e81cf) (w 0x2076c0ed0001 0x14cc00040f781ee 0x3ee07d80008313 0x20c5c4d10001)) (q (w 0x3fc00040a5814a 0x29e053800081ff 0x20c8c4630001 0x2d40004125824a) (w 0x64e2608000816b 0x2019c0330001 0x1e400040438086 0x65e2df800080f3))))) (q (q (q (q (w 0x20ccc11916dd 0x51c0004105820a 0x3e0078000828f 0x20cdc3390001) (w 0x3340004107820e 0x67e32b8000819b 0x20d0cd7f0001 0x1a7c000407f80fe)) (q (w 0x360068000834b 0x209bc119026d 0x46402240018292 0xe608c8038808b) (w 0xb2208cc2d3111d 0x119a006c00d0a16 0x4341ed86ab01ca 0x38240d282b102aa))) (q (q (w 0x5bc17f85528293 0x1d8443b88510c0a 0x13ac25384a30852 0x524444806703ca) (w 0xf1c70481770352 0x162c2e085c50b8e 0x22340e785290c16 0x111408c8127003a)) (q (w 0x224200ec8910036 0x73c08c801d010e 0x19e0868670803b 0x18ca043c85101ae) (w 0x3c406080c3029a 0x52602881708233 0x17f200ec01d010d 0x2252043c295029e)))) (q (q (q (w 0x222442880f9008e 0x14c406a8087008f 0x373a0a6c2d3003a 0x14f4446414f8616) (w 0x5409b888f0336 0x10843208891112e 0x2c24647810d00fa 0x1ef4077870701f2)) (q (w 0x21c444885107ae 0x14c4093814f01aa 0x5600e82d3029a 0xbf44888bcd06ed) (w 0x1f9444688951f2a 0x21e32383c300fb 0x224421184010096 0x111c06b404b8a62))) (q (q (w 0x12c02384dd08e6 0x5400e82d30a62 0x17f463c845e808f 0x356250800a8097) (w 0x4b4098813d083e 0x14c435b82950096 0x76023801d05a6 0x5400e802b01ad)) (q (w 0x27aa00ec2cd002b 0xca015c0ef0e0e 0x3da023c31f0fce 0x49c03f8107025e) (w 0x544025c015003a 0xaac35584ca81ef 0x20427582450432 0xbf47fd802b0852)))))) (q (q (q (q (q (w 0x68407d80cf0226 0x1d3406b810d0262 0x12c0a1802d0786 0x11c07b817b0086) (w 0x561278015003a 0x10ea00ecc991171 0x55409381070172 0x5406e83af01c2)) (q (w 0x1b42cb80628057 0x1404b8fe9005e 0xac0028128805f 0xebc0708155024e) (w 0xfc06b801501ba 0x21c448402b802a 0x49c05e81971b9e 0x5401f80d70056))) (q (q (w 0x185432386448057 0x1f94301860506e2 0x2eb418385c10786 0x21dc4888124807f) (w 0x2ec09080ef0eae 0x12c02685168097 0x6c00a83c30f2e 0x2a403e404b8176)) (q (w 0x191c448804b0786 0x5400780590d52 0x1ec2cf401b8036 0xf5c3de803f01e2) (w 0xfe00883c304ea 0x3c401f82570291 0x57c4288011175a 0x21dc077870707b6)))) (q (q (q (w 0x6c44a8891111e 0x46015810d0096 0x3d4078803b112d 0x2224011888f07b6) (w 0x22440088851009a 0x5402583c30f2e 0x162a008c02b021a 0x223c2948155099a)) (q (w 0x22340e783cd0fb2 0x6e169888b01ae 0x6c011c06b02b9 0x40200dc0ef0e0e) (w 0x106c26e81610cda 0x4416985310036 0x320c03a401b802a 0x434011402b80c2))) (q (q (w 0x6e00d80ef0e0e 0x3dec00f87b1035d 0x6042b680de803f 0x14a410282cb0c9e) (w 0x438c44786e70276 0xebc0828407111a 0xf5c3d683c30fe2 0x8e08f84f10efa)) (q (w 0xee23a80891122 0x46c08f81950901 0x7d421580f9191e 0xeac09c803b1112) (w 0xd4445877d14a2 0x1c1c3cb8785112e 0x3bc1e1816d10a2 0xfaa01ac3af020a))))) (q (q (q (q (w 0x13c41d5840721c6 0x222c44b85890efa 0x1fc43cb86751122 0x6c01a82d30786) (w 0x461278011002a 0x21dc44484a902cd 0x326c0bd401b9116 0xc78c80e3005e)) (q (w 0xb404a801b028e 0x4400a82cd112a 0x54a00dc011016a 0xd60e7802f821a) (w 0xee093807f020d 0x394021802f07b5 0xac1d883d0805f 0x25c07d80d70102))) (q (q (w 0xbc04c8003019e 0x5da015c2d30076 0x5cc015803f81ce 0xa2c2c9402b808e) (w 0xec1e687d902a2 0x5cc1698047007e 0x40c011402b8056 0x225c87181390112)) (q (w 0x222c1e187cb08ea 0xd45474023911a 0x164c0d381390516 0x222c3c687d91112) (w 0xac0b683cd0046 0x6c16980151122 0x4405a824f0022 0x560b483768023)))) (q (q (q (w 0x55200dc0eb0769 0x73c06b40238516 0x461a980108057 0xf5c4c58d6f00d1) (w 0x34c0028072806b 0x55400782b10bb6 0xee0b18e3e800b 0xd201fcff907fd)) (q (w 0x4401f81cf0076 0x12ac0c6403b800a 0x2ac01fc8891bd2 0xe0c06a8a808087) (w 0x11e02d80b30ac2 0x2a9c34a856100ed 0x11c01f8dbf0c4a 0xd43ea80430b66))) (q (q (w 0x4406d81770646 0x4e401d8005039e 0x160c581cf000a 0x262c4488f091cf1) (w 0x57a01ac87707ae 0x21da01dc123008a 0x2144008811d000a 0xbfc17140059122)) (q (w 0x1c068403f851e 0x13645a582b10042 0x12003c0d702aa 0x193411b402184c6) (w 0x46407a8a05051e 0x15c42068293004e 0x213c43f861d0306 0xf5c3d6887d110a))))))) (q (q (q (q (q (q (w 0x1992021c3cd0fb2 0x4478d8bad044a 0x251414c8f34808b 0x1032023c8bf19e2) (w 0x247c023804b8526 0xfc1eb898b0a6a 0x2812023c3cd0db6 0xec08c80f50496)) (q (w 0x5b436f8123095e 0xf3436d803f0fb2 0x81400e82da809b 0x88c2a98471175a) (w 0x1eb42ff8047009a 0x761e687d907ae 0x3d45028f35045d 0x6a4173829919e2))) (q (q (w 0x5dc1838945175a 0xfc00e88b91166 0x262c34c8215008a 0x441e686db07ae) (w 0x182c2e08040808b 0x89c11080168083 0x10c0228850808f 0x1400386990042)) (q (w 0x4d437240458022 0x3e647bd87b080b7 0xa4c0d4802703b6 0x60c10a8a1902ee) (w 0x21f4427887f050e 0xf5c3d686990bfe 0x60c025888e804f 0x14a409982da80c3)))) (q (q (q (w 0x134111888f0aa6 0x19d42ff818300c2 0x1f641eb87ad1316 0x13634c888d079a) (w 0x162c0c283e51949 0xf5c4c5822f0c16 0x9c026885080c3 0x1c022867500b6)) (q (w 0x1e00283af0022 0x9e0b686df0075 0x2eb46758f7b05cd 0x1b6c43b8911007e) (w 0xb8a01dc08f079a 0x5ba01fc28f0602 0x74c29486d502fe 0x9c08c80f503b6))) (q (q (w 0xf5c3d681230a6a 0x1b6c0c1803f0fb2 0x82c7da4045879a 0x5fc502860b091a) (w 0x223c02785290532 0x1eb401f80450122 0xf343ec86db07ae 0x3f5a01fc0110306)) (q (w 0x3d40da81db0dae 0x48c25785350232 0x60c2a083cd0fb2 0x2252022c3d70f5a) (w 0x280a01fc88d007e 0x162c06c85cb00a6 0x2d9a026c5350c16 0xafc3a1839307da))))) (q (q (q (q (w 0x1032027c0c90332 0x15c02781850032 0x5b436f812302be 0xf343ec862f0fe2) (w 0x1f941eb87ad074e 0xfc428404f8786 0xba2010c0070042 0x2ac44480f90046)) (q (w 0x8e1e686db0306 0xea41c881b7196d 0x60c50c85411f32 0x442f8802280a7) (w 0x112011c005111a 0x132013c0270a52 0x31415e810b140a 0x7c1ed82e705d2))) (q (q (w 0x14a4851840d0752 0x244047888f112e 0x19d42ff8183004e 0xf3436d83d70f5a) (w 0x1c011888d0022 0x63a002c0050042 0x641d481b50dae 0x1e2068639045a)) (q (w 0x8aa002c00510a1 0xddc12283790436 0x1406b8169039e 0x7e00883d71316) (w 0x4406b81cf0069 0xb44855401f803e 0x1232010c17501fe 0x98c00f40238306)))) (q (q (q (w 0x11607886ae806b 0x21fa026c27d1b01 0x55c026820506de 0x1edc02985291032) (w 0x1b3c36b871b0ed2 0x17fc0228091011a 0x12bc02886750306 0xf0c3a680050046)) (q (w 0xf3436d83d70f5a 0xd401f8011111a 0x24d443b404d803e 0x1140138091011e) (w 0xf3436d85ff0576 0x1341228d810306 0x7c002803f0cea 0xfe008888d006a))) (q (q (w 0x8a00ec01d0085 0x88c30640238056 0x19d470480270b82 0x5400e85ff0022) (w 0xfc34c8023048a 0x7c002888d0306 0x19c4288011006a 0xb7c792400590a2)) (q (w 0x24b47e9806505fe 0x3c443b88910f02 0xf0c3a6809107b6 0x5ba00ac0ef0e56) (w 0x20a200ec7b502d6 0x43c44580d7001a 0xbfc00e8f350cb2 0x24b483c8fd300ca)))))) (q (q (q (q (q (w 0x1f2c3a688771122 0x43407787070786 0x1429b801502b2 0x8945d6400d8022) (w 0x5643b88950076 0x14008800d0146 0x4340aa400d854e 0x3ac172815d0516)) (q (w 0x1cec0e4837705fa 0x17cc07780210e0e 0x14008800d05d6 0xa2c07f400d8cca) (w 0x9840068850803b 0x984002400d800a 0x4440ff84fe803f 0x58c414800b18c6))) (q (q (w 0x438c0958877119e 0x35bc0488891112e 0x3400285370cca 0x7c008816d0dbe) (w 0x20a40b180cc8017 0x446b7810d0282 0xe4c00a867109d6 0x6cc1e187f1028a)) (q (w 0x199444b889521c6 0x4400f800d0016 0x1642880050476 0x50a005c02d1139) (w 0x2c44a400d8136 0x4c408480d68017 0x418f80ca802b 0x307464180b70012)))) (q (q (q (w 0x600880ed0ad6 0x30c42ef8cb508d1 0x3b4004807f01b6 0x4240178098803f) (w 0x3b4000801f0006 0x600282610022 0x1a3c60e83cf0311 0x1fc07e808b013e)) (q (w 0x540048193033e 0x1a42001c01101da 0x3f4045809f1b9a 0xba00ac193033e) (w 0x5404c80090212 0x443b80ed0006 0x44002802d04c2 0x6c444a40019122))) (q (q (w 0x370c7e987cb111a 0x416640038786 0x12000c00504c2 0xc4484009864e) (w 0x24b2001c6990012 0x2e07787570016 0x43436780f307b5 0x8140ab80d70e36)) (q (w 0x23c048848d039e 0xcc444805f02f2 0x370c7e9825105fa 0x1400488910b2a) (w 0x4200ac0010022 0x5413085950006 0xc4c252816e8007 0x154c47a85cd0b9e))))) (q (q (q (q (w 0x22240a28dfd19ce 0x225c3c08891112a 0x1f2c3f28877111a 0xc07783c30eae) (w 0x140168001002a 0xc6a000c2610022 0x128410083b3178e 0xcc6fd854f02ee)) (q (w 0x3f4c3e582fd058a 0x1bc29b83c31b86 0xa9c33a82eb1296 0x14000832704a2) (w 0x14193800b0022 0x3a2001c8910022 0xf0c6e18fd30f96 0x225c43b8781111e))) (q (q (w 0x44002802d0a6e 0x2e33a80030002 0x2d5c2a6864f0ec5 0x1eac205810b20d6) (w 0x3f4c5b485290bc2 0x223c1e183cd1b86 0x21dc128888d112e 0x44002802d0016)) (q (w 0x41aa005c0030002 0x3f4c012854d0626 0x22540a2888f1b86 0x2c0168877112e) (w 0xc0008011000a 0x13c20c40019122 0x2e11d80008007 0x1a44323801d0c5d)))) (q (q (q (w 0x30cc0bb831f0b0a 0x1f641d984eb1d3e 0x223c1e684a10a52 0x14131817d111a) (w 0x5600580110002 0x3e641d480290721 0x244112840d1cc6 0x19445c7401d8a52)) (q (w 0x1c0bc8d4505f6 0x57c07280bf00ae 0x91c125801d0246 0x1cac0b686df0a52) (w 0xf343ec87ab01de 0xcc3d98972800f 0xd7417e810b0e12 0x19d4238855306c2))) (q (q (w 0x1eca00ec3cd0f56 0x3e642e483cb0eb2 0x88c112860b0b16 0x11d40ce805d011e) (w 0x1eac00e824b000e 0x223c44b83cd0a52 0x19d42ff8327111a 0x44005801504c6)) (q (w 0x8ba003c001000a 0x314366401582ae 0x48c048813f018e 0x761e687d907b6) (w 0x7e06080c30b31 0x2010c091027d 0x9bc317402384c6 0x54c206828b0032)))))))) (q (q (q (q (q (w 0x92c03081cf0442 0x43405f8057048e 0x3bc091815f002e 0xf343ec816d0dbe) (w 0x89402540198a52 0x11c73140258446 0xdc31780410cee 0x154c21780ff0516)) (q (w 0x223c2948019004a 0x1f644468895112e 0x8c07783cd0f56 0x4400085ff000a) (w 0x6600480070016 0xdfc22885d10365 0x1cb40ad86cd0866 0x92c6788ceb0eca))) (q (q (w 0x1d5c6738017048e 0x351438c80148047 0x1cac00b824719d6 0x11dc29d836c802b) (w 0x8bc0ad86cd0c5e 0x47c02a872d0046 0x57c00b801519d6 0x1f94395816d0dbe)) (q (w 0x339c1e687d90786 0x7400f80ef0eae 0x542948002802b 0x7c01040038c92) (w 0x22540a28003003a 0x2400c8699111a 0xb6400880070016 0x600085ff000a)))) (q (q (q (w 0xe40774003816a 0x214444680eb000b 0x406c6e1829e800f 0x20a004c8770022) (w 0x29463c400b8002 0x1a00ac45f0bfa 0x24003c0110002 0x16002888c8013)) (q (w 0x108a001c0030011 0x3c09086a70b46 0x24c07280388013 0x2144004888d0642) (w 0x45c07780110472 0x48401685f7001e 0x2252004c0030002 0x274250888d11ea))) (q (q (w 0x169c323815106f6 0x2402c86ab0d52 0x224408b83c30fca 0x3c01682630bee) (w 0x2600180010242 0x4239800b00b1 0x9fc323803c8017 0x48401685f30016)) (q (w 0x24001800f0002 0x2140d180b08017 0x4f47088ba914de 0x59403882151f86) (w 0x214421182950262 0xb400a800d0472 0x2b400783c100f2 0xc09081910296))))) (q (q (q (q (w 0xd6c42f400d8002 0x27417e84a10036 0x3fc1bb828b06f6 0x3a7c3f286110c8e) (w 0x1641e186ab0d52 0x252c298814b001a 0x3c01680110016 0x2400180010242)) (q (w 0x4400080048013 0x21440758261000b 0x12005c003005a 0x1284057400581d6) (w 0x4b4038815d1052 0x540538239021a 0x2c001802d0002 0x4a006c009112e))) (q (q (w 0x1bfc25b842d134e 0x20a46a68497022a 0x12440888cf02c6 0x4008888b034e) (w 0x3e44b80eb0cea 0xc007800d0061 0x2c004888f01d6 0x2c00490e31122)) (q (w 0xb442882eb0be6 0xb442880050006 0xafc68e40058006 0x24404781870caa) (w 0x22441da812307b6 0x2254050888f112e 0x44005800901d6 0x2144000823b000a)))) (w 0xb40038003005a 0x6 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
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
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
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
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h16 h31 h39 h55 h59 h61 h76 h79 h94 h95 h97 h103 h112 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u12 := (R (R (R Z3928 u39 39) u76 76) u103 103)
  have u17 := (R (R Z3993 u39 39) u103 103)
  have u81 := (R (R Z3994 u39 39) u103 103)
  have u33 := (R (R Z4079 u39 39) u103 103)
  have u48 := (R (R (R Z4105 u39 39) u103 103) u112 112)
  have u50 := (R (R Z4106 u39 39) u103 103)
  have u114 := (R (R Z4107 u39 39) u103 103)
  have u47 := (R u63 (R u48 (R u15 Z2392 15) 48) 63)
  have good : Claims4 f s2541410 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3883,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1076,(R u98 Z1950 98),Z2871⟩,⟨⟨Z293,Z4075,Z293,Z293⟩,Z1230,(R (R Z2196 u47 47) u59 59),(R Z3094 u59 59)⟩,⟨(R (R Z560 u76 76) u79 79),Z1398,Z2354,Z3463⟩,⟨Z934,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2682,Z3716⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3917,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1130,Z2064,(R Z2910 u128 128)⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4121,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,(R Z1260 u17 17),Z2223,(R Z3201 u61 61)⟩,⟨(R u15 Z634 15),Z1433,(R u48 (R (R Z2458 u16 16) u47 47) 48),Z3536⟩,⟨(R Z964 u81 81),(R (R Z1798 u97 97) u103 103),(R (R Z2726 u55 55) u61 61),Z3763⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u76 76),Z4024,(R (R Z188 u66 66) u76 76),(R (R Z188 u66 66) u76 76)⟩,(R Z1180 u95 95),Z2103,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u1 Z420 1),Z4161,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u18 Z1296 18),(R (R Z2272 u76 76) u112 112),(R u63 (R u48 Z3270 48) 63)⟩,⟨Z681,Z1490,(R (R Z2616 u55 55) u59 59),Z3595⟩,⟨(R u82 Z1007 82),(R u98 Z1840 98),Z2753,Z3810⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4049,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1211,(R u98 Z2145 98),Z2995⟩,⟨(R (R Z507 u66 66) u76 76),Z1355,(R Z2323 u125 125),Z3339⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),Z1515,(R Z2644 u123 123),Z3639⟩,⟨(R Z1046 u17 17),(R u34 Z1906 34),Z2789,Z3849⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3900,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u18 Z1087 18),(R u48 Z2026 48),(R Z2880 u55 55)⟩,⟨⟨(R u15 Z302 15),(R (R Z4103 u39 39) u103 103),(R u15 Z302 15),(R u15 Z302 15)⟩,Z1234,Z2201,Z3112⟩,⟨(R (R u12 Z588 12) u16 16),Z1403,Z2364,Z3488⟩,⟨(R Z940 u17 17),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2693,Z3735⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z3949 u39 39) u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1151 u31 31) u55 55),Z2074,Z2922⟩,⟨⟨Z388,Z4128,Z388,Z388⟩,Z1267,(R u48 Z2229 48),(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨Z652,(R Z1444 u76 76),Z2499,Z3542⟩,⟨Z970,(R u34 Z1802 34),Z2732,Z3774⟩⟩,⟨⟨⟨Z194,Z4032,Z194,Z194⟩,Z1186,(R Z2114 u97 97),Z2966⟩,⟨⟨(R u1 Z426 1),Z4165,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u18 Z1305 18),Z2283,(R u63 (R u48 Z3274 48) 63)⟩,⟨Z706,(R (R (R Z1497 u94 94) u95 95) u125 125),Z2623,Z3603⟩,⟨(R u82 Z1011 82),Z1872,Z2761,Z3823⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4055,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1215,(R u98 Z2154 98),Z3004⟩,⟨(R u15 (R u12 Z517 12) 15),(R (R Z1367 u31 31) u59 59),(R Z2328 u125 125),Z3385⟩,⟨(R (R (R Z828 u76 76) u79 79) u112 112),Z1606,Z2652,Z3651⟩,⟨Z1053,(R u34 Z1917 34),Z2799,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R (R Z3906 u39 39) u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1103 82),(R u48 Z2031 48),Z2889⟩,⟨⟨(R u15 Z317 15),(R (R Z4110 u39 39) u103 103),(R u15 Z317 15),(R u15 Z317 15)⟩,Z1242,Z2209,(R (R Z3119 u123 123) u128 128)⟩,⟨(R u15 Z620 15),(R u12 Z1411 12),(R Z2376 u112 112),Z3495⟩,⟨Z950,(R (R Z1768 u33 33) u39 39),(R Z2697 u114 114),Z3745⟩⟩,⟨⟨⟨Z139,Z3956,Z139,Z139⟩,Z1156,Z2083,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z402,Z4132,Z402,Z402⟩,Z1277,(R u48 Z2235 48),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨Z664,Z1452,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3560⟩,⟨(R u18 Z981 18),(R u98 Z1826 98),Z2739,Z3793⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4038 u39 39) u103 103),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1191,(R u34 Z2122 34),Z2972⟩,⟨(R u65 Z443 65),(R u82 Z1323 82),(R (R Z2299 u47 47) u61 61),Z3323⟩,⟨(R Z720 u94 94),Z1502,Z2630,Z3616⟩,⟨Z1025,Z1887,(R Z2776 u50 50),Z3830⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4062,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1222,(R u98 Z2161 98),(R Z3016 u114 114)⟩,⟨(R u15 Z524 15),Z1381,(R u48 Z2332 48),Z3434⟩,⟨(R u82 Z906 82),(R (R Z1631 u16 16) u31 31),Z2656,Z3670⟩,⟨Z1063,(R u98 Z1932 98),(R u127 Z2834 127),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3913,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1115 82),(R (R Z2058 u103 103) u112 112),(R Z2906 u128 128)⟩,⟨⟨(R Z347 u79 79),Z4114,(R Z347 u79 79),(R Z347 u79 79)⟩,Z1251,(R Z2219 u123 123),Z3177⟩,⟨(R u15 Z630 15),Z1424,(R Z2381 u112 112),Z3517⟩,⟨Z960,Z1792,Z2710,Z3759⟩⟩,⟨⟨⟨Z173,Z3960,Z173,Z173⟩,Z1171,Z2091,Z2948⟩,⟨⟨Z406,Z4156,Z406,Z406⟩,(R Z1286 u81 81),(R u48 (R u12 Z2242 12) 48),(R u63 Z3266 63)⟩,⟨(R Z668 u79 79),(R (R Z1469 u31 31) u61 61),Z2597,Z3578⟩,⟨(R u82 Z997 82),(R u98 Z1836 98),(R Z2748 u125 125),Z3801⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4045,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1199,(R u34 Z2131 34),(R Z2990 u50 50)⟩,⟨(R u65 Z450 65),Z1341,Z2306,Z3328⟩,⟨(R u15 Z735 15),Z1509,Z2639,Z3620⟩,⟨Z1038,(R (R Z1900 u97 97) u103 103),Z2782,Z3837⟩⟩,⟨⟨⟨Z283,Z4068,Z283,Z283⟩,Z1226,Z2185,Z3087⟩,⟨(R u15 Z531 15),(R (R Z1392 u95 95) u123 123),(R u48 Z2342 48),Z3456⟩,⟨Z917,(R (R (R Z1655 u94 94) u95 95) u128 128),Z2678,Z3697⟩,⟨(R Z1070 u81 81),(R u98 Z1942 98),(R u127 Z2847 127),Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3884,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1077 18),Z1955,Z2872⟩,⟨⟨(R Z296 u66 66),Z4076,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1231,Z2197,(R Z3096 u59 59)⟩,⟨(R (R Z561 u76 76) u79 79),Z1399,Z2361,Z3464⟩,⟨Z935,(R u98 Z1735 98),Z2690,Z3719⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3944,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1132,Z2065,(R Z2911 u128 128)⟩,⟨⟨Z353,Z4122,Z353,Z353⟩,Z1262,(R u48 Z2224 48),Z3220⟩,⟨Z643,Z1438,(R u48 (R (R Z2459 u16 16) u47 47) 48),Z3538⟩,⟨(R Z965 u81 81),Z1799,Z2727,Z3764⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u76 76),Z4028,(R (R Z189 u66 66) u76 76),(R (R Z189 u66 66) u76 76)⟩,(R Z1181 u95 95),Z2106,(R Z2962 u123 123)⟩,⟨⟨(R u1 Z421 1),Z4162,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u18 Z1297 18),(R (R Z2274 u76 76) u112 112),(R u63 Z3271 63)⟩,⟨(R Z694 u16 16),(R (R Z1494 u94 94) u95 95),(R (R Z2619 u55 55) u59 59),Z3596⟩,⟨(R u82 Z1008 82),(R u98 Z1841 98),Z2755,Z3813⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4050,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1212,(R u98 Z2148 98),Z2997⟩,⟨(R (R Z509 u66 66) u76 76),(R (R Z1363 u31 31) u59 59),(R Z2325 u125 125),Z3341⟩,⟨Z817,Z1516,(R Z2645 u123 123),Z3641⟩,⟨(R Z1048 u17 17),(R u34 Z1910 34),Z2793,Z3854⟩⟩⟩,⟨⟨⟨⟨Z88,Z3901,Z88,Z88⟩,(R u18 Z1089 18),(R u48 Z2028 48),(R Z2881 u55 55)⟩,⟨⟨(R u15 Z305 15),(R (R Z4104 u39 39) u103 103),(R u15 Z305 15),(R u15 Z305 15)⟩,Z1235,Z2203,Z3113⟩,⟨(R (R u12 Z590 12) u16 16),(R u12 Z1404 12),Z2365,Z3489⟩,⟨(R Z941 u17 17),Z1746,(R Z2694 u114 114),Z3738⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3950,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1153 u31 31) u55 55),Z2076,Z2932⟩,⟨⟨Z393,Z4129,Z393,Z393⟩,Z1268,(R u48 (R u12 Z2230 12) 48),(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨Z653,(R Z1445 u76 76),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3543⟩,⟨(R u18 Z971 18),(R u34 Z1810 34),Z2733,Z3787⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4033,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1187,(R Z2115 u97 97),Z2968⟩,⟨⟨(R u65 Z437 65),Z4166,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u18 Z1306 18),Z2285,Z3317⟩,⟨Z712,(R (R Z1498 u94 94) u125 125),Z2624,Z3613⟩,⟨(R u82 Z1012 82),(R (R Z1874 u33 33) u39 39),Z2762,Z3826⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4059,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1216,(R u98 Z2157 98),Z3010⟩,⟨(R u15 (R u12 Z518 12) 15),Z1369,Z2329,Z3399⟩,⟨(R u18 Z890 18),Z1617,Z2653,Z3661⟩,⟨Z1057,(R u34 Z1918 34),(R Z2802 u114 114),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3907,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1108 82),(R Z2034 u39 39),Z2897⟩,⟨⟨(R Z323 u39 39),(R (R Z4111 u39 39) u103 103),(R Z323 u39 39),(R Z323 u39 39)⟩,Z1245,Z2211,(R (R Z3120 u123 123) u128 128)⟩,⟨(R u15 Z621 15),Z1412,(R Z2377 u112 112),Z3496⟩,⟨Z951,(R (R Z1769 u33 33) u39 39),(R Z2699 u114 114),Z3749⟩⟩,⟨⟨⟨Z141,Z3957,Z141,Z141⟩,Z1162,(R Z2086 u33 33),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z403,Z4153,Z403,Z403⟩,Z1280,(R u48 (R u12 Z2236 12) 48),(R u127 Z3260 127)⟩,⟨(R Z665 u79 79),Z1453,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3561⟩,⟨(R u18 Z982 18),(R u98 Z1827 98),Z2742,Z3794⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4039,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1192,(R u34 Z2125 34),Z2977⟩,⟨(R u65 Z446 65),(R u82 Z1329 82),(R (R Z2300 u47 47) u61 61),Z3324⟩,⟨(R Z721 u94 94),Z1503,Z2632,Z3617⟩,⟨Z1027,Z1888,(R Z2778 u50 50),Z3831⟩⟩,⟨⟨⟨Z275,Z4063,Z275,Z275⟩,Z1223,(R u98 Z2163 98),(R Z3017 u114 114)⟩,⟨(R u15 Z525 15),(R Z1388 u95 95),(R u48 Z2333 48),Z3437⟩,⟨(R u82 Z907 82),Z1649,Z2665,Z3689⟩,⟨Z1064,(R u98 Z1936 98),(R u127 Z2837 127),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3914,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1121 82),(R (R Z2059 u103 103) u112 112),(R Z2907 u128 128)⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4118,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,Z1254,(R Z2220 u123 123),(R Z3198 u61 61)⟩,⟨(R u15 Z631 15),Z1425,(R u127 Z2420 127),Z3521⟩,⟨Z961,(R (R Z1793 u97 97) u103 103),(R (R Z2721 u55 55) u61 61),Z3760⟩⟩,⟨⟨⟨Z174,Z4019,Z174,Z174⟩,(R Z1176 u95 95),Z2093,Z2958⟩,⟨⟨(R u1 Z408 1),Z4157,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1288,Z2252,(R u63 (R u48 Z3267 48) 63)⟩,⟨(R Z670 u79 79),(R (R Z1470 u31 31) u61 61),Z2598,Z3579⟩,⟨(R u82 Z998 82),(R u98 Z1837 98),(R Z2750 u125 125),Z3803⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4046,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1200,(R u34 Z2134 34),(R Z2991 u50 50)⟩,⟨(R u65 Z452 65),Z1343,Z2309,Z3333⟩,⟨(R (R (R u15 Z746 15) u16 16) u47 47),Z1510,(R Z2641 u123 123),Z3632⟩,⟨Z1039,(R (R Z1901 u97 97) u103 103),Z2783,Z3842⟩⟩,⟨⟨⟨Z287,Z4069,Z287,Z287⟩,Z1227,(R (R Z2191 u47 47) u59 59),Z3091⟩,⟨Z554,(R (R Z1393 u95 95) u123 123),(R u48 Z2343 48),Z3458⟩,⟨Z922,(R (R (R Z1656 u94 94) u95 95) u128 128),Z2679,Z3703⟩,⟨(R Z1072 u81 81),(R u98 Z1943 98),(R u127 Z2850 127),Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3885,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1081 18),Z2011,Z2875⟩,⟨⟨(R Z298 u66 66),Z4077,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1232,Z2198,Z3097⟩,⟨(R (R Z563 u76 76) u79 79),(R u12 Z1400 12),Z2362,Z3465⟩,⟨Z936,(R u98 Z1736 98),Z2691,Z3722⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3945,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1135,Z2067,Z2912⟩,⟨⟨(R Z378 u16 16),Z4123,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1264,Z2226,(R (R Z3224 u125 125) u128 128)⟩,⟨Z650,(R Z1441 u76 76),(R u48 (R (R Z2460 u16 16) u47 47) 48),Z3539⟩,⟨(R Z966 u81 81),(R u34 Z1800 34),Z2729,Z3765⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z4030,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,Z1182,Z2109,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u1 Z423 1),Z4163,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u18 Z1299 18),(R (R Z2275 u76 76) u112 112),(R u63 (R u48 Z3272 48) 63)⟩,⟨(R Z695 u16 16),(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R Z2620 u55 55) u59 59),Z3598⟩,⟨(R u82 Z1009 82),Z1850,Z2756,Z3816⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4053 u39 39) u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1213,(R u98 Z2151 98),Z2998⟩,⟨Z512,(R (R Z1364 u31 31) u59 59),(R Z2326 u125 125),Z3353⟩,⟨(R (R (R Z825 u76 76) u79 79) u112 112),Z1525,(R Z2646 u123 123),Z3642⟩,⟨Z1051,(R u34 Z1911 34),Z2794,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3902,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z1094 18),(R u48 Z2029 48),(R Z2883 u55 55)⟩,⟨⟨(R u15 Z308 15),(R (R Z4108 u39 39) u103 103),(R u15 Z308 15),(R u15 Z308 15)⟩,Z1236,Z2205,Z3117⟩,⟨Z618,(R u12 Z1406 12),Z2374,Z3491⟩,⟨Z948,Z1754,(R Z2695 u114 114),Z3739⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3951,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1154 u31 31) u55 55),Z2077,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z400,Z4130,Z400,Z400⟩,Z1273,Z2231,(R (R Z3228 u94 94) u125 125)⟩,⟨Z654,(R Z1446 u76 76),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3553⟩,⟨(R u18 Z972 18),(R u34 Z1811 34),Z2736,Z3789⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4034,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1189,Z2117,Z2969⟩,⟨⟨(R u65 Z440 65),Z4167,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1316 82),Z2294,Z3318⟩,⟨(R Z718 u94 94),(R (R Z1499 u95 95) u125 125),Z2626,Z3614⟩,⟨Z1021,(R (R Z1875 u33 33) u39 39),Z2767,Z3828⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4060,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1217,(R u98 Z2158 98),(R Z3013 u114 114)⟩,⟨(R u15 (R u12 Z519 12) 15),Z1370,(R u48 Z2330 48),Z3412⟩,⟨(R u18 Z891 18),(R (R Z1629 u16 16) u31 31),Z2654,Z3663⟩,⟨Z1058,(R u34 Z1922 34),(R Z2804 u114 114),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3908,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1109 82),Z2053,Z2898⟩,⟨⟨Z329,(R (R Z4112 u39 39) u103 103),Z329,Z329⟩,Z1247,Z2214,(R (R Z3122 u123 123) u128 128)⟩,⟨(R u15 Z622 15),(R u12 Z1413 12),(R Z2378 u112 112),Z3498⟩,⟨Z952,Z1780,Z2700,Z3756⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3958,(R u12 Z159 12),(R u12 Z159 12)⟩,Z1167,(R Z2088 u33 33),Z2946⟩,⟨⟨Z404,Z4154,Z404,Z404⟩,(R Z1282 u81 81),(R u48 Z2240 48),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨(R Z666 u79 79),Z1455,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3572⟩,⟨(R u18 Z983 18),(R u98 Z1828 98),Z2745,Z3799⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4040,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1196,(R u34 Z2126 34),Z2978⟩,⟨(R u65 Z447 65),(R u82 Z1334 82),(R (R Z2302 u47 47) u61 61),Z3325⟩,⟨(R Z722 u94 94),Z1504,Z2633,Z3618⟩,⟨Z1032,Z1898,(R Z2779 u50 50),Z3832⟩⟩,⟨⟨⟨Z276,Z4064,Z276,Z276⟩,Z1224,Z2170,Z3071⟩,⟨(R u15 Z529 15),(R (R Z1389 u95 95) u123 123),Z2339,Z3445⟩,⟨(R u82 Z910 82),(R (R Z1653 u94 94) u95 95),(R Z2671 u50 50),Z3691⟩,⟨Z1065,(R u98 Z1937 98),(R u127 Z2841 127),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3915,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1126 u94 94),(R (R Z2061 u103 103) u112 112),Z2908⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z4119,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,(R Z1256 u17 17),(R Z2221 u123 123),(R Z3199 u61 61)⟩,⟨(R u15 Z632 15),Z1427,(R (R (R Z2430 u79 79) u103 103) u112 112),Z3524⟩,⟨Z962,(R (R Z1794 u97 97) u103 103),(R (R Z2722 u55 55) u61 61),Z3761⟩⟩,⟨⟨⟨Z177,(R (R Z4022 u39 39) u103 103),Z177,Z177⟩,(R Z1177 u95 95),Z2096,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u1 Z411 1),Z4158,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u18 Z1290 18),Z2257,(R u63 Z3268 63)⟩,⟨Z671,(R (R Z1471 u31 31) u61 61),Z2610,Z3589⟩,⟨(R u82 Z999 82),(R u98 Z1838 98),(R Z2751 u125 125),Z3806⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4047,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1202,(R u34 Z2135 34),Z2992⟩,⟨Z459,Z1344,Z2311,Z3335⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),Z1513,(R Z2642 u123 123),Z3633⟩,⟨Z1043,(R (R Z1904 u97 97) u103 103),Z2787,Z3847⟩⟩,⟨⟨⟨Z288,Z4073,Z288,Z288⟩,Z1228,(R (R Z2193 u47 47) u59 59),(R Z3092 u59 59)⟩,⟨Z558,Z1394,(R u48 Z2344 48),Z3460⟩,⟨Z924,(R (R Z1657 u95 95) u128 128),Z2680,Z3704⟩,⟨(R Z1074 u81 81),(R u98 Z1948 98),(R Z2855 u103 103),Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3886,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1083 18),(R u48 Z2025 48),Z2878⟩,⟨⟨Z300,Z4078,Z300,Z300⟩,Z1233,Z2200,Z3111⟩,⟨(R u12 Z574 12),Z1401,Z2363,Z3467⟩,⟨Z937,(R u98 Z1739 98),Z2692,Z3733⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3946,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1141,Z2070,Z2920⟩,⟨⟨Z381,Z4127,Z381,Z381⟩,Z1265,(R u48 Z2228 48),(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨Z651,(R Z1443 u76 76),Z2488,Z3540⟩,⟨(R Z967 u81 81),(R u34 Z1801 34),Z2730,Z3773⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u76 76),Z4031,(R (R Z193 u66 66) u76 76),(R (R Z193 u66 66) u76 76)⟩,Z1184,(R Z2112 u97 97),Z2965⟩,⟨⟨(R u1 Z424 1),Z4164,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u18 Z1303 18),Z2276,(R u63 Z3273 63)⟩,⟨Z701,(R (R (R Z1496 u94 94) u95 95) u125 125),Z2621,Z3602⟩,⟨(R u82 Z1010 82),Z1852,Z2757,Z3817⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4054,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1214,(R u98 Z2152 98),Z3003⟩,⟨(R u15 (R u12 Z513 12) 15),(R (R Z1366 u31 31) u59 59),(R Z2327 u125 125),Z3375⟩,⟨(R (R (R Z826 u76 76) u79 79) u112 112),Z1526,Z2647,Z3644⟩,⟨Z1052,(R u34 Z1916 34),Z2795,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3903,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u18 Z1095 18),Z2030,(R Z2884 u55 55)⟩,⟨⟨(R u15 Z314 15),(R (R Z4109 u39 39) u103 103),(R u15 Z314 15),(R u15 Z314 15)⟩,Z1239,Z2207,(R (R Z3118 u123 123) u128 128)⟩,⟨(R u15 Z619 15),Z1407,Z2375,Z3493⟩,⟨Z949,Z1766,(R Z2696 u114 114),Z3741⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3955,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1155 u31 31) u55 55),Z2080,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z401,Z4131,Z401,Z401⟩,Z1274,(R u12 Z2233 12),(R (R Z3229 u94 94) u128 128)⟩,⟨Z663,Z1447,Z2525,Z3559⟩,⟨(R u18 Z974 18),(R u34 Z1812 34),Z2738,Z3792⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4035,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1190,(R u34 Z2119 34),Z2971⟩,⟨(R u65 Z441 65),(R u82 Z1322 82),(R (R Z2297 u47 47) u61 61),Z3321⟩,⟨Z719,Z1501,Z2627,Z3615⟩,⟨Z1023,Z1886,Z2768,Z3829⟩⟩,⟨⟨⟨Z244,Z4061,Z244,Z244⟩,Z1218,(R u98 Z2160 98),(R Z3015 u114 114)⟩,⟨(R u12 Z522 12),Z1375,(R u48 Z2331 48),Z3415⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z1630 u16 16) u31 31),Z2655,Z3665⟩,⟨Z1059,(R u34 Z1924 34),(R Z2805 u114 114),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3912,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1114 82),Z2056,Z2901⟩,⟨⟨Z332,(R (R Z4113 u39 39) u103 103),Z332,Z332⟩,Z1248,(R Z2217 u123 123),(R Z3123 u128 128)⟩,⟨Z628,Z1421,(R Z2379 u112 112),Z3505⟩,⟨Z953,Z1781,Z2706,Z3758⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3959,(R Z164 u2 2),(R Z164 u2 2)⟩,Z1168,(R Z2089 u33 33),Z2947⟩,⟨⟨Z405,Z4155,Z405,Z405⟩,(R Z1285 u81 81),(R u48 (R u12 Z2241 12) 48),(R u63 Z3265 63)⟩,⟨(R Z667 u79 79),Z1464,Z2594,Z3575⟩,⟨(R u18 Z985 18),(R u98 Z1829 98),(R Z2747 u125 125),Z3800⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4044,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1197,(R u34 Z2128 34),(R Z2989 u50 50)⟩,⟨(R u65 Z449 65),(R Z1337 u94 94),Z2303,Z3327⟩,⟨(R Z723 u94 94),Z1507,Z2636,Z3619⟩,⟨Z1037,(R (R Z1899 u97 97) u103 103),Z2781,Z3835⟩⟩,⟨⟨⟨Z281,(R (R Z4067 u39 39) u103 103),Z281,Z281⟩,Z1225,Z2174,Z3086⟩,⟨(R u15 Z530 15),(R (R Z1390 u95 95) u123 123),(R u48 Z2341 48),Z3452⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R (R Z1654 u94 94) u95 95) u128 128),(R Z2673 u50 50),Z3692⟩,⟨Z1069,(R u98 Z1938 98),(R u127 Z2843 127),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3916,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1129,(R (R Z2062 u103 103) u112 112),(R Z2909 u128 128)⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z4120,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,(R Z1259 u17 17),(R Z2222 u123 123),(R Z3200 u61 61)⟩,⟨(R u15 Z633 15),Z1429,(R u48 Z2446 48),Z3525⟩,⟨Z963,(R (R Z1795 u97 97) u103 103),(R (R Z2724 u55 55) u61 61),Z3762⟩⟩,⟨⟨⟨Z186,Z4023,Z186,Z186⟩,(R Z1179 u95 95),Z2102,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u1 Z417 1),Z4160,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u18 Z1293 18),(R (R Z2271 u76 76) u112 112),(R u63 Z3269 63)⟩,⟨Z678,(R (R Z1473 u31 31) u61 61),(R (R Z2615 u55 55) u59 59),Z3591⟩,⟨(R u82 Z1000 82),(R u98 Z1839 98),(R Z2752 u125 125),Z3809⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4048,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1210,(R u34 Z2137 34),Z2994⟩,⟨(R Z484 u2 2),Z1349,Z2313,Z3337⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),Z1514,Z2643,Z3635⟩,⟨(R Z1044 u17 17),Z1905,Z2788,Z3848⟩⟩,⟨⟨⟨Z289,Z4074,Z289,Z289⟩,Z1229,(R (R Z2195 u47 47) u59 59),(R Z3093 u59 59)⟩,⟨(R (R Z559 u76 76) u79 79),Z1395,(R u48 Z2345 48),Z3462⟩,⟨Z926,(R u34 Z1723 34),Z2681,Z3706⟩,⟨(R Z1075 u81 81),(R u98 Z1949 98),Z2859,Z3882⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
