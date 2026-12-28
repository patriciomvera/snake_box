import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s2106565 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 1089988771796639890) (lf 3244363) (lf 141841429446674)) (node (lf 106113677893785) (lf 139103053717661) (lf 16107307120) (lf 106113677893785)) (node (lf 102266796662930) (lf 1941709) (lf 117660227125306) (lf 102266796662930)) (node (lf 581699) (lf 8389566525) (lf 581699) (lf 581699))) (node (node (lf 5570224147) (lf 1540279456911376406) (lf 3375457) (lf 5570224147)) (node (lf 100067236438150) (lf 893029) (lf 136349643374616) (lf 100067236438150)) (node (lf 100617260679318) (lf 1085498367919390896) (lf 786499) (lf 100617260679318)) (node (lf 127007083520135) (lf 3187075) (lf 127007083520135) (lf 127007083520135))) (node (node (lf 5838659603) (lf 66526963769369) (lf 3342701) (lf 5838659603)) (node (lf 11745452171) (lf 66528037642343) (lf 12482723875) (lf 11745452171)) (node (lf 136351858475160) (lf 133605831098546) (lf 16643981408) (lf 136351858475160)) (node (lf 181424519471170) (lf 3490079) (lf 181424519471170) (lf 181424519471170))) (node (node (lf 3959644179) (lf 14161633435) (lf 3219847) (lf 3959644179)) (node (lf 12953460911) (lf 15906463915) (lf 16241770610) (lf 12953460911)) (node (lf 106115557187741) (lf 66527500640313) (lf 106115557187741) (lf 106115557187741)) (node (lf 7584096337) (lf 3522871) (lf 7584096337) (lf 7584096337)))) (node (node (node (lf 9799024774) (lf 6241853525) (lf 3440975) (lf 9799024774)) (node (lf 105563922071696) (lf 53332555800657) (lf 85772107743256) (lf 105563922071696)) (node (lf 7852171315) (lf 16175194287) (lf 131953878499386) (lf 7852171315)) (node (lf 696397) (lf 14020088509751603462204) (lf 696397) (lf 696397))) (node (node (lf 12013723795) (lf 8191327264458147414166) (lf 3490145) (lf 12013723795)) (node (lf 3288670217) (lf 1612345848116297798) (lf 100066027552796) (lf 3288670217)) (node (lf 66524816023607) (lf 7852679267) (lf 16643981379) (lf 66524816023607)) (node (lf 1646665) (lf 3350935) (lf 1646665) (lf 1646665))) (node (node (lf 100615582834823) (lf 119311441666201) (lf 3482023) (lf 100615582834823)) (node (lf 1941675) (lf 108807751456828358694338600) (lf 16107044899) (lf 1941675)) (node (lf 3959840795) (lf 68727597867093) (lf 16643981413) (lf 3959840795)) (node (lf 6241755211) (lf 3309861) (lf 6241755211) (lf 6241755211))) (node (node (lf 12550643867) (lf 120960373571738) (lf 3416479) (lf 12550643867)) (node (lf 132504104607919) (lf 130857723248810) (lf 105565330604086) (lf 132504104607919)) (node (lf 139100906021021) (lf 1693419987324829752) (lf 139100906021021) (lf 139100906021021)) (node (lf 132505178546321) (lf 3408193) (lf 132505178546321) (lf 132505178546321)))) (node (node (node (lf 110511187435657) (lf 14564368595) (lf 3277139) (lf 110511187435657)) (node (lf 811043) (lf 193520556769360) (lf 102264782405656) (lf 811043)) (node (lf 1499191) (lf 1974385) (lf 12885450816) (lf 1499191)) (node (lf 1745101) (lf 139104597410012) (lf 1745101) (lf 1745101))) (node (node (lf 116558702747794) (lf 1777753) (lf 3309923) (lf 116558702747794)) (node (lf 12550791339) (lf 128108608643239) (lf 10469769244) (lf 12550791339)) (node (lf 66524279119897) (lf 7718199347) (lf 126458199326806) (lf 66524279119897)) (node (lf 14564270279) (lf 3547567) (lf 14564270279) (lf 14564270279))) (node (node (lf 963853893275631750) (lf 977398781112287384) (lf 3342709) (lf 963853893275631750)) (node (lf 1941645) (lf 136905372803273) (lf 12483674170) (lf 1941645)) (node (lf 103366643826842) (lf 136905641320661) (lf 136354877866086) (lf 103366643826842)) (node (lf 14832738507) (lf 3309863) (lf 14832738507) (lf 14832738507))) (node (node (lf 33537051025429) (lf 53332555767837) (lf 1425552) (lf 33537051025429)) (node (lf 132504104607889) (lf 1941613) (lf 12214640694) (lf 132504104607889)) (node (lf 16980091037) (lf 136905573990584) (lf 16980091037) (lf 16980091037)) (node (lf 63227757748243) (lf 3522881) (lf 63227757748243) (lf 63227757748243)))) (node (node (node (lf 10537279629) (lf 16443482325) (lf 3473751) (lf 10537279629)) (node (lf 100617059360903) (lf 16309346531) (lf 10201333784) (lf 100617059360903)) (node (lf 1396146124410372118) (lf 1657386792259289136) (lf 133053792796736) (lf 1396146124410372118)) (node (lf 6912811079) (lf 1139544861982818492) (lf 6912811079) (lf 6912811079))) (node (node (lf 3691192343) (lf 53332287348761) (lf 3457383) (lf 3691192343)) (node (lf 1532075) (lf 1071984270166999206) (lf 136349911810076) (lf 1532075)) (node (lf 106115288719513) (lf 134706483585203) (lf 138552827412566) (lf 106115288719513)) (node (lf 15638077641) (lf 3326235) (lf 15638077641) (lf 15638077641))) (node (node (lf 7969822186296669536392) (lf 14832787659) (lf 3449251) (lf 7969822186296669536392)) (node (lf 130853696299174) (lf 16040960227) (lf 1425504) (lf 130853696299174)) (node (lf 35738222026805) (lf 136355885498580) (lf 138554572243056) (lf 35738222026805)) (node (lf 183623811153990) (lf 3359031) (lf 183623811153990) (lf 183623811153990))) (node (node (lf 8117414157133615890572) (lf 16980353237) (lf 1179715) (lf 8117414157133615890572)) (node (lf 102816619585683) (lf 16175177933) (lf 136351656640566) (lf 102816619585683)) (node (lf 106115490054320) (lf 942139) (lf 106115490054320) (lf 106115490054320)) (node (lf 16309215443) (lf 3260741) (lf 16309215443) (lf 16309215443))))) (node (node (node (node (lf 1138823) (lf 1744981) (lf 3293515) (lf 1138823)) (node (lf 106113677893777) (lf 139103053652125) (lf 16241524850) (lf 106113677893777)) (node (lf 133053390700723) (lf 16980517101) (lf 12483035194) (lf 133053390700723)) (node (lf 614467) (lf 8389501021) (lf 614467) (lf 614467))) (node (node (lf 5570256915) (lf 1540278906820018198) (lf 3408225) (lf 5570256915)) (node (lf 126455515504774) (lf 958565) (lf 138548666662936) (lf 126455515504774)) (node (lf 1515577) (lf 1085498367650955440) (lf 15435874371) (lf 1515577)) (node (lf 127008023044231) (lf 3227907) (lf 127008023044231) (lf 127008023044231))) (node (node (lf 5838921751) (lf 136903762043093) (lf 3285391) (lf 5838921751)) (node (lf 12550758539) (lf 62129454243913) (lf 12885426211) (lf 12550758539)) (node (lf 136352328261784) (lf 2007157) (lf 16912449632) (lf 136352328261784)) (node (lf 1679563) (lf 3522847) (lf 1679563) (lf 1679563))) (node (node (lf 1270046982634954770) (lf 122060556353738) (lf 3309947) (lf 1270046982634954770)) (node (lf 11879702673) (lf 16040878283) (lf 16644423800) (lf 11879702673)) (node (lf 139101174472891) (lf 1693419988130267224) (lf 139101174472891) (lf 139101174472891)) (node (lf 62128917192781) (lf 3359035) (lf 62128917192781) (lf 62128917192781)))) (node (node (node (lf 11208417415) (lf 5973385237) (lf 3457359) (lf 11208417415)) (node (lf 319523) (lf 1585320401323098192) (lf 10200834072) (lf 319523)) (node (lf 7852204085) (lf 1958119) (lf 133053390143546) (lf 7852204085)) (node (lf 11953940565911115726914) (lf 139104664527069) (lf 11953940565911115726914) (lf 11953940565911115726914))) (node (node (lf 12013756563) (lf 999917878962176150) (lf 3514795) (lf 12013756563)) (node (lf 7046832169) (lf 1612345848116297766) (lf 102265050841116) (lf 7046832169)) (node (lf 66524279136281) (lf 7852679251) (lf 16912449603) (lf 66524279136281)) (node (lf 5436416009) (lf 3449251) (lf 5436416009) (lf 5436416009))) (node (node (lf 118207768879239) (lf 136903762043033) (lf 3506545) (lf 118207768879239)) (node (lf 1548465) (lf 136905372803303) (lf 16643981347) (lf 1548465)) (node (lf 11584825526706189451290) (lf 68727597867061) (lf 16912449637) (lf 11584825526706189451290)) (node (lf 7315497035) (lf 3326245) (lf 7315497035) (lf 7315497035))) (node (node (lf 12550627475) (lf 122059885199514) (lf 3383707) (lf 12550627475)) (node (lf 132503030849681) (lf 130857723052202) (lf 12214362166) (lf 132503030849681)) (node (lf 12953559197) (lf 136905641238713) (lf 12953559197) (lf 12953559197)) (node (lf 114912656949392) (lf 3440961) (lf 114912656949392) (lf 114912656949392)))) (node (node (node (lf 11476885643) (lf 16443416787) (lf 3342675) (lf 11476885643)) (node (lf 1315106070263562274) (lf 1585320401323098192) (lf 105563317338136) (lf 1315106070263562274)) (node (lf 1396146674501828646) (lf 62129454063665) (lf 117660629778496) (lf 1396146674501828646)) (node (lf 14228750536) (lf 139104597409980) (lf 14228750536) (lf 14228750536))) (node (node (lf 1237015) (lf 53332287348821) (lf 3342691) (lf 1237015)) (node (lf 11745452171) (lf 131407143526567) (lf 10469810204) (lf 11745452171)) (node (lf 35737953443865) (lf 13651113095330339110962) (lf 131955757547606) (lf 35737953443865)) (node (lf 15638012103) (lf 3490073) (lf 15638012103) (lf 15638012103))) (node (node (lf 10330573028832560988180) (lf 14967087315) (lf 3252619) (lf 10330573028832560988180)) (node (lf 1071953480082866342) (lf 131957033582792) (lf 12886327360) (lf 1071953480082866342)) (node (lf 103366643761306) (lf 139104664576213) (lf 138553901154406) (lf 103366643761306)) (node (lf 14832771277) (lf 3326247) (lf 14832771277) (lf 14832771277))) (node (node (lf 51131384569883) (lf 68725987057741) (lf 12214992950) (lf 51131384569883)) (node (lf 1466419) (lf 68727060930637) (lf 126456051843126) (lf 1466419)) (node (lf 175926223011896) (lf 136904768684216) (lf 175926223011896) (lf 175926223011896)) (node (lf 12470512450370236071954) (lf 3547567) (lf 12470512450370236071954) (lf 12470512450370236071954)))) (node (node (node (lf 792721505079361672) (lf 1761367) (lf 3490135) (lf 792721505079361672)) (node (lf 127005875364007) (lf 16242229475) (lf 126454038577176) (lf 127005875364007)) (node (lf 101167352135846) (lf 132506789224625) (lf 136352327729216) (lf 101167352135846)) (node (lf 6912925767) (lf 1958111) (lf 6912925767) (lf 6912925767))) (node (node (lf 5838675991) (lf 66526426882073) (lf 3506535) (lf 5838675991)) (node (lf 1400971) (lf 1071984270166769830) (lf 138548935098396) (lf 1400971)) (node (lf 136901614297241) (lf 134156727894226) (lf 15435874400) (lf 136901614297241)) (node (lf 14027399305) (lf 3391773) (lf 14027399305) (lf 14027399305))) (node (node (lf 1269787) (lf 14967005387) (lf 3506553) (lf 1269787)) (node (lf 130853629149350) (lf 16040960203) (lf 1425509) (lf 130853629149350)) (node (lf 35738222026781) (lf 138554908754132) (lf 136355683172466) (lf 35738222026781)) (node (lf 1712209) (lf 3424567) (lf 1712209) (lf 1712209))) (node (node (lf 221207) (lf 16980353229) (lf 14362476630) (lf 221207)) (node (lf 133603213631667) (lf 1974509) (lf 138550679928886) (lf 133603213631667)) (node (lf 106115490054304) (lf 207816020082746) (lf 106115490054304) (lf 106115490054304)) (node (lf 14430134419) (lf 3293509) (lf 14430134419) (lf 14430134419))))) (node (node (node (node (lf 1204359) (lf 6241820755) (lf 3342667) (lf 1204359)) (node (lf 106113677861009) (lf 1135028616360984732) (lf 16644178040) (lf 106113677861009)) (node (lf 133053122240658) (lf 1974511) (lf 12483076154) (lf 133053122240658)) (node (lf 680003) (lf 8389369917) (lf 680003) (lf 680003))) (node (node (lf 12013707411) (lf 119311441748167) (lf 3440993) (lf 12013707411)) (node (lf 7046766631) (lf 1892455) (lf 10469269532) (lf 7046766631)) (node (lf 35737953558581) (lf 1085497268139327664) (lf 16107044931) (lf 35737953558581)) (node (lf 117661167575174) (lf 3293443) (lf 117661167575174) (lf 117661167575174))) (node (node (lf 100615582834835) (lf 119311441764505) (lf 3375473) (lf 100615582834835)) (node (lf 1450155) (lf 62129454243881) (lf 14362001443) (lf 1450155)) (node (lf 1531963) (lf 68727597867123) (lf 15435874405) (lf 1531963)) (node (lf 1663115) (lf 3178789) (lf 1663115) (lf 1663115))) (node (node (lf 10537361555) (lf 122060556353690) (lf 3375485) (lf 10537361555)) (node (lf 16174686383) (lf 15235375275) (lf 16912859260) (lf 16174686383)) (node (lf 12685107357) (lf 1693419988130267192) (lf 12685107357) (lf 12685107357)) (node (lf 62128917192777) (lf 3350935) (lf 62128917192777) (lf 62128917192777)))) (node (node (node (lf 13355901063) (lf 6241820693) (lf 3490127) (lf 13355901063)) (node (lf 352291) (lf 193520556802136) (lf 11678187544) (lf 352291)) (node (lf 4094074901) (lf 1958063) (lf 136351925076026) (lf 4094074901)) (node (lf 1679561) (lf 139104664395965) (lf 1679561) (lf 1679561))) (node (node (lf 14161436819) (lf 999917878962077846) (lf 3539297) (lf 14161436819)) (node (lf 1400875) (lf 1612345848116068390) (lf 10469531676) (lf 1400875)) (node (lf 35737953542169) (lf 7852679219) (lf 14362083414) (lf 35737953542169)) (node (lf 7047159881) (lf 3482023) (lf 7047159881) (lf 7047159881))) (node (node (lf 118209782145171) (lf 136903762026649) (lf 3539313) (lf 118209782145171)) (node (lf 1941681) (lf 132506789404873) (lf 16912449571) (lf 1941681)) (node (lf 103916399583387) (lf 112434676543674628493180980) (lf 131956831289446) (lf 103916399583387)) (node (lf 6241787981) (lf 3162407) (lf 6241787981) (lf 6241787981))) (node (node (lf 12550627467) (lf 1810525) (lf 10201727000) (lf 12550627467)) (node (lf 16174817457) (lf 129757540335786) (lf 117659958689846) (lf 16174817457)) (node (lf 16980123837) (lf 136905574121688) (lf 16980123837) (lf 16980123837)) (node (lf 1728595) (lf 3473729) (lf 1728595) (lf 1728595)))) (node (node (node (lf 13624369291) (lf 14832836821) (lf 3359063) (lf 13624369291)) (node (lf 1368103) (lf 1859683) (lf 10201096216) (lf 1368103)) (node (lf 1396146674501828630) (lf 1657386792527921232) (lf 12885688384) (lf 1396146674501828630)) (node (lf 1630279) (lf 139104597278908) (lf 1630279) (lf 1630279))) (node (node (lf 1677910035) (lf 53332287348809) (lf 3359079) (lf 1677910035)) (node (lf 1433771) (lf 127008828350631) (lf 131951865233436) (lf 1433771)) (node (lf 66524816023593) (lf 134706483716307) (lf 133055269191766) (lf 66524816023593)) (node (lf 13490512009) (lf 3522841) (lf 13490512009) (lf 13490512009))) (node (node (lf 10330573028832560988168) (lf 14967087307) (lf 3375481) (lf 10330573028832560988168)) (node (lf 1071953480082866342) (lf 136355080093896) (lf 1425475) (lf 1071953480082866342)) (node (lf 102816283967642) (lf 139104933028053) (lf 133057014022256) (lf 102816283967642)) (node (lf 15906611405) (lf 3309867) (lf 15906611405) (lf 15906611405))) (node (node (lf 10478164998020038606868) (lf 53332555702301) (lf 12483428410) (lf 10478164998020038606868)) (node (lf 63225878470707) (lf 1639378441399468108) (lf 131953610063926) (lf 63225878470707)) (node (lf 175926223011888) (lf 1024115) (lf 175926223011888) (lf 175926223011888)) (node (lf 14430150867) (lf 3178821) (lf 14430150867) (lf 14430150867)))) (node (node (node (lf 1812111379) (lf 1540279456911474758) (lf 3539287) (lf 1812111379)) (node (lf 127005338427527) (lf 827491) (lf 131951596797976) (lf 127005338427527)) (node (lf 101167352135830) (lf 1085498367919587536) (lf 138551351017536) (lf 101167352135830)) (node (lf 127008023060679) (lf 1949918) (lf 127008023060679) (lf 127008023060679))) (node (node (lf 47832447000599) (lf 66526963769429) (lf 3309929) (lf 47832447000599)) (node (lf 102816082649227) (lf 1071983720075411622) (lf 1425443) (lf 102816082649227)) (node (lf 136902151184537) (lf 134156727894194) (lf 16107044960) (lf 136902151184537)) (node (lf 15638143177) (lf 3359007) (lf 15638143177) (lf 15638143177))) (node (node (lf 1946378259) (lf 14967005339) (lf 3539321) (lf 1946378259)) (node (lf 1450033) (lf 15906660555) (lf 15436464230) (lf 1450033)) (node (lf 68723839311901) (lf 138555110105300) (lf 138554706460786) (lf 68723839311901)) (node (lf 7583965261) (lf 3473719) (lf 7583965261) (lf 7583965261))) (node (node (lf 19193348118) (lf 14832738461) (lf 1179744) (lf 19193348118)) (node (lf 133602945163411) (lf 16980484301) (lf 105565599039546) (lf 133602945163411)) (node (lf 106115489988768) (lf 2072701) (lf 106115489988768) (lf 106115489988768)) (node (lf 133605092909203) (lf 3342661) (lf 133605092909203) (lf 133605092909203))))) (node (node (node (node (lf 1204363) (lf 7852433491) (lf 3359055) (lf 1204363)) (node (lf 88521156264080) (lf 1827031) (lf 16912613500) (lf 88521156264080)) (node (lf 133053390676114) (lf 16175194343) (lf 126456320278586) (lf 133053390676114)) (node (lf 811075) (lf 68727329366109) (lf 811075) (lf 811075))) (node (node (lf 10403111059) (lf 999917878962176198) (lf 3473761) (lf 10403111059)) (node (lf 3825606697) (lf 57731273252903) (lf 11678220316) (lf 3825606697)) (node (lf 35737953558553) (lf 1990771) (lf 16241279043) (lf 35737953558553)) (node (lf 126457260597382) (lf 3326211) (lf 126457260597382) (lf 126457260597382))) (node (node (lf 118207768879251) (lf 136903762043081) (lf 3457393) (lf 118207768879251)) (node (lf 1548459) (lf 66528037642281) (lf 15435874339) (lf 1548459)) (node (lf 4094124059) (lf 66528306159669) (lf 16241279077) (lf 4094124059)) (node (lf 1679437) (lf 3195173) (lf 1679437) (lf 1679437))) (node (node (lf 10537361547) (lf 122060556288154) (lf 3391869) (lf 10537361547)) (node (lf 106114751783057) (lf 130857723248842) (lf 102266795671606) (lf 106114751783057)) (node (lf 16980091067) (lf 1693419988130136120) (lf 16980091067) (lf 16980091067)) (node (lf 132505178579089) (lf 3375425) (lf 132505178579089) (lf 132505178579089)))) (node (node (node (lf 13356032135) (lf 7852433429) (lf 3539279) (lf 13356032135)) (node (lf 417827) (lf 193520556802128) (lf 100065759117336) (lf 417827)) (node (lf 7852236853) (lf 16040911023) (lf 138550948364346) (lf 7852236853)) (node (lf 1745097) (lf 139104127525053) (lf 1745097) (lf 1745097))) (node (node (lf 117108525703317) (lf 999917328870719638) (lf 3162467) (lf 117108525703317)) (node (lf 19998793762) (lf 1612345298024710182) (lf 117658213859356) (lf 19998793762)) (node (lf 66524816023605) (lf 64329148424243) (lf 14362124374) (lf 66524816023605)) (node (lf 14027399367) (lf 3514795) (lf 14027399367) (lf 14027399367))) (node (node (lf 118209782145159) (lf 136903761928345) (lf 3359091) (lf 118209782145159)) (node (lf 1941693) (lf 136904835915977) (lf 12215238710) (lf 1941693)) (node (lf 103366643826858) (lf 139104933028083) (lf 133056342933606) (lf 103366643826858)) (node (lf 7315628109) (lf 3211559) (lf 7315628109) (lf 7315628109))) (node (node (lf 837755303000948874) (lf 68725987057749) (lf 1179683) (lf 837755303000948874)) (node (lf 16174686353) (lf 130857051963562) (lf 12214599734) (lf 16174686353)) (node (lf 139101174472861) (lf 136905574121656) (lf 139101174472861) (lf 139101174472861)) (node (lf 47834460741651) (lf 3506497) (lf 47834460741651) (lf 47834460741651)))) (node (node (node (lf 13624500363) (lf 16443449557) (lf 3424599) (lf 13624500363)) (node (lf 1324087979945549858) (lf 13060808269526108487714) (lf 117657945423896) (lf 1324087979945549858)) (node (lf 1396146674501730326) (lf 1657386792527724592) (lf 131954281152576) (lf 1396146674501730326)) (node (lf 5839069255) (lf 139104060407996) (lf 5839069255) (lf 5839069255))) (node (node (lf 47830433718291) (lf 66526963769431) (lf 3424615) (lf 47830433718291)) (node (lf 12550758539) (lf 1071984270166999238) (lf 133051376877596) (lf 12550758539)) (node (lf 66524816023577) (lf 134706483716275) (lf 136353804124246) (lf 66524816023577)) (node (lf 14564335817) (lf 3244315) (lf 14564335817) (lf 14564335817))) (node (node (lf 7969714099905612644488) (lf 14967087259) (lf 3424633) (lf 7969714099905612644488)) (node (lf 130853696299178) (lf 136355549880520) (lf 14362722390) (lf 130853696299178)) (node (lf 1548349) (lf 138555110105330) (lf 136355548954736) (lf 1548349)) (node (lf 663623) (lf 3326259) (lf 663623) (lf 663623))) (node (node (lf 8117414155484147122316) (lf 68725987057693) (lf 12886081600) (lf 8117414155484147122316)) (node (lf 92487031319405306755432466) (lf 16980517101) (lf 133053121708086) (lf 92487031319405306755432466)) (node (lf 175926222979120) (lf 1024059) (lf 175926222979120) (lf 175926222979120)) (node (lf 16309199059) (lf 3227973) (lf 16309199059) (lf 16309199059)))) (node (node (node (lf 3422724115) (lf 1540279456911474710) (lf 3318163) (lf 3422724115)) (node (lf 127005875298439) (lf 860261) (lf 133051108442136) (lf 127005875298439)) (node (lf 101167352037526) (lf 1085498367919587504) (lf 14362001475) (lf 101167352037526)) (node (lf 118210990497927) (lf 3162371) (lf 118210990497927) (lf 118210990497927))) (node (node (lf 3691175955) (lf 66526963769417) (lf 3244397) (lf 3691175955)) (node (lf 12550791339) (lf 1908841) (lf 12214255651) (lf 12550791339)) (node (lf 105565532897432) (lf 134156727763122) (lf 16241279072) (lf 105565532897432)) (node (lf 1663051) (lf 3440927) (lf 1663051) (lf 1663051))) (node (node (lf 3959660571) (lf 14966939803) (lf 3187075) (lf 3959660571)) (node (lf 62126769446953) (lf 15906660523) (lf 16107552880) (lf 62126769446953)) (node (lf 12953559227) (lf 2039929) (lf 138555109113976) (lf 12953559227)) (node (lf 6510223433) (lf 3506487) (lf 6510223433) (lf 6510223433))) (node (node (lf 88521223381137) (lf 16980353181) (lf 15436218470) (lf 88521223381137)) (node (lf 133603213598867) (lf 2072813) (lf 12482797626) (lf 133603213598867)) (node (lf 106115221553312) (lf 8389566557) (lf 106115221553312) (lf 106115221553312)) (node (lf 16309182611) (lf 3162443) (lf 16309182611) (lf 16309182611))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x762150c2a105e9 0x6dc0c9456183c2 0x159623584348ac7 0xf9c1dec46b0779) (w 0x14ec16085408acf 0xfc61d883f08ad3 0x115a2b5c05b02a1 0x15be1f5856d88b2)) (q (w 0x64a2b8c299056d 0x116421245738492 0xa442bbc4570aeb 0xd8a2bdc3670af3) (w 0xef4210457d8582 0x160623584548aff 0x11522c1c46b0841 0xb042be82a90aca))) (q (q (w 0xf8e23583e28b0b 0xf622c3c3ad0871 0x11ac22245898b02 0x16362bb83668b17) (w 0x10fa1d8c3b10785 0x62c17a83f708a6 0xf0e05f80da85eb 0x10fe0248099023d)) (q (w 0x53a19ac33505cd 0x12c116458f81f6 0xa441b083188b23 0xf9c210844502ee) (w 0x3fe07f800886c3 0x10d2089c1290225 0x55c2b5458b8b16 0x164e17b831c8ad7)))) (q (q (q (w 0xc1c165809b0571 0x165e21584288b2b 0x166e147859987de 0x1032205c4490815) (w 0xeac1ed440d8856 0xf6e2bf828e8757 0x5d2122c2450ae5 0x11ac1ec45738b32)) (q (w 0x167e2b783668b3b 0xf7a2d0c59d07cd 0x116420b45a3875e 0x8842d3c3bf0b4b) (w 0x16ae23584148b53 0xeac1df45ad88aa 0x16c62d284088b5f 0x14da2d9c0b301ad))) (q (q (w 0x16d628984ed0252 0x10822dbc27b0325 0x11a423345b98b56 0xebe1d783c088cf) (w 0x13bc28a81290a81 0x16ee1fa818a8783 0xea604983a90795 0xba21e5c34f06e1)) (q (w 0x11ac20345bd8532 0x10222e0c4210b7f 0xc3c15d45c388b2 0x26c06d45c58136) (w 0x129c0ae84e48b8f 0xe6c05e80da8b93 0xc7c0dc82d48b97 0x3e408e45cd8642))))) (q (q (q (q (w 0x6f419145cf808a 0xeb422345d1836e 0x135c11b84e2875b 0x31c06782ea888f) (w 0x113e235844e8ba7 0x35a149c5770525 0x117c1cf45d58162 0x24c00083c50baf)) (q (w 0x176e15f83648bb3 0x22eec24106cd 0xda21cfc3a1073e 0x12821d0c1170b12) (w 0x134a2c4c1270252 0x178626785df8252 0x17722f1c12b06cd 0xa4e12082930256))) (q (q (w 0xe422eec2f705d1 0x55c1ca45e58686 0xbdc1c845e78686 0x16de13c85b68bd3) (w 0x168408a45eb84c6 0x11c11445a182e6 0x32c06b45ed848a 0xd641c845ef818e)) (q (w 0x80610982008be3 0xe5a2f9c2cd0639 0xafc15445f58432 0xffe22f83fe8bef) (w 0x9aa2fcc12b0a35 0x116421b45fb83f2 0x2c007822e8bfb 0x180610a81928bff)))) (q (q (q (w 0xc722c0c581080d 0x8ec1b342d585aa 0x1816169836c8c07 0x482303c1c504d5) (w 0x175c1fa40a38146 0xd722ebc18b0002 0x3ec0904609871a 0x183607d81548c17)) (q (w 0xa32307c2170721 0x10ac22545738ae6 0x9ec0e182668c23 0x164612285908c27) (w 0x16f230ac2390519 0x169c10f45bd8616 0x33c1c8461780fa 0x15fc1464619872a))) (q (q (w 0x16c136807d0c37 0x7e414385fb04c6 0x9ac0e882648c3b 0x187e01d807c83a3) (w 0xaea310c0fb0681 0xcea311c1b9035e 0x5740b946258532 0x167e2cf817282bb)) (q (w 0xcec15f834306c5 0x16e41484627856e 0xc8a315c2210c53 0x5dc1b480dd057e) (w 0x15fc148462d826e 0x18be02f807c8aff 0xb04120857906d1 0xec11c85a88af3)))))) (q (q (q (q (q (w 0xbf417346318c3e 0x184630884288c67 0xb0e16181e50629 0x18d61a882fb05ad) (w 0xe6c31bc1c505dd 0x30c08046398532 0x1c14c86390682 0xa442e081d8800f)) (q (w 0x4542d1841a8c77 0x16be2d781148b47 0x45231ec2fb0c09 0xaa415f836f0246) (w 0x106c21583df0876 0x3cc267863f8442 0x93401e848c8c83 0x90c26b819b0c82))) (q (q (w 0xcfc14a863d0462 0x137426783510676 0x105c2ba828c8c83 0x190e02182210aeb) (w 0x1364136819b088e 0x1904143826909ae 0x1906267800709ba 0x18f22bfc57f00f9)) (q (w 0x18fa322c3510486 0x8c4126848d007a 0xd4419f80f30c7a 0x1f231fc4cf09ba) (w 0x192602186478b52 0x136426b844700b6 0xa1c26b819b0c7e 0x4c1778295099e)))) (q (q (q (w 0x1c26e839b0c82 0xd443128644800f 0x1906061860c8c7f 0x1392322c0bb0c71) (w 0x9a413c864b86ee 0x1904327c4d10c9b 0x18c42464651800e 0xd4431e824d09b2)) (q (w 0x191426e819b00b6 0xaa405280968ca7 0x106c215843b055e 0xf4420981f3043a) (w 0xe941d3841f07ca 0x12f426a80410002 0x135c0cd805b0c8e 0x80c19384d9088e))) (q (q (w 0x4c17782950222 0x194c32284dd0736 0x1c14384d70ca2 0xb7c0aa4007838a) (w 0x29632780ff0682 0x1ac101c37709a1 0xac19f835309ca 0x2960038009014a)) (q (w 0x13941a080ff0405 0x29416e833b06a6 0x16c3184007800e 0x135c0cd84d904d2) (w 0x18f41268215091a 0x29626e83510c7e 0x3ec16f85d3029d 0xff40c542038c42))))) (q (q (q (q (w 0xff61a9864a87a3 0x1fc2e980d100f1 0x18c42468471005e 0x193402d806f04ae) (w 0x134400280030736 0x66c1cd84cf0406 0x16c03e400389ae 0x1e6136828c805f)) (q (w 0xefc03c802f04d1 0x105c23584590842 0xc0218221082a 0x136426b819b088e) (w 0x137400380a5050e 0x18841fe84d08007 0x58425340798676 0xd9c1c485e104ee))) (q (q (w 0x1054235845508ca 0x10c0a9822102ae 0x111c03c84cf0202 0x97c26b84d90336) (w 0xd4c27184e5050e 0xcec1a0834306a2 0x137400182dd05c2 0xe003800505e2)) (q (w 0x18d415b800f0571 0x1c00182990676 0x160c1ec40038736 0xc542c582a8800f) (w 0x106a03cc2c103c2 0x69c11340a58856 0x10b41f8815c82c3 0x5fe042817e8407)))) (q (q (q (w 0x8aa1ecc3f307c1 0xe72006c227001a 0x98c10c833b05b2 0xb6c1ce42d98006) (w 0xa2a001c00305b2 0x46216cc3150c22 0x340b042db87b2 0xc06180819282c3)) (q (w 0x7dc18040038006 0x10c03e40038006 0x10bc22f83f48603 0xb0415443e18316) (w 0xfde1fb818a87eb 0xadc15c800f0349 0xff616b82b6801f 0x187220ac34f0721))) (q (q (w 0x8c40d3822f0066 0x182c267441782c2 0x134430e80330072 0x8c420b83770bfe) (w 0x584125848d02c2 0x70c13185b709ca 0x92e14384d90326 0x78402183db005d)) (q (w 0x7440e1826304da 0x133c26b84df0326 0x105220bc24b09b2 0x160e27284658b6e) (w 0x123409d80490239 0x1ac07d80090c62 0x135c1bb84d100da 0x66c0c981d100b6))))))) (q (q (q (q (q (q (w 0x105c26e824b09ae 0x92e001858309b2 0x105e11085b90515 0xddc2c5c0b909a1) (w 0xc0c981c305d6 0xc2c1824b0736 0xfee1fd818a8497 0xf24154841f0332)) (q (w 0x29c19d8093052a 0xc641a183490696 0x10ec225857d06d2 0xa2c214842b08b6) (w 0x98a0ccc1e10582 0x8c40cc826d0386 0x12f426a84d902c2 0x64c0e384dd09b6))) (q (q (w 0xd2612584e309be 0x6621a5c35d0675 0x98c13684d9088e 0x12f426a83490386) (w 0x64c0e384dd09b6 0xd2612584e309be 0xa2c2be826d0bc9 0x17aa214c42108aa)) (q (w 0x64c1a484e50386 0x8fc11e82f48693 0x13542228429062a 0x10a627282c109b6) (w 0xa2c2c1c57706c5 0xe5c1c9826d0686 0x10a41c3828a8bcb 0x161421a846b0842)))) (q (q (q (w 0x66c0f082a900f2 0x13641738447052a 0xe6c14384d70386 0x92c27182c10692) (w 0x71c26e800309be 0x11c246424b8326 0x11e11882410456 0xc821a4c5c1051d)) (q (w 0x79c2384429818a 0xc140e182eb0852 0x1706182839c8853 0xc0c984290495) (w 0x181410a82628497 0x1052214c30505c6 0x10a41ce45eb84f2 0x10a612583510676))) (q (q (w 0x18aa30ec16d09a5 0x18f624686358076 0x18140f08231049a 0x181626e819b09be) (w 0x10ac18e843b0bed 0x884315841b03b6 0x8c4126848d0076 0x17de02181148837)) (q (w 0xddc26880fb099e 0x10e422483dd01e6 0xdc415f81230552 0x66c302841b06da) (w 0xa1c27284d709b2 0xa54214839b0bd6 0xc1a8833b067e 0x15f21eec24b09ba))))) (q (q (q (q (w 0x18ea20dc5610b02 0x137c18282d503b6 0x135c223819b0836 0xc13181bf02c2) (w 0xd0c26e83dd09c6 0x13641258219042e 0x10e617982d88853 0xcec1ce82e304c5)) (q (w 0x1126214824b042a 0x136422381e10515 0x11ac210826304da 0xb040cd82a9086a) (w 0xb8c0b084df09ae 0xf7427184dd060a 0x1124214833b052a 0xb8e13c839082c3))) (q (q (w 0x5841ce442989ca 0x80e101828c82c3 0x10d626e83f509bd 0xb040cc81e10871) (w 0x1e41c385848333 0x10da03cc19b0332 0x137c21a85610b86 0x137c03c84288333)) (q (w 0xa5426d84bd09aa 0x1392214c4dd0676 0x3bc2e644378722 0x10a421cc2d503d6) (w 0x138c0c884d9088e 0xf740b084d70736 0xb9a214c0030496 0x1e420d8295037e)))) (q (q (q (w 0x10e426f40798336 0x136c25e84d500f2 0x1364223839b09ba 0x10a41a1835309ca) (w 0x644271816109ae 0xa1c1ee80030496 0x66c2b0407982c2 0x111c15f836282c3)) (q (w 0x22125c4e3001e 0x8ac00683dd8052 0x11ac22a824b050e 0x137c0df8561080e) (w 0xff600b83fd032a 0x109419081db0521 0x92c22b8459018a 0xff41ce8287088e))) (q (q (w 0xd0c26c821706a2 0xb9c2de83410676 0x1e418580030532 0x92c0e181928497) (w 0x1e414c830b05ce 0xb2c18e40798006 0xd462d6821c8497 0xc21fec1370b3d)) (q (w 0xa1c2fd4407804a 0x10e610c86088853 0xd32046c08d015d 0x60c0e040af8546) (w 0xb2614f82c88383 0x25a047c08f01ed 0x6140f9408b8116 0x2460488296812f)))))) (q (q (q (q (q (w 0x207bc3a50001 0xe8c00041f3874e 0xa5e1e280928003 0x24a1a6c3c70125) (w 0xfe40c540938792 0xdee231837a8317 0xeca1d1c4690775 0xfcc1da43a58856)) (q (w 0xece22f842e874f 0xd321dac45f0799 0x114c000434d88c2 0xeee22983f68003) (w 0x100a0c5c4430315 0x107c07b43c5883e 0xf1e20f83fa81ef 0xf4a1dcc3e50771))) (q (q (w 0xf941eb43c987ca 0x7ce1f281f2879b 0x24614e81870121 0x54214ec3510af9) (w 0xf4e0aa8351818e 0xf5e1b385ad043d 0x84e19e82130681 0xe521f2c3070739)) (q (w 0x5ac0be43f3819e 0x5dc2b7836882d7 0xc8418e80dd057e 0xfe604a82ba87ef) (w 0x18321fdc09f0011 0x8ba1a8c0fb06a2 0x6540ec41a38346 0xf5e01e83d68807)))) (q (q (q (w 0x89a20fc2f105cd 0x32417744038806 0x10be17883148857 0x10f21ebc12b07ad) (w 0x179c1b3443d878e 0x16ac1f8845502e6 0x9c0044443883a 0x22224c22b001a)) (q (w 0x98c1328027002a 0x7d400ac22b001a 0x17b4025800888a7 0xd561aa839088af) (w 0x10de1a18345086d 0x134a22cc2bf0639 0xa0c0c9445f82e6 0x85430742818502))) (q (q (w 0xc6405383648507 0xb3415b42c7858e 0x118e0ce830708c3 0x118a234c0f102f9) (w 0x6bc18e44638532 0x6e418f41af8366 0xc2c2b841b98642 0x15be078832288d7)) (q (w 0xb9a2b8c2990695 0x161618585818532 0xd8c1b4810b015d 0x179e01d848c8b87) (w 0x17ae0e681c903b1 0xc7418f80ef03d5 0x17c40c78191060a 0xe441a18363057e))))) (q (q (q (q (w 0x8404b419189c6 0x104a0f5c21d0442 0x884010809703e6 0xb342354021843a) (w 0x31c2de45ed8006 0x62a2fdc2f7072e 0x7b420880790352 0x135426d821d03d6)) (q (w 0x7dc03c418b89c2 0x68400441a98326 0x181607784708823 0xa44304c1db0642) (w 0xbdc0c8845b0b2e 0x116e223826d09ca 0xe1e18a838706c5 0x7140e182450891))) (q (q (w 0x183e143826304ca 0xbe617c81c305cd 0x17a42f8821708a5 0x762229c28705ee) (w 0xc142c9463f8382 0x68e02781a28b27 0xb0418a81cf05e9 0xe5c06382e8839f)) (q (w 0x73c26f830505ee 0x9b427184d509b6 0xbd6152829b09ca 0x5614381f90029) (w 0x1604322c1c30351 0x17b623585ed059a 0x6540f685750439 0x10a403382848aeb)))) (q (q (q (w 0x5cc2cc828c8c97 0x15c40c780788b33 0x11ac0de82268ae3 0xe72326c079033a) (w 0x63c325464f850e 0x7e403c81c5031a 0x115e22b82288c97 0x89c307819d0b6d)) (q (w 0x19c214460f850e 0x1040cb85d680cf 0x9c413a857f0c76 0x6fc02d8069094e) (w 0x136c136826304ca 0xfea328c4bd09aa 0x1b430346538b9e 0xaea303c37909a2))) (q (q (w 0xd8c09182bf0ca6 0xc2c1ce465586ce 0xafc1fc81128caf 0x17841b38369065a) (w 0x71413343f9899e 0xc2c1fc465980da 0xcac2be43f989a6 0x10942d5856d043a)) (q (w 0x161c21a465b8842 0x87414e84190652 0x196c145865103da 0x66c2e084df03c2) (w 0x135c271865709ba 0x13841bc84d1088e 0xbdc1cd8608853b 0xdd41cd845a8c13)))))))) (q (q (q (q (q (q (q (w 0x2e4175445b89c2 0x64432ec2550ca3 0x116c14584250ada 0x139422382f70c12) (w 0x13841bc84d106ea 0x10da0c8c29d0736 0x10de1ba84e505fe 0x116e03681c504d1)) (q (w 0xde426884370ca9 0x9a417081528c13 0x10c0b1802f072e 0x139430484cf07f2) (w 0xde4268845b06ea 0xfe60f9840485c3 0x17ac0f886098c7e 0x15b41708195043a))) (q (q (w 0xec41ec85bf0b56 0xa442168421084a 0x78425e84d504da 0x48c329811e8cbf) (w 0x10c19584cf06ce 0x65420b821d0066 0xde4268845b05c2 0x16ac21683d90762)) (q (w 0xa2c212856d0842 0xafc16f82b685c3 0xbc41c7831502a6 0xbac1bc858a871f) (w 0x13441ba84e5071e 0x1622c5c4e106f2 0xd9c091811d080e 0xcc021832b099e)))) (q (q (q (w 0x6c40da8417043a 0x95412b858b032a 0xb8413c85b704fe 0x10942d583ad0ada) (w 0x197c1458421084e 0x139422384d709c6 0xa741cd84e106ea 0x1660c884df03c2)) (q (w 0xb1c1b38131052d 0x87c19581f1073e 0x10942d583ad0ada 0xec1488421084e) (w 0x3cc199413183c2 0x30c1778155052a 0x65426784370caa 0x15b410f821d0086))) (q (q (w 0x108421285ab089e 0x94c12d825d0522 0x4c4246805903da 0x136c0c884df03c2) (w 0x135c27184bd09aa 0x13841bc84d1088e 0x17c202cc29d0736 0xb54173818f04aa)) (q (w 0x76c0f084df05ee 0x18ea098c29b0736 0x64617b82e7037e 0x64426f865b0521) (w 0x137414d819b0262 0x138c14e839b00b2 0xdd4272844709ae 0xbc132405989c2))))) (q (q (q (q (w 0x16ac021821f03da 0x4c621684210762 0x10420c8c32b043d 0x160417780030186) (w 0x6a20dac30b0532 0x6d40e181c50822 0x15c41bb81ff09a2 0xc2c2f685fb09ca)) (q (w 0xa642158580836b 0x16b41b1425d8616 0xa2c021837f043e 0xafc04f84cf0262) (w 0x240d0846b057a 0x96c0e181c50352 0x15c40f681ff04ba 0x111c26b84e309ca))) (q (q (w 0x137c0f0830b0532 0xaf2098c059036a 0xafc23542798342 0x9e604f8278853b) (w 0xc2c14c80fd0012 0x15840ca8626858f 0x108421285bf0ada 0xac13481bf0522)) (q (w 0xa641a081e10616 0x714009826885ab 0xb5408082c70c72 0xb1e14c80790682) (w 0x87418a81950539 0x108421385ab075a 0x96c17f8580853b 0xb1e1858657058e)))) (q (q (q (w 0xaf422e809505b5 0x133c0d080430c4e 0x188422d80f301fe 0xc2c14c80790682) (w 0xbc414e82908343 0x6840f6825b0b02 0x78418582c70cae 0x138c0da84df0262)) (q (w 0x4c602c844709ae 0x6862b8825904b9 0x6d615e81b30571 0xe2c2c082550739) (w 0xa7614c830b0676 0xafc26f81e105b1 0x160423585ed05e2 0x68414e82590aea))) (q (q (w 0x135c185813104da 0xe5a098c059088e 0x178422141a182ce 0x163414542c789a6) (w 0xd0c08d81e10246 0xf9419f82b309be 0xace1ce80fb0c42 0xb5619f838d02a1)) (q (w 0x137c30c83430835 0xb6e0df839d060a 0xb6c13142e189ba 0x32c0dc42db89ba) (w 0x78426f82f7072e 0x10140c481c08667 0x1042d581f30042 0x18ec148862b0842)))))) (q (q (q (q (q (w 0xb6c1cd838d8666 0x13441bb84e500f2 0x66c19384bd09aa 0x63c1ae42db89ba) (w 0x3ec19f807905c2 0x192426742e189c6 0x994131805b05c2 0x4c416d84dd0336)) (q (w 0x138c26b844700b2 0x63c1c6835c85c3 0x135407d833f00f2 0x13740cd8327097a) (w 0x111c02c813105b6 0xb841cd84e309ae 0xb7422c82a8871b 0x1e40c7834b052a))) (q (q (w 0xf960648152873f 0xe7c1638163072e 0x5840ec84df03b6 0x161c0178269037e) (w 0x107420c83b10816 0xe3426780430442 0x138c16d82e10736 0x13740cd8059088e)) (q (w 0x15f2163c4d70262 0x15b4010821d040e 0xa2c21084250b56 0x54216dc19b03c2) (w 0xcfc142843900d2 0x1e407d818d031e 0xb86272837709a2 0xe3616d85c109bd)))) (q (q (q (w 0xc9c09884dd04da 0x12f427184d7088e 0xe7e163805909aa 0x134a203c15b0ae5) (w 0x6e406e840701da 0x133a208c30505ee 0x111c26b82e10c86 0x10c110441b84da)) (q (w 0x108407d85ab099e 0x1044268828d05aa 0x106c2db827f094e 0xb6c26f839f04ae) (w 0x12f426a82c704da 0x164193844709c6 0x135c09884dd0336 0xb941ae833c858f))) (q (q (w 0xb5607d826702aa 0x129c1cfc2770519 0xe040b9441b80d2 0xfc426985e106ce) (w 0x10de2d58455083a 0x10dc07882fb0371 0x6a426f830508e2 0xb540df81c302c2)) (q (w 0x1640fb84e304ce 0x134420d84190816 0x169421284e506ee 0x66c16381ed043a) (w 0x111c26b813109ba 0xa440ed831c85ab 0xb7c21a82a9057e 0xd740aa833d052a))))) (q (q (q (q (w 0xe6c26e84e301f6 0x178415f856e85bf 0x76c1b3836308e2 0x1094146829106fe) (w 0x138c2d584550b4a 0xe1c16d44378736 0x10dc26f81e10582 0x134420d82d505be)) (q (w 0x12f426a84e506ee 0x1640fb832709c6 0x109420c83ad0b0e 0x8742d584550b4a) (w 0x66c22382c703da 0x7de26b813109ba 0x76426f83050665 0x184c0df81a902c2))) (q (q (w 0x17a2133c19b04ce 0xb5618282f7066a 0x17ac21883c50c7d 0x10d40f082db0122) (w 0x99c13082d509be 0x102c19384bd09aa 0x7b410e84190b0e 0xc52130c4dd0336)) (q (w 0x7841608295083e 0x137416a84df086a 0x7dc130839b04b6 0xeb42c3805909c6) (w 0xb1c0f6821d0832 0x4c426e819b088e 0x94c1c641f789ae 0x137416381f704da)))) (q (q (q (w 0x135402c83270262 0x111c26b84e3097a 0x654019822e80b3 0x16c0df863b0afe) (w 0x4c6143826504c6 0x4c40fa82ff0be1 0x139422984df03c2 0x7de02c84e106ea)) (q (w 0x109c22282f5051d 0x6540ec840b0b7e 0x1374004804b0452 0x98c307806b037e) (w 0x114c26f81e104ca 0x8a627282870cb2 0xbf40c9819f0459 0x24118837509ca))) (q (q (w 0xa1c1bc84d10cb2 0x2402585f109c2 0x123411481fb03ea 0x8c411f823d0482) (w 0x1394268865903ee 0x138c270837506f2 0x15fa025c059050e 0x164c01984df03c2)) (q (w 0x6c40db81bd045e 0x8c41bb84e500f2 0x108420d41f580b6 0x164c03e84e5077a) (w 0x78411784df0066 0x4c40d881b7037a 0x16c00a823100f2 0x134414381f904ca))))))) (q (q (q (q (q (q (w 0x7e400a826503ea 0x12e02c82870096 0x8c4098c1af044d 0x1394182841105ee) (w 0x6242e141f586ee 0xea422084510542 0x15f41b480a70216 0x10941d6856d0632)) (q (w 0xb0414582d9084e 0x7de1ed807c8217 0x8c4115803300be 0x7d426f81e10216) (w 0x16dc13f84dd094e 0x138427281f9053a 0x12f426d837906ee 0x164a0fac26d050e))) (q (q (w 0x1702114c1b7037a 0x22a116c059050e 0x17941da81630bbe 0xaac17880a7052e) (w 0xd1c18c831506d2 0x13742be82c10652 0x139425e84db0cae 0x15b426f81e106ea)) (q (w 0x109c2128565075a 0x784053c28b0842 0xd242b0416389be 0x24035826b037e) (w 0x123422b8195033e 0x181c0b182310482 0x58e26f81e1050e 0x784270826d014d)))) (q (q (q (w 0x164400440a789be 0xc5417882ed0186 0x195c26e829b0582 0x9b41478427075a) (w 0xb0421782ec84b7 0x2426e829b0186 0xeb412d819f033a 0x904246828f084e)) (q (w 0x58c0fd8259014e 0x9ec11684df03c2 0x13841ba84e50b6e 0x7d4268826d050e) (w 0x29e27180590096 0x30e0cf80ff02a9 0x89c0db81bd0639 0x10a417282dd0186))) (q (q (w 0x63c1a5828500d2 0x1e4182864b031a 0x4c20b1c1f9050e 0x4c618282f70452) (w 0x3ec267812b0229 0x4c42db422d81e6 0x4c60fc828702c6 0x924246812b0af1)) (q (w 0x6fc0cc8195044e 0xa1414a80690852 0x6340c784dd0696 0xb8426780790c9a) (w 0x7840fc828709c6 0xacc267416389be 0xd0c2be829309ba 0xf642b6822d067e))))) (q (q (q (q (w 0xa2c246842d084a 0x8bc11882490066 0x6360f0826d044e 0x78425e84db0215) (w 0x10a2085c4df09ba 0x11c004806d038a 0x6340cf819d0216 0x137c0b1837d0b6e)) (q (w 0x29c19381f90262 0x12c13681f509a2 0x11e02c84e3050e 0x54a025c46b09b9) (w 0xbcc18a40598172 0x3ec08d40a783ba 0x11e02384d88217 0x16ea098c42b05cd))) (q (q (w 0x63631f816387fe 0x58411a819b0392 0x164a0ccc20903c2 0x76c0f084df05a2) (w 0x67e21e82c8833b 0x1060f880410445 0x77612382430325 0x7c613782330515)) (q (w 0x3e15b81b1001d 0x7d6127824d0325 0x74e10a81d30ac5 0x8260df82590805) (w 0x67a116c13d06e5 0xc5418b81ad0156 0x67e0e186328157 0x195a0d0c2ff0341)))) (q (q (q (w 0xdb41c5830b0cba 0x11c0d085b7059e 0x54c0158104835b 0x6842684105829e) (w 0x13841ba84e506f2 0xb4418a84de8487 0x2e41764249857e 0x9661b6838b049b)) (q (w 0x101431f81cb0492 0x76402081bf03e6 0x137425e84d50336 0x10842d585bf035a) (w 0x6741478427075a 0x10613680470b6e 0x11c12482f10499 0x135c143820904b2))) (q (q (w 0x109c2df83ad0082 0x16dc0ce828f0842 0x6b414d824304da 0x13941bc84d109b2) (w 0x10602384e106ea 0xc2c32b838f0cb9 0xeb40cd802f09ba 0x109c01d86350762)) (q (w 0x137c24684d7085a 0x6c412782470516 0x9b42db819d0452 0x134402082310342) (w 0x13641ba837909ca 0xe5a017c4e1008e 0x1e2020c2ff02e2 0xc2c0d8800f044a)))))) (q (q (q (q (q (w 0x89a007c46b0532 0x6ce03c81ad8366 0x72e07d80b9029d 0x6ce0fc82870365) (w 0x826167864504b9 0x1192112c1ff0681 0x3bc19242438006 0x936308828e8493)) (q (w 0x47a12cc03900f9 0x16da04fc049013e 0x540fc8287035a 0x7e41238078835b) (w 0x18fa123c02f008e 0xc141e284df03c2 0xa5404882e70862 0x106420585870552))) (q (q (w 0x161426e819b043a 0x6a40f681c70386 0x6f419380790006 0xbc11884d9057e) (w 0x18f212dc24709ae 0x9861188079049e 0xe0c31f82c302c5 0x58414581f10392)) (q (w 0x169420583ad084a 0x9840f6821d0832 0x136426a84db03c2 0x3c26e819b0462) (w 0x135c017804704b6 0x93c2f34161848e 0x87411081ed00f2 0xbec18e41638462)))) (q (q (q (w 0x98611882908393 0x109413081db0391 0x137c18281630b4a 0x3c26e819b02c2) (w 0x135c01784d9008e 0x820b0c25b048e 0x584272416383e2 0x10140c4863e82c3)) (q (w 0x16fc2d581f30042 0xa2c20b8421006e 0x7c617f8414806f 0x13740cd803704da) (w 0x6f40ce848d001e 0x91c26b8243049e 0x136419384bd09aa 0xbc0b080470462))) (q (q (w 0x9b41f98414801f 0x6540cd804a806f 0x100411a83ba8097 0x136c025863f0316) (w 0x62a0b0c32709aa 0xc9c02581610512 0x8740f783f882c3 0x16fc2d5818b0c7e)) (q (w 0xa2c16c842105e6 0x6760f084bd09aa 0x91e0c6824d014d 0xaa405383e10121) (w 0x10242df85fd088a 0x67411a8233048e 0x78410484dd0336 0x139419384d509b6))))) (q (q (q (q (w 0x29e0d984d7057e 0x6a400181c30ca1 0x58a001c2d1060a 0x16fc2d585970332) (w 0x66c18a84450896 0x78405384dd0706 0x135c00184df0412 0x135426d82bf0366)) (q (w 0xddc2688327097a 0xb94061400389ca 0x112407f84290682 0x192c0068079044e) (w 0x1e600a81f9050e 0x6240f783f90381 0x16ac2b08021043a 0x78414584210b7e))) (q (q (w 0x1fc00c801a814f 0x134c23885c90022 0xe241b980dd027a 0x119c18b836d0686) (w 0x13942138423075a 0x71c17981a9051e 0x8d40f084db031a 0x29c11c848d0466)) (q (w 0x135425e83270096 0xddc268807909ae 0x3c26c800309ca 0x7841a48047005e) (w 0xc140e4401189b2 0xbec302831e8033 0xc00884df060a 0x11c01784d9001e)))) (q (q (q (w 0xb0c12e84dc8023 0xeb42b0818d037e 0x78426a84db0816 0x49408584ce8037) (w 0x5cc04a83a90246 0x24426982c5055e 0x10c411683150156 0xf1c24685fd088a)) (q (w 0x8e420485bf07a2 0x10640c58161046a 0x136c0f0801b07da 0xc9c1af84bd09aa) (w 0xe0c1c2837709a2 0x135c025827304de 0x1394008826d002a 0x11c26c800f0006))) (q (q (w 0x18a40c5401b805e 0x8b41f8845e80f3 0x8e40c6848d081e 0x640ed8079046a) (w 0x6c26f83730246 0x9cc00a84d70096 0x44136838504de 0x135426d84e50006)) (q (w 0x1364023802f064e 0x5cc30e4003801e 0xbc41f8839302ae 0x48c14582d9085a) (w 0x55c2cd81728023 0x93418a40198246 0x134c00c839305e2 0x4411c848d027a))))))))) (q (q (q (q (q (q (q (q (w 0x13640f081ad09ae 0xd3c1b682bf06e2 0x11c001802f001e 0x6618183928023) (w 0xd3c1b682d10485 0x11c001802f001e 0xd3c01b801109be 0xe023802f0006)) (q (w 0xa5a007c15f02f1 0xc82008c0910766 0x64a00dc2fb01de 0xa32017c5b706aa) (w 0x37c1d440378aee 0x12e1978114808f 0xaea03cc08302f5 0x1b4320407f857e))) (q (q (w 0x7f4026822a8107 0x8a41418192814f 0x160c14840ab85ee 0xe440e9836c8187) (w 0x49605e815281ff 0x13e20afc2770405 0x2fc0aa4161826e 0x5ee14c82ee82c7)) (q (w 0x16620c5c37709cd 0x5ca0c6c241026e 0x54a096c159025a 0x84419d419980d2) (w 0x2fc0a9419d842e 0x6b614c819c8353 0x36a0d9c0e501ad 0xe8206dc0d9018a)))) (q (q (q (w 0xadc15e82bf012a 0x70607285cc837f 0x69a080c1010681 0x69e117822b0362) (w 0x26c08f41c783f6 0x7ee13f84ae8393 0x6f416941fd82b6 0x142402f84b48407)) (q (w 0x140c1bb85428413 0xc1417d82e88423 0x89e0fc833a842f 0x8a617480cf02a5) (w 0x8b61c9821906b1 0x12604c80490241 0x48619e821306b9 0xd9a109c30901a5))) (q (q (w 0xa6415c4037806e 0xbfc11681a08467 0x17d41ac422d82ce 0xc0c18481c08487) (w 0x2d417f82e88383 0x17bc0a94247861a 0x90c1ab424d8162 0x93e17b831e8487)) (q (w 0xf0a12dc34f0725 0x27406c425d861a 0xe6c00580d884c3 0x99e08f811b07ba) (w 0x1752135c5b7072d 0x85a137c0cd061a 0x9ce07e829b016a 0x762141c1e1051d))))) (q (q (q (q (w 0x662142c21d0b62 0xc1c2f9416982d2 0xb2c183831e8333 0xa2e18281b88513) (w 0x16da043c27f010d 0x7a40c9429383d2 0x6f40d8846a852b 0xa8611d83d6853b)) (q (w 0xe62159c26d072d 0x1262140c28102e2 0x150215bc2370476 0xaee15b84a10472) (w 0xaf62968241092d 0xb619c802d020d 0xaee15d82bd0a6d 0xb0e24f82390a7d))) (q (q (w 0x47c08d8029020d 0xb16186839c820f 0xbe2163c1e10521 0xc1c12542c9860a) (w 0xade15b82bc8497 0x93a15ec35305c5 0xc342d9424f860a 0xb3e11c86348597)) (q (w 0x14e2169c30f0b8d 0x66c2a942d586ee 0xc2404d85cc85b3 0x2ce059800885b7) (w 0x6d615c81b505ad 0x157a15cc1950b89 0x54216bc5530582 0xc0c1cb42df804e)))) (q (q (q (w 0xc0c121801885c3 0x90e0fc800c8033 0x88a02ec05d03e5 0x86422d40a5814a) (w 0xb8e036815483e7 0x35a173c16502a5 0x552176c30901d6 0x4720aac11d004e)) (q (w 0x42e07d810b0016 0x8ac11781b10c01 0x55607c81548363 0x46a115c0cd05d1) (w 0x66c010411b8136 0x8ec01e83a08043 0x3d408a422f8256 0x69614381a485df))) (q (q (w 0x4e00980170851 0x5e0b680ed02f1 0x1772179c34f06dd 0xe424b42f5860a) (w 0xa4c04342f98086 0xe4c1b5832502fa 0x5b40768017027a 0xc0c0b683970606)) (q (w 0x123c01d84ec802f 0x6c4132408785f2 0x3b614381f903a2 0x11420e8c05f04b1) (w 0x2dc2c74265879a 0xbe607d833e8527 0xc1417b80f10641 0x461bc801081e3)))))) (q (q (q (q (q (w 0x73e0f181cf051d 0xbf611e823f07a2 0x24421881cf078d 0xd9411e823f0652) (w 0x15b41d6859706d2 0x5cc1f583ed07de 0x73e09781590582 0x43c057804708a1)) (q (w 0x5cc1b48365047a 0x8fe04d81b4847b 0x22e160808b0555 0x22c1b483c905f9) (w 0x15942b683ad0b2e 0xf9c1f583ed07de 0xed404542ab8582 0x56422a82970aca))) (q (q (w 0x37c1558173047a 0xbf414841598582 0x10ec2b28597088a 0x11c14b83b50116) (w 0x37e06f8159025e 0x5aa0acc3770a01 0x14e2040c0e10102 0xbc4159416b82e2)) (q (w 0xeb42cb8317051e 0x176a11ec3ed07de 0x5640b542978686 0xace06683968557) (w 0x14e4178c2ff072d 0xaac13f82fd82b2 0x175a155c1590a72 0x15cc01f81e50416)))) (q (q (q (w 0x14b4317823d03c6 0xef4262852f0a3e 0xe8c02f807507ce 0x9b40ad817507d2) (w 0x32c07285330566 0x56429c84ed01ba 0x140415584af0a26 0xbdc0dc85b680eb)) (q (w 0xcfa0f1c30905c2 0xbc41ce81e584a6 0xfbc2cb82828417 0x82c1a785b502e6) (w 0x56c178826d0a5a 0x17ba105c513095e 0xc341054253861a 0x1d412981e30a66))) (q (q (w 0x56429c85010556 0xef40a4807c80eb 0x82e1bc853483c7 0xbc2141c0750a02) (w 0x2320b5c53902d6 0x18bc01f80f707aa 0x12bc02f803f8296 0xf9c1de83e302d6)) (q (w 0x13b4262851f02ea 0x23607980dd0a26 0x3520b5c15902d5 0x52c04a80ad061a) (w 0xf9c2ce83e30226 0x13b429b85b502e6 0x82c0f8805f0a26 0x3cc29c816b095e))))) (q (q (q (q (w 0x14040ac8283011a 0x940688076811b 0xcdc01681010056 0x12bc0818395072e) (w 0xa0c046815702b6 0x144c0ac85390a02 0x3d403a8534804b 0xae276850101e6)) (q (w 0xf9c1de83e3007d 0x9ec0fa402d80be 0x16d4105834f06e2 0xb428981730246) (w 0x131428f827f095e 0xb628981fd09da 0x9fc257815b0b41 0xb424b8087024e))) (q (q (w 0x13b4280802b004a 0x9628981590a72 0x7ea015c1e10af1 0xa3421683b103a2) (w 0x9b427684970576 0x5b429c402d8a5a 0x56401282fd007f 0x5f4042847a80eb)) (q (w 0x1d4070802d02da 0x14040ac8539004a 0x940ac803e805b 0x1de073847a807f) (w 0x12bc02f81e103ed 0x5e409e808704fe 0x14042968077007e 0x9401680170a66)))) (q (q (q (w 0x56429c807504da 0xb616a8500804b 0xc842e881d50325 0x9601284d6807f) (w 0x1d618386230331 0x1de17b83050b99 0xc82020c27f0081 0xfa046c2f7060a)) (q (w 0x2d4175403f842a 0x31406682ea815b 0x3460f38294819b 0x84a06ac09b01b1) (w 0xbdc07280b505b6 0x3d60168533004a 0x165c147826d0c31 0x12bc0ad817307de))) (q (q (w 0x6e41b581db0502 0x394181831f0642 0xba080c5010246 0x8c41e5829b0592) (w 0x17c08e80330afe 0x5c400484af04e6 0x76c133826b0132 0x35404682cb0372)) (q (w 0x14042e082f701ca 0x3d42998101004a 0x3d601685130a5a 0x22a080c2990415) (w 0x4bc1a68011079e 0x11341f88177026a 0x7841b083190aca 0x44428084c50a5e))))))) (q (q (q (q (q (q (w 0x11a008c2c1004a 0x37c0488433039e 0x14c4008837903c2 0x1404262852f0a3e) (w 0x4629b80250222 0x14040088101047d 0xc4401284d70a5a 0x3d4016851306fa)) (q (w 0x95420a401189ae 0x22e17f80b505d6 0x32c0bb81e10479 0xa6c04d80d301ba) (w 0xbfc05a82e90116 0x246012839d0246 0x82c1e5820305e5 0x35a06fc3110a02))) (q (q (w 0x24406f4101816a 0x41c045839c81bf 0x14b404880df0136 0x135c07a8011004a) (w 0x62008c02d0a26 0x254156402d818e 0xb340f483228117 0x4418684d68123)) (q (w 0x37e07e82248023 0x167a07ac12902e5 0x1a4173410386fe 0x44e0358008820f) (w 0x18a097c0e30ba9 0x35a000c001076e 0x33c1f2413581c6 0x18c1dc8412827b)))) (q (q (q (w 0x88a011c023012e 0xa031c181030a 0x59402c409781b2 0x56605f80028297) (w 0x8a20a5c0690295 0x25412e415b8172 0x8d40ef862a82cb 0x4bc001416b832e)) (q (w 0x5e60f0848082e3 0x942003c0070229 0xdc41b78215037a 0x16240b0848e82fb) (w 0x16242fc849282c3 0x66605c8216832f 0x24a0dec375093d 0x6f425140938266))) (q (q (w 0x186412b81528267 0x162064c1670192 0x79420a405982ce 0x59c17041bd869e) (w 0xe6c0e282ea839f 0x9d413883d083a3 0x77e1bb848683ab 0x796151829f06c5)) (q (w 0x40a077c0ef0119 0xe6c0ad4103870a 0x44e036811282b7 0x142a0efc1df08e9) (w 0xe6c00d41e786ea 0x862d580208037 0x7d6094823706d1 0xe5a052c0a507bd))))) (q (q (q (q (w 0xddc27e41f784aa 0x7f61bc84fc83f7 0x14d20b6c16d0031 0xddc2ae4203850e) (w 0x79c287421386f2 0x5f41ca41e78426 0x84e0cd854c82fb 0x156210ac2770971)) (q (w 0x8e429c401b8036 0x8542af42178946 0x1e60b78078842b 0xd2a00bc01702d9) (w 0xddc251416d833a 0xa1c121416f8922 0x5ee185817a833b 0xb7a048c3070121))) (q (q (w 0xc3c06a40298052 0x88e0cd850681ab 0x11d2112c3790a05 0xde4248422986f2) (w 0x8f6112853e846b 0x22031c0630a3d 0x8dc281423f81f2 0xb1400142438a02)) (q (w 0x99e18682e884a3 0x9ce2a182370a71 0x141a131c1f904c5 0xde4286427786f2) (w 0x90a141c55b0503 0x8f414182370416 0x71e02681c68417 0x3e607c806b02c5)))) (q (q (q (w 0x54205ec0bd05c5 0x66c10e4151847e 0x90e21085ab047b 0xc34060c0c10c6d) (w 0xa3e02680ec8507 0x542016c02d05e9 0xddc1114125824a 0xc24051415185b2)) (q (w 0xc601880568147 0x6fa02bc19709d1 0x3ac06c41978256 0x24607580908447) (w 0x35a145c2f70515 0x9aa14ac17701ba 0x35c001426b85ee 0x37406a8002853f))) (q (q (w 0x2d4069417582ea 0xa1c0e342a381c6 0x6ce18481b2838f 0x836106801d0bad) (w 0xd4029801d00f9 0x2bc132808e803b 0x66c169854e806b 0x23e21085ab0442)) (q (w 0x2be1cf8107096d 0x127c161803b011e 0x2ba132c0bf0a7e 0x2be1be81e7017e) (w 0x80400481f306b5 0x4ec1b8843f0b9e 0x14d411882370ab6 0xa6c06041f3850e)))))) (q (q (q (q (q (w 0x10fc2e781c90012 0x57428c42018736 0x12dc10081230272 0x23c1f88033020e) (w 0x9940f980af085a 0x79c14380bf0a6a 0x4ec11640af86fa 0x304169829a820f)) (q (w 0x41c21f85cf0012 0xf1a060c0bf0736 0x5ac30a827504e2 0x127c161803b011e) (w 0xdec29a84b70182 0x149c2a3828702d2 0x2fc0a280af0aba 0x16612b8058811f))) (q (q (w 0xa6a047c08f0a7d 0xbfc06982670136 0x23c0f3839b016a 0x33406581f6815f) (w 0x2bc060c39b05fe 0x6ca047c08f03ce 0x58402b40af816a 0xc2407285d480af)) (q (w 0x8ec01d821e820f 0x4d605a81348273 0xec40b9856b0c3d 0xac4069415d87e2) (w 0xa420b4c31b01a7 0x10841b481770626 0xefc1de856d07ce 0x63c0db80308367)))) (q (q (q (w 0x2c407080d68063 0x63e09f83728163 0x32c066825f0351 0x2fc06b80250736) (w 0xa52012c39b004a 0xe720dbc0bf061a 0x9626b830d004a 0xc60dd80890061)) (q (w 0x18b2044c0e50005 0x7aa0ddc3e708aa 0x104c10e82070656 0x6240f7860883d7) (w 0x16fc2d58021043a 0x6260cd82910842 0x14c054810d0bb1 0x2a602a8177003a))) (q (q (w 0x44c12980990249 0xe6c058410d8132 0x4341e140b184a2 0x2a40b9410d861a) (w 0xcb419882a08153 0xfe0e9803e824b 0x7420bcc17908f9 0x1b605b806d027a)) (q (w 0x40205bc0bf04cd 0x17ba070c0e10736 0x384001413d8736 0x26c18780da81c3) (w 0x74601e822081b7 0x38412841ef8472 0xa6014800883e7 0x15f20a6c14d01ad))))) (q (q (q (q (w 0x7e402841f7846e 0xa6149802880a3 0x2028c1ff00a1 0x51c03884c109fe) (w 0xe9c0b9801d00a6 0x87c20e83f10762 0xa038c03b0c2e 0xa1c131411b8236)) (q (w 0x806185823283ff 0x71a051c3070145 0xc3c13041c7800a 0x2de13780b68467) (w 0xd20b4c30702d1 0x454084820f003e 0xf409585e300a6 0x10741ec83a70476))) (q (q (w 0xda00fc5ab08aa 0x8ec0384035846e 0x42606e80d880e3 0x35a107c1010005) (w 0x29408c422b8456 0x139c1bc84f6814b 0x95e21082c684a7 0x79c1cd80c1041d)) (q (w 0x98e198821e84c3 0x99614d82470005 0x79c13282610cad 0x62e0c584fa84c3) (w 0x1412008c1f30021 0x145a132c54b06ee 0x714033426783c2 0x2d406680d680cf)))) (q (q (q (w 0x94412a839b0006 0x22e15f808a81af 0xc10780e303bd 0x35c0f882510736) (w 0x90c16340d784c2 0x90e1cd829e841f 0x87a0ddc23b0375 0x9462d5859d0096)) (q (w 0x20b2c16509f9 0xf6403e801d05de 0xd9c22e83b1074e 0x164c28e8345073e) (w 0x130c288829103b6 0x59212ac0390482 0xe41ec811705de 0xafc12a826682cb))) (q (q (w 0x10b422e829106d2 0x13a428d824102ca 0x8320b2c49300ae 0x59400141ab8356) (w 0x6b414e819282cb 0x83611b821c835b 0x7ba12ac2b707f9 0x5b40064261832a)) (q (w 0x27604e81b4801b 0x16ba0b6c237073d 0x6d601c82590256 0x88201fc0dd007d) (w 0x88a12cc19b046e 0x4ac08b42238612 0x74611d81d084cf 0x5a211dc28b04d5)))))))) (q (q (q (q (q (q (q (w 0x8ec2e68247018e 0x1384184824f011a 0x138407280d705ee 0x2361bb855d028a) (w 0x5a627080e30905 0x1382127c13b0239 0xa6c1bb855d048e 0xc0427b80d90136)) (q (w 0xb1a0b4c16909c2 0xef421080d70416 0x14fc1cd821b02d2 0x80c285808d0aaa) (w 0x5a627080bf011b 0xe6c27085ef0209 0x2340b484e1011e 0x23e0d481e6811b))) (q (q (w 0x23a082c13d09c1 0x142c02f84b70082 0x16c1cd84e10baa 0x1572020c105011a) (w 0x54c28583770182 0x16c0828041018a 0x10627082c5011a 0x134a046c09b04b9)) (q (w 0x352047c1f301b6 0x403e40c181ca 0x3160d6801480fb 0x932058c0b10005) (w 0x5ac0ea40d5861a 0x11da02ec07b00ba 0x1ee001839b026a 0x10204bc39b012d)))) (q (q (q (w 0x7e402040db8b7a 0x4f619e8040820b 0x1020a9c2990081 0xd4c0204169869e) (w 0x3ee07d804082d7 0xa6a07ec0fd0081 0x188402041ad864e 0x7e6305804083ab)) (q (w 0x102101c4630081 0x29c020421b857a 0x8b6193822c814f 0x102090c1210081) (w 0x89c020419d833a 0x661938018844f 0x102085c10b0081 0xbe4020424d84b6))) (q (q (w 0x4e009804084b7 0x1020e5c1cb0081 0x5ec02040ed81da 0x6f60de804082f7) (w 0x79a135c6250081 0xc9c00b41e7864e 0x7c60f88040802f 0xb206fc0df0081)) (q (w 0xa3c020402d864e 0x82e193820a84df 0x1020ffc1ff0081 0x80402042718c1a) (w 0x9d61a880408403 0x4ca014c0290081 0x1440204133864e 0x5600a804080a3))))) (q (q (q (q (w 0x102129c32704a5 0x20c020406780ce 0x3600680408107 0x18ea020c0c50081) (w 0x6dc00140c583c2 0xa3e0a980b68517 0xc0c18280890371 0x32c03b40898b6e)) (q (w 0x36c1818089072e 0xc0c0448397018e 0xb4407f832480ef 0x93413d80cb005e) (w 0x1dc017c1f102d2 0x7a412440778606 0x6b40cc80d68113 0x2c01840ff80ee))) (q (q (w 0x3940c780a1000a 0x92c144807503a6 0xb44044811101fe 0x5c13f83030b6e) (w 0x73c06b400b80ee 0x6b4016400b8016 0xba200bc0770016 0xc0c18f80c701a6)) (q (w 0x640658017060e 0x2e00180770016 0x8f200bc1af08c1 0x662d58021040e) (w 0xbdc10d80170325 0xba00bc1530592 0x9cc2af402185ee 0x294079813c805b)))) (q (q (q (w 0xbe04a8195056a 0x152018c03d04cd 0x14e0e680530356 0x18a02ac2870589) (w 0x135203ac51f0086 0x55c11d4077815e 0x4a40bb80f501ba 0x64c10c80408113)) (q (w 0x54c10182c9044e 0x13fc1bb852a8083 0x76c15f825d0b26 0x76415782a9012a) (w 0x60420c840b0b0e 0x14a2050c1870306 0x158429040a581ae 0x832063c40d015f))) (q (q (w 0x2ba069c1850302 0x31c21d40af8816 0x60406b852907ea 0x149429181870306) (w 0x60406340e580ee 0x31e03b85250306 0x254072825d09a9 0x61c063843b055e)) (q (w 0x1062063c5230302 0x60c0c08075015e 0xc3c32780770a4a 0x93a03ac4d5018e) (w 0x18c24a85290066 0xa142d28239046e 0x6042b081e10812 0x1d427581850306)))))) (q (q (q (q (q (w 0x1d427580fb0a3e 0x8dc05240778a42 0x60c0c081e1050a 0x147c03b8521030a) (w 0x71409840778a4a 0xc2c0a980df0012 0x13ac08282870346 0x18bc25640a580ea)) (q (w 0xcc041806709fe 0x41414381a70012 0x19e03a84eb038e 0x6040ce82310189) (w 0x149403b85210306 0xec40338076815f 0x60c2908561081e 0x29405781810a4a))) (q (q (w 0xbb426a406780ee 0x4e009806708f2 0x76c09b82dd07ed 0x18ec294800d092a) (w 0x77405582450012 0x540e181c70462 0x60c0c083050082 0x19c0098105050e)) (q (w 0x1d427581f30a22 0x101a006c1ff0a42 0x8c427f84ad007e 0x9bc03580650146) (w 0x1407e80a7009a 0x1d427581f30a22 0x9b414380670a42 0x6c413e806e800b)))) (q (q (q (w 0x17fc02780ed03f2 0xa1c03a84eb0012 0x140068013020a 0x17040334005801a) (w 0xe6c17d80ac801b 0x560a985948027 0x93c21f80fd0011 0x8e401984950276)) (q (w 0x714050821d00c6 0x60400a80130a46 0x13ac00684d5030a 0x147c033852100ea) (w 0x284291400d800a 0x147c06980670182 0x1d42758521000a 0x34294400589aa))) (q (q (w 0x3e40044005800a 0xfc40848176801b 0x13fc04680c68027 0x1d4275800506f2) (w 0xa0c006400589aa 0xcac061400d8132 0x560f082c1041e 0x35c14082250416)) (q (w 0x6b405b80550022 0x38c121403f854a 0x13608685088083 0x13e1bc808d08e9) (w 0x8a4006c00d04b9 0x132027c04f035a 0xfe13b8379007e 0x8a202ac2db01b1))))) (q (q (q (q (w 0xfc17b805501d6 0x6b400680d703ce 0xc34151400d861a 0xc006804f0136) (w 0xa341968006801b 0x9040958039006e 0xcc08f8086800f 0x13e0a98120807f)) (q (w 0x54c10082970279 0x45408b80f3012a 0x35a02ac3ab0ada 0x334065825f0352) (w 0x18e001839b0202 0xe6c17b80170b99 0x54c05a822a80cb 0x8dc0c440678736))) (q (q (w 0x14242847f08de 0x19c0bc82870022 0x19e114847d0006 0xe6c114801703bd) (w 0x1bc0e081de80df 0x19e06b80670006 0x24a037c2390521 0x18409680a901ee)) (q (w 0x12a401d857f011e 0x4425984ab094a 0xe9c1d883f1050e 0x1860028291085a) (w 0xc0402dc05b01a9 0x195c12f817a80eb 0x236109863080ef 0x24e21c82e504d1)))) (q (q (q (w 0x2a2000c0050001 0x140c44099800a 0x1f6002807c8143 0x6202ec00500b9) (w 0x140294019800a 0x14e0348270800b 0xfc41d883a70131 0xc3409a40a3885a)) (q (w 0x276187809c814b 0x6a010c02100c9 0x133405081db03c2 0xa1c008854306f2) (w 0xa1c1398487028a 0x16ac0eb82208037 0x76c01d855f0376 0x7842ac80d700cb))) (q (q (w 0x85c0f9851d0736 0x157a053c0110946 0xe9c04c813701ae 0xa4421683f10762) (w 0x128c10b803b014e 0x51400884cd0a96 0xc6204cc1f30a3a 0x3741d6819500fe)) (q (w 0x78404b8427059e 0x121a03fc39b058e 0x35c001839b025e 0x10b404d8012812f) (w 0x1474167806f05b2 0x19402640a783e6 0x26409b80a703c2 0x157c29c839b0946))))))) (q (q (q (q (q (w 0x7aa032c1f30a3a 0x11c15f82d70572 0x5cc0bb8369021e 0x157c266854b0af6) (w 0x143a023c1f30a3a 0xf742bf85cb028e 0x5d40e4811b0066 0x11c091843f0136)) (q (w 0x10842d584250ada 0x784163842d07e2 0x147400180650a72 0x150c04b802d03e6) (w 0x5400c4047850e 0x15b4023855303ee 0x13341638421084a 0x25c016855f0a72))) (q (q (w 0x143a00ac543050e 0x15642af801b020e 0x25c0018553002a 0xc00a85590182) (w 0xac4009845c802b 0x69415f81bf03ea 0x3ac04882330646 0xb41cd81db090e)) (q (w 0x150c14385390086 0x157c00a84fb0252 0x94402a401b812e 0xa442bd8421084a) (w 0x150c094801b008f 0x10c04b802d0abe 0xa1c29c801509f6 0x13ec02180468037)))) (q (q (q (w 0x33c23440478a72 0x76c2438321010a 0x48c007850e80cb 0x1942bf804700be) (w 0x150c1cd80810976 0x3a429c84fb0086 0x8bc04a8222801f 0x76c2438323057e)) (q (w 0x3c251812b008e 0xe6c00d851d01d2 0xb42af85430a72 0x5427d8287012e) (w 0x121c073817e801f 0x4a4095851d0946 0x15640f080470246 0x157c2a18003001e))) (q (q (w 0x13ec1438097005a 0x22c191400f802a 0x156400180eb0446 0x121c0ed81e10b0e) (w 0xb6412c862b0832 0x13ec021800f0aa6 0x25c2af802d002a 0xe6c14385390a86)) (q (w 0x560958004801f 0x53c0b180cb0299 0x3ec001830d017e 0xa408e401b8a1e) (w 0x6a014c0fb0216 0x12c1b3401b828a 0x7403e40478252 0x17dc1ef83a5075e))))) (q (q (q (w 0x7400040398072 0x127410981d08003 0x76c2cb806e803b 0x196210839e8097) (w 0x8fa03ec1a101ad 0x174c0e5406d80da 0xaea040c3d304be 0xf4a042c28700c6)) (q (w 0x3a036c06d0226 0x2fc020408b86ea 0x44001847b0123 0x8b429c4097850e) (w 0x266143801106ea 0x16e30f805b0005 0x15b42d281910c05 0x29c1f5828a814f))) (q (w 0x16a2053c085026e 0x14342a8805b0336 0x169413181148153 0x7cc1df80570756) (w 0x9428684f900b6 0x55c379010e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,5801462419664885660257522238578713),(1,174),(2,46525008323715867382412655021611229206),(3,4464630033127347511321),(5,16980516919),(6,1499251),(7,16913260668),(8,14362820694),(9,15975952320762193911864),(10,381136357553358569743388005309679308840982),(11,1139543212849684594),(12,124825907926790698598850594),(13,1135009922716500082),(14,846823530906563873359207784503),(15,849264348114804446113095409689),(16,1139543211842601074),(17,4206235996808101986331),(18,14362787926),(20,846779546632380530),(21,4464621029226963206169),(22,1135043459901522009),(23,4949479931739378680936744920473622),(24,11437526309087280939033),(26,4464634536726975143992),(27,4464634536726975152184),(28,1785067464219673320949038641807385),(31,963871486468358167),(32,122607291941009),(35,7626953570371634206016490975977494),(36,824256600088977543),(37,1932159145617317913),(38,1080964527627829306),(39,1135043461042815090),(40,950343094393421938),(41,842273747042017394),(42,127247965455200005283831830),(43,1116998272919207993),(44,139103188000955),(45,157242712842265),(46,30226724577598625403871259),(48,38385981816191906452793112953870319641),(49,2040031),(50,1855551772463661085),(51,14966800528),(54,122608097353862),(55,1585320400987488281),(56,56219515116004346255835161),(58,1288132309509922871),(59,127005002784882),(60,1139516820946133137),(61,14966849600),(62,16980582620),(63,571995701889117195141569503257),(64,8781654584619269767282),(65,102816619257970),(66,14966521945),(67,117659959230487),(68,11807055750379109621815),(69,16913260659),(70,72544035183608147294240793),(71,15503646784),(72,122608097288337),(73,74962440743135703331070106),(75,1826902),(76,136354408063062),(78,9150666051479267565703),(79,1040432681274515591),(80,34458186325193663852445730),(81,874015894127888561545417007126),(82,1433745),(83,4523440377132661012146585925263382),(84,614087777147791399817660538902),(85,614082943732197454962865405977),(88,1581243),(89,96218744242310),(91,15168135343),(94,102816284008587),(96,132506654793903),(100,1139544862049951931),(104,132505379938449),(107,2039994),(109,129757875617906),(111,124257096065138),(112,1827009),(119,139104395853969),(120,1139543210836107409),(125,102816619585650),(126,100617327632498),(129,4612231005115496538168),(133,842274297670066290),(144,1135043460707270770),(146,4464630027627306311705),(153,138548666589208),(156,1540297598853333017),(165,1532061),(168,1135033562417520711),(169,15504007282),(170,842274297670353043),(172,1532075),(173,124259780747418),(174,130873119857255742324539417),(175,4612122915974116999197),(176,1116992773347090489),(178,74960485185570016083058752),(180,139104933027954),(181,139104664330354),(182,12987070844371909402653),(183,138550948593688),(184,15973441681),(190,76473745668169972097417368),(197,138550948839478),(198,4464548965583463874585),(203,4827785482278861670450123669446678),(207,139104194674893),(214,15436898419),(217,86744892178375571109584952),(218,544965794837250073),(219,1441254696840339512),(222,9335174027361587183730),(223,4827785482278861670450123736801302),(228,1040432681274695830),(232,12618117929805699014681),(234,1017928977057505394),(241,227053110976534),(242,206716307021912),(243,16912957555),(247,12618009843414642122777),(249,193),(253,105565599539264),(254,105565599457344),(256,127558852329586),(260,1080966175620202523),(261,1117010367815245913),(264,16912957536),(265,1080990361923018823),(266,9298275991627162722397),(269,139104060350578),(274,12483190880),(278,139104865443955),(282,102264782872600),(291,16980394159),(297,102266796138550),(298,64683139704580399499280409),(299,226506979418200),(300,12618117938603604238358),(301,1098993770350174322),(304,12618469216075332902937),(306,16912957541),(309,134155922456690),(314,102816619380850),(316,8781690634857973473415),(320,136351925076083),(325,175934410334264),(327,127006143799410),(354,1818799),(355,193521630584920),(359,436896997980028953),(361,127005875364010),(384,157236001693722),(467,3547417),(469,3449143),(472,3547423),(478,3383583),(480,1116998272918749241),(489,12550815898),(492,3547447),(507,596759038729620380977033912376),(509,1040432130444902538),(545,103674724075314193145274424),(691,2629919),(692,1117019159009239136),(694,3449209),(701,4464634536726706651192),(703,436897547735482390),(721,1544765462205054998),(722,3449175),(723,2810143),(725,3383639),(732,2892119),(753,13872496542762075086873),(769,13872496542762007986201),(781,157786428899416),(783,157236001456153),(789,3579064714900986707990),(803,396364600662245398),(804,396364600662482970)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2106565,get4 s2106565 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2106565 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x4ac01c805d0369 0x13042828125000e 0x1e1bc822504a6 0x7cc05381650a29) (w 0x9404380ab000e 0x1e1438085001a 0xa32006c0a300dd 0x12c1f74005800a)) (q (w 0xe6c17b808907ee 0xe607980388097 0x17617f80bb01b5 0x180c1a181ed04b5) (w 0x57420e845d0272 0xa037c13701f6 0x5c06f8009013a 0xe6c04ec15300ba))) (q (q (w 0x155c07580208147 0xb3c242800303c2 0x14dc05185510336 0x29e0038021850e) (w 0x14340538377001d 0x14e0ac8052814f 0xef4210828d042a 0x84143853700b6)) (q (w 0x860038085014e 0x187c0a380730045 0xdc22e82050762 0x9ac1a1836704aa) (w 0x8e09b807103da 0xde0428287011e 0x86c1fb80d100cd 0x32039c39b05ee)))) (q (q (q (w 0xac0f08545098e 0x110a015c03b026e 0x234104822104fe 0x23601d81370426) (w 0x1cc01b802b8056 0x1c0108097026e 0xde0f9807b010a 0x40c0c683810069)) (q (w 0x3c0fd8035826e 0x840f98085006e 0x1bc03d4037812e 0x840f98007006e) (w 0x9e40c94021812e 0x37c0cf816b0012 0xe6c0a9805d04d6 0x17c13f84b0806f))) (q (q (w 0x14b411086470886 0xdc29d4097850e 0x1c40f680970336 0xec03785030422) (w 0xa1c2968007010a 0x8428a8541026e 0x5242d1402183e6 0xefc0ca830103de)) (q (w 0xe6c0a98055032e 0x45201bc12b007a 0x115401dc3d903c6 0x54c0df406f88ba) (w 0x108400a828c80e3 0xb3c20e85ab074e 0x1c200ac1ef0c92 0x168c0f740718736))))) (q (q (q (q (w 0x1c4090819501e6 0xf6095803d02a6 0x8c03981e10119 0x2140b0818b001a) (w 0xa1c0438025000e 0x8427c84f1097e 0x18403c8472811b 0x13d40f0857f00be)) (q (w 0x17e273839b002e 0x76c0f080f109e9 0x1860cd82cf08e6 0x184279814100bd) (w 0x62c003808d09d2 0x841438025010e 0x3bc2ab405f810a 0x76c0f0800f090a))) (q (q (w 0x132c286800d06ee 0x8c015400d8a92 0xd4007804b050e 0x2140b0800d010a) (w 0xa1c0438025000e 0x462006c05f0042 0x108404a83d903c6 0x155c163807f085a)) (q (w 0xddc007839b002e 0x78407885568047 0x66c167848503b6 0xddc00780230aa2) (w 0x982011c51b0a1a 0x4ac01b8071003e 0x7c12c85068057 0x84c2648014806f)))) (q (q (q (w 0x10b401d8420802b 0x7940058015058e 0x4ac015803700de 0xe9c000401586fa) (w 0x7bc324816d083a 0x1540ca83bf084a 0x61bb812b00e2 0x16ac1d384210009)) (q (w 0x7bc32482cf083a 0xddc260800102a2 0x4ac00a800f04ca 0x94042800d0046) (w 0x840038287010e 0x5c4239400180be 0x8400080058736 0xef412b8556801b))) (q (q (w 0xdf4015805b002e 0x132c01c40158736 0x3c01e804f02be 0xa00ac145002a) (w 0x740d9802380ea 0xd4007801f0096 0x2140b080150152 0xa1c0438025000e)) (q (w 0x3400081450042 0x34058807a801b 0x7b401740018002 0x36038826b0402) (w 0x342b4800b0a79 0x178c1b48343057e 0x4ac281821100de 0xa9c29d400b8a82)))))) (q (q (q (q (q (w 0x1541b4803103a2 0x4ac2b683ab0b4a 0xefc011800a801b 0x42778541001a) (w 0x940038085010e 0x8d2000c2870042 0x87a003c001045a 0x15b41d585a5008e)) (q (w 0x400381328017 0x784077849c801b 0x18ac00ac46d03b6 0x27424d401d8336) (w 0x125c042839b003a 0x7e0008499050e 0x96c013809302a9 0x474028800903aa))) (q (q (w 0x20c07d810b0052 0xa342dc82588043 0x48c02781030936 0x3c0b780fb0042) (w 0x125c2508085003e 0x340008499050e 0x1094163849c803f 0x7424d8055002e)) (q (w 0x40c30d8022802f 0x15c00b800f02de 0xe6c006801f091e 0xa1c24b84a1010a) (w 0x3600084930932 0x28200bc05d07f5 0x3f400b849b002a 0x214091803f023a)))) (q (q (q (w 0x424c84970916 0xa1c00680870066 0x50c0104015800e 0x124c250808500e6) (w 0xa1c00680870002 0x15ea00bc015000e 0xb1c0f084210032 0x28c24d8017093a)) (q (w 0x122c0428007002a 0x424c84970942 0x1e143800d010e 0x5ba00ac0010265) (w 0x21c00a81230042 0x5ba00bc001050e 0x5c0af848900a6 0x21c003800f002a))) (q (q (w 0xa1c0428499001a 0x60f980010926 0x1e091815f095d 0x1f2006c0d70001) (w 0x34000801580b2 0x3240de40178116 0x4407d800102d2 0x1a00cc287004a)) (q (w 0x1b41e9810b00d2 0x21429680190036 0xa1c012801101f6 0x1e00b82870a26) (w 0xe6c00680fb0101 0x59c0be400d802e 0x46000828702d2 0x52c1de80650951))))) (q (q (q (q (w 0xa2a00cc08500b6 0xef403d83e7024e 0x3c00c801b80b6 0x3406b813f0022) (w 0x4600b8001000e 0x35c008801b09dd 0x1e0008007001a 0x35c1ba8015001d)) (q (w 0x1e0f980068023 0x54c05c807702b5 0x5600b800101ae 0x35c20e83b10045) (w 0x3424780870442 0x21400a849b0336 0x1c14384970002 0x72402280b28003))) (q (q (w 0x4c09182d3013e 0x1e04d80010736 0x82c1ba822d0059 0x1c216400d850e) (w 0x8b40268225058e 0xde4001808f0182 0x1422003c375001e 0xfac2128089058e)) (q (w 0x94c14081fd0016 0x104239401386f2 0x4a00ac0bf0046 0x4e1ba800f045a) (w 0x4c021822d04a5 0xfaa007c375001e 0x140c0db80430016 0x150428a83c109de)))) (q (q (q (w 0x340018007001e 0x1e008809906f2 0x9400a8567036d 0x91c0f3400b850e) (w 0x1c0d68003016e 0x294001400783e6 0x1ac13a400d80ce 0x3ec05e80490012)) (q (w 0x60008003000e 0x340018007051d 0x9642d38014800f 0xa1c00080250006) (w 0x3400080048013 0x1214004847e800b 0x10c00380030122 0x340008025000a))) (q (w 0xf040054005850e 0x400180050a2a 0xb140708063001a 0x6) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2936 := (m.lowC 56 0 [57, 58, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h15 h16 h31 h39 h55 h59 h61 h79 h86 h95 h97 h103 h109 h112 h117 h123 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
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
  have u71 := (R u7 Z300 7)
  have u8 := (R u39 (R u15 (R u7 Z309 7) 15) 39)
  have u5 := (R u39 (R u15 (R u7 Z315 7) 15) 39)
  have u3 := (R u39 (R u15 (R u7 Z318 7) 15) 39)
  have u23 := (R u39 (R u15 (R u7 Z320 7) 15) 39)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u84 := (R u86 (R u82 Z906 82) 86)
  have u90 := (R u86 (R u82 Z910 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2106565 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R Z2114 u97 97),Z3665,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z815,Z2374,(R Z3914 u8 8),Z815⟩,⟨(R (R Z1282 u81 81) u90 90),(R u117 (R u86 Z2789 86) 117),Z4054,(R (R Z1282 u81 81) u90 90)⟩,⟨(R u34 (R u1 Z1663 1) 34),(R u61 Z3184 61),(R u34 (R u1 Z1663 1) 34),(R u34 (R u1 Z1663 1) 34)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z2195 u47 47) u59 59),Z3758,(R u1 Z421 1)⟩,⟨(R (R Z964 u81 81) u84 84),(R u34 (R u18 Z2560 18) 34),Z3938,(R (R Z964 u81 81) u84 84)⟩,⟨(R (R Z1393 u95 95) u123 123),(R Z2909 u128 128),(R Z4085 u112 112),(R (R Z1393 u95 95) u123 123)⟩,⟨Z1782,Z3318,Z1782,Z1782⟩⟩,⟨⟨(R u15 Z525 15),Z2242,Z3817,(R u15 Z525 15)⟩,⟨(R u117 Z1065 117),Z2652,Z3985,(R u117 Z1065 117)⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R Z2964 u123 123) u125 125),(R Z4139 u112 112),(R (R Z1444 u84 84) u90 90)⟩,⟨(R (R (R Z1877 u5 5) u45 45) u53 53),Z3465,(R (R (R Z1877 u5 5) u45 45) u53 53),(R (R (R Z1877 u5 5) u45 45) u53 53)⟩⟩,⟨⟨(R u15 Z630 15),(R u109 Z2320 109),Z3868,(R u15 Z630 15)⟩,⟨(R u86 Z1210 86),(R u117 Z2736 117),(R Z4031 u23 23),(R u86 Z1210 86)⟩,⟨Z1529,Z3091,Z1529,Z1529⟩,⟨(R u39 Z2019 39),Z3579,(R u39 Z2019 39),(R u39 Z2019 39)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u34 Z2128 34),Z3683,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R (R Z827 u79 79) u112 112),Z2446,Z3918,(R (R Z827 u79 79) u112 112)⟩,⟨(R u18 Z1297 18),(R u127 Z2841 127),Z4061,(R u18 Z1297 18)⟩,⟨(R u34 Z1723 34),(R Z3203 u64 64),(R u34 Z1723 34),(R u34 Z1723 34)⟩⟩,⟨⟨(R u65 Z446 65),Z2218,Z3762,(R u65 Z446 65)⟩,⟨(R u18 Z982 18),(R (R Z2615 u55 55) u59 59),Z3944,(R u18 Z982 18)⟩,⟨Z1401,(R u61 Z2917 61),Z4099,Z1401⟩,⟨Z1799,Z3328,Z1799,Z1799⟩⟩,⟨⟨Z546,Z2258,Z3830,Z546⟩,⟨(R u86 (R u82 Z1109 82) 86),Z2671,Z4009,(R u86 (R u82 Z1109 82) 86)⟩,⟨(R u61 Z1466 61),Z2977,Z4149,(R u61 Z1466 61)⟩,⟨(R u34 Z1910 34),Z3495,(R u34 Z1910 34),(R u34 Z1910 34)⟩⟩,⟨⟨(R u109 Z654 109),(R (R u109 Z2327 109) u125 125),Z3875,(R u109 Z654 109)⟩,⟨Z1217,(R (R u117 Z2748 117) u125 125),Z4035,Z1217⟩,⟨Z1536,(R (R Z3096 u59 59) u64 64),Z1536,Z1536⟩,⟨Z2056,Z3615,Z2056,Z2056⟩⟩⟩,⟨⟨⟨Z185,(R u98 Z2145 98),Z3703,Z185⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R (R Z2460 u16 16) u47 47) u64 64),Z3924,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1341,Z2859,Z4065,Z1341⟩,⟨(R u98 Z1739 98),(R (R Z3224 u125 125) u128 128),(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨(R (R Z510 u66 66) u90 90),Z2223,Z3773,(R (R Z510 u66 66) u90 90)⟩,⟨(R u86 Z1051 86),Z2624,(R Z3952 u112 112),(R u86 Z1051 86)⟩,⟨Z1410,(R u61 Z2931 61),Z4118,Z1410⟩,⟨(R u98 Z1827 98),Z3339,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩,⟨⟨(R Z560 u79 79),(R Z2271 u112 112),Z3849,(R Z560 u79 79)⟩,⟨(R u86 (R u82 Z1121 82) 86),Z2690,(R Z4018 u23 23),(R u86 (R u82 Z1121 82) 86)⟩,⟨(R (R Z1496 u95 95) u125 125),Z2994,Z4156,(R (R Z1496 u95 95) u125 125)⟩,⟨(R u98 Z1936 98),Z3505,(R u98 Z1936 98),(R u98 Z1936 98)⟩⟩,⟨⟨Z677,Z2342,(R (R Z3900 u8 8) u23 23),Z677⟩,⟨Z1228,Z2753,Z4042,Z1228⟩,⟨(R u86 Z1546 86),(R (R Z3120 u123 123) u128 128),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2080,Z3619,Z2080,Z2080⟩⟩⟩,⟨⟨⟨(R u86 Z287 86),(R u98 Z2160 98),Z3721,(R u86 Z287 86)⟩,⟨Z960,(R u117 Z2525 117),(R Z3931 u112 112),Z960⟩,⟨(R (R Z1367 u31 31) u59 59),(R (R Z2884 u55 55) u64 64),Z4076,(R (R Z1367 u31 31) u59 59)⟩,⟨(R u39 Z1752 39),(R Z3229 u128 128),(R u39 Z1752 39),(R u39 Z1752 39)⟩⟩,⟨⟨(R u15 Z518 15),Z2230,Z3789,(R u15 Z518 15)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z2642 u123 123),Z3959,(R u117 (R u86 Z1058 86) 117)⟩,⟨Z1426,Z2948,Z4123,Z1426⟩,⟨(R u98 Z1837 98),Z3449,(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩,⟨⟨Z615,(R u109 Z2307 109),Z3861,Z615⟩,⟨(R (R Z1180 u71 71) u95 95),(R u117 Z2727 117),(R (R Z4025 u23 23) u112 112),(R (R Z1180 u71 71) u95 95)⟩,⟨Z1501,(R (R Z3015 u90 90) u114 114),Z4164,Z1501⟩,⟨(R (R (R u39 Z1979 39) u47 47) u55 55),Z3572,(R (R (R u39 Z1979 39) u47 47) u55 55),(R (R (R u39 Z1979 39) u47 47) u55 55)⟩⟩,⟨⟨Z723,(R u109 Z2361 109),(R Z3904 u8 8),Z723⟩,⟨Z1273,(R u117 Z2782 117),Z4048,Z1273⟩,⟨(R (R Z1654 u95 95) u128 128),(R u63 (R u61 Z3137 61) 63),(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩,⟨(R u109 Z2102 109),Z3637,(R u109 Z2102 109),(R u109 Z2102 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2117,Z3668,(R u65 Z24 65)⟩,⟨Z817,Z2375,(R Z3915 u8 8),Z817⟩,⟨(R (R Z1283 u81 81) u90 90),(R u86 Z2794 86),(R Z4056 u112 112),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u34 (R u1 Z1666 1) 34),(R u61 Z3185 61),(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z2196 u47 47) u59 59),Z3759,(R u1 Z424 1)⟩,⟨(R (R Z966 u81 81) u84 84),(R u34 (R u18 Z2561 18) 34),Z3939,(R (R Z966 u81 81) u84 84)⟩,⟨Z1394,(R Z2910 u128 128),Z4091,Z1394⟩,⟨Z1792,Z3321,Z1792,Z1792⟩⟩,⟨⟨(R u15 Z531 15),Z2252,Z3823,(R u15 Z531 15)⟩,⟨(R u117 Z1069 117),Z2653,Z3987,(R u117 Z1069 117)⟩,⟨(R (R Z1446 u84 84) u90 90),Z2965,(R Z4140 u112 112),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u117 (R u109 Z1886 109) 117),Z3467,(R u117 (R u109 Z1886 109) 117),(R u117 (R u109 Z1886 109) 117)⟩⟩,⟨⟨(R (R Z643 u5 5) u45 45),(R (R u109 Z2323 109) u125 125),Z3871,(R (R Z643 u5 5) u45 45)⟩,⟨(R u86 Z1211 86),(R u117 Z2738 117),(R Z4032 u23 23),(R u86 Z1211 86)⟩,⟨Z1530,(R (R Z3092 u59 59) u64 64),Z1530,Z1530⟩,⟨Z2025,Z3589,Z2025,Z2025⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u34 Z2132 34),Z3684,(R u65 Z128 65)⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2456 u47 47) u64 64),Z3920,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u18 Z1303 18),(R u127 (R u117 Z2843 117) 127),Z4062,(R u18 Z1303 18)⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3220,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨(R u65 Z449 65),(R Z2219 u123 123),Z3763,(R u65 Z449 65)⟩,⟨(R u18 Z983 18),(R (R Z2616 u55 55) u59 59),Z3945,(R u18 Z983 18)⟩,⟨Z1404,(R u61 Z2918 61),Z4101,Z1404⟩,⟨(R u34 Z1812 34),Z3333,(R u34 Z1812 34),(R u34 Z1812 34)⟩⟩,⟨⟨Z547,Z2259,Z3831,Z547⟩,⟨(R u86 (R u82 Z1113 82) 86),Z2678,Z4013,(R u86 (R u82 Z1113 82) 86)⟩,⟨(R Z1468 u31 31),Z2978,Z4151,(R Z1468 u31 31)⟩,⟨(R u34 Z1911 34),Z3496,(R u34 Z1911 34),(R u34 Z1911 34)⟩⟩,⟨⟨(R u109 Z663 109),(R (R u109 Z2328 109) u125 125),Z3881,(R u109 Z663 109)⟩,⟨Z1218,(R (R u117 Z2750 117) u125 125),Z4036,Z1218⟩,⟨(R u86 Z1540 86),Z3112,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R (R Z2059 u103 103) u112 112),Z3616,(R (R Z2059 u103 103) u112 112),(R (R Z2059 u103 103) u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),(R u98 Z2151 98),Z3706,(R u65 Z237 65)⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),(R (R Z2461 u16 16) u64 64),Z3925,(R (R u18 (R Z900 u2 2) 18) u22 22)⟩,⟨(R (R Z1363 u31 31) u59 59),Z2878,Z4068,(R (R Z1363 u31 31) u59 59)⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z3225 u125 125) u128 128),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩,⟨⟨Z512,Z2224,Z3774,Z512⟩,⟨(R u86 Z1052 86),Z2633,Z3953,(R u86 Z1052 86)⟩,⟨Z1411,(R Z2936 u59 59),Z4120,Z1411⟩,⟨(R u98 Z1828 98),Z3437,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩,⟨⟨(R Z588 u16 16),(R u109 Z2303 109),Z3854,(R Z588 u16 16)⟩,⟨(R Z1177 u95 95),(R (R Z2696 u84 84) u114 114),(R Z4019 u23 23),(R Z1177 u95 95)⟩,⟨(R (R Z1497 u95 95) u125 125),Z2997,Z4157,(R (R Z1497 u95 95) u125 125)⟩,⟨(R u98 Z1942 98),Z3506,(R u98 Z1942 98),(R u98 Z1942 98)⟩⟩,⟨⟨Z681,Z2343,(R Z3901 u8 8),Z681⟩,⟨Z1235,Z2767,Z4044,Z1235⟩,⟨(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R Z3122 u123 123) u128 128),(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R (R Z1629 u16 16) u31 31) u64 64)⟩,⟨(R Z2089 u45 45),Z3620,(R Z2089 u45 45),(R Z2089 u45 45)⟩⟩⟩,⟨⟨⟨(R Z400 u71 71),Z2170,Z3722,(R Z400 u71 71)⟩,⟨Z961,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3934,Z961⟩,⟨(R (R Z1389 u95 95) u123 123),Z2904,Z4077,(R (R Z1389 u95 95) u123 123)⟩,⟨(R u39 Z1763 39),(R u127 Z3260 127),(R u39 Z1763 39),(R u39 Z1763 39)⟩⟩,⟨⟨(R u15 Z519 15),Z2233,Z3791,(R u15 Z519 15)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z2645 u123 123),Z3960,(R u117 (R u86 Z1059 86) 117)⟩,⟨Z1430,(R (R Z2959 u123 123) u125 125),(R Z4135 u112 112),Z1430⟩,⟨(R u98 Z1838 98),Z3452,(R u98 Z1838 98),(R u98 Z1838 98)⟩⟩,⟨⟨Z618,(R u109 Z2313 109),Z3863,Z618⟩,⟨(R (R Z1181 u71 71) u95 95),(R u117 Z2729 117),(R Z4026 u23 23),(R (R Z1181 u71 71) u95 95)⟩,⟨Z1503,(R (R Z3016 u90 90) u114 114),Z4165,Z1503⟩,⟨Z2011,Z3575,Z2011,Z2011⟩⟩,⟨⟨(R u15 (R u7 Z735 7) 15),(R u109 Z2363 109),(R Z3907 u8 8),(R u15 (R u7 Z735 7) 15)⟩,⟨Z1274,(R u117 (R u86 Z2783 86) 117),Z4049,Z1274⟩,⟨(R (R Z1655 u95 95) u128 128),(R u61 (R (R Z3149 u45 45) u53 53) 61),(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩,⟨(R u109 Z2103 109),Z3639,(R u109 Z2103 109),(R u109 Z2103 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u34 Z2122 34),Z3670,(R u65 Z25 65)⟩,⟨Z820,(R Z2381 u112 112),(R Z3916 u8 8),Z820⟩,⟨(R (R Z1285 u81 81) u90 90),(R u127 (R u117 Z2834 117) 127),Z4057,(R (R Z1285 u81 81) u90 90)⟩,⟨(R u34 (R u1 Z1668 1) 34),(R u61 Z3187 61),(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩⟩,⟨⟨(R u65 Z440 65),Z2198,Z3760,(R u65 Z440 65)⟩,⟨(R u18 Z974 18),Z2594,Z3941,(R u18 Z974 18)⟩,⟨Z1395,(R Z2911 u128 128),Z4095,Z1395⟩,⟨(R (R Z1794 u97 97) u103 103),Z3325,(R (R Z1794 u97 97) u103 103),(R (R Z1794 u97 97) u103 103)⟩⟩,⟨⟨Z541,Z2253,Z3826,Z541⟩,⟨(R u86 (R u82 Z1103 82) 86),Z2654,Z3995,(R u86 (R u82 Z1103 82) 86)⟩,⟨Z1447,Z2966,Z4141,Z1447⟩,⟨(R u117 (R u109 Z1898 109) 117),Z3488,(R u117 (R u109 Z1898 109) 117),(R u117 (R u109 Z1898 109) 117)⟩⟩,⟨⟨(R u109 Z651 109),(R (R u109 Z2325 109) u125 125),Z3873,(R u109 Z651 109)⟩,⟨(R u86 Z1212 86),(R u117 Z2745 117),(R Z4033 u23 23),(R u86 Z1212 86)⟩,⟨(R u86 Z1534 86),(R (R Z3093 u59 59) u64 64),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2028,Z3613,Z2028,Z2028⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u34 Z2135 34),Z3686,(R u65 Z129 65)⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R (R Z2458 u16 16) u47 47) u64 64),(R Z3922 u23 23),(R u18 (R u1 Z836 1) 18)⟩,⟨(R u18 Z1305 18),(R u127 (R u117 Z2847 117) 127),Z4063,(R u18 Z1305 18)⟩,⟨(R u98 Z1735 98),Z3222,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨(R u65 Z452 65),(R Z2221 u123 123),Z3764,(R u65 Z452 65)⟩,⟨Z1023,(R (R Z2619 u55 55) u59 59),Z3947,Z1023⟩,⟨Z1406,(R u61 Z2919 61),(R Z4115 u112 112),Z1406⟩,⟨(R u34 Z1813 34),Z3335,(R u34 Z1813 34),(R u34 Z1813 34)⟩⟩,⟨⟨Z554,Z2265,Z3832,Z554⟩,⟨(R u86 (R u82 Z1115 82) 86),Z2679,Z4015,(R u86 (R u82 Z1115 82) 86)⟩,⟨Z1481,Z2990,Z4154,Z1481⟩,⟨(R u34 Z1916 34),Z3498,(R u34 Z1916 34),(R u34 Z1916 34)⟩⟩,⟨⟨(R u109 Z664 109),Z2329,(R Z3895 u8 8),(R u109 Z664 109)⟩,⟨(R u86 Z1223 86),(R (R u117 Z2751 117) u125 125),Z4039,(R u86 Z1223 86)⟩,⟨(R u86 Z1541 86),(R (R Z3118 u123 123) u128 128),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2064,Z3617,Z2064,Z2064⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),(R u98 Z2154 98),Z3716,(R u65 Z238 65)⟩,⟨Z917,Z2488,Z3926,Z917⟩,⟨(R (R Z1364 u31 31) u59 59),(R (R Z2880 u55 55) u64 64),(R Z4070 u112 112),(R (R Z1364 u31 31) u59 59)⟩,⟨Z1746,(R (R Z3226 u125 125) u128 128),Z1746,Z1746⟩⟩,⟨⟨(R u15 Z513 15),Z2228,Z3784,(R u15 Z513 15)⟩,⟨(R u117 (R u86 Z1053 86) 117),Z2636,Z3957,(R u117 (R u86 Z1053 86) 117)⟩,⟨Z1412,Z2946,Z4121,Z1412⟩,⟨(R u98 Z1829 98),Z3439,(R u98 Z1829 98),(R u98 Z1829 98)⟩⟩,⟨⟨(R Z590 u16 16),(R u109 Z2304 109),Z3858,(R Z590 u16 16)⟩,⟨(R Z1178 u71 71),(R (R Z2697 u84 84) u114 114),(R Z4020 u23 23),(R Z1178 u71 71)⟩,⟨(R (R Z1499 u95 95) u125 125),Z3003,Z4162,(R (R Z1499 u95 95) u125 125)⟩,⟨(R u98 Z1948 98),Z3524,(R u98 Z1948 98),(R u98 Z1948 98)⟩⟩,⟨⟨(R Z694 u16 16),Z2344,(R Z3902 u8 8),(R Z694 u16 16)⟩,⟨Z1248,(R (R Z2778 u22 22) u53 53),Z4046,Z1248⟩,⟨(R (R (R Z1630 u16 16) u31 31) u64 64),(R u63 (R u61 Z3125 61) 63),(R (R (R Z1630 u16 16) u31 31) u64 64),(R (R (R Z1630 u16 16) u31 31) u64 64)⟩,⟨(R u109 Z2091 109),Z3632,(R u109 Z2091 109),(R u109 Z2091 109)⟩⟩⟩,⟨⟨⟨(R u1 Z411 1),(R (R Z2191 u47 47) u59 59),Z3724,(R u1 Z411 1)⟩,⟨Z962,(R u34 (R u18 Z2551 18) 34),Z3936,Z962⟩,⟨(R (R Z1390 u95 95) u123 123),(R Z2906 u128 128),Z4078,(R (R Z1390 u95 95) u123 123)⟩,⟨Z1780,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z1780,Z1780⟩⟩,⟨⟨Z522,Z2235,Z3799,Z522⟩,⟨Z1063,(R Z2646 u123 123),(R Z3981 u23 23),Z1063⟩,⟨Z1439,(R (R Z2960 u123 123) u125 125),(R Z4137 u112 112),Z1439⟩,⟨(R u98 Z1839 98),Z3460,(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩,⟨⟨(R u15 Z619 15),(R u109 Z2315 109),Z3864,(R u15 Z619 15)⟩,⟨Z1182,(R u117 Z2732 117),(R Z4028 u23 23),Z1182⟩,⟨Z1516,(R (R Z3017 u90 90) u114 114),Z4166,Z1516⟩,⟨(R u39 Z2014 39),Z3577,(R u39 Z2014 39),(R u39 Z2014 39)⟩⟩,⟨⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u109 Z2364 109),(R (R Z3909 u8 8) u112 112),(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47)⟩,⟨Z1277,(R u117 Z2787 117),Z4050,Z1277⟩,⟨(R (R Z1656 u95 95) u128 128),Z3177,(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩,⟨Z2106,Z3641,Z2106,Z2106⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u34 Z2125 34),Z3680,(R u65 Z28 65)⟩,⟨(R (R Z825 u79 79) u112 112),(R u127 (R u109 Z2420 109) 127),(R Z3917 u8 8),(R (R Z825 u79 79) u112 112)⟩,⟨(R (R Z1286 u81 81) u90 90),(R u127 Z2837 127),Z4059,(R (R Z1286 u81 81) u90 90)⟩,⟨(R u34 (R u1 Z1669 1) 34),Z3194,(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩⟩,⟨⟨(R u65 Z443 65),(R Z2217 u123 123),Z3761,(R u65 Z443 65)⟩,⟨(R u18 Z981 18),Z2604,(R Z3943 u23 23),(R u18 Z981 18)⟩,⟨Z1400,Z2912,Z4097,Z1400⟩,⟨(R (R Z1795 u97 97) u103 103),Z3327,(R (R Z1795 u97 97) u103 103),(R (R Z1795 u97 97) u103 103)⟩⟩,⟨⟨Z542,Z2257,Z3829,Z542⟩,⟨(R u86 (R u82 Z1107 82) 86),Z2665,Z4005,(R u86 (R u82 Z1107 82) 86)⟩,⟨(R u61 Z1457 61),Z2969,Z4147,(R u61 Z1457 61)⟩,⟨Z1905,Z3489,Z1905,Z1905⟩⟩,⟨⟨(R u109 Z653 109),(R (R u109 Z2326 109) u125 125),Z3874,(R u109 Z653 109)⟩,⟨Z1216,(R (R u117 Z2747 117) u125 125),Z4034,Z1216⟩,⟨(R u86 Z1535 86),(R (R Z3094 u59 59) u64 64),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2053,Z3614,Z2053,Z2053⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u34 Z2137 34),Z3688,(R u65 Z130 65)⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R (R Z2459 u16 16) u47 47) u64 64),Z3923,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u18 Z1306 18),(R u127 Z2850 127),Z4064,(R u18 Z1306 18)⟩,⟨(R u98 Z1736 98),Z3223,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨Z498,(R Z2222 u123 123),Z3765,Z498⟩,⟨(R (R (R (R Z1046 u5 5) u22 22) u23 23) u53 53),(R (R Z2620 u55 55) u59 59),Z3950,(R (R (R (R Z1046 u5 5) u22 22) u23 23) u53 53)⟩,⟨Z1407,Z2922,Z4116,Z1407⟩,⟨(R u98 Z1826 98),Z3337,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩,⟨⟨Z558,Z2269,Z3833,Z558⟩,⟨(R u86 (R u82 Z1120 82) 86),Z2681,(R Z4017 u23 23),(R u86 (R u82 Z1120 82) 86)⟩,⟨(R (R Z1495 u95 95) u125 125),Z2992,Z4155,(R (R Z1495 u95 95) u125 125)⟩,⟨(R u34 Z1922 34),Z3500,(R u34 Z1922 34),(R u34 Z1922 34)⟩⟩,⟨⟨(R Z665 u79 79),Z2341,(R Z3898 u8 8),(R Z665 u79 79)⟩,⟨(R u86 Z1224 86),(R (R u117 Z2752 117) u125 125),(R Z4041 u112 112),(R u86 Z1224 86)⟩,⟨Z1542,(R (R Z3119 u123 123) u128 128),Z1542,Z1542⟩,⟨Z2068,Z3618,Z2068,Z2068⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),(R u98 Z2157 98),Z3719,(R u65 Z239 65)⟩,⟨(R (R Z938 u3 3) u23 23),(R Z2513 u53 53),Z3929,(R (R Z938 u3 3) u23 23)⟩,⟨(R (R Z1366 u31 31) u59 59),(R (R Z2883 u55 55) u64 64),Z4075,(R (R Z1366 u31 31) u59 59)⟩,⟨(R u39 Z1751 39),(R (R Z3227 u125 125) u128 128),(R u39 Z1751 39),(R u39 Z1751 39)⟩⟩,⟨⟨Z516,Z2229,Z3787,Z516⟩,⟨(R u86 Z1057 86),(R Z2641 u123 123),Z3958,(R u86 Z1057 86)⟩,⟨Z1413,Z2947,Z4122,Z1413⟩,⟨(R u98 Z1836 98),Z3445,(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩,⟨⟨Z613,(R u109 Z2306 109),Z3860,Z613⟩,⟨(R (R Z1179 u71 71) u95 95),(R (R Z2699 u84 84) u114 114),(R Z4023 u23 23),(R (R Z1179 u71 71) u95 95)⟩,⟨Z1500,(R (R Z3013 u90 90) u114 114),Z4163,Z1500⟩,⟨(R u39 (R u7 Z1965 7) 39),Z3561,(R u39 (R u7 Z1965 7) 39),(R u39 (R u7 Z1965 7) 39)⟩⟩,⟨⟨Z722,Z2345,(R Z3903 u8 8),Z722⟩,⟨Z1260,(R u117 Z2781 117),Z4047,Z1260⟩,⟨(R (R (R Z1631 u16 16) u31 31) u64 64),(R u63 (R u61 Z3128 61) 63),(R (R (R Z1631 u16 16) u31 31) u64 64),(R (R (R Z1631 u16 16) u31 31) u64 64)⟩,⟨(R u109 Z2096 109),Z3635,(R u109 Z2096 109),(R u109 Z2096 109)⟩⟩⟩,⟨⟨⟨(R u1 Z414 1),(R (R Z2193 u47 47) u59 59),Z3756,(R u1 Z414 1)⟩,⟨Z963,(R u34 (R u18 Z2557 18) 34),Z3937,Z963⟩,⟨(R (R Z1392 u95 95) u123 123),(R Z2907 u128 128),Z4081,(R (R Z1392 u95 95) u123 123)⟩,⟨Z1781,Z3317,Z1781,Z1781⟩⟩,⟨⟨(R u15 Z524 15),Z2240,Z3813,(R u15 Z524 15)⟩,⟨(R u117 Z1064 117),Z2647,Z3983,(R u117 Z1064 117)⟩,⟨(R (R Z1441 u84 84) u90 90),(R (R Z2961 u123 123) u125 125),(R Z4138 u112 112),(R (R Z1441 u84 84) u90 90)⟩,⟨Z1852,Z3463,Z1852,Z1852⟩⟩,⟨⟨(R u15 Z621 15),(R u109 Z2317 109),Z3866,(R u15 Z621 15)⟩,⟨Z1200,(R u117 Z2733 117),(R Z4030 u23 23),Z1200⟩,⟨(R u86 Z1528 86),Z3071,Z4167,(R u86 Z1528 86)⟩,⟨(R u39 Z2016 39),Z3578,(R u39 Z2016 39),(R u39 Z2016 39)⟩⟩,⟨⟨Z814,(R u109 Z2365 109),(R Z3912 u8 8),Z814⟩,⟨Z1280,(R u117 (R u86 Z2788 86) 117),Z4051,Z1280⟩,⟨(R (R Z1657 u95 95) u128 128),(R u61 Z3183 61),(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩,⟨(R u109 Z2109 109),Z3661,(R u109 Z2109 109),(R u109 Z2109 109)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
