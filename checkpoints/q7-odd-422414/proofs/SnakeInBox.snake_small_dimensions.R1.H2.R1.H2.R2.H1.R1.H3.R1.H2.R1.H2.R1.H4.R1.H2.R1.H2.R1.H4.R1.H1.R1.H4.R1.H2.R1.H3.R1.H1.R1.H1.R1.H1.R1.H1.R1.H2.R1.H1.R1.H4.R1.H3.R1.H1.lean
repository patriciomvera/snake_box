import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s2456429 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 3383707) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 6715398561535624495238) (lf 14027432077) (lf 1630362445917470762)) (node (node (lf 43432789794823) (lf 12482723870) (lf 43432789794823) (lf 43432789794823)) (lf 63225878437907) (lf 102158438020455122562727954) (lf 13872528070710125199448)) (node (node (lf 118207768879239) (lf 12482797626) (lf 118207768879239) (lf 118207768879239)) (lf 12416622745) (lf 1794139) (lf 3195173)) (node (node (lf 8117414157133615890572) (lf 16644874360) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 98531217785703672605851654) (lf 123709823778976) (lf 3211609))) (node (node (node (lf 79187223900077411688054791) (lf 123154966773776) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 15637749897) (lf 114363102478534) (lf 7315497005)) (node (node (lf 10805715087) (lf 12215148598) (lf 10805715087) (lf 10805715087)) (lf 7852171315) (lf 6241820755) (lf 133056612221114)) (node (node (lf 101715094462613) (lf 15435874371) (lf 101715094462613) (lf 101715094462613)) (lf 12685107379) (lf 53332555817045) (lf 3375413)) (node (lf 53328528793625) (lf 7047028807) (lf 958565) (lf 3309923))) (node (node (node (lf 1138699) (lf 117657945423896) (lf 1138699) (lf 1138699)) (lf 7315234859) (lf 53331750363153) (lf 64329148555347)) (node (node (lf 10403111059) (lf 16107462768) (lf 10403111059) (lf 10403111059)) (lf 1499191) (lf 52232775720983) (lf 8658034785)) (node (node (lf 32437673615379) (lf 123159664394326) (lf 32437673615379) (lf 32437673615379)) (lf 12685107357) (lf 123709890977949) (lf 3326269)) (node (lf 319523) (lf 58829979623499) (lf 1044962122311188646) (lf 3309933))) (node (node (node (lf 13624270987) (lf 10469531676) (lf 13624270987) (lf 13624270987)) (lf 16174669993) (lf 123709085524113) (lf 2007157)) (node (node (lf 117108525703317) (lf 16107552880) (lf 117108525703317) (lf 117108525703317)) (lf 31339772813337) (lf 66526426882133) (lf 3424519)) (node (node (lf 981886983818403978) (lf 15033213024) (lf 981886983818403978) (lf 981886983818403978)) (lf 1679561) (lf 6376054863) (lf 3359055)) (node (lf 1482925) (lf 1053955576194228362) (lf 132506789404873) (lf 3252619)))) (node (node (node (node (lf 1204363) (lf 3506559) (lf 1204363) (lf 1204363)) (lf 3825541159) (lf 44535523139655) (lf 15906726091)) (node (node (lf 113811198713999) (lf 14630469662) (lf 113811198713999) (lf 113811198713999)) (lf 100617462112403) (lf 133605361361107) (lf 136905641238713)) (node (node (lf 819738705199775878) (lf 123157785346106) (lf 819738705199775878) (lf 819738705199775878)) (lf 16711622825) (lf 12765570287955625001034) (lf 3326245)) (node (node (lf 17044242358287) (lf 136354877866086) (lf 17044242358287) (lf 17044242358287)) (lf 113812943986823) (lf 63229100089443) (lf 3473755))) (node (node (node (lf 11208351879) (lf 128652524994576) (lf 11208351879) (lf 11208351879)) (lf 10994520700901422022666) (lf 113813011087502) (lf 1067481769849749676)) (node (node (lf 7674566190327676371080) (lf 13825761358) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 93091568025198314593337364) (lf 7852433429) (lf 7315628093)) (node (node (lf 6789122479188201341064) (lf 16643981379) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12550758555) (lf 6241869909) (lf 3473719)) (node (lf 53328528777233) (lf 7047159881) (lf 2007269) (lf 3424615))) (node (node (node (lf 2885804043) (lf 15369175064) (lf 2885804043) (lf 2885804043)) (lf 1548461) (lf 123709085573325) (lf 1666395641519816754)) (node (node (lf 14161240211) (lf 16644333688) (lf 14161240211) (lf 14161240211)) (lf 1396146674501828646) (lf 12617996333166656897094) (lf 3195139)) (node (node (lf 50031738740763) (lf 128657222615126) (lf 50031738740763) (lf 50031738740763)) (lf 851282596235411612) (lf 123709890863261) (lf 3195205)) (node (lf 1368227) (lf 58829979607051) (lf 1908841) (lf 3441009))) (node (node (node (lf 7453250302387237781643) (lf 123155772080156) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1417361) (lf 8855378520966094717072) (lf 7852679253)) (node (node (lf 17044108140551) (lf 12214362166) (lf 17044108140551) (lf 17044108140551)) (lf 66524279136281) (lf 53332287348761) (lf 3375385)) (node (node (lf 51129505521691) (lf 131956428636256) (lf 51129505521691) (lf 51129505521691)) (lf 1876173) (lf 53332690018385) (lf 3539279)) (node (lf 1368103) (lf 6241755211) (lf 136905372803273) (lf 3449251)))) (node (node (node (node (lf 1105927) (lf 9663922192) (lf 1105927) (lf 1105927)) (lf 1384615) (lf 12322848423588720623686) (lf 1062978719843958954)) (node (node (lf 927820697673220230) (lf 15435874334) (lf 927820697673220230) (lf 927820697673220230)) (lf 133603213631667) (lf 133605092909203) (lf 16712007864)) (node (node (lf 963870385950048390) (lf 128655343566906) (lf 963870385950048390) (lf 963870385950048390)) (lf 33539064487979) (lf 121510733439179) (lf 3326247)) (node (node (lf 10551960966121102983182) (lf 133057014022256) (lf 10551960966121102983182) (lf 10551960966121102983182)) (lf 127007486173319) (lf 133606435250403) (lf 3375457))) (node (node (node (lf 13356032135) (lf 85772107743256) (lf 13356032135) (lf 13356032135)) (lf 102816082649227) (lf 44535523123217) (lf 13577380161132188991568)) (node (node (lf 1812127763) (lf 15033172003) (lf 1812127763) (lf 1812127763)) (lf 16443154611) (lf 16443482325) (lf 1711438234393477180)) (node (node (lf 828750302635278472) (lf 13825253454) (lf 828750302635278472) (lf 828750302635278472)) (lf 33539064438813) (lf 53332555767837) (lf 3277113)) (node (lf 123705863938201) (lf 13490512009) (lf 1612345848116297766) (lf 3178857))) (node (node (node (lf 5033517067) (lf 133051108442136) (lf 5033517067) (lf 5033517067)) (lf 11745452175) (lf 132505178595529) (lf 16443662547)) (node (node (lf 15944596496403) (lf 13825851470) (lf 15944596496403) (lf 15944596496403)) (lf 101717107957911) (lf 118211661586583) (lf 3326211)) (node (node (lf 102814874558603) (lf 123159932829786) (lf 102814874558603) (lf 102814874558603)) (lf 12617973920) (lf 995415378645057692) (lf 3342661)) (node (lf 434221) (lf 120410416455883) (lf 66527500755017) (lf 3539313))) (node (node (node (lf 95118293049483) (lf 128653330300956) (lf 95118293049483) (lf 95118293049483)) (lf 1974441) (lf 63227757764691) (lf 136905641320661)) (node (node (lf 30238650327059) (lf 123157516910646) (lf 30238650327059) (lf 30238650327059)) (lf 12416639157) (lf 53332287332377) (lf 3490077)) (node (node (lf 85837127663781805736280076) (lf 15436914790) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 47834058006599) (lf 106390194929471084095537232) (lf 3162451)) (node (lf 10847144904496058220550) (lf 5436448781) (lf 8855486620552901755048) (lf 3375485)))) (node (node (node (node (lf 4764852231) (lf 102264245534736) (lf 4764852231) (lf 4764852231)) (lf 1384585) (lf 114912858300615) (lf 7315742797)) (node (node (lf 44531361882121) (lf 16643981342) (lf 44531361882121) (lf 44531361882121)) (lf 8929061900174174208146) (lf 1089990970819895442) (lf 1990843)) (node (node (lf 84628054144109948558278664) (lf 14362001475) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 1414163272303001642) (lf 14698569931) (lf 3326251)) (node (lf 18144022470681) (lf 1035945575462789254) (lf 1876069) (lf 3514795))) (node (node (node (lf 92919001391241) (lf 11678187544) (lf 92919001391241) (lf 92919001391241)) (lf 8633913990596238000266) (lf 62128917192781) (lf 16175177937)) (node (node (lf 5570453523) (lf 15436374118) (lf 5570453523) (lf 5570453523)) (lf 12685058197) (lf 52232775721043) (lf 1056889)) (node (node (lf 17044376608779) (lf 131955220676686) (lf 17044376608779) (lf 17044376608779)) (lf 4094009373) (lf 6241820701) (lf 3440955)) (node (lf 10805780625) (lf 1044949476249747592) (lf 128108608413863) (lf 3359083))) (node (node (node (lf 11476770955) (lf 10940022812) (lf 11476770955) (lf 11476770955)) (lf 1433773) (lf 132505178595473) (lf 16309313747)) (node (node (lf 117108257235091) (lf 1425509) (lf 117108257235091) (lf 117108257235091)) (lf 101167352135830) (lf 118211594469526) (lf 3482023)) (node (node (lf 120409073868939) (lf 128657491050586) (lf 120409073868939) (lf 120409073868939)) (lf 811075) (lf 6510338079) (lf 3424585)) (node (lf 1482915) (lf 129207314800843) (lf 108807456308923179341512744) (lf 3473779))) (node (node (node (lf 17043571204103) (lf 286750) (lf 17043571204103) (lf 17043571204103)) (lf 63225610018867) (lf 63227757748243) (lf 1103514964915290292)) (node (node (lf 47832447049751) (lf 128655075131446) (lf 47832447049751) (lf 47832447049751)) (lf 12416639129) (lf 66526963769369) (lf 3473695)) (node (node (lf 6936696433977169445004) (lf 16108003440) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 47834057990151) (lf 106390194929469984315408416) (lf 3359063)) (node (lf 100617059360903) (lf 15906480331) (lf 59930565173323) (lf 3473789))))) (node (node (node (node (node (lf 1138823) (lf 3408255) (lf 1138823) (lf 1138823)) (lf 8486285992611741450374) (lf 15906611405) (lf 1630362445917274154)) (node (node (lf 9961593089371192508422) (lf 548894) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 92484965266054652776169490) (lf 120410953392339) (lf 13872528070710125199416)) (node (node (lf 118209782161559) (lf 113262180548666) (lf 118209782161559) (lf 118209782161559)) (lf 16711622837) (lf 51133398278171) (lf 3227941)) (node (node (lf 18144022454295) (lf 128658296356966) (lf 18144022454295) (lf 18144022454295)) (lf 98531217821732469624815622) (lf 15101198496) (lf 3277145))) (node (node (node (lf 10134560903) (lf 9664503824) (lf 10134560903) (lf 10134560903)) (lf 1400875) (lf 936862535504150670) (lf 110016382146554406048989228)) (node (node (lf 114908697043081) (lf 12482723875) (lf 114908697043081) (lf 114908697043081)) (lf 4094107701) (lf 7852433491) (lf 8657805373)) (node (node (lf 88520954929289) (lf 15704342595) (lf 88520954929289) (lf 88520954929289)) (lf 103916399583387) (lf 53332555817037) (lf 3359031)) (node (lf 53328528793617) (lf 5973352521) (lf 1876195) (lf 3342691))) (node (node (node (lf 1006739467) (lf 119856968712216) (lf 1006739467) (lf 1006739467)) (lf 7315365933) (lf 62127843385361) (lf 64329148424243)) (node (node (lf 12013723795) (lf 16241279011) (lf 12013723795) (lf 12013723795)) (lf 31339772796967) (lf 48934106488855) (lf 8657969249)) (node (node (lf 50029859659795) (lf 14362124374) (lf 50029859659795) (lf 50029859659795)) (lf 103916399665309) (lf 121510733455517) (lf 3350935)) (node (lf 352291) (lf 58829979639883) (lf 1044962122311188646) (lf 3285391))) (node (node (node (lf 11476885643) (lf 113260167282716) (lf 11476885643) (lf 11476885643)) (lf 1433745) (lf 132505178546321) (lf 8121131123)) (node (node (lf 810733705035423890) (lf 16241770610) (lf 810733705035423890) (lf 810733705035423890)) (lf 66524279136309) (lf 48934106603545) (lf 3391755)) (node (node (lf 981886983751221386) (lf 15369764960) (lf 981886983751221386) (lf 981886983751221386)) (lf 1745097) (lf 6376054815) (lf 3408207)) (node (lf 1876141) (lf 1053962173263995018) (lf 132506789404841) (lf 3375481)))) (node (node (node (node (lf 1335435) (lf 3539327) (lf 1335435) (lf 1335435)) (lf 2751782921) (lf 44535523139599) (lf 15772442827)) (node (node (lf 113811198697611) (lf 15033171998) (lf 113811198697611) (lf 113811198697611)) (lf 133602945179827) (lf 120410819158163) (lf 16712106216)) (node (node (lf 963853893275631750) (lf 12483076154) (lf 963853893275631750) (lf 963853893275631750)) (lf 16711622809) (lf 12765570287955625000986) (lf 3211559)) (node (node (lf 10551681742394114621454) (lf 131957099724906) (lf 10551681742394114621454) (lf 10551681742394114621454)) (lf 127008023060679) (lf 106993846205060452603936802) (lf 3490139))) (node (node (node (lf 13355835527) (lf 131951059927056) (lf 13355835527) (lf 13355835527)) (lf 10994736873683535806474) (lf 1712209) (lf 1080994217999302828)) (node (node (lf 1204243) (lf 14362632278) (lf 1204243) (lf 1204243)) (lf 12416622771) (lf 14832804051) (lf 1711438234930479196)) (node (node (lf 720660063086346376) (lf 117661569302606) (lf 720660063086346376) (lf 720660063086346376)) (lf 846779546229620890) (lf 6241869901) (lf 3506487)) (node (lf 53328528744465) (lf 99135754527527676485877768) (lf 1892455) (lf 3457383))) (node (node (node (lf 5033287691) (lf 126454038577176) (lf 5033287691) (lf 5033287691)) (lf 1941677) (lf 132505178595533) (lf 1666395641519685682)) (node (node (lf 14161436819) (lf 12215238710) (lf 14161436819) (lf 14161436819)) (lf 1396146674501828630) (lf 12617996333166656897046) (lf 3227907)) (node (node (lf 85232590957988797898440714) (lf 131955757547606) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 1548473) (lf 1008927827197329612) (lf 3227973)) (node (lf 1400995) (lf 99739700883462732043010058) (lf 66528037642343) (lf 3457393))) (node (node (node (lf 15944059559947) (lf 10469810204) (lf 15944059559947) (lf 15944059559947)) (lf 1974445) (lf 8855446076609772716176) (lf 8121131093)) (node (node (lf 30238650343447) (lf 113261912113206) (lf 30238650343447) (lf 30238650343447)) (lf 66524279119897) (lf 66526426882121) (lf 3424537)) (node (node (lf 85835946946058649289785356) (lf 133055940280416) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 1876181) (lf 53332555800657) (lf 3178833)) (node (lf 56628540153895) (lf 7315497035) (lf 136905372803241) (lf 3539321)))) (node (node (node (node (lf 1006706695) (lf 10939924496) (lf 1006706695) (lf 1006706695)) (lf 12416524455) (lf 12322848423588720623630) (lf 1941613)) (node (node (lf 927837190414786698) (lf 15704342558) (lf 927837190414786698) (lf 927837190414786698)) (lf 6863008549520194945170) (lf 1089990970954121427) (lf 136905574121656)) (node (node (lf 1253401) (lf 131953878499386) (lf 1253401) (lf 1253401)) (lf 33539064487963) (lf 14832853203) (lf 3162411)) (node (node (lf 10551960966121102950414) (lf 136355548954736) (lf 10551960966121102950414) (lf 10551960966121102950414)) (lf 127008023044231) (lf 1053968771944571042) (lf 3408225))) (node (node (node (lf 13745036271623) (lf 10200793112) (lf 13745036271623) (lf 13745036271623)) (lf 129205167055019) (lf 62128917192783) (lf 1657395039200706664)) (node (node (lf 5570224147) (lf 15033720928) (lf 5570224147) (lf 5570224147)) (lf 12685090997) (lf 14832803989) (lf 1711431637323710524)) (node (node (lf 828750302635262088) (lf 15369617486) (lf 828750302635262088) (lf 828750302635262088)) (lf 4094124077) (lf 6510321741) (lf 3326265)) (node (lf 10805813393) (lf 15638077641) (lf 1612345848116068390) (lf 3211625))) (node (node (node (lf 80396297311661228071944203) (lf 136349643374616) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 11745419407) (lf 114912858284177) (lf 16443662515)) (node (node (lf 29139004497941) (lf 14362722390) (lf 29139004497941) (lf 29139004497941)) (lf 101717107859607) (lf 14430126278) (lf 3350935)) (node (node (lf 120407060603019) (lf 14630559834) (lf 120407060603019) (lf 120407060603019)) (lf 581699) (lf 6510338139) (lf 3162439)) (node (lf 10773348927599370633250) (lf 129206509478091) (lf 66527500754985) (lf 3359091))) (node (node (node (lf 918828891648401546) (lf 131951865233436) (lf 918828891648401546) (lf 918828891648401546)) (lf 1974417) (lf 63228026200147) (lf 136905641320629)) (node (node (lf 47830836371475) (lf 12214640694) (lf 47830836371475) (lf 47830836371475)) (lf 101717107974297) (lf 66526426865689) (lf 3359007)) (node (node (lf 103914386186389) (lf 15704342629) (lf 103914386186389) (lf 103914386186389)) (lf 56630151028807) (lf 106390194929471084095537184) (lf 3227987)) (node (lf 100617059377319) (lf 7315628109) (lf 9150634525732254580904) (lf 3391869)))) (node (node (node (node (lf 2617434119) (lf 113259361976336) (lf 2617434119) (lf 2617434119)) (lf 1908905) (lf 114912858300559) (lf 7315742765)) (node (node (lf 10035172900632860393480) (lf 1425443) (lf 10035172900632860393480) (lf 10035172900632860393480)) (lf 1482805) (lf 1089990970954113170) (lf 1925339)) (node (node (lf 84628054252200188107210772) (lf 14630469699) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1414163272303001626) (lf 14698504347) (lf 3162419)) (node (lf 18144022470673) (lf 1646665) (lf 827491) (lf 3539297))) (node (node (node (lf 110511187435657) (lf 100065759117336) (lf 110511187435657) (lf 110511187435657)) (lf 1417261) (lf 53331750395921) (lf 16175145169)) (node (node (lf 10134659219) (lf 15704342563) (lf 10134659219) (lf 10134659219)) (lf 16443220149) (lf 48934106587207) (lf 1056881)) (node (node (lf 32437673631771) (lf 133054732320846) (lf 32437673631771) (lf 32437673631771)) (lf 11658617006051033448476) (lf 6241755165) (lf 3473723)) (node (lf 123705863905425) (lf 1663051) (lf 127008828350631) (lf 3391851))) (node (node (node (lf 13624254603) (lf 11678220316) (lf 13624254603) (lf 13624254603)) (lf 11745468561) (lf 132506252353741) (lf 16309313715)) (node (node (lf 99516339626131) (lf 1876142) (lf 99516339626131) (lf 99516339626131)) (lf 101167352037526) (lf 14430027926) (lf 3514795)) (node (node (lf 837755303000948874) (lf 131956025983066) (lf 837755303000948874) (lf 837755303000948874)) (lf 630857) (lf 6376087639) (lf 3162443)) (node (lf 1417385) (lf 120410416439435) (lf 108807751456828358694338600) (lf 3506547))) (node (node (node (lf 43431850270727) (lf 1335326) (lf 43431850270727) (lf 43431850270727)) (lf 63225878454323) (lf 63228026183699) (lf 1117027413064843444)) (node (node (lf 100615582834835) (lf 131953610063926) (lf 100615582834835) (lf 100615582834835)) (lf 16711622839) (lf 66526426767385) (lf 3490079)) (node (node (lf 8117288054694580748428) (lf 16241279077) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 56630151012359) (lf 123709890896033) (lf 3408215)) (node (lf 127005875364007) (lf 13758980237) (lf 59930564976683) (lf 3506557))))) (node (node (node (node (node (lf 1204359) (lf 3441023) (lf 1204359) (lf 1204359)) (lf 8486322021408760414342) (lf 14832738445) (lf 1630361895557480490)) (node (node (lf 113809185431691) (lf 13825064990) (lf 113809185431691) (lf 113809185431691)) (lf 92487031319405306755432466) (lf 133605092925651) (lf 13872528070710125068344)) (node (node (lf 118209782145171) (lf 117660227125306) (lf 118209782145171) (lf 118209782145171)) (lf 136901614280857) (lf 51133398212635) (lf 3260709)) (node (node (lf 18144022454287) (lf 131956831289446) (lf 18144022454287) (lf 18144022454287)) (lf 118211393167559) (lf 123709823778976) (lf 3359067))) (node (node (node (lf 13355786375) (lf 15369109520) (lf 13355786375) (lf 13355786375)) (lf 58827831877675) (lf 114363102478478) (lf 132507057873069)) (node (node (lf 14026940557) (lf 12483584058) (lf 14026940557) (lf 14026940557)) (lf 7852204085) (lf 6241853525) (lf 7852630109)) (node (node (lf 101715631349911) (lf 16107044931) (lf 101715631349911) (lf 101715631349911)) (lf 12685107371) (lf 6510321755) (lf 3408183)) (node (lf 18143888220177) (lf 7047094345) (lf 1908965) (lf 3359079))) (node (node (node (lf 2885787659) (lf 123155503644696) (lf 2885787659) (lf 2885787659)) (lf 1417387) (lf 62128917192721) (lf 63228563054643)) (node (node (lf 14161207443) (lf 16241680498) (lf 14161207443) (lf 14161207443)) (lf 31339772698647) (lf 52232641470535) (lf 3162371)) (node (node (lf 32437673615371) (lf 15369683030) (lf 32437673615371) (lf 32437673615371)) (lf 12685058205) (lf 121510733389981) (lf 3547567)) (node (lf 417827) (lf 50033081278475) (lf 127558852591782) (lf 3375473))) (node (node (node (lf 13624369291) (lf 117658213859356) (lf 13624369291) (lf 13624369291)) (lf 1974447) (lf 132506252353681) (lf 66528306159701)) (node (node (lf 954862087519248530) (lf 16644423800) (lf 954862087519248530) (lf 954862087519248530)) (lf 31339772715033) (lf 53332287348809) (lf 3244303)) (node (node (lf 1286173) (lf 126458870415456) (lf 1286173) (lf 1286173)) (lf 1876169) (lf 6375989279) (lf 3457359)) (node (lf 1876149) (lf 1679437) (lf 136904835915977) (lf 3408249)))) (node (node (node (node (lf 1335443) (lf 83572547584016) (lf 1335443) (lf 1335443)) (lf 7046766631) (lf 44535523106831) (lf 15772442795)) (node (node (lf 113811198697607) (lf 827422) (lf 113811198697607) (lf 113811198697607)) (lf 102816485367955) (lf 133605361377491) (lf 136905574121656)) (node (node (lf 963870386017198226) (lf 15369453626) (lf 963870386017198226) (lf 963870386017198226)) (lf 9150418326558640242840) (lf 12765570287955624935450) (lf 3260711)) (node (node (lf 86441664234464075638292494) (lf 133056611369066) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 127008023109831) (lf 106994141352965631956762658) (lf 3539291))) (node (node (node (lf 11208417415) (lf 133050571571216) (lf 11208417415) (lf 11208417415)) (lf 102816082665643) (lf 53331750412365) (lf 1974385)) (node (node (lf 1543675923) (lf 14630469667) (lf 1543675923) (lf 1543675923)) (lf 12685058227) (lf 16443416787) (lf 1711438234930479164)) (node (node (lf 828750302635278484) (lf 119860592590926) (lf 828750302635278484) (lf 828750302635278484)) (lf 1548349) (lf 6241869853) (lf 3522871)) (node (lf 88521223381137) (lf 14027399367) (lf 57731273482311) (lf 3506535))) (node (node (node (lf 2885902347) (lf 128653061865496) (lf 2885902347) (lf 2885902347)) (lf 12684992653) (lf 114912858316945) (lf 1666395090623021106)) (node (node (lf 7748434236364146507923) (lf 12483674170) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1396146674501730326) (lf 12617996333166656798742) (lf 3260675)) (node (node (lf 102814874558611) (lf 133055269191766) (lf 102814874558611) (lf 102814874558611)) (lf 1548449) (lf 1008927827197329564) (lf 3260741)) (node (lf 1466531) (lf 99740291179273090748661770) (lf 62129454243913) (lf 3482023))) (node (node (node (lf 24740957921293) (lf 15369207836) (lf 24740957921293) (lf 24740957921293)) (lf 16174653585) (lf 1728595) (lf 8121131061)) (node (node (lf 47830836387863) (lf 117659958689846) (lf 47830836387863) (lf 47830836387863)) (lf 66524279021593) (lf 66526426882073) (lf 3244315)) (node (node (lf 85837127537679366701088780) (lf 136354475212896) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 125358554317000) (lf 53332555735073) (lf 3211601)) (node (lf 56628540137479) (lf 6241787981) (lf 136904835670185) (lf 3187075)))) (node (node (node (node (lf 1543626759) (lf 11678122000) (lf 1543626759) (lf 1543626759)) (lf 15637749927) (lf 12322848423588720590862) (lf 7584194667)) (node (node (lf 927837190414786694) (lf 16107044894) (lf 927837190414786694) (lf 927837190414786694)) (lf 8929061901273753084066) (lf 981902380739747986) (lf 1990891)) (node (node (lf 48932092846103) (lf 133053390143546) (lf 48932092846103) (lf 48932092846103)) (lf 33539064422427) (lf 14832853195) (lf 3244331)) (node (node (lf 10551960965571011592206) (lf 136355683172466) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 963883583378350214) (lf 1089997568963535010) (lf 3440993))) (node (node (node (lf 22541666230281) (lf 10200834072) (lf 22541666230281) (lf 22541666230281)) (lf 129204361715851) (lf 53331750412305) (lf 1657395039200706640)) (node (node (lf 3422773267) (lf 1876003) (lf 3422773267) (lf 3422773267)) (lf 12416622741) (lf 1098999269653364884) (lf 1056863)) (node (node (lf 1269787) (lf 126457662455886) (lf 1269787) (lf 1269787)) (lf 4094124061) (lf 53332555702301) (lf 3359035)) (node (lf 123705863938193) (lf 14027399305) (lf 1612345298024710182) (lf 3309929))) (node (node (node (lf 9597722763) (lf 10469228572) (lf 9597722763) (lf 9597722763)) (lf 96218744414351) (lf 132506252353743) (lf 134706483716307)) (node (node (lf 46731190542357) (lf 14631157850) (lf 46731190542357) (lf 46731190542357)) (lf 100617327796375) (lf 118211594469526) (lf 3416479)) (node (node (lf 120409073885339) (lf 15369715802) (lf 120409073885339) (lf 120409073885339)) (lf 614467) (lf 6510338135) (lf 3211591)) (node (lf 1384611) (lf 113813212455051) (lf 66528037642313) (lf 3391859))) (node (node (node (lf 1171471) (lf 133051376877596) (lf 1171471) (lf 1171471)) (lf 1080959579624636560) (lf 63228026216531) (lf 134706483601589)) (node (node (lf 30238650327047) (lf 15369420854) (lf 30238650327047) (lf 30238650327047)) (lf 136901614297269) (lf 66526963769417) (lf 3408159)) (node (node (lf 121506572181645) (lf 15705350250) (lf 121506572181645) (lf 121506572181645)) (lf 56630687899719) (lf 106390194929471084095471648) (lf 3277139)) (node (lf 127005338443943) (lf 14027432139) (lf 9150666052578913616040) (lf 3416479)))) (node (node (node (node (lf 4764917767) (lf 117657408552976) (lf 4764917767) (lf 4764917767)) (lf 12416524425) (lf 114912858267791) (lf 7584194637)) (node (node (lf 10035389081661512728588) (lf 1425571) (lf 10035389081661512728588) (lf 10035389081661512728588)) (lf 3825639475) (lf 1744981) (lf 1925307)) (node (node (lf 84628054252200188107210760) (lf 15033172035) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1414163272302936090) (lf 990912328639266970) (lf 3277107)) (node (lf 53328528793629) (lf 5436416071) (lf 860261) (lf 3162467))) (node (node (node (lf 900812294115631238) (lf 102264782405656) (lf 900812294115631238) (lf 900812294115631238)) (lf 4094009387) (lf 62127843418129) (lf 132506990739664)) (node (node (lf 12013707411) (lf 15704809578) (lf 12013707411) (lf 12013707411)) (lf 16443154581) (lf 48934106587159) (lf 1056865)) (node (node (lf 50029859676187) (lf 136353267253326) (lf 50029859676187) (lf 50029859676187)) (lf 12685107381) (lf 123709890978005) (lf 3506491)) (node (lf 15100813465) (lf 50033081294923) (lf 127558852821190) (lf 3457387))) (node (node (node (lf 10403045515) (lf 100066027552796) (lf 10403045515) (lf 10403045515)) (lf 16174669997) (lf 123709085556881) (lf 16309182643)) (node (node (lf 117108525670547) (lf 15436464230) (lf 117108525670547) (lf 117108525670547)) (lf 100617260679318) (lf 118211594469526) (lf 3547567)) (node (node (lf 981870491076804746) (lf 133055537627226) (lf 981870491076804746) (lf 981870491076804746)) (lf 696393) (lf 6376087631) (lf 3244363)) (node (lf 1482921) (lf 129206509461643) (lf 108807751488355205353373736) (lf 3539315))) (node (node (node (lf 43432789811215) (lf 1425438) (lf 43432789811215) (lf 43432789811215)) (lf 63225878470707) (lf 102157552558725185994768402) (lf 2039929)) (node (node (lf 118207768879251) (lf 133053121708086) (lf 118207768879251) (lf 118207768879251)) (lf 136901614297257) (lf 103972048137830297584173128) (lf 3522847)) (node (node (lf 8117414157133615939732) (lf 16242221170) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 56630687883271) (lf 15101296848) (lf 3424599)) (node (lf 127005338427527) (lf 14832771277) (lf 58830516477995) (lf 3539325))))) (node (node (node (node (node (lf 1335431) (lf 3473791) (lf 1335431) (lf 1335431)) (lf 8486322024707295297670) (lf 1695823) (lf 15906726115)) (node (node (lf 113809185431687) (lf 14362001438) (lf 113809185431687) (lf 113809185431687)) (lf 102816619602099) (lf 118211795902611) (lf 13872528070709319761976)) (node (node (lf 118209782145159) (lf 119859250413626) (lf 118209782145159) (lf 118209782145159)) (lf 12416524441) (lf 50033349713947) (lf 3309861)) (node (node (lf 18144022421519) (lf 133056342933606) (lf 18144022421519) (lf 18144022421519)) (lf 127007486189767) (lf 1859683) (lf 3391835))) (node (node (node (lf 10134610055) (lf 126453501706256) (lf 10134610055) (lf 10134610055)) (lf 58827831861259) (lf 114363102445710) (lf 132507057627309)) (node (node (lf 14027071633) (lf 13825064995) (lf 14027071633) (lf 14027071633)) (lf 7852236853) (lf 7852466261) (lf 7852499005)) (node (node (lf 101715094462601) (lf 16241279043) (lf 101715094462601) (lf 101715094462601)) (lf 12550824091) (lf 53332555816989) (lf 3424567)) (node (lf 53328528777241) (lf 5436416009) (lf 1941733) (lf 3408231))) (node (node (node (lf 1812062219) (lf 10201374744) (lf 1812062219) (lf 1812062219)) (lf 12684992683) (lf 101553901350691461298487368) (lf 1666395641519816786)) (node (node (lf 12013756563) (lf 16643981347) (lf 12013756563) (lf 12013756563)) (lf 30239992635415) (lf 52232641470487) (lf 3187075)) (node (node (lf 50029859659787) (lf 126458199326806) (lf 50029859659787) (lf 50029859659787)) (lf 12684992669) (lf 123709890928797) (lf 3178821)) (node (lf 811043) (lf 58829174300683) (lf 127008761233574) (lf 3408241))) (node (node (node (lf 13624500363) (lf 119857237147676) (lf 13624500363) (lf 13624500363)) (lf 16174669969) (lf 8265082710607389065360) (lf 66528306159669)) (node (node (lf 1237015) (lf 102266795671606) (lf 1237015) (lf 1237015)) (lf 66524279136297) (lf 66526963769431) (lf 3457297)) (node (node (lf 33537319477275) (lf 128657893703776) (lf 33537319477275) (lf 33537319477275)) (lf 1745101) (lf 1843297) (lf 3490127)) (node (lf 1026919682631073954) (lf 5436448843) (lf 136904835915945) (lf 3424633)))) (node (node (node (node (lf 89070240874630) (lf 85771570872336) (lf 89070240874630) (lf 89070240874630)) (lf 7046897705) (lf 43435743043599) (lf 15772246187)) (node (node (lf 783705509597364358) (lf 1875998) (lf 783705509597364358) (lf 783705509597364358)) (lf 102816619585683) (lf 120410953375891) (lf 16712106168)) (node (node (lf 963870386017198214) (lf 126456320278586) (lf 963870386017198214) (lf 963870386017198214)) (lf 1531963) (lf 12765570287405265141786) (lf 3309863)) (node (node (lf 10551960966121102983190) (lf 136355146301546) (lf 10551960966121102983190) (lf 10551960966121102983190)) (lf 118211393151111) (lf 106994141370980030466244642) (lf 3318163))) (node (node (node (lf 13355901063) (lf 136349106503696) (lf 13355901063) (lf 13355901063)) (lf 129204361732267) (lf 53331750412361) (lf 62129722695761)) (node (node (lf 5570207763) (lf 14631067738) (lf 5570207763) (lf 5570207763)) (lf 12148170901) (lf 14295916693) (lf 1711438234930348092)) (node (node (lf 828746454143238280) (lf 123159127523406) (lf 828746454143238280) (lf 828746454143238280)) (lf 4094124085) (lf 6510321749) (lf 3211577)) (node (lf 10805813401) (lf 15638012103) (lf 1612345848116297798) (lf 3539303))) (node (node (node (lf 5033385995) (lf 131951596797976) (lf 5033385995) (lf 5033385995)) (lf 11745452199) (lf 123709085573321) (lf 16443662563)) (node (node (lf 1220629) (lf 1425475) (lf 1220629) (lf 1220629)) (lf 1396146124410372118) (lf 12617996332616565440534) (lf 3293443)) (node (node (lf 120407060603027) (lf 136353804124246) (lf 120407060603027) (lf 120407060603027)) (lf 1515681) (lf 1008927827197264028) (lf 3293509)) (node (lf 1859747) (lf 99740291233316286277107722) (lf 62129454243881) (lf 3506545))) (node (node (node (lf 42333143965709) (lf 126454307012636) (lf 42333143965709) (lf 42333143965709)) (lf 1384593) (lf 50033618231379) (lf 112434528969722038816768052)) (node (node (lf 47832447000599) (lf 119858981978166) (lf 47832447000599) (lf 47832447000599)) (lf 11511308765289616048152) (lf 66526963769429) (lf 3391773)) (node (node (lf 85837127663781805736280084) (lf 15435874405) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1630279) (lf 53332287299617) (lf 3244369)) (node (lf 10846928731713944436742) (lf 7315529805) (lf 9150666052579048063144) (lf 3219847)))) (node (node (node (node (lf 2617368583) (lf 100065222246416) (lf 2617368583) (lf 2617368583)) (lf 1515689) (lf 12322848423038629232654) (lf 62129722712109)) (node (node (lf 1187857) (lf 16241279006) (lf 1187857) (lf 1187857)) (lf 8929043885775664726162) (lf 1089988771796639890) (lf 1990875)) (node (node (lf 84626873552489231146975240) (lf 136351925076026) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 32439015923739) (lf 14832853147) (lf 3309867)) (node (lf 1318945) (lf 1035941177416278150) (lf 1089999767986790562) (lf 3490145))) (node (node (node (lf 40133852274697) (lf 10939990040) (lf 40133852274697) (lf 40133852274697)) (lf 8633913991695816810658) (lf 62127843434513) (lf 1657395039200673872)) (node (node (lf 5570256915) (lf 15435874339) (lf 5570256915) (lf 5570256915)) (lf 16443187381) (lf 1761367) (lf 25636634718)) (node (node (lf 17044376608787) (lf 128656685744206) (lf 17044376608787) (lf 17044376608787)) (lf 4094074909) (lf 6510321693) (lf 3391803)) (node (lf 15100813469) (lf 15638012041) (lf 128108608643271) (lf 3342697))) (node (node (node (lf 10403029131) (lf 10469269532) (lf 10403029131) (lf 10403029131)) (lf 96218677297294) (lf 123709085573265) (lf 134706483585203)) (node (node (lf 86321931657363) (lf 15033811040) (lf 86321931657363) (lf 86321931657363)) (lf 101167352135846) (lf 14430126230) (lf 3449251)) (node (node (lf 120409073868947) (lf 126458467762266) (lf 120409073868947) (lf 120409073868947)) (lf 680003) (lf 6510338127) (lf 3342663)) (node (lf 1417379) (lf 129206375243915) (lf 66528037642281) (lf 3424627))) (node (node (node (lf 17043571204107) (lf 136349911810076) (lf 17043571204107) (lf 17043571204107)) (lf 1466419) (lf 50033618214931) (lf 136905641074869)) (node (node (lf 47830836371463) (lf 126456051843126) (lf 47830836371463) (lf 47830836371463)) (lf 12416639145) (lf 53332287234073) (lf 3440927)) (node (node (lf 121508719730837) (lf 16107044965) (lf 121508719730837) (lf 121508719730837)) (lf 56630687948871) (lf 106390194929471083827036192) (lf 3342675)) (node (lf 127005875314855) (lf 14832738507) (lf 1925227) (lf 3441021)))) (node (node (node (node (lf 4765048839) (lf 119856431841296) (lf 4765048839) (lf 4765048839)) (lf 15637881001) (lf 113813078204559) (lf 7584194605)) (node (node (lf 10035389081661512728584) (lf 12214255651) (lf 10035389081661512728584) (lf 10035389081661512728584)) (lf 4094074931) (lf 5973385299) (lf 1794235)) (node (node (lf 88520954929301) (lf 1876035) (lf 88520954929301) (lf 88520954929301)) (lf 1414162721943142426) (lf 1810525) (lf 3309875)) (node (lf 18144022437905) (lf 5973286983) (lf 893029) (lf 3228003))) (node (node (node (lf 900812294652559497) (lf 113259898847256) (lf 900812294652559497) (lf 900812294652559497)) (lf 3020251149) (lf 62128917192777) (lf 1990771)) (node (node (lf 14161191059) (lf 16107044899) (lf 14161191059) (lf 14161191059)) (lf 9002857885867424759956) (lf 52232775721031) (lf 8658034801)) (node (node (lf 50031738724379) (lf 119861129461846) (lf 50031738724379) (lf 50031738724379)) (lf 12685107373) (lf 123709890977997) (lf 3522875)) (node (lf 15100813457) (lf 58829174317131) (lf 127558852821158) (lf 3244397))) (node (node (node (lf 11476787339) (lf 102265050841116) (lf 11476787339) (lf 11476787339)) (lf 1433769) (lf 132506252353737) (lf 1099011914909499570)) (node (node (lf 99516339658901) (lf 15704899690) (lf 99516339658901) (lf 99516339658901)) (lf 1515577) (lf 53332287348821) (lf 3383707)) (node (node (lf 981886983818403986) (lf 136354072559706) (lf 981886983818403986) (lf 981886983818403986)) (lf 11953940565911115726914) (lf 6376087583) (lf 3342667)) (node (lf 1876137) (lf 1053962173398221003) (lf 136905372803303) (lf 3309941))) (node (node (node (lf 43432789794827) (lf 12214255646) (lf 43432789794827) (lf 43432789794827)) (lf 63225610002451) (lf 102158438002440724053245970) (lf 66528306077785)) (node (node (lf 100615582834823) (lf 136351656640566) (lf 100615582834823) (lf 100615582834823)) (lf 136901614297241) (lf 103972048106303450790821912) (lf 3178789)) (node (node (lf 8117414155484147122316) (lf 16643981413) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 98530627489893313900199942) (lf 15101296800) (lf 3490135)) (node (lf 127005875298439) (lf 15906513101) (lf 1630362445917470794) (lf 3359103))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16ba4cbc48d09a5 0x16c24ccc35306b2 0x10924cdc1c1038e 0x134a4cec429075a) (w 0x1e924cfc5af06de 0x200437949a19002 0x25942e5896c9347 0x269e27c884a934b)) (q (w 0x264c4b484f9109d 0x26ae02f808e9353 0x26b6044844d0849 0x269e4c489a712c9) (w 0x1f224d7c7e90fcd 0x18dc3f3c7e70fd2 0x26ce0a489089363 0x1e524dac5910b79))) (q (q (w 0x172c34049b78fd2 0x255c0a4890e9373 0x26f64d187909377 0x26fe36f87ff0d6d) (w 0x1e424e0c8010fc5 0x20043ff49c39002 0x1adc4e3c791138b 0x1f8a4e5c5771393)) (q (w 0x172c4dc85af1342 0x1cd64008734939b 0x273e4c28445104d 0x274644a84451021) (w 0x74c3a7878f0e0d 0x1b643d549d386be 0x1f8a4ebc5b513ab 0x276635b89c5938a)))) (q (q (q (w 0x270439149db9372 0x277610a85f49383 0x1f124efc027084d 0x278e3ff89e19002) (w 0x2796226845306d9 0x95a4f3c6dd0df9 0x202435b49e98466 0x1adc36e880a93d7)) (q (w 0x109a37ec6fd13db 0x39c16c49ef86de 0x11140d5857693e3 0x27d608084da93e7) (w 0x22224fbc1490321 0x222a4fcc5530ab2 0x27e64fc89510abe 0x19ea38dc7ed0e35))) (q (q (w 0xeb426d49fb856e 0x1e964f087a493fb 0x1f9c31949ff8c62 0x1ae430a85cb0d0e) (w 0xe5c225836c9403 0x3ac0c94a03875a 0xaac1494a058342 0x28260fd85be940f)) (q (w 0x1fc2505c4550b05 0x1e643cb4a0d8dbe 0x28463e68764941f 0x16a44c0830b0d25) (w 0x117c2c146938b4a 0x1d9e3cc87669427 0x1bca36bc6d70e4d 0x26f42ba46f3941a))))) (q (q (q (q (w 0x28562ad88888e4f 0x285e0a78153001d 0x1e443c2c8010f09 0x1cde3fa87369433) (w 0x285c4834a1b8dea 0x22bc0074a17914a 0x5540a68151115f 0x1e143f84155942e)) (q (w 0x2876459800e942f 0xd22452c8a5001d 0xdb250fc3510492 0xe342104a21889e) (w 0x288629f8a209447 0x1cb2402c8050d6d 0x240af49ed93da 0x11241b6415f82c2))) (q (q (w 0x22142b1892a82c3 0x15942b08886944b 0x20043914a25944a 0x289e36d872a8e47) (w 0x1df2514c6fb059a 0x28b637b8a2b8fd2 0x20043bc4a2f899a 0x28c636b86f68ef3)) (q (w 0x9f437d8a27059d 0x2286450800e9467 0xb7251ac7cd100d 0x139c47f4a3783f6) (w 0x1e4251cc8f111da 0x1fd43f94a3b8ef2 0x1b6e36d86fa947b 0x1c0237dc21503cd)))) (q (q (q (w 0x1c060e9872f0fde 0x234c19e825f03cd 0x92448289451156 0x28fe12c81e68e5f) (w 0x22ae4a288ab03cd 0x1c22520c74706bd 0x222a369c1d30da6 0x28fa384c5630aaa)) (q (w 0x19cc37d4a3f84be 0x72434786910b52 0x290e24784d68df7 0x291618d87370e49) (w 0x20043b04a47859e 0x1e1a525c7911493 0x1dee3bd8a4d8fea 0x2392322c6450b69))) (q (q (w 0x1aec35c899304ca 0x294650886f8949f 0x1ae44b64a53882a 0x11d44444a558d7a) (w 0x86c0f34a57912e 0x92434786910576 0x296e35d884e94b3 0x29760e481cd05ad)) (q (w 0xd4433e869314b2 0x392349c2f9037a 0x297e15c84b302ee 0x298643e856311a5) (w 0x109c2108061011d 0x223c2b1894494c7 0x299e15682d694cb 0x297a534ca2f0325)))))) (q (q (q (q (q (w 0x57c0344a5f8176 0x28fa034c3f70a7e 0x28fe52e81fb14ce 0x2976468856510f9) (w 0x24fa50aca15110d 0x285650a85630abe 0x95a533c1fb0b89 0x1a6452b4a6b83f6)) (q (w 0x157c4af4a578d3e 0x172c2d94a6d9132 0x22642b2893c94df 0x22642b1894e94e3) (w 0x29d644e800e94e7 0x221a454c8a9001d 0x29de38489410ab2 0x29e64b285591121))) (q (q (w 0x225c53dc5891125 0x29fe2c4896694fb 0x2a0653e855912d6 0x2a0e447855912c5) (w 0x22ce459855910f5 0x80a542c48709ad 0x194c14c42038392 0x4ec4374a878562)) (q (w 0x2022544c90f1122 0x1bf40c948098f32 0x16942d4868c9517 0x2a3e1fa846a951b) (w 0x23923e5c6d90f95 0x2542548c8d309ce 0x18aa549c8690a5a 0x11aa54ac5a707fe)))) (q (q (q (w 0x1ee254bc36306ce 0xe4421347b99002 0x1f5e3f487d69533 0x109c21483f507c5) (w 0x2a7640087d29537 0x2a7e2ff87b90fe1 0x1c92550ca9d0f89 0x2a963ea8aa38fea)) (q (w 0x1abc506ca0d0fa5 0x1ad413e83350c92 0x2aa62158426954f 0x1f92555c5a70c51) (w 0x1a0c3558aad947a 0x2ac63f686c4955f 0x2ace0e980010dfe 0x226255ac4f90d09))) (q (q (w 0x1fd43ea4ab78cc6 0x192455282ca9573 0x1a1426082ca954b 0x1b7c36a87e30e4a) (w 0x130635a87d30faa 0x12e416589c10d09 0x1ad4260864b098e 0x1f543fa87a68983)) (q (w 0x1b562ac887c898f 0x23eac3bb0bfd 0xe62362c6c70d8a 0x13e42bc46c7875a) (w 0x2aee51e87c68af3 0x192a55ec02f084d 0x1b1c2124abf8cc6 0x91411c46c78852))))) (q (q (q (q (w 0x95a561c2571583 0x2b0c562c1c90396 0x2b1e228836c9587 0x1aba36ec6dd0e7d) (w 0xcd4433473f8cc6 0x14dc19a86ae9593 0xba455a4acb8d6a 0x73c2d18594956b)) (q (w 0x2b3639a87f08b2b 0x1ca2567c5370d55 0x159444546d98db2 0x198c2604ad1925e) (w 0x27843b044c184fa 0x155c2ac88848ec3 0x27e41ec89e195a2 0x7a4111825695a3))) (q (q (w 0x2b56222863695a7 0x2b5e41985591089 0x2b66478855910fd 0x3a56dc27d0c99) (w 0x1b5446b48b39166 0x2b7613288948dab 0x74c3b887ed0dfd 0x2b8604586d495bf)) (q (w 0x2b8e4b385591125 0x1cec3dec7cd0f79 0x1b6636c87aa95cb 0x2b160078ac51139) (w 0x1eea573c27d0635 0x2b9430047bb8fea 0x12b424b4ae5863a 0x2bae309863c95d3)))) (q (q (q (w 0x1d1c3b8c7ed0ee1 0x2bbe2e485ae95db 0x1d1c3adc7ed0eb5 0x2882578c35f0796) (w 0x15fc2c18a218a7a 0x2bd622a857c95e7 0x1ac257bc1e90599 0x9dc16c4af98c2a)) (q (w 0x2bf61c284da95f7 0x12ac2be841909b5 0x2bfe57e84d706da 0x1ea2580c6150c69) (w 0xe3421447a98fd2 0x2c1629f836c9607 0x17ca583c3850841 0x1372584c63d0436))) (q (q (w 0x2a8c3c34b0b871e 0x2c3628884d49547 0x162436f87d30c8d 0x1f4e255836c8dbf) (w 0x1a2c34882b70cf1 0x2c1629e8b04856f 0x134a587c4ed0d09 0x1c8c3e24b118832)) (q (w 0x2c4e2e486908e47 0x1a2c347821f0be1 0x18dc3d285b2843f 0x86c3484b158d6a) (w 0x1ad454f86b0962f 0x2c663de8602953f 0x2a520b0c44f02c1 0x11542104a958496))))))) (q (q (q (q (q (q (w 0xb6410982029637 0x20dc0074b1d85ba 0x45588746906f 0xdc019874786be) (w 0x46c08e80d501a2 0xab41a84037834a 0x19ea08eca070526 0xd1c0bc42938576)) (q (w 0x12ac2bf407180e2 0x7560ea800e9563 0xc361a882170619 0xada58fc45f06d9) (w 0x15fa590c68b0b52 0x1a32591c58307fa 0xb342d882df0b92 0x2c9e1248350964b))) (q (q (w 0x2ca6469855b11a9 0x1ad430a852d0d61 0x164e2d185929657 0x15362a683670a9d) (w 0x1f3a2a7c4450aed 0x123426b47cf8f32 0xf661ec8420965b 0x63a597c9bd0ae5)) (q (w 0xc72598c56301da 0xa2416c4b33866a 0x2cde3fa86f4966b 0x271635b89c50d09) (w 0x27242b94b398cc6 0x2cf652688029677 0x149459fc6b70a12 0xb2a5a0c5530d7a)))) (q (q (q (w 0x11d413e850b1546 0xef41e287469547 0xecc1d685c49687 0x2cc450d831c968b) (w 0x28c40c94b478276 0x6d42344b498596 0xd9c1b1857d0afe 0x18a620186289697)) (q (w 0x2d3630283170c99 0x17fa5a7c4d10969 0x28ec2bb4b518c2a 0x5240c74b53899a) (w 0x2d5e0d7835096ab 0x2d5459bcb370f0d 0x1d1a5acc1490a1a 0x2c7a5adc47708de))) (q (q (w 0x4f42864b1f88b6 0x92c3144b5d8786 0x1a5424c4b5f8c7a 0x26f42bb4b618d36) (w 0x2d8e09d818e937b 0x2d96406819b1061 0x14325b3c38d09b9 0x84412b4b698a4a)) (q (w 0x19402e842496d7 0x2dbe10e803c96db 0xf3436887430ebd 0x1f3c3cb4b718002) (w 0x173421f86308f9f 0x27b64f682ca96e7 0x1ada513ca270efd 0x1d943e68b75900e))))) (q (q (q (q (w 0x63a5bcc41716ef 0x28c41654b7b8dfa 0x2df603e8a8a9463 0x1df63be89b70ae5) (w 0x26de2658a2d0325 0x18c24dec9bd031d 0x28bc0c74b7f8866 0x2e060d0887c945f)) (q (w 0x80a5c1c42f0aed 0x68441c4b858422 0x1adc404877e970f 0x1ada5c4c4cd1013) (w 0x14dc59d4b8b9006 0x2e3e2928b3a971b 0x200a5c8c34116ad 0x1adc3f9c7f30fea))) (q (q (w 0xd7a5c9c6ab1007 0x3e45c447518ea2 0x1adc51a87aa9713 0x23842e585af0f57) (w 0x2e56215857c946b 0x15d25cbc0750325 0x27fc2d74b998856 0x1ffc4e1857093ff)) (q (w 0x1dfe3cc877e9387 0x1fce35b87f30d61 0x202a5cdc42b0821 0x1adc18f8b9d8dba) (w 0x1cb63a2872c973f 0x1d1607782e913d9 0x21f25d0c33510b5 0xbc26b4ba3827a)))) (q (q (q (w 0x10ac2104ba589a6 0x10825d4c36f174f 0x1a0a5d5c4250056 0x9c2144bad85be) (w 0x2c2e585838f175f 0xd425d8c3350635 0x1fec3584bb3837a 0x134a3cbc7970f32)) (q (w 0xe625dacba5072e 0x234a5dbc4211756 0xb41014bb989ae 0x87a5ddc2d705b2) (w 0x68c43e4bbd895a 0x63a5e0c815177f 0xffc2be4bc381f2 0x2ef41b643ff8806))) (q (q (w 0x278e4f186b6977b 0x20525e2c5cb0b5d 0x2f260d18bc784e6 0x179c2df82130d21) (w 0x1d2e3a5835e9797 0x2f363188abb0d55 0x16f42df80310729 0xe461c885c6979f)) (q (w 0x27762de89dd0b8d 0x1a2a5e8c5c90c61 0x6f441c4bd38bbe 0x2f5e17d82da97ab) (w 0x21f25ecc7910ae9 0x3c07e8b87970e 0x29645ab4bdb913a 0x67441c885b0616)))))) (q (q (q (q (q (w 0x20043c885750342 0x227429286b70ffe 0x8542f847ff91b6 0x1aba44ec6911003) (w 0x6d440a4a598cc2 0x2f7621584370b02 0xd7a5efc1490a19 0x157c35b474f8e9e)) (q (w 0x16d410685dc97c3 0x3f441c45dd8b5e 0x1ada5f1c4f909ae 0x292c2ba49c39386) (w 0xd7a525c07d0826 0x1e643c54aed95da 0x2e765ce86b68f17 0x23825f2c0f90595))) (q (q (w 0x28d446e4be793b6 0x2f9e5f388dc946b 0x2f9c5eac4ed17a9 0x2fae0df846897d3) (w 0xc6a5f6c4551611 0x271c2ba4b9d973a 0x15d24e3c52517c2 0x2ddc2084be19392)) (q (w 0x1adc59e850a97df 0x2fc61118b32967b 0x10425e4cbc910f9 0xe342694bf386ee) (w 0x2fde0df881497eb 0x1fd437a819100fa 0x157409e850b0f0e 0x6423c3c19710b6)))) (q (q (q (w 0x2fee09e8bf980fa 0x136c3b2836f0829 0x2a2c40380e70f9a 0x6423b2c07d0d6e) (w 0x2052403c07d14a6 0xbec3474a5380fa 0x164e0e7859297fb 0x80214cc1cd0531)) (q (w 0x72410342018392 0x19e62d48678840f 0xa5a2cbc1cf0b2d 0x72c11b4297839a) (w 0x8e60e58238846f 0xa52102c1c90409 0x16a44fd4295839a 0x19ee2d4867a93f7))) (q (q (w 0x17c22f7c5a50bdd 0x16942fa45f18b4a 0x18ae2d3862a8beb 0x281a2f9c5a50be5) (w 0x7345434a07839a 0x2b060e58ac0950f 0x8aa149c4b10525 0x1afc4dc422b8386)) (q (w 0x17662ce85d89373 0xf3a1c1c3530705 0xd541e643cf86aa 0xf2e1aa83ca879b) (w 0x19ba2edc59d0bb5 0x714142466f8b42 0xa0e0e28282850b 0x188a0f7c1c103dd))))) (q (q (q (q (w 0xd5c24046238b3e 0x11f61ab847c8903 0x8a223fc35708fd 0x7040f842298386) (w 0xe061a9838083e3 0x16321bfc35306fd 0x71c2c5458d838e 0x163e0e3858e8b17)) (q (w 0x2a12502c5591409 0x1b0455a4a8581fa 0x2d562af8b54956b 0x27ca5b4c55316d1) (w 0x1afc4e649f38d86 0x4760e6811c939b 0x28fa2a7c6c30a9d 0x151c5a5434b8696))) (q (q (w 0x2d2e1aa8b70947f 0x2d4a034c54900d1 0xd545a14b538aaa 0x2dc62a98b8e9687) (w 0x26f25adc35716b5 0x159440349bd8ab2 0x271e2ac89c6900f 0x25c7c19f16a9)) (q (w 0x1b4400046cf8d9e 0x1b2636480008da3 0x2365c6cb0001 0x1b8401040018d9a) (w 0x14e37180528043 0x74a366c6ff03a5 0x1c140e946e18e06 0x74e38381d28dc7)))) (q (q (q (w 0xd7a154c7210551 0x1d341af46ff8e92 0xeae3ac83aa86bf 0x1bba35bc80b0d6d) (w 0x1fd402946ef8fea 0x1bae3f486ea80a7 0xeaa010c7e90041 0x1f3437343ab8fd2)) (q (w 0x1bc63cc86f08dcf 0x1d4a381c7ed0f39 0x1fb438947058fda 0x1b263f786c88e0f) (w 0x1e7a37fc7ef0dfd 0x1f843b947138fc2 0x1b2e3f086ca8e43 0x1d2a370c7e10dc1))) (q (q (w 0x1f0c38647498fc2 0x63e180008e1b 0xd7a371c7c30dc5 0x1e3c367435f8f86) (w 0x1d2e3c7874e8d9f 0x1c62388c7430e21 0x1d0c39947198e86 0x1d063a187408e67)) (q (w 0x3a368c7430da1 0x76400741c98392 0x73e0e7800e83b3 0x3a0e5c1cb001d) (w 0x75c00741cd839a 0x1d0e43d800e83af 0x3a3a6c8b9001d 0x2304007474f918a)))))))) (q (q (q (q (q (q (q (w 0x1d6642c800e8ea7 0x3a3b9c8c9001d 0x204c007478f917a 0x1e00381e6801f) (w 0x79a005c00b03cd 0xd642c6400d801a 0x162e1ac858a83cf 0x79a2c6c3590b1d)) (q (w 0x166c2c541e78b36 0x16362cd858c8b17 0xa4a2c7c5a30b2d 0x158c5e142938b52) (w 0x1e662af8b588b2f 0x2d1a034c40500d1 0x1af45b844058332 0x1e7e2b18b888f3b))) (q (q (w 0x271a3e1c55b1545 0x62420b47cd8d7a 0x28ac508850f099e 0x2e2c4028b75149a) (w 0x1fa61e18bf28fc3 0x172c3f6c6150c61 0x23943f7c69511be 0x1d8a3fac8e1177a)) (q (w 0xcd45ce480b949a 0x9dc2a3885b027e 0x21665ca87ee9027 0x10ac22a87e911a1) (w 0x92e1258aaa90f7 0x238443d88b99612 0x2dd450887cb10b2 0x236c1b688e51026)))) (q (q (q (w 0x233434a88df11aa 0x204e46e88d31652 0x216c42cc13f1761 0x1cdc43d857d0a8e) (w 0x87c5ba8b8b1422 0x23744698b291026 0x237c46a88db06da 0x204e46682770d2a)) (q (w 0x1ac4470861317d9 0x1cd45c587f11656 0x4fc19a831b0e6e 0x236c28f854710b6) (w 0x1f444f38b8e917b 0x205441c87ef10fa 0x10ac22b811f11c2 0x15f42bf84b515ea))) (q (q (w 0x1a5446f88e5117a 0x22f6073827711ba 0x22f434782d1140d 0x204c26b8bb50186) (w 0x197c46a88db06da 0x1a542c98699119a 0xcd452282ca9027 0x234c42d80ef027e)) (q (w 0x30c25a84d70a8e 0x232c5038839017a 0x1a3c17d830b05be 0x233440986b911ca) (w 0x164c32f869904ee 0x1a5446a88db06da 0x284443d8be89027 0x23544698b2916ea))))) (q (q (q (q (w 0x15f435c88dd0afe 0x23062af887c917b 0x18c43e288c5937e 0x2bd447085cb0c2a) (w 0x1ae421588bd176a 0x19c425888e50afa 0xdb446e88130cc2 0x1a5446f88d511b6)) (q (w 0x1f2c43d87f49027 0x1a5446f8b751422 0x236c1b6848511a6 0x216a3fac42b11ba) (w 0x142429688bd836e 0x23443b183c3149a 0x23945de8af510f6 0x15f42bf87f50d72))) (q (q (w 0x1a5446f88d511ba 0x2ca446984ab08da 0x236c1b68813090a 0x1c0e647f58d2e) (w 0x52459848138016 0x65c0d8883910fa 0x116c3f788e09193 0x15242c087ef8856)) (q (w 0x1f2c39b885910b6 0x9dc4608b751716 0x1cdc42c88bc938f 0x23344e388c11716) (w 0x164c32f869904ee 0x237434a88d50fea 0x291628f8580938f 0x1524285813f10b5)))) (q (q (q (w 0x1fbc2be8aa38a3e 0x2dd44f587cb0f16 0x2334460846d11ca 0x237447289c70d32) (w 0x1a3a3f7c8d50fea 0x2aae59189c7869e 0x2e2a3f7c7ef0fea 0xf0c59f4b2b949a)) (q (w 0x1ae455588e4967f 0x274a3f7c7f50fde 0x1fa2555c5d10ba6 0x2ed42ae88d316ee) (w 0x15f4215844911a2 0x1abc46287f0968f 0x147c2a4885b066a 0x1fd446e8b4711aa))) (q (q (w 0x198434a88df11aa 0x231634c88cd0fde 0x2c725a3cba10d5d 0x23125acc005018a) (w 0x18d2462c7ef0ca2 0xc543014b7193c6 0x2e2635c88e496ef 0x2d8c59880e71771)) (q (w 0x17ec3594bb18d6a 0x293451e831d0a1a 0x2ec441c4bb98e6e 0x2c8c0cb81bd10fa) (w 0x4fc19a8bb90dea 0x237c28f854910b6 0x15f446686b50cc2 0x1aec470845b0d32)))))) (q (q (q (q (q (w 0x6423fac7f50d2a 0x1b3c38f4bb1966e 0x231432887f48e3f 0x1fbe34b88d50fde) (w 0x23823fac3d1176d 0x2ee622d88c58d76 0x165a5dec72d0595 0x29440c84bc3827a)) (q (w 0x4f45f6c41717d3 0x6dc40a885b00fa 0x21f25f9c197037e 0x2ffe4f5878b16ba) (w 0x1084600c06107c5 0x2fd44684c03884e 0x301e125863c980b 0x23845a887bd16e9))) (q (q (w 0xdbc5f74c0991be 0x12145944bef89a6 0x3cc36844898912 0x30360c98c0b81ee) (w 0x4fc607cb2b0a19 0x233428f854710b6 0x285c2864c118786 0xcd4296813f0d62)) (q (w 0x10441b789dc9827 0x27ac60487670b0e 0x3b43cc4c1591b6 0x216c43e88390a5a) (w 0x305e0cb81b7037a 0x19c45e94c1991a6 0x30642428bee9837 0x2fbe2be857f0856)))) (q (q (q (w 0x2fba60cc07d10f9 0x237c46883c31822 0x233446d836d0d2a 0x2fbe34b88d50d32) (w 0x1fce47086150fe5 0x2e72608c8df066a 0x301c2db865f04ee 0xeec60884551636)) (q (w 0xcd425584b10a3e 0x16de2a3885b027e 0x238422a8c170b05 0x234c2db8c130c2a) (w 0x151c255885b17ea 0x1bcc35845b791be 0xcd4296813f1662 0x6f442d887d1072))) (q (q (w 0x2fd2379c197036e 0x1bcc4698b1b890a 0x15fc57a88e10c2a 0x18d22dbc8df0b6e) (w 0x16dc5f74c118856 0x236c1b687ef0d2a 0x1a5c46a8699119a 0x2ca42ae8c048b6f)) (q (w 0x1a5c46a85b70912 0x122646d836d0fde 0x104a2dbc9e30c61 0x278e215846514a6) (w 0x216a529c52d16b9 0x2aec3564b2997ba 0xf0c51188d096bb 0x1b443bb4bef8776))))) (q (q (q (q (w 0x340038a74980b 0x9ac60fc00b183b 0x236c1a883070602 0x1d9c60c84129843) (w 0x205446889eb0786 0x237c215845d0892 0x10dc5f484129833 0x4f45984be980fa)) (q (w 0x1fce3f988de9847 0x1012612cb230911 0x2fbc46986f30bf6 0x6f441c887d066a) (w 0x279c5fc88d08de7 0x1434469878d1446 0x21f440a86f3182e 0x4fc6128197037e))) (q (q (w 0xfdc2a483fd10b6 0x237c24487ef0a3e 0x1bce34c88cd0d2a 0x2fbe0a4819f17d1) (w 0x112446883c31829 0x12243f7842b08b6 0x21f260ac69511be 0x30542be4c178292)) (q (w 0x306424446f38de6 0x177c5af4c158d2a 0x216c19a87f31833 0x15f446d851f0a92) (w 0x309e30a88e0984b 0x23343798c151849 0x12243f786950d32 0x1bce34b88d48913)))) (q (q (q (w 0x18545b844898912 0x309637e8b30982b 0x1372614c8c111a9 0x1a5c6144c2b8726) (w 0x306c47244898912 0xdb435d86b911c2 0x306e24487ef11b6 0x238435c8c1911c9)) (q (w 0x1fbc34a88db0d76 0x15f42448c1b1772 0x12262448c1b1772 0x2ee603d837b0829) (w 0x142260dc47b1685 0x157423a887b1016 0x202e22a88d10786 0x2dea43dca3d0f4d))) (q (q (w 0x285c2854c2d81d6 0x142c3bd84ca985f 0x30c623a84ed01da 0x2e8e3c28ba30a15) (w 0x1eb2619c2df06a1 0xddc2d785090f16 0xc2460f47ad8786 0x142a61ac8db0606)) (q (w 0x20e409e8b31166e 0x30de0cb81bd10fa 0x1aba61cc7cb0c6d 0x30ee19a813f185e) (w 0xcd461ec8030d5d 0x1a744664c3f919a 0x10dc40a4c4191be 0x18546204c43837e))))))) (q (q (q (q (q (q (w 0x310635786ab066a 0x239433188e11006 0x311628f848911c6 0x3112623c2e90d05) (w 0x23542a3885b1182 0x311646d836d0a7a 0x1f5c30987f70d55 0x162440586471612)) (q (w 0x30ec466869d11be 0x239433188db08ea 0x312646e848911c6 0x301c31481db0be5) (w 0x2d5443e45f39612 0x17cc34e88cd0c53 0x65c35587fd13ce 0x39c58485830c26))) (q (q (w 0x234c5da84d708aa 0x216c255851f1892 0x198c29e88d50a8e 0xdb424488e311ca) (w 0x23422f9cc4511b6 0x2ffe28f845517fe 0x142432385f90d55 0x1f943c28a9d147a)) (q (w 0x1a02624c6630fc6 0x301c2e48c4917aa 0x1a7446f8bff0b06 0x234c23a8c3b119a) (w 0x23542a3885b0a3e 0x238c47286630a7a 0x311446d836d0912 0x2ffe3318c3e97ab)))) (q (q (q (w 0x1d8c5268a5310f9 0x1d8e1e1842b0822 0x1e2403e8a11082d 0x21f40df8a53102a) (w 0x237c3b185830786 0x23441b78bff0d3a 0x17cc5ea8bf509a6 0x151c42d84ab0a3e)) (q (w 0x238c472853d11aa 0x230446d836d0912 0x236c1b6853d11aa 0x1d8e09f8b3c8be7) (w 0x2f5623a8789919a 0x10ac3188ba30f89 0x160a5d1c6150a3e 0x1a7446f8ba3186e))) (q (q (w 0x216c28f88e117aa 0xe642134ba388ea 0xf8c5eac0610006 0x202c3d688d1176e) (w 0x1e2434e88df0b12 0x11d45d18bd311ba 0x151c42d851f11a6 0x1224471853d11aa)) (q (w 0x12c42f9868b0b92 0x142a3c4c8db06da 0x1eb635788590c86 0x2e2c3f88737149a) (w 0x202e09f8335137e 0x1d842084ba3919a 0x2fdc2c147618c62 0xf0c3b0842b086e))))) (q (q (q (q (w 0x2e8c34e88df0c2a 0x238410f8bf511a2 0x216c24488e311b6 0x134c1b7868b0b92) (w 0x11541a785828ec3 0x1e243b08bd3176a 0x23542a384ab0a3e 0x12c42f9868f0a7a)) (q (w 0x1a822f9c8db06da 0x23042f947618656 0x236c1b6853d11aa 0x1e2609e8c308be7) (w 0x23062658a2d0319 0x2fde26b80e716f5 0x136a5ffc18f10f9 0x1f1431a4c3f81ce))) (q (q (w 0x27c613b89f0988b 0x2d0a624c0ed10f9 0x26da625c37906e2 0x313627680ed033e) (w 0x216c43e852d0f11 0x1e260de8839036e 0x3b403e813d1181 0x6fc42d887d102a)) (q (w 0x1f02460c197036e 0x90c627c6230e96 0x314e0308a7498a3 0x27ba62ac4831769) (w 0x10a24f7c4cd00ea 0x1f46264c5780ea 0x27ac3b389e2989b 0x278c5288bf898b3)))) (q (q (q (w 0x16024f1c465102a 0x67c5984c5b8856 0x316662c887c98bb 0x6f441c84ed1181) (w 0x4f45fb48c188ea 0x65c0db885b10fa 0x2fde2bf878911a6 0x21f23c4c7890afd)) (q (w 0x65c0df88150eca 0x234c2be842b0afe 0x238c2f988e50f12 0x31023b2c8d10912) (w 0x4f4331852d185e 0x23840db885b10fa 0x2fdc236876515ea 0x15fc24488e311ca))) (q (q (w 0x4ec5fc47658be6 0x6dc40a885b10fa 0x279c3c4c197037e 0x1ab2617c6b717ef) (w 0x26fc3f881b71742 0x234457a88e10c2a 0x237c4668663185e 0x1d9446a869b0d3e)) (q (w 0x238c47285f30afe 0x14b461d47658912 0x9c41a28c1c9743 0x307646d835104d6) (w 0x30ee30f861d13a5 0x1d92620c32d06a1 0x16244ff4c5f9852 0x238446e86150b96)))))) (q (q (q (q (q (w 0xdbc52e8af517ea 0x10ac530848309a6 0x317c34d88df0afa 0x122447188e50eca) (w 0x1d962f988db06da 0x2fae2f98beb0af9 0x317e36887570701 0x2e8a630c46d09ad)) (q (w 0x15fa5d1c52d0d3a 0x23425f5c5f317d6 0x23342f9857f185e 0x1a3a632c69d18c7) (w 0x31a616f8c678cc2 0x3162635c2d309ad 0x2fac63288df0786 0x2fae2f9857d11a2))) (q (q (w 0x14b42e486611799 0xbec42d86910d1e 0x14b44054c59836e 0x1eb2632c1b710b6) (w 0x30b23d6c52d027e 0x216c43e88cb027a 0x6f40db8c591072 0x1a7446f8615032e)) (q (w 0x23842158c65119a 0x3ac13e89ec985b 0xbec41c887d1196 0x30b262cc2df037a) (w 0x12244718beb15ea 0x1d942f9857d0afe 0x235434f8c6297d7 0x2d743184c2d97d6)))) (q (q (q (w 0xcd42e4866118c7 0x316442d86910d1e 0x2bd44708615036e 0x1a7c46f88cd185a) (w 0x10ac5f588d50d36 0x1224471857f0afa 0x1a425f5c7650be6 0x17240848c2d85f6)) (q (w 0x162428e89ff0182 0x6f446e836f0832 0x2fd426984d7174a 0x237c53086150906) (w 0x15f4215857f0d36 0x29746148af511c2 0xdb42f9876517d6 0x17ce24488e311b6))) (q (q (w 0x2fae09e852d0a15 0x2d6262ccb230be5 0x2fec40a4b598196 0x1adc0df89e710fa) (w 0x313441c4bfb832e 0x31360da81b1102a 0x1e1e42d852d0f0d 0x234462c8bfb1179)) (q (w 0xbe45ab48bd91aa 0x31662e4863c97f7 0x236c60f4c658d02 0x31b6576847e983f) (w 0x132428484090ae1 0x27ac5158a4d141e 0xe0a637c8051716 0x7a42df43838032))))) (q (q (q (q (w 0x10cc4e14c718b92 0x176610785d898e7 0x31ba63ac9c50d02 0x61443e4c7788ea) (w 0x283c28684130aea 0x2e2c4f58a4d0ece 0x1a5446f8c798786 0x9b61368c1e98f7)) (q (w 0x104c20887550705 0x31f627a856b0dfe 0x1aaa63fc42b1611 0x175c31b4c81947a) (w 0x1a0c2e5858a9907 0x74c14f82a30c92 0x18743a587a11906 0x13bc35586af0c3e))) (q (q (w 0x26bc51e87cb09ea 0x2e2c5ba8c730fae 0x32162198663100a 0x3214643c6150d55) (w 0x2e2c51e85250cc6 0x2364467889b11ca 0xdbc23684d2990b 0x1262645c5091913)) (q (w 0x323626d84d3018a 0x1aac35782430c45 0x1d243df86630c47 0x23645e48575085a) (w 0x2e2c51e88e1119e 0x1efe47284ef09ea 0x51c20b80810da1 0x233c269887d06de)))) (q (q (q (w 0xf0c28687671136 0x11ec23689eb0f16 0x31e42168751167e 0x2a4427a84ef0f7e) (w 0x283c64288cf11b2 0x2baa3dfc8e513d6 0x323e34086ab0b92 0x28f440289af0cc6)) (q (w 0x283c2b8842b1716 0x238447287bf13d6 0x40c10047bf990a 0x1efa648c02d190b) (w 0xe2c2de47bf8a4a 0x325634a88de9927 0x10cc3df8c7b11c5 0x50c3ba847e98f7))) (q (q (w 0x10b4286835f10fa 0x2cfc5c58c79149a 0x325446788d90786 0x238c27784e709ea) (w 0x104263cc8e50f7e 0x238a1c1c4130706 0x128c3554c978d2a 0x10bc2168c6d0c26)) (q (w 0x283c2868571016e 0x2e2c4f58a4d147a 0x325c46f83c3167e 0x326625b88cf11b2) (w 0x319264dc7bf192d 0x10bc2168c6d0946 0x14342b880b70856 0x27ac4d78a4d141e))))))))) (q (q (q (q (q (q (q (q (w 0xf0c59f88051716 0x12dc64c8c9b11be 0x1efc47288cf11b2 0x319663d88e118f2) (w 0xde42668015082d 0x18141bb81e698f7 0x1b14023804d082e 0x1d2c52087a118f6)) (q (w 0x14342b8842f085a 0x29343dd8767141e 0x20145c589eb1456 0x11bc64b88df0786) (w 0x31944698c6f08ee 0x1efc44d88cf11b2 0x7ba3dfc52518f2 0x1a1c1058013058a))) (q (q (w 0x17441d584150b66 0x2364386835f085e 0x4e4d787a9119e 0xcb45ab8c491071) (w 0x198c59c86ad05be 0x216c00987750902 0x28f430985370a66 0x12844f587671716)) (q (w 0x28ac26484cd0166 0x10420f7c377100a 0x1b42105c3ed07d2 0x104440a804b00f6) (w 0x18f42158463082a 0x31fa03dc89b119e 0x1b42162c5ab11b6 0x1054208804b002a)))) (q (q (q (w 0xeac03d82c48757 0x2a4426684c90166 0x233c44d88d306ee 0x1a042e485d10ea2) (w 0x4c3ba84810cc6 0x128405981ef0416 0x26bc3b384c9099a 0xddc40289eb1456)) (q (w 0x1efc47288cf11b2 0x21f2009ca9111a6 0x1bcc471407b830e 0x20144d78c7483df) (w 0x118e34b88e2858b 0xb1637f87b30589 0x15dc266807b0829 0x198c162842f06e2))) (q (q (w 0x233c46c81ef0a66 0x2a4446987bf11ca 0x201451580130c5a 0x14bc4f58a0f0ece) (w 0x1a042ec86848027 0x7be37f87b300f7 0x18d2240c69b11bd 0x192414e81d30c3e)) (q (w 0x17543a587a10b16 0x198c59c8c830d02 0x1f2c40289af0fae 0x1a9434045d996ea) (w 0x176464b470d8c62 0x226c46788d90bee 0x312458088de9893 0x172c4708b750f96))))) (q (q (q (q (w 0x26bc299852f0e1a 0x10cc5ba87cb100a 0x2394548801311c2 0x191c05c847c8027) (w 0xd14005470d8c92 0xd44138826b1893 0x10bc2bb8197183a 0x2ce433182df058a)) (q (w 0x283c46788d911b6 0x118c2d5862d13d6 0x14cc3df88d511ca 0x118e29b885b0a5e) (w 0xf3a5e3c435178d 0x162420a84110096 0x1dc45e3870d0b5a 0x17443a48a410eba))) (q (q (w 0x233c46c86630d02 0x1d9c40289af0fae 0x16b6297853313d6 0x10bc21982c511c2) (w 0x14bc29988cf11b2 0x16b446e42c58cc6 0x238c25b88e508c6 0x1efc46a80130d2e)) (q (w 0x26e458085d888c7 0x198c162846311c2 0x14cc297869711c6 0x239444d88cf11b2) (w 0x4c25b87bf11aa 0x2dd43e58805135e 0x2f6c0808b86858b 0x16b60838c2a88c7)))) (q (q (q (w 0x30822ecc48f14e9 0x17e4356832d035e 0x1a6c46f858918fa 0x13bc25b88cf11b2) (w 0x14dc42d86630a66 0x2f6e46a84f91072 0x31f42c585f91889 0x1d2c3d0856b096e)) (q (w 0x13bc46788d90a66 0x16242404c1d89ea 0x1c345ed88e1183a 0x26fc3eb8a3d0ece) (w 0x1dc44028b8b13d6 0x236429986631482 0x13d425b88d5119e 0x39c5ff4bdb89de))) (q (q (w 0x23945ed82c497ff 0x1a5c47187bf0026 0x15c2009c7bf11aa 0x23844f58a0f178e) (w 0x2352162c01318e6 0x2f1c1c14bdb8d36 0x1d543b8870d0bf2 0x1aac30c86ff1482)) (q (w 0x27ac3eb8a3d0ece 0x2f6c46f88051716 0x13d446788d90b56 0x238c33184ef09ce) (w 0x1d2c3e086228707 0x15d40cb8c208c47 0x23642fb8623085a 0x20e427784f5119e)))))) (q (q (q (q (q (w 0x1abc196862d09f2 0x2bb438646238cc6 0x188c46f85890c32 0x1f5c51e8a0f0d56) (w 0x23744028b8b13d6 0x236447186630706 0x13bc27384f5119e 0x1efc46a80130d2e)) (q (w 0x3012162c8e5058a 0x191c324870d0172 0x16d4020867f03da 0xdbc53a88cb0b5e) (w 0x135c2698ba50206 0x139c44d88cf17c6 0xe0e27c883909de 0x2f6a311c0410d89))) (q (q (w 0x198c64347c18f7e 0x238c3e088df15db 0xb144708b8b147a 0x235434b88e50026) (w 0xebc2df40138f7e 0x31642d742c58b8e 0x1f061c984da8f7f 0x29d2393c727031d)) (q (w 0x21f25e3c10101fa 0x2c7c2c04be3989a 0x142c18986ae980b 0x1f5c5268a3d0c96) (w 0x3012189c8051716 0x235c46d8367185e 0x15045a34c1d8026 0x117c2be4b478a3e)))) (q (q (q (w 0x4c46b8c1d0eca 0x216c5ee86348ecb 0x238430a86ad066a 0x198c00988d70eca) (w 0x2e2c51e88e511c6 0x1a6c46f8b750f96 0x235c5c58a3d168e 0x239447186630026)) (q (w 0x15fc28f83128ecb 0x11d45d0885b17c6 0x238c331876511aa 0x234c00988d711ca) (w 0x1e2446b4765919a 0x1e246024b478026 0xd8c00988d711b6 0x30ae34b8764983b))) (q (q (w 0x160a617c6950ec9 0x234c60e85511192 0x30ac46a8361119a 0x12241b188db163e) (w 0x279c00988d70eca 0x2ddc28647658d6e 0x1fcc1e186151193 0x23544668c2f11be)) (q (w 0x2e2c3dd8a4d1856 0x15fa3b2c76511c2 0x2d1c3b28b778a3e 0x235c46686b713ce) (w 0x116c2be47658026 0x11d459f4c1d8be6 0x307428f853f11aa 0x235c2f9869d11be))))) (q (q (q (q (w 0x307647188d30026 0x1d92615c69d0ec9 0x23046024c2f8d3e 0x235423a8b3f0a3e) (w 0xd8c61588df185e 0x235c47288db183a 0x238c3b288d30026 0x23945f187869183)) (q (w 0x234c23a801311ae 0x2f8e07b8b428f0f 0x1d92602c3770991 0x23064608c1d8d32) (w 0x2f8a615c0ed1515 0x142c26785090286 0x1e1e3c3887c97c7 0x147c576869d11bd))) (q (q (w 0x1a7c46a87870afe 0x28f43b2801311ae 0x238c46088e11716 0x237a3b2cc1d11ca) (w 0x4ca3c3c6950c2a 0x23061a8813114be 0x17ca52fc61d0c61 0x30762be845f08b6)) (q (w 0x30be1b183ad1919 0x31361b1838b1919 0x17861b085e1180d 0x307262cc0e718c1) (w 0x31962f988bd0a7e 0x2332637c46d0c95 0x1b6c3c48c758d3e 0x26bc6474c7993d6)))) (q (q (q (w 0x101c6324c7b947a 0x1542632c01311ae 0x307450981b718f2 0x235c632836106c6) (w 0x2d1c63a4c658026 0x1b6c00988d70afe 0x101c45e8b4793d6 0x22f263cc01311ae)) (q (w 0x101c2f98c790a7e 0x235245ec01311ae 0x20545fc8b47027a 0x6dc0df885b10fa) (w 0x4c46b857f032e 0x12025a3c9eb0db6 0x28f45a3851f15da 0x239463288e11716))) (q (q (w 0x30bc2c1448191c6 0x2d1c2408551036e 0x1d9445e836106c6 0x2dd2240c01311ae) (w 0x237a45ec5cb1872 0x22f446e89b5167e 0x134c236848d11aa 0x238421583b3075a)) (q (w 0x15fc50985830a3e 0x1d94240848911ca 0x2faa45ec01311ae 0x2fe423686f5149a) (w 0x23541d6813d09a6 0x2d1e24486970afa 0x20545a386970aa1 0x6dc0df885b10fa))))))) (q (q (q (q (q (q (w 0xd841b188bd032e 0x235c3b284810912 0x294420940138026 0x15142a1836c8903) (w 0x1d962198be08a8b 0x14dc19a87970ae9 0x16f401882008f2f 0xaac14c48bd8b7e)) (q (w 0x136a5a3c2dd05b6 0x9b42334c398716 0x16f2632c63d042e 0x17946494c798bca) (w 0x31fe158867898fb 0x232c17f868d05b2 0x39c07680f91072 0x324e25882b6991f))) (q (q (w 0xada64bc5df17a6 0x326e1b18c998bd2 0x1a4264ec217183d 0x32862e48c9f8616) (w 0x16fc45e848318d5 0x2f2c15b8bcf0d22 0x134a5e7c5df1936 0x10cc5b845d98bb2)) (q (w 0x236c2038bcf11c2 0x2f3c47086150026 0x163c009840711b6 0x10cc60a4c6b91be) (w 0x1ab2652c8e11947 0x192430986010622 0xd9c33b866118ca 0x238c15b868b0d22)))) (q (q (q (w 0x2d32188c8db1936 0x16245458b7b081e 0x2e2c3dd88050fae 0x118c3118a40969b) (w 0x19a414083e5169a 0x39c323864d06da 0x134c26d846d0906 0xddc1bd837311a6)) (q (w 0xc442e485af06de 0x236c34f8c9b119a 0x101c44d88cf11b2 0x26fc3f885890026) (w 0x1eec40287d70f52 0x235c63588dd1716 0x237a188c8df11c6 0x235c46a8311194a))) (q (q (w 0x2382188cbdb10fa 0x188e2e485e90c62 0x2d361b183b3056d 0x17243188bf70fa1) (w 0x23342f98367056e 0x237c30a869f169a 0x15f4470842b17b6 0x4c46d857f183a)) (q (w 0x8a25fbc8d50622 0xada383c6cd0e0e 0x18543114c6b8b92 0x326c2c188e11886) (w 0x1f1446f8b4d056e 0x14f429f85f3137e 0x4c18888d517ee 0xc4646a869b11b6))))) (q (q (q (q (w 0x188e40287d70c8d 0x2fde082828f05b9 0xde421983ab099d 0x2d45e98b4311c2) (w 0x162c323864d0cc2 0x1d4423a889b0b56 0x23641de874b0f42 0xaec33c4c43919e)) (q (w 0x329e09a8b7a994b 0x1e2c3eb8c430a15 0x20145a087670efe 0x31dc27284df13d6) (w 0x17dc471801308ea 0x310e46b83110a4a 0x181c3128bcb183d 0x1a4433b836718ca))) (q (q (w 0x236c2ef8bd3056e 0x32a63ff887c8c0f 0x313430388e10866 0x4c2038c4311a6) (w 0x181e46b83110a02 0x139426f8be310f9 0x236423a8c7706ee 0x27ac3c5877f1136)) (q (w 0x2ed25f1c8e30622 0x10cc23688e11936 0x21f40a487ff0a16 0x27ac3c58be311a6) (w 0x1a74466860711ba 0x4c20388db0a4a 0x3072303c8d70622 0x1e2c34e88cd1546)))) (q (q (q (w 0x236c64d85f313d6 0x238c23a80130c0e 0xd9c2f947ff8622 0x2f7431b4aa386c6) (w 0x2f7628f852d10b6 0x1a745f1cc171199 0x1f143c58bdd0a16 0x23842e489bf13d6)) (q (w 0x4c46d87ff056e 0x238c23a86071546 0x1e2446647ff8622 0x2c8c4f586db0d3a) (w 0x236c15b83af0be6 0x234c5518501191a 0xc4430380130ffe 0x17c40ee86788c0f))) (q (q (w 0x18543208bcc8fff 0xf0c4708c090866 0x238c1888525167e 0x18643a34bdd91be) (w 0x17fc1bd8373009a 0x23742c485af0c0a 0x1eec5b48bdd0bbe 0x11cc23d878b0f52)) (q (w 0x2cfc4f588051716 0x4c44d88cf11b2 0x149446f83c311c6 0x23825eec5c90622) (w 0x1aac309861518ca 0xd8c1b386610cee 0x1fc415b868b0d22 0x4c20388db137e)))))) (q (q (q (q (q (w 0x2f74188852511be 0x2ca25eec60711ae 0x1aaa594c51f0a5a 0x18c45948b3f0c82) (w 0x26fc60487c50fe2 0x2f7418883c311c6 0x181c46f88e10c2a 0x236c15b85c90bbe)) (q (w 0x2ca65ee8aa30026 0xdbc1bb8c8d11a5 0x17fc30987bf183b 0x30243d487bb163e) (w 0x23742c488051716 0x238c28088db1652 0xc4430388df0786 0x306a188cbdd1546))) (q (q (w 0x11d4602460788e6 0x1f5c40247bf9012 0x2ca65e588bc9013 0x63a313c627183d) (w 0x1a541884bdd81d6 0x306e21987ec980b 0x15c4355842b15d5 0x2bae29287910fe2)) (q (w 0x177c5e98661137e 0x14940098c7311c2 0x306c64a4c4391ae 0x26fc47087c518cb) (w 0xc4400985c90bbe 0xe7c2084c7391ae 0x127c05b8c6d085e 0xf0c59f861916d2)))) (q (q (q (w 0x1984355869511be 0x1fc43b3878b0d16 0x233c46c89bf13d6 0x149400983110c7e) (w 0x310e6398c4311ae 0x237c59f846d1769 0x235c63288e098ef 0xc442e489bf0f8a)) (q (w 0x17a434a8c7698cb 0x4c188840718ca 0x310c46988d70a4a 0x19843c386aa9887) (w 0x4c1888c430d16 0x26fc3f888d70a4a 0x127c1cf8c6c8f0f 0x9b2632c5710822))) (q (q (w 0x319421a8815042e 0x2cfc30c8b69016e 0x238460288df0786 0x198433986ab0f0e) (w 0x1e2c621868b0d22 0x27ac3c887f10ece 0x18fc46788d9137e 0x235c29280130622)) (q (w 0x11c00b874684db 0x11bc23b842f085a 0x2cfc3f48b69082e 0x1e2c3b385250786) (w 0x16cc64a837713d6 0x201446e87a906ee 0x233c46c85c918e6 0x1e1e46b83111136))))) (q (q (q (q (w 0x2e6a621c68b0025 0x184c575863d0976 0x238429287f10d56 0x237c1e18b3f0c2a) (w 0x310c33086ab180a 0x26fc4f587f10ece 0x9b43c388d70a4a 0x3272136c3110de6)) (q (w 0x2052312c63d0c4a 0x6d443e883917de 0x237c2a883c30362 0x1a542c1857d119a) (w 0x140424483610d32 0x9b424483b31546 0x1bce18886f30622 0x1aac30a8c0511bd))) (q (q (w 0x1a2c33089bf0fe2 0x301a379c0130de6 0x1a2c34886730c4a 0x1bcc4708b1f0bd2) (w 0x12241b08aa311b6 0x4e009826d0622 0x216c379c1b70afd 0x4c28f88d50a5a)) (q (w 0x4e188869704da 0x21f2136c3350f59 0x60c43e431193ee 0x1e2c265850b0f0f) (w 0x1eb63ce89eb0efe 0xe342de4aeb88ea 0x2bc60288af09737 0x2d2c3ab835b0701)))) (q (q (q (w 0x7402780b10da2 0x132c26485090a16 0x15c43c887790f0a 0x1a3c1968a5886b7) (w 0x1fc441c830b06a2 0x1e744df81971702 0x109403a831094b3 0x2fbe60b8b688623)) (q (w 0x16242d74c058776 0x288c621c36f11ba 0x310c2694c658842 0x2d04621c46d17ea) (w 0x2342639cc650776 0x32a263bc0130622 0x23346028c770ade 0x27ac3c586db0d3a))) (q (q (w 0x234463988df0adf 0x1ea452c85c90026 0x142a639c8e3100a 0x305e26b846d182e) (w 0x307c64ac6770d1d 0x136a64ec26b186a 0x29624efc38f13be 0x238430a88df0ade)) (q (w 0x1fc435586130c7a 0x31cc3458661137e 0xeec62185088adf 0x2142144a5998ca) (w 0x15bc2158ca89887 0x32442e3456f91ae 0xe345cd85e709b6 0x21c0428a7498e7)))))))) (q (q (q (q (q (q (q (w 0x305c07386289923 0x279c3c2869d119a 0x10ac2ba879b0f22 0x29043ad83cc8c53) (w 0xdbc3c384ce982f 0xc2c34747878842 0x1aac655c6611953 0x17dc60b83eb195b)) (q (w 0xfae02788cf11b2 0x1e1c03a8c0d10f9 0x234444d88cf084a 0x1fb447047878026) (w 0x2ca23f6c5c90bbe 0x1fb63f6869105f6 0x1b142e4837d0b5d 0x193433080b50d16))) (q (q (w 0x23721bec5890c8e 0x1e1c215837d0fda 0x163c1e08a410ea2 0x233c46c83eb11be) (w 0x137c27280131136 0x1b6c4df87f10f8a 0x20143eb87a90efe 0xeec57584e91072)) (q (w 0x1e2c284850b009e 0xfae471847513d6 0x327a3c3ccab0c8d 0x30360d588390c76) (w 0x235c2b783eb11a5 0xf445cc8c6487d7 0x17243c887a91702 0x26fc402883906da)))) (q (q (q (w 0x163c6398c7d1736 0x2fd4241869b11be 0x234447188db11a6 0xfac5ed456f8026) (w 0x2f6e30a86329733 0x237c2e485df11c2 0x2ca263ec9bf0f8a 0x32b2594c69105fe)) (q (w 0x2ca42ef88e10c2a 0x1fc42748cab9072 0x32aa656c8df137e 0x1fc46568b3b1702) (w 0x2e642c788df137e 0xfac46a88d70ade 0x1aac6038c268adf 0x1a2c15b866106ce))) (q (q (w 0x17625ccc8df11b6 0x31942d783db06de 0x2e622ecc9df0b12 0x238c46f85d90b92) (w 0x10413f86d0984f 0x118c3ab864d1196 0x136c1bf846d0206 0xdbc1cf801f09a6)) (q (w 0x226c46785af0b62 0x20e4650846391a6 0x32ae2ba85711702 0x1f5c655842b184d) (w 0x20143c887f10f52 0x1a6c46f8589137e 0x235400988d111a6 0x32741b64c2791c6))))) (q (q (q (q (w 0xf446048c9b0bd6 0x16bc1b784210776 0x234446d8b990b92 0x26fc3f885890026) (w 0x238c46f88050f52 0x2e6646a88dd0d36 0x1e1c25d8ca10b5d 0x15d42b88b811072)) (q (w 0x1ea43eb8b990856 0x16244df88050f22 0x2374613869b11be 0x235c1f588d50ade) (w 0x314c21343eb91c6 0x15be1c68a2313be 0x2f023c3c7cf0c69 0x741c04b9988b2))) (q (q (w 0x136a5e0c4cb0992 0x2fd41c6856f018a 0x234c5488aea8adf 0xfac46b856f184f) (w 0x314e471801311a2 0x121c648860b0851 0x313464689dd152e 0x324646d8bf5071a)) (q (w 0x234c548847506b5 0x16ac629842b1922 0x4c468889b119e 0x23542fb83eb11ae) (w 0x65c1a8435b91c6 0x1a0c63b832d05be 0x23343318c050d5e 0x27ac3c586db0d3a)))) (q (q (q (w 0x2e2c51e8805135e 0x10ac31b4c0591c6 0x2dd43e58c0518a7 0x23841ad88dd0b96) (w 0x23541f588e511ae 0x270e21589c286b7 0x1a7446686630625 0x4c4688bf508da)) (q (w 0x1e52189c8e311aa 0x32323c9c79318f6 0xc42602c363070a 0x1aac3fe89e71792) (w 0x236c58486130c12 0x1a74466801311a2 0x182647188e50cc6 0x116440a8bbf0c51))) (q (q (w 0x182600988d10c12 0x182202fc05f0849 0x23444728313180a 0xd6c61388d50026) (w 0x238c1f588d711aa 0x15bc46843138d36 0x2f1c41c435b8026 0x29d2304c4f909b6)) (q (w 0x198c340462993be 0x235c2b88795135e 0x10ac2e488e311ca 0x163c5cd835b07d6) (w 0x1e5600988d10626 0x136c41c80031909 0x1e54304c4f90c12 0xe345cd85c7042a)))))) (q (q (q (q (q (w 0x163c1f588e511ae 0x1e5600988d10626 0x2bb25dfcaeb11a9 0x237c47089bf0fe2) (w 0x301c1f281ee978f 0x1a0423885c9074a 0x1fdc3bc89af0992 0x308419686af0fe2)) (q (w 0x15c40cb8b811072 0x236433187930ae6 0x2f1c31685ab119e 0x4c468842106de) (w 0x3082613c8e311a6 0x28f441c86af065a 0x15cc3f281971702 0x198c2e487930d02))) (q (q (w 0xf445e38793980e 0x2efc00988d1184e 0x2a444e188e311a6 0xfac47288d70f2a) (w 0xecc4ee47958626 0x7c3aa837e9387 0x10e433285b10dfe 0x28d45f385cb087e)) (q (w 0x4c46788d911c2 0x2f2440287a911ba 0x1e442c48b3b0ae2 0x12dc47288dd137e) (w 0x23842e58a58946b 0x27ac3c5801311a2 0x238c46e88050f52 0x2ffc26b4bbf91aa)))) (q (q (q (w 0x191c2ff846d0a0e 0x2964584867f0c26 0x28d46028bbf1792 0x4c46888db11aa) (w 0x27ac3c586db0b12 0x1eec40287d70f52 0x238c47288dd1716 0x191c33f85d894b3)) (q (w 0x140451a838308da 0x162400988d114b2 0x237440287d70f52 0x23821c1c8e311ca) (w 0x20e423185cb1732 0x10ac2b8857509f2 0x4c46884b70706 0x1ea44df87910b12))) (q (q (w 0x239446e88050fae 0x185c319438391c6 0x16c43a5820903a6 0x10e433286670d0e) (w 0x23845f385cb087e 0x162444d88cf11b2 0x1ea44df87e30f8a 0x1e4a231c8dd100a)) (q (w 0x15c4215842107a2 0xf9c02887468bb3 0x18f430985ff0c02 0x11e400d85c90ba2) (w 0x132426685af08e2 0x118c2ec836f0b6a 0x2bac2b888d50856 0x23641c188d31522))))) (q (q (q (q (w 0x4c468889b119e 0x1dfc4df87910b12 0x1eec40287a913d6 0x237c47288dd1716) (w 0x1bfc3aa438391c6 0xc4c3ca838288c7 0x16c2189c3eb11ae 0x1a0a1c1c5d303d6)) (q (w 0x3e40c942c38586 0x176634a831287d7 0x18ca332c3bb0849 0xd423c9c68d0b92) (w 0x1f7c337479585f6 0x19cc60f466f8e96 0x1a3c1a882490436 0x2e0441c830b193e))) (q (q (w 0x27242b9819711ca 0xe023efc31311ae 0x10ac2b74a358032 0x4c46889c90ae2) (w 0x1a1c2eb86d294b3 0x10e421f82df0ea2 0x1e443f1857106a2 0xcb41978333032e)) (q (w 0x1fcc3ce89bf08de 0x233c46c88d30f5a 0x18ca3d6c8e11136 0x172c575c9bf0f8a) (w 0x18543d68a5911ba 0x1a5446688d511be 0x1eb647086990d2e 0x16444da89c306b5)))) (q (q (q (w 0x4c468838d11b6 0xc4c3d687de86b7 0x17242e247ad91ae 0x26d60a48c0e8fbf) (w 0x10ac6398b870ae9 0x270e5fa856f0cb2 0x31f4345864f1651 0x270c46984e91072)) (q (w 0x4c46886951392 0x270e03a84248c9f 0x19ba327c64f11c9 0x1aac46484a70782) (w 0x1fc43c587bb16e6 0x27ac5c5832f0f8a 0x237c30a87f3137e 0x1a5c34a88cd11aa))) (q (q (w 0x18fc46788d90d32 0x193e32788dd11c2 0x129e15384a70cdd 0x135a337c3af0841) (w 0x1aaa4e4c491020a 0x1eb2253c6b1094e 0x193e46b83130c9e 0x1aac3e2867f0c61)) (q (w 0x237c30a8803137e 0x15bc21588e106b6 0x19f4548801311a2 0x237c30a8aea86b7) (w 0xd6c46e85cb0bb2 0x238446b83130f5a 0xfe431e435b8c9e 0xc461ea83108bb3))))))) (q (q (q (q (q (w 0x2e6a327c44b158d 0x177c5e98bf50caa 0x1a3c168865e8cab 0x19fe242867109ae) (w 0xc4622583110c51 0xdb422885e9180d 0x1eb62288b068c53 0x235c52ccbc91675)) (q (w 0x19cc3124ac786b6 0x189a312c68b0d22 0x18f46038673042e 0x189e2ef8bd30d22) (w 0x2edc5ea869707c5 0xc7a575c62906c6 0x31b425380b90bf6 0x14342ba849f0746))) (q (q (w 0x293451e87910a16 0x27dc37a89a30e6e 0x205443e81a30292 0x109446a8075010a) (w 0x18a41ea83e50d2e 0x1a6433f8a75119a 0x233c46c88db1392 0x19542c984b70c7e)) (q (w 0x277c472869511be 0x267a05cc01311a2 0xc445f784910bf2 0x1a6434b88cd11aa) (w 0x129c309863d0b92 0x233c46c85750746 0x26fc3f887910c7e 0x1ea44f5878b0db6)))) (q (q (q (w 0x237c32a88dd100a 0x4c46888e50d2a 0x281a188cbc907ca 0x1a3c32f86990186) (w 0x1214338899f89ae 0x236c05c83110c52 0x239432a86950b26 0x267a05cc01311a2)) (q (w 0x18a424286710cfe 0x1a542c980b90896 0x4c46888db0caa 0x1a645f140b991ca) (w 0x2edc46a83bb0a1a 0x1e2c57583610fea 0x236c34a862713d6 0x4c46888e50172))) (q (q (w 0x20546068be08173 0x2b1c05c842b08b2 0x4c468831311ae 0x109a05cc35b11ca) (w 0xc461c68a231802 0x2fd42b784850c9d 0xeec63b462791b6 0x2c2430986b11192)) (q (w 0x19f446d85750856 0x279c5c587bb149a 0xe14601464f8d6e 0x10ac33fc3610cab) (w 0x1fc45e485750c9e 0x235446f89bf0f22 0x1a6434b8695119a 0x189e00988d10c4e))))) (q (q (q (w 0x2962125c3f90495 0x301a327c67d1522 0x92c58445d98bb2 0x23261dd84288497) (w 0xc4c46b86270c9d 0x1f4a05cc0b906b6 0x2764343431387ee 0x189e38e828286b7)) (q (w 0x10ac31887cf0aed 0x15be5cd85c90ade 0x1f2c3008b7315e1 0x2e2c5ba8c090f76) (w 0x4c46788d90b12 0x193e46f88e10c2a 0x1f4421489e7172d 0x136c318851901ce))) (q (w 0x15bc2e4856b09a6 0x2e446b838d1736 0x2a2a2b7c01311a2 0x201451584cd146a) (w 0xe3b 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,95666102321231),(16,127242025229758921382625287),(27,3122240455364105195389349438561857214248787978),(41,126033247002113479417102347),(47,936862535503929483),(52,68010231737543660301041803),(56,6383294111765882896523),(61,7627077366491404415415201427030088),(92,1008901982633312348),(142,837769598262837394),(170,707150362641645626),(175,119859250954395),(176,1026944424327389391),(228,91819019944070),(229,94018043199622),(230,98416089710726),(231,124804368777350),(233,14905419600110310195234),(234,92918531571846),(235,95117554827398),(236,99515601338502),(243,194621209362531),(247,4192714342002547144192284552566689011404963906),(248,1324114368224616454),(256,819750800968704134),(257,1035923583082487942),(258,1035927981128999046),(259,1035927981531652230),(261,12322848430735546228806),(271,9187577558973267345608),(276,1342104577746755594),(277,1342130966025822218),(283,1053944579064430763),(284,1053944578930204810),(293,614091105900292577526392905928),(310,7708172398800219968447085843800093),(321,11289668611578937106450),(322,11289920815357093109778),(329,136355885326525),(330,1089973376620331187),(331,1089971177462849682),(332,1089973376486105234),(340,124523639335178673135697940),(347,1121529363693338836),(353,930969599633468175430514532391),(354,127008761258150),(390,9150431837357522288792),(392,70730683825120790760251596),(393,1026942225236975816),(421,1040456870933225647),(429,4722911475605470642232),(431,14794739153262386675778),(446,35536884682795029349003011510790767709051402018826),(447,12027664488512367419398),(448,12027736546106405347334),(449,13208413748962376736809),(456,1040455772629418119),(469,67963555842068352477073370509482319890),(485,12175256455500821782538),(486,12175328513094859710474),(487,12175328519691929477130),(492,1058466322915647686),(501,86441664482175249685929998),(511,15906644173),(514,26296350451642499535708185),(561,12064621030353373036610),(574,12470404365078758055954),(575,12470512451469814947858),(576,10588854480660022771726),(580,133605763907758),(595,517250467801930458530140274575428035346498),(608,36574249222369283047620663),(611,3039591),(674,1026942225773822109),(678,123160135155868),(679,106389641527148872540094481),(695,2576043722912809763266000397007649791482789919),(700,871548477747684347247044329497),(709,194620672491619),(710,194621209395299),(711,16242262243),(713,15705358563),(714,16242229475),(715,10551929453568162258970),(726,1040449725516931207),(731,4722875449008146071632),(748,1085496168627699915),(749,13282196222757367775272),(750,7302553858654636807934968194465862),(752,1085496168560591049),(759,1117024664621465768),(760,1080992019110232232),(761,1013422079767593088),(762,1117024664621220008),(771,2332724719933924086383570313297926),(772,532374065141008076556435464281),(785,4722888963654916227154),(786,75264598474127207351058606),(787,14757656497436332810258),(788,75264524655621865488376012),(789,131957301805228),(802,108203104070562660382826534),(807,326709955692433852159987550708826465009740),(810,70730204196260227071967433),(818,114363101986891),(823,1049453076279804105),(828,134706416484532),(829,136355885252788),(831,8634058129426297249993),(841,136904298651801),(859,28992077918),(866,14351864145614343323654),(867,8486466158039661658246),(868,14499438098204019736582),(869,14647012050793696149510),(870,14315123789751604543522),(871,14942159955973048975366),(872,15089733908562725388294),(873,15089887040847405711394),(874,15033811039),(875,3449143),(876,2941239),(877,3514655),(878,3547451),(879,15237533085669964701778),(880,14647165183078376472610),(881,14794739135668052885538),(883,3481873),(885,3449113),(887,3416349),(888,3514653),(889,15101296797),(893,1121529910227468455),(894,19261292638),(895,14499591248083033849922),(896,11548112178695171801122),(897,3187043),(898,3187015),(899,247605539200120032794440384522),(900,15033163863),(902,916177787583101432530488442964),(904,3350823),(905,3252579),(908,3350827),(909,3186995),(910,443749476181874853909641100049313706532886),(911,11326598117525976858630),(912,3252563),(913,3023159),(915,2596388618048186500197491214073878),(918,3547447),(919,117660428451898),(921,3350841),(922,3383611),(923,3416379),(927,14020102023299734405180),(928,3350845),(929,80273610948638),(930,38690090763120168722120729),(931,2028448957264014187361744988487686),(932,14647165200672710262850),(933,14942313105852063088706),(934,1035908187906162790),(935,1089951383434608754),(936,15052993570294320398402),(937,1080944184179867760),(940,702641815480746012),(941,3187019),(944,73148646144799645946429594),(945,38689094629935189986861085),(946,38689795628729639025369120),(947,3514703),(952,3187027),(953,1116972981198831736),(956,3383639),(957,2842967),(958,103670111835338168452448288),(959,3514711),(962,3383643),(963,1589841044790149200),(964,86446497920994007447101499),(965,3514715),(967,1053922586415644778),(969,111230362982074064168689772),(970,136901815623840),(971,316945294633278678010943504413),(972,27808651491856696322809878),(974,53332421574688),(975,4722762847470307696671),(978,3023207),(980,3449191),(981,24093130846),(982,1085485721589465289),(988,3383659),(989,3416427),(990,3481963),(991,316947410474823938545774420047),(992,127008022642823),(993,2332704912893443004169322554933270),(997,3481969),(998,436899197002973215),(999,3023201),(1001,1026942225236984008),(1002,1630414672786972770),(1003,3449203),(1007,127006881923177),(1008,2596381189501071964797173506818079),(1011,3088753),(1012,826976288808761382545797021775),(1014,911199133069724564227581894736),(1015,1094501168389357742),(1017,72544183036800956768157756),(1018,69521315265630145689002184),(1023,74055635756519731484065992),(1024,8855486620552901755047),(1025,25569525854),(1026,28186771550),(1027,24181431293125797785845777),(1028,24898437214),(1029,38689869402194035402563613),(1033,8412526043962317013138),(1051,684627416971264024),(1068,1414180314733232157),(1085,3121511),(1102,75264487744119318754295975),(1104,819735405792378934),(1106,837749804301860922),(1108,927821796849270862),(1109,963869287847886934),(1111,981864992377716826),(1113,1008886590141939807),(1116,614091105900292577526392914120),(1118,8560329705972183711912),(1120,995396683457306760),(1122,16107552897),(1124,113812742193227),(1227,133605361377478),(1228,196819561537603),(1229,196819561537571),(1230,113813011112078),(1231,75264635376617605081743542),(1232,3383655),(1233,3383583),(1234,9150621011627119288416),(1235,9150621011629736509529),(1236,9150666047626010296409),(1237,783720353071489158),(1238,932357836364963985),(1239,3449209),(1240,1697927435847008336),(1241,8264979067335235330075),(1242,38689094629935189449990175),(1243,232759326963785795112051851278),(1244,13872496542763753201752),(1245,8486484160886587252763),(1246,316941969755170267668999782422),(1247,27717009502),(1248,3088695),(1249,114363102478351),(1250,4722911482202540408888),(1251,16712106145),(1252,133605092679827),(1253,4722803383716452892704),(1254,36574286196931022469922886),(1255,8855473062466563088465),(1256,1080943081916342302),(1257,2028448957264014187371642338213922),(1258,3481959),(1259,1914086473058533414),(1260,25301090398),(1261,38690090862213657397018712),(1262,74962256293719262832951494),(1263,118211460325511),(1264,15034073183),(1265,40047557432692940459858478011454316570),(1266,1026937277300465809),(1267,3547423),(1268,1058448728514674830),(1269,28723642462),(1270,4722789852024635015190),(1271,846813858651195502013163159567),(1272,101167351095319),(1273,106389641527148872540037137),(1274,118210788794503),(1275,86441664500191847218667534),(1276,15034171487),(1277,136355885252793),(1278,118211527385238),(1279,316946806196426614562297086022),(1280,4464621031426389377080),(1281,72846267160992591470190726),(1282,10551974489564368805902),(1284,1044962122311065775),(1285,132506252337312),(1286,3121523),(1287,3514721),(1288,3481935),(1289,132506252288160),(1290,14631485535),(1291,3121499),(1292,2892123),(1293,2580767),(1294,1008886590141939808),(1295,837770697841574044),(1296,8412728729038447321295),(1297,1040449725382910154),(1298,14362984543),(1299,2810167),(1300,1292563883072208918),(1301,3449175),(1302,2810143),(1303,232759326963731751916523438102),(1304,1292563883072307222),(1305,10588949044705714552854),(1307,1040432131183337622),(1308,9150593984536427307062),(1309,2892119),(1310,3416445),(1311,1080987619922919581),(1312,14315123807345938333762),(1313,120410952876179),(1314,123709018079325),(1315,18136064257745605194104854),(1316,3383631),(1317,21269615559050743809829540848082346001),(1318,3416411),(1319,2031745),(1320,2744607),(1321,104576031423285595509874717),(1322,16644833409),(1323,102810176348190),(1325,131951596937240),(1326,13825851487),(1327,13577380161131920359501),(1328,14362722399),(1329,7674777888649368436870),(1330,15369683039),(1331,1044962120432017583),(1332,232759326963731751916523405326),(1333,1040432130981970062),(1334,136354072559711),(1335,13208413754460270542886),(1336,136353267253343),(1337,136353804124255),(1339,15034138719),(1340,126458870415455),(1341,1053905541636317214),(1342,1089999759597133854),(1343,8634085096041432768608),(1344,8929278097140443013215),(1345,15369764959),(1346,118211795427475),(1347,134702658117778),(1348,1035930179346415643),(1349,4722789838828884639758),(1350,16711983288),(1351,8855446076609705607312),(1352,1117010367009792089),(1353,1008926173768187997),(1354,16108069073),(1355,1080987070167130256),(1356,1040445877024571527),(1357,8634058125027579117706),(1358,3383667),(1359,32644945174231758020362300),(1360,3039601),(1361,123709353738368),(1362,35063091961344752762634262),(1363,287236849347511875358536687645),(1364,113812742193233),(1365,20106703344301110340738612848971055138),(1366,3121529),(1367,38690090862210908685041720),(1368,123709354041504),(1369,2028404384168011861222355525255174),(1370,13872496542762679066649),(1371,136347294523422),(1372,3416435),(1373,3121521),(1374,936862532081139847),(1375,1666398390298755122),(1376,128655344099466),(1377,8633913992245169733770),(1378,80273879416966),(1380,981870486714032187),(1381,14020047966908723978269),(1382,3121467),(1383,14020102020550485614621),(1384,129207650312287),(1385,96216797241383),(1386,13577380161131920498705),(1387,123155503636504),(1388,123157516902454),(1389,13651108582383788974135),(1390,11744968734),(1391,12507342870528068485154),(1392,1008920125582172255),(1393,128657893703775),(1394,32644945174212514352021530),(1395,11585073225236054728730),(1396,1103514963975757970),(1398,114852675774871425656905820),(1399,1612416766616289350),(1401,1026944424797135008),(1402,132506252443855),(1403,1396207697464320022),(1404,14020102018901151023164),(1405,101167351906355),(1406,118211393167510),(1407,68917073721254765286482070),(1408,1657395039200698448),(1409,1040449725315760270),(1410,1026944424931451080),(1412,74962293209726508034818248),(1413,968389382498762887),(1414,8154447287109140660374),(1415,113643749955257344492765209),(1416,968389382633021643),(1417,16711614569),(1418,34155991790803599562948646),(1419,16711614633),(1420,1914089222441615402),(1421,1094501717474189519),(1422,8486326530506415587462),(1423,1085492869623087313),(1424,136905439903956),(1425,15101173920),(1426,7261870236196289693586831184281622),(1427,12349448352),(1429,23287824478),(1430,133605361377430),(1431,86745150360733360006561824),(1432,10551929440923711389721),(1433,1414162721406165018),(1434,828762948898046099),(1435,2842911),(1436,4722911481652784595000),(1437,4722803383716721393696),(1438,4722789871818260496410),(1439,38689574254288856049926223),(1440,53332421525578),(1441,2028466290842674116885172300431366),(1442,127007620407462),(1443,8929061901822569136274),(1444,232749654376493142173167042574),(1445,262466865186225991416331452422),(1446,1121529363424747721),(1447,73752592532275843088703636),(1448,1630365194696540234),(1449,316941969755201819257287737366),(1450,10551947470165694996502),(1451,103366442328217),(1452,1035943925054292115),(1453,2028466291749516060052333485178886),(1454,1661898639029403708),(1455,8892384613399460028624),(1456,129206845071506),(1457,86441664356061815668711446),(1458,5756068777307792465944),(1459,1040449725517127830),(1460,1558298803491651610),(1461,96218677321870),(1462,114363102093451),(1463,900821639964467334),(1464,576522881958920272),(1465,111225898279994892151955529),(1466,28455207006),(1467,15100805213),(1468,4722789864670293966862),(1469,4722789838828884672534),(1470,38689094571355955815170065),(1471,111225898279994892219064399),(1473,871548476862227118711013711904),(1474,126455515504774),(1476,16644423809),(1477,27918336094),(1478,4722803383716452499485),(1479,86441553675596823252877329),(1480,102816686514329),(1481,576524531226361948),(1482,15101296721),(1485,1044962122311327951),(1486,4722789854223926706202),(1487,4722789853673566847002),(1488,38689906295681632461873181),(1489,71030811945821095468949533),(1490,14430126215),(1491,113813011087441),(1492,113813010128967),(1493,114363102478471),(1494,13872784779737511657576),(1495,932356186828890247),(1496,12802463743113668280334),(1497,123707676098713),(1498,1035946125889749192),(1499,8486466158589753508040),(1500,100949106390483070995275783),(1501,8486331036855090659496),(1502,1950089428668399638),(1504,6937391252185562137352696987500616),(1505,86441553801710807428620317),(1506,13208413754460270772294),(1508,132502828884001),(1509,136904701657257),(1510,38689906381259372707414096),(1511,5050919227134584114104352888176814),(1512,13577853047339735679056),(1515,136901479940246),(1516,124524082223690521716064288),(1517,1657395039200698472),(1518,86441664338047417159204889),(1519,104575551798932479471476767),(1520,4722803383716721328160),(1522,11437373169657520209951),(1524,279802861550175733525608874001),(1525,12765570287405264789533),(1526,232756606401022273084432007182),(1528,1414224295198171162),(1529,4563973012618029794969479878852639),(1530,127008023134415),(1531,968376736504135827),(1532,86441664446133808216096785),(1533,103366375219353),(1534,16712106167),(1537,8634058125577939419334),(1538,1089990971021189321),(1539,1085496168627699916),(1541,123615875086320927760375818),(1544,1657439570428305516),(1545,38689611147776452572176413),(1546,576522881891811408),(1547,2150183031385254387290908018622474),(1548,75264524655623515829674192),(1549,111225898279994342463250511),(1550,73148055821959987861250119),(1551,98967724851368),(1553,86441553801698162977775641),(1554,38689094607384752834166809),(1556,14631157855),(1557,38689094607384752834158606),(1558,16712007863),(1559,1089990971021205705),(1560,2454456316664039130489589294383129),(1561,12617777209),(1562,136901614223532),(1563,4563973012618029799479677448503325),(1564,127008023060630),(1565,2292182186367447838471540521107490),(1566,576524530286821436),(1567,14430027799),(1568,12349341757),(1569,932356186828841099),(1570,1855553422805008464),(1571,113643749955257345633607705),(1572,8412566572510404124811),(1573,2028466291749552967052931537059858),(1574,1089998118048161993),(1575,2271899778577775247328590166507564),(1576,2271899778577775247328590166507581),(1577,1657439570428305512),(1578,8486488680436583743688),(1579,113813011087375),(1580,14429085719),(1581,123709823385681),(1582,10551929440373620023313),(1583,2068998919981883390543564107759622),(1584,14429634643),(1585,38689906381259372707315772),(1586,7261635015195971207121345381752936),(1587,16711614581),(1588,16711065657),(1589,1121529363424772201),(1590,2312442308819152052944432278290450),(1591,1666447868389384242),(1592,127008760471591),(1594,14698266682),(1596,1121523315976511686),(1599,134706416484531),(1600,1878071421143187548),(1601,13577380165530570850345),(1603,14020102020550821240924),(1604,14429085767),(1605,104580015920006067334496327),(1606,1089990971021230278),(1607,616567288136450170950418423831),(1609,9187582063672540561629),(1610,136903493353653),(1611,9187568552323835527389),(1612,9187568552323634069705),(1613,1121529364297318601),(1614,1121528812662014120),(1615,16712007833),(1617,4722875448457920495695),(1618,134706416484541),(1619,5719067175281458667542),(1620,16712106137)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2456429,get4 s2456429 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2456429 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x514301804b0321 0x302c38e4a07844e 0x10fc3a88a410e0a 0x1c76299852f0ad6) (w 0x2dc251ac4e70aed 0x1eec4f38a070e3a 0x15bc4698b8b0d6e 0x238430a864f11ba)) (q (w 0x4c44d88cf11b2 0x1a7c46685330a5e 0x149446a869b11be 0x2e6a2b7c8d70172) (w 0x1724603464f8bbe 0x10941b783d10b5e 0x107c28e471d884e 0xc5c3004a5989ba))) (q (q (w 0x11b4323864d0d4a 0x644073813514b2 0x162438e80751516 0x15dc215864f11ba) (w 0x2ae43d489e70f22 0x201435b89bf0f76 0x1a7c466851f1716 0x1a6c2c7856f11be)) (q (w 0x235c05c852511aa 0x296600988d111c6 0x162450383cb0bfd 0x29040f786130eb6) (w 0x17241d2842b0c7a 0x279c3c886810aee 0x1adc4df87bb135e 0x198c3168b8b100a)))) (q (q (q (w 0x236452c81ef91ca 0x2334299852f119e 0x163c2b788df0d3e 0x2e429288d50d36) (w 0x281e00988e311ae 0x18a42418b110a39 0x1d409a871d0896 0x20143d48a8b16f6)) (q (w 0x280c2e48c6494b3 0x120c28c838f056e 0x296407384d709b6 0x201446e87a90b12) (w 0x163c46f88db0c9e 0x4c46888e30d36 0x171c2f186088c9f 0x1c322f1c38d1736))) (q (q (w 0x178c46e85891012 0x198c27a8a410ee2 0x234c503864f11ca 0x14bc28f88cf11b2) (w 0x237c00988d10a66 0x235434d858f0ade 0x238c46b80b90a4a 0xdbc64784cc8bc7)) (q (w 0x177c60385bd06ce 0xe942d746098b1e 0x1b443a8839d0c9f 0x64407b80f3028a) (w 0x162438e80751516 0x15dc215860911ba 0x28ac3d489e70f22 0x236440286b7137e))))) (q (q (q (q (w 0x4c468889b119e 0x2aa2304c8e311be 0x18240f7480986de 0x14cc29788cf11b2) (w 0x237c34f88cd0026 0x235434d858f0ade 0x178c46b80b90a4a 0x5141be41ef91c6)) (q (w 0x177425d84c316f6 0x1f2c3f688dd0b12 0x20145ba8ab90f52 0x226c46788d91716) (w 0x139425b8a9109ce 0x1394520874b0f6a 0x18b42f181ef0ad6 0x233446f858f0ade))) (q (q (w 0x233c46c869f0d36 0x149446a85330a5e 0x21f447188d70172 0x235c29288d50d2e) (w 0x3145fa41ef8172 0x2d9a1bec38d09b6 0x1a022b7c0c90182 0x1dfc3ed45e38fc6)) (q (w 0x1fb61c38c788c13 0x18da501c2110401 0x15b45b84a078f9e 0x237c470861503de) (w 0x2e429288d50d36 0x2f240f740b991ae 0x132a05cc0b911ae 0x11d426441ef88ea)))) (q (q (q (w 0x11d434c88e28adb 0x29d60b0858294b3 0x236c00988d11546 0x2b1e05c81b51523) (w 0x2bae1c2849109a5 0x26de0768475136d 0x1602578cc2b11a5 0x2e45518161036e)) (q (w 0x2c1e46d801311a2 0x133a548ca910171 0x233452c85090ef6 0xe1446980ed0f32) (w 0x109421383bb06de 0x4c4688aa302c2 0x20e405c85f311b6 0xe144ef8a628ef7))) (q (q (w 0x20e43bd807515e2 0x2a440cb81b110fa 0x15242a085f311aa 0x2a8c0b08b070a3e) (w 0x236c00988d10172 0x11d461b477b958e 0x31ac4724a5991a6 0x1a7446f8aed18ca)) (q (w 0x2e2c46687a9147a 0x14b4470880b100a 0xfdc31f885b11aa 0x5842be877b0aa2) (w 0x234405c88db1546 0x1eac632480b8026 0x18f42e48ba311be 0xffc46a885b1016)))))) (q (q (q (q (q (w 0x15f43bd855107ee 0x234446d8aa302c2 0x2a4452c80b90026 0x216c05c88d50a5a) (w 0x145421047ab8ef6 0x1fcc19a8c749017 0x147c3bd885b0d36 0x236c55181610afa)) (q (w 0x1eac05c801311a2 0x202e1c3880a8fe7 0x1d40738a8b10f9 0xe142138421161a) (w 0x4c4688aa302c2 0x14fc2f9819711b6 0x236c64d4a638172 0x12ec3404a918c7e))) (q (q (w 0x1f5c4d785af0c8e 0x17242c488050f52 0x237c2f08b5f11ba 0x2a4447286630d36) (w 0x17cc3f98a6311a6 0x1eac2c1857d0a7e 0x234405c8aa302c2 0x15f23d5c8db0026)) (q (w 0x234455181610aa2 0xd843bd88db0026 0x2e43d588e30912 0x17a431286288027) (w 0x4a05cc36111b6 0x4e3d588e30d2e 0x235a312c38509a5 0x2fc446646298d7a)))) (q (q (q (w 0x1bd434e86110e6e 0x4f41e18bf911be 0x21f442d83f717e6 0x30740cb81b706da) (w 0x20542c1857d193a 0x234446a88db04e6 0x1fbc2ca88dd0bd6 0x23942ef85e90c52)) (q (w 0x4c35d88e10d72 0x12ac5da8a588ef7 0x6dc28f836d10b6 0x1dec2c1857d07fe) (w 0x177c2f487ef11c6 0x238431488d511b6 0x4c35c88e50d76 0x9ac61a86908ef7))) (q (q (w 0x239435d88e10ef6 0x18ec3bdc0130d72 0x1eae00986bb11c2 0x238434883091939) (w 0x4c35c88e50d76 0x23843bd8b1f0f56 0x4c31488db0d76 0x1dee5d88a528c53)) (q (w 0x16ba3d5c6dd0639 0x4a3f9c2cb0db2 0x2db43b048d58d7a 0x10944d5808f0c22) (w 0x1a3c1fb82b11756 0x9ac1a78551183e 0x271a047c34d193a 0x23c1ff85510962))))) (q (q (q (q (w 0x17a42f587ef0b2a 0x2bd435c88e50bbe 0x11542c181b7037e 0x4c31486bb11c2) (w 0x1a42047c8d511ae 0x23940478761869e 0x238422a85830d72 0x235c00986290d76)) (q (w 0x1a5c15b408f91aa 0x238447285e90c53 0x14fc1b686bb0d72 0x1af446b857d0a7a) (w 0x1fbe047801311b6 0xc6c52082810d89 0xdcc1bd83c7077e 0x201c4f188dd0e6e))) (q (q (w 0x1e2409d8bcf0dea 0x233446f858f066a 0x233c46c869f0d36 0x127421588d11136) (w 0x12244718465102a 0x6dc42d819708be 0x2c7c29e857f10fa 0x1fbc46d86bb11c2)) (q (w 0x4c35e88d7011e 0x11961848690877f 0xefe00983bf1711 0x1aec47080b91931) (w 0x15f429e853f06da 0x2e635e88d711b6 0x235c05c84551189 0x23c1df8b890d7a)))) (q (q (q (w 0x12c465240138026 0x153a047c68f06a2 0x1a3205cc4450f0e 0x19ac61d43bf8576) (w 0xfec03944898cda 0x1e2615c812c8f0f 0x18da3f7c13f0a15 0x3140e448158b92)) (q (w 0xcd4358485b805a 0x17542eb8c3a90fb 0x231604584249137 0x23360a081450da1) (w 0x23460a181470d9d 0x23562a4854706d9 0x2c45048d78afa 0x280a46dc8f5001a))) (q (q (w 0x236a4f1c02904a6 0x1a7447348db800e 0x296604584289407 0x95a531c1a310fd) (w 0x2d2a548cb6b040a 0xc412b4ac78096 0x29a60768a6895e3 0x160246dc8f511b5)) (q (w 0xc041a84b0788ae 0x98c4654b0d868a 0x2d9e1a283509653 0x2dc61a3834511b5) (w 0x26e25c0c2150409 0x9340394b87935e 0x236a5c4c17b02fa 0x64246dc301060e))))))) (q (q (q (q (q (q (w 0x22ca5cbc13d0abe 0x270c0c54b9995c2 0x278418d873d0db6 0x1b540f482569387) (w 0x2ec60d488549747 0x27825dfc2dd15b1 0x2a0c1b684831622 0x2b62588c9f914ee)) (q (w 0x215429b8aa705f6 0x147406088b302a6 0x87c34886610962 0x27fc2e485cb1132) (w 0x2fd41b78a791502 0x2c4458584d309ae 0x220457188970c2a 0x120c34f869b0d2e))) (q (q (w 0x114c22c836d112a 0x2a0c35a842b089a 0x222c4fc89e114ee 0x147406088b2889b) (w 0x27342b489fe88a7 0x172c35a8589156e 0x22436a44599132 0x15a622689e1084a)) (q (w 0x21e1c78087084d 0x29dc08281071165 0x2f1e04388b29623 0x1a7c560cac11521) (w 0x123c26b8b110daa 0xe341c7841f1166 0x27844fc83db14ee 0x134a5e4c56915a2)))) (q (q (q (w 0x113453b8bc7091e 0x15a44f089f907b6 0x2c2c229444d9792 0x114e4fc89e114ee) (w 0x1fca2b4c4d314ed 0x1a2c34785c905be 0x9f45538661156e 0x225c540869f1102)) (q (w 0x147c2a2869710aa 0x39c588845315b2 0xdbc4fc8a8309ae 0x29dc4f08569070a) (w 0xbec185810888a7 0x2b2c3308ab70d1e 0x1a2a3f9c7a7147a 0x15e456b4b0b9926))) (q (q (w 0x2d7c0818a0f0856 0x2b2c44a8ad90ff6 0x226455b85cb154e 0x1fcc2d785c91616) (w 0x147c1c7836f0d6a 0xe142a288550352 0x2a0c4fc8a7713c2 0x225c22688111116)) (q (w 0x1a7c44084d71502 0x15a422980090d2e 0x2d3a2bcc9f914ee 0x2e8c2da47fb8cc2) (w 0x29dc1c7836f0fe6 0x220434b889713c2 0x135c44589f90d3e 0x18c02e8a8110aa))))) (q (q (q (q (w 0x15e428e869702a6 0x27e453b84530012 0x1fec56544538ad2 0x1e9c26b8a3d0176) (w 0x2a7c30a88950e3a 0x10641dd8537066a 0xe141e8836d083e 0x1fce13e86488af3)) (q (w 0x2ae4588866115b2 0x1c743d384d7096a 0xf441b683db14ee 0x1c7654189f913c2) (w 0x27fc22c85c90ec1 0x1c7444a84450c2a 0x15e442a80dd1712 0x145444088971502))) (q (q (w 0x22cc34f86970a36 0xf6c20c841f06da 0xe3c1c2845307a2 0x2a0c35a856906de) (w 0x222c4fc89e114ee 0x376571844d1022 0x114e15b87ff043d 0x191c22ccaa10c61)) (q (w 0x1ad444c8ab70b96 0x9dc13e8bbe8a37 0x2a742d8864d03d2 0x1ad431887c51342) (w 0x16ac54184528af3 0x2b8c30a851b0906 0x222c2268811088a 0x123444b8a81112a)))) (q (q (q (w 0x3742368a7713f2 0xe145a684208e3b 0x111430a851b0e3a 0x222c4f08a83112a) (w 0x11b4571844d1022 0x29dc2468a81112e 0x113606e89f90a32 0x112c2128bab1731)) (q (w 0x146422687ad06da 0x120c24789e11506 0x37653b89f901ba 0x27e2226c4c70c8d) (w 0x1a6c06e451b8d36 0xac414b40dd93f2 0x134c42d84da8e3b 0xe342c785c70ff7))) (q (q (w 0x2b4453b80dd1122 0x1a5c4f089f907b6 0xe343fd47ff93f2 0x37444889e114ee) (w 0x171c34d858e953f 0x1a5c4f0838d153e 0x29dc4fc80dd1122 0xe343ff842915c2)) (q (w 0x278406e889114ee 0x1ffe34b89f881bb 0x2a7e4f08bf514ed 0x1b6616686d90b69) (w 0x2a92550c4d714ed 0x2bba553c66305d2 0x1984394868b13aa 0x1922394caa50596)))))) (q (q (q (q (q (w 0x19842d784c7898e 0xb7c348868f0b92 0x9f4553896d0e52 0x2a840738b1115b2) (w 0x2a1456b869f1212 0xe3c1b789f91166 0x25ac4f08a770ad2 0x1ffc54080dd0ab2)) (q (w 0x21a2394ca9f14f2 0x147c2a186af066a 0xb5c31d8800950b 0x2b64542851d16da) (w 0x1ad4324827704fa 0xe1439483db12d6 0x2a0c4fc8a7713c2 0x28f455c80dd0ab2))) (q (q (w 0x2a042e485af0f4e 0x29e42b4836f0ffe 0x2a863488c67153e 0x4ec28e854310d1) (w 0x18ec2124aa5826a 0x2a0c10f86d50116 0x19844f089f907b6 0x1fe43e58b00954f)) (q (w 0xcd435a86150d5a 0x2c12e86d49597 0x10ac5658969042e 0x14740a98b6d10d2) (w 0x1a2c58586610cee 0x27841ed8aa10ffe 0x2a0c4fc80dd0ab2 0x38a568cae30e52)))) (q (q (q (w 0x12d40a982b50242 0x1e9c51e8a850a3a 0x17243448aa70b5e 0xdbc35a8aa115a2) (w 0x2a7c53c87ff1502 0xe1439483db0012 0x15644fc89e10ad2 0x38e53b84d701ba)) (q (w 0x89413d85d315bd 0xc7418d85af0e1a 0xcd436e89a1153a 0x2a1443487fd0fe2) (w 0x140438486b50a86 0x1564458896113f2 0x486331849d01ba 0x2b2c4b482650da9))) (q (q (w 0x54c5b688690856 0x25b433181210a3a 0x1a7c4848aa501c6 0x2b8c540872907b6) (w 0xdbc54f8a7913f2 0x1ffc4b589e10ad2 0x27e434d80dd0ab2 0x54c0a788b281c7)) (q (w 0xf441c785450a3a 0x15a41c280e306da 0x27e44f08a8314ee 0x16bc43d86ac8243) (w 0x114c4b689a50cc6 0xdbc35a89690c2a 0x1a6c5408ae312d6 0xcd454f8a790ffe))))) (q (q (q (q (w 0x1a7c484812110d2 0x27842b4838501c6 0x156454189f914ee 0x9f44e1454381ba) (w 0x3740738b1115b2 0x22c410819b09ae 0x112c21286d5135a 0x21a409d83350a86)) (q (w 0xf4434f89090242 0x1ffc4b580e306da 0x29dc5418569070a 0x3742ac89f913c2) (w 0x10a40138b9881c7 0x38c247812189b6 0x150e4f08a7713f2 0x24244d286150af1))) (q (q (w 0x11b4541869f08a6 0x38c246896b0906 0x15644b48a7713f2 0x2b8c5408a7901ba) (w 0xe342688a790a36 0x2784215844b0a86 0x38c241836d091a 0x37654189f914ee)) (q (w 0x3744ef8b990849 0x27e4071848f13c2 0xe1409040dd94ee 0x38c24789e101ba) (w 0x38a06ec9f914ee 0x37606e89f90a32 0x2b02071c0c30399 0x1ab2090ca9100c6)))) (q (q (q (w 0x26bc341444b8c36 0xf861f0851c8a37 0x95a2a1c1fb05b5 0x2a422b4c1cb0392) (w 0x109c212838d00ce 0x171c10a82008af3 0xe3c26d42018b7a 0x1b5613e88a48d13)) (q (w 0x802384c38d0b8d 0xa6416c4201871a 0x2d1c10181dd0426 0x1ca62c486468427) (w 0x114a3ffc27d0c95 0x2a344c0487b870a 0xd4c231837e9167 0x11ae1fe846a88c7))) (q (q (w 0xb224d6cab90c95 0x2e6c4b849c384fa 0x136a4f0c5a30b4a 0xe342e249f9871a) (w 0x29e61d784da94ef 0x1f5c1658c690c95 0xa45a34a818dae 0xac2e34a838426)) (q (w 0x11144c84a858052 0xd844fe8654953f 0x2a9655686ac9543 0x114460383af084d) (w 0x2a9e2a3816088a3 0x1db42234aad8b06 0xfdc1f14ac18dfe 0x2b461d783989597)))))))) (q (q (q (q (q (q (q (w 0x2aca56bc6150d59 0x1922559c06b00da 0x29740094ad98b12 0x2b8621b863695bf) (w 0x218a571c0f90995 0x2c4648188850276 0x244c44a813b10e5 0x2db629b8572969f)) (q (w 0x18c25a4c0f91691 0x10cc2094b998d76 0x26141bb84169747 0x1b0c5bf4bab9272) (w 0x2424349891696ff 0x1c5a5dfc83d11ce 0x20b25e3c2290d9e 0x1c3a74bc984c6))) (q (q (w 0x1a5e7c97d0016 0x204a5e9c25f04b2 0x325eac25f04b2 0x1c4524be3911e) (w 0x1d0a5f3c90d0016 0x2f8c447800b000e 0x2f9e0068be697c7 0x2fbe1958699052d)) (q (w 0x12625f8c2310395 0x2a943414bf38956 0x7e407f82dc954b 0x1fdc2e5851a97ff) (w 0x135624784d48a37 0x2e8623a86631741 0x171a600c2c50729 0x111449c4c0986de)))) (q (q (q (w 0x7e412b4c0b886a 0x303e1e18c12981b 0x20c260ec51f0af9 0x210a60fc87709f2) (w 0x2aca610c95f09f2 0xf0c2084ab3806a 0x30ae1e18412984f 0x15242c084010301)) (q (w 0x30de0fc82dc986b 0x3196292853710cd 0x20b2633c6631319 0x198c4ae4c698cc6) (w 0x15fc591855098d7 0x31d61bb88ea98e7 0x23da3bec77d03dd 0xcf41a84c778b12))) (q (q (w 0xf141de8b5a98f3 0xcf4146832a877b 0x94412c825f001a 0x31cc1b1846898f7) (w 0x10042c04c7d8b06 0xd841b185508803 0x2a4e6328a92990b 0x224a632cc850afd)) (q (w 0x2e940844c8f8c2a 0x163c2df4c9189ae 0xdb2649c69d0d32 0x165222ec45d08c2) (w 0x227264cc6110d2a 0x2276347867906c6 0xb5a64ec6bb0c65 0x10cc2ba4ca1849e))))) (q (q (q (q (w 0x32b62e586329957 0x17861b18b1f0bc1 0xf0c4f587670825 0x1f5c3264caf8aba) (w 0x32ce58f857c9963 0x143265ac3c31111 0x18544ff4cb78786 0x113622685ae9973)) (q (w 0x12646468005072d 0x1aec30a85b69977 0x32f629288888b6f 0x226265fc69f1101) (w 0x224a660c4e70d22 0xfdc6014cc38d36 0xb5a5dbcbb70732 0x275c5ba4cc585f6))) (q (q (w 0x13b441e49d78b12 0xc43fd4cc7922e 0xecc2fa4cc98006 0x20dc27687729997) (w 0x333e28984d2999b 0x334627384ed1089 0x334442984e912d9 0x250427c884099a7)) (q (w 0x195c065829899ab 0x18ec2f846578562 0xd9c2344cd78766 0x33544a74cd986c6) (w 0xac416b4cdb99a6 0x135c32b82d899bb 0x1ab232bc2fb17fa 0x7e40854cdf941a)))) (q (q (q (w 0x134c1d78bb499c3 0x259c274884c99c7 0x2144274896a99cb 0xb5c061829899cf) (w 0xed401e4ce985b6 0xd1c1a28be299d7 0x15e6045857899db 0x33be138826b17c5)) (q (w 0x33c6184830317c5 0x109a679c695112d 0x114267acad119ae 0xf8c4ce445186c2) (w 0x6645ee4cf786c2 0x33e61858bb297bb 0x33ee26983af0d21 0x1d7a67ec37716a5))) (q (q (w 0xd041a84cff8e32 0xec401e4d018616 0x340e26d81310062 0x341647d843311d5) (w 0xafa011c0230079 0x1abc06782770cc2 0x1cdc51e816f0636 0x1e1a067c3350dde)) (q (w 0x1694400478780b6 0x236e17c88da9003 0x3352586c1af1619 0x6bc6804cd199a2) (w 0x2f7e2af8bde99ab 0x204a580c6bb1601 0x1ae439f4813801a 0x2be635d8af88e7f)))))) (q (q (q (q (q (w 0x7ba571c56315c5 0x41c61b41ef8ab6 0x1fa62ae87e8986f 0x2fe25f5c55f17d5) (w 0x15745294bf98aca 0x27de2af89f694a7 0x308a64dc3651935 0x3740094c238332)) (q (w 0xfae2b183ea9a03 0x30c2655c6c31955 0xd5c6364c318ab6 0x306e3618c1a98db) (w 0x1efa60bc355182d 0xc2bc47bf8aba 0x2f1e0e18bc68af3 0x2ce24edc6bf13b5))) (q (q (w 0x1aec5e64b398d72 0x1fd61b087f4979b 0x320a5f4c56517d1 0x167c61d4c838d7e) (w 0x2e636180b89877 0x122244dc59d1135 0x157c4db44898b3e 0x2aae2ce8aaa936f)) (q (w 0x1f82534c56314d1 0xc04a47e18aca 0x1408740938126 0x1b0c5b94095821a) (w 0x43e2ad856c821b 0x32aa2b6c5571745 0x1afc5764b738aae 0x2cfe2ae8b3e95db)))) (q (q (q (w 0x33d23cbc6bd0f2d 0x1b940414ba396d6 0x24345f34cab8d96 0x33d60fc8b4697cf) (w 0x2e02683c5890b61 0x218a684c0310b72 0x1082685c80f086a 0xddc2d94d0d95a2)) (q (w 0x34463d1858c9a1f 0x80e14c80050405 0xe6214cc02705b5 0x19c3634d1399ee) (w 0x345e306858e9a2b 0x17d62df82c50be9 0x34662e4836f14cd 0x346e44581bf1021))) (q (q (w 0x316a68ec433086e 0x11a42be4c5b8a3e 0x347e1b183670956 0x24ba690c69b1111) (w 0x1d0a691c821086e 0x2af2692c08d0116 0xa2416b4d27811a 0x1a3415882d89a53)) (q (w 0x34b619a873e9a57 0x2652697c69b12bd 0x263a698c9870b96 0x15a2699c9830b96) (w 0x34d65e9800b001a 0x1d3269bc25904be 0x9645e9800b001a 0x25c41788d3984be))))) (q (q (q (q (w 0x2c00687729a77 0xbec69ec981000e 0x34fe10b825905e2 0x2502600cc010b8d) (w 0x35064b5895103de 0x25326a1c6950b25 0xf0c3024d458cc6 0x19d633a865e9a8f)) (q (w 0x5726a4c6610cbd 0xf0c2404d4b8182 0x145457a4481831a 0x1a742c74d4d8842) (w 0x354608182d89a9f 0x134a6a9c4750c8d 0x14b46184d558a22 0x355e2218c3a9863))) (q (q (w 0x35664c0866312f9 0x343b98663179d 0x356e6ac80070016 0x2ede2be84d7176d) (w 0x1c005800d039d 0x7ec2fa4d5d8b46 0x358614388129abf 0x2c6b1c00d0391)) (q (w 0x359e25686789acb 0x35a641684371275 0x257a6b5c6631321 0x1c1a6b6c8770a5a) (w 0x198c47f4d6f847a 0x304660884249ae3 0x114a6b9c5891789 0xecc3374d758962)))) (q (q (q (w 0x172c341466f8be2 0x4e409b86d09aef 0x2aee55d8b009af3 0xa1c1954d7b95f2) (w 0x1f3c58043438686 0x35fe34e88809afb 0x7ba6c0c6991101 0xa414c4d8389da)) (q (w 0xa661c484228053 0x19e2304c6090c95 0x17c233cc291050e 0x5441a14d858436) (w 0x131e26385b08687 0xa3c19580c105b1 0x362610d85f49b0f 0xb626c5c1fb1412))) (q (q (w 0x7ec16b4d8d820a 0xb6c0fb8d609b1f 0x13b44ed4d9185b2 0x1ae4401873e9b27) (w 0x29f42e585b09b2b 0x36661bb88849b2f 0x366e44b86951125 0x179e18485e70d21)) (q (w 0x6f42bf82191181 0x226c27586809b3b 0xb2a6cfc6b91876 0x18441b4da184fa) (w 0x314210842713be 0x19226d1c4db09a6 0x158c4194cdf99be 0x14442104da59082))))))) (q (q (q (q (q (q (w 0xe146d14da789a6 0x212429e836d1b4a 0x20ca6d1c0dd0a7e 0x368c6d4c8430abe) (w 0x368c5108da89b47 0x20ca6d1c0dd1092 0x368c6d5c83f0aca 0x2c00688369b47)) (q (w 0x20de42480071092 0x3400580070f1d 0x1bf44fb4dad92ea 0x1c0e54daf80fa) (w 0x1c4544db1801a 0x36ce499800d0016 0x27dc6dac13b10cd 0x177c45e4db78322))) (q (q (w 0x36ee2c489569b73 0x36f649783c312a1 0x2e926dac1491b69 0x3ac42047d38fa6) (w 0x39c26b4dbf81f2 0x370e3608be09b83 0x2c00680071439 0x6a40d3880c9b8b)) (q (w 0x5f402b80728353 0x52442a40738302 0x157c4424dc7827e 0x4f442f4dc98aba) (w 0x220407689049b97 0x3b44764dcd907a 0x23aa6e7cdbf1076 0x2082615c8f91856)))) (q (q (q (w 0x3a6e8c19f0342 0x258c6e24dd38016 0x34003874c9b8b 0x2f3a6eac9710016) (w 0xeb44cb4bcf801a 0x2fb62b28bec9baf 0xb326ecc6bb16e9 0x4ec5ee4ddb81f2)) (q (w 0x82415281d29bbb 0x2cdc5f54ddf8b42 0x35063bf8d409bc3 0x1a2a3ffc4750ffd) (w 0x260a6f1c5a90b4a 0x105420983770786 0x379e1bb84149bcb 0x37a635d84371829))) (q (q (w 0x1a0a374c9a30dd1 0x14bc3a549d993b2 0x37b613188d29bd7 0x1d4252fc43914bd) (w 0x2e0a6f7c5330a5e 0x14cc6f54b8389ea 0xe460fe83909bd7 0x16fa00dc01b03e1)) (q (w 0xb8c3694df19b12 0x39c0c74df385ce 0x37de03a84269beb 0x15d26fcc0750cc9) (w 0x18026fdc6350d52 0x14942ba4dfd8f7a 0x346668c84149bff 0x216a700c08d1585))))) (q (q (q (q (w 0xf6c2124e0387b6 0x381e0a286c49c0b 0x3762704c13b10c9 0x1ada705c6151bfa) (w 0x115c2c147ab8f56 0x15fc2a3845c9c1b 0x5245ce4e0f8b06 0x3846443893f142a)) (q (w 0x219429b843517c1 0x39c0f482ce9c27 0x1ac42fd850c9c2b 0x2c3403a8d368bf7) (w 0x22aa70bcdcf13ee 0x385c5aa4e19868e 0xad40394e17928a 0x35ea70dcb671646))) (q (q (w 0x98c4a5881d088a 0x29126bdc52504ca 0x373c2158af9037a 0x2e2c5bd8c15147a) (w 0x524132894b0d76 0x24fc4a48d7b1282 0x1ada522c6950d2e 0x279c132894b0d76)) (q (w 0x291419a88651c2e 0x241434b893f142a 0x9944a54a45910e 0x384470bc6bb1af7) (w 0x387612c88aa9c23 0x2dea70fcb0d04be 0x219470f8dcf1c2e 0x28540a48e11066a)))) (q (q (q (w 0x23b413e8887127e 0x1d4438c822a9c23 0x129429983a90c3e 0x2c0431b86350632) (w 0x1f2c36e89cb17c2 0x376435b8445028a 0x246406e8941173a 0x37ea1d4c6bb1286)) (q (w 0x27ac22287cb141e 0x1aec06e89411bb2 0x24661a28e188e33 0xb7c6fdc1b706a1) (w 0x2c0462d8af89c2f 0x1cec39a87cb0fe2 0x2c34432813b0636 0xad40be4c5b837a))) (q (q (w 0x24640db854106a2 0x386609a813b10ca 0xba4330868d129d 0x368435685c905be) (w 0x1f2c36b87f10c66 0xc6c39d87390e6a 0x316c4208dcf1c32 0x22ac35d86150752)) (q (w 0x98c12c894b103a 0x23b413e826504be 0xea64a48905129a 0x289415a844900e5) (w 0x15045bd83510b02 0x1aec38c8e19036e 0x9644a5881d1156 0x221c132825f04c6)))))) (q (q (q (q (q (w 0x373c19a8865065a 0xea419a88651c3e 0x29144a68e110d36 0x21921d4c887120a) (w 0x67c0cd8841161a 0x98c12c881d1156 0xea644383a904be 0x2504222853717c1)) (q (w 0x1f2c6ec471981ba 0x19cc181868e8e73 0x1aec2228dfe948b 0x1c6635d871898b7) (w 0x1d1a6ffc0f50d89 0x12a405680150746 0x15d435783f10086 0x5bc0c8818f0ae6))) (q (q (w 0x1b6c50787f102e2 0xc6c39e87350de2 0x156419a813b0a6e 0x149439340438d7a) (w 0x2b635e85590292 0x1e22254c6971429 0x336c4e246f18566 0x38460b0857c8f13)) (q (w 0x31ba3f7c5270fdd 0x11742c24c6f8cc2 0x1e2606e87889c33 0x11ae4ce846b0849) (w 0x35da710c3011765 0x1bf45fc4e238d7e 0x38962938be08dfb 0x37fa703c1411c0d)))) (q (q (q (w 0x13d42b84dff81e2 0x38a618183509c4f 0xea44694e2b9156 0x162c33386488753) (w 0x221a333c7a103a6 0x6fc5834e2d9b9e 0x1bfc3c084fe960f 0x1a3c158889c89ff)) (q (w 0x38be2c4864c8f03 0x38c615682b305ad 0x33a2719cb771b29 0x37e43014e3583e6) (w 0x38de0dd857e9bf3 0xbec2ef82651775 0x38ee33188749c73 0x257a142c71f0509))) (q (q (w 0x11d4325471f8a4a 0x139c21a893c9c7b 0x52a71fc5730aea 0xa120a5c6cb0dda) (w 0x165a142c1c5016a 0x2daa376c0f91462 0x14943574a318116 0x13942178b529c83)) (q (w 0x23412b4b5386e2 0x15cc273882e9c87 0x342c51a4e3f9c7e 0x28d671f853710ee) (w 0x38fe47b85df11f5 0x20aa1dbc3b70079 0x3916605881b0866 0x264a723c47517d5))))) (q (q (q (q (w 0x15d42b9844509ce 0x392e35d89689c93 0x15dc29284351259 0x149461e4e4d8ae6) (w 0x393e456814a987b 0x12dc6e780ef1065 0x36c60058db09ca3 0x12f63c584bd0a15)) (q (w 0x394e006800b02b9 0x2cec4f584bd16f5 0x2f3e4be8bce897b 0x2dca72ac1c905ad) (w 0x207a72bc433140e 0x4f44ad4e598a4a 0x14c43a84e5b90e6 0x279c5cb45318a6a))) (q (q (w 0x12f60a484bc8a6b 0x33a272ec14916f5 0x167434041f783ee 0x177c3484e5f8b42) (w 0x24fc07c88ee9cc3 0x39960a187469cc7 0x31425cbc6db172d 0x314635586af07de)) (q (w 0x2f8452683e70a19 0x572733c5231716 0x374a734c003000a 0x239a6e9c007001a) (w 0xf40994e6b8292 0x39560e68e549cdb 0x39be179828b1aa1 0x2e7233cc6790d1d)))) (q (q (q (w 0x7a46004e7184fa 0x389e2178e269ce7 0x181e28686070a15 0x16d273ac4b30255) (w 0x2bbc3484e7786ee 0x24dc30a893895df 0x1c00687589cf3 0x343a94e7b8016)) (q (w 0x274a73ec00b000e 0x274e45f8977124a 0xbba73fc52512b1 0x19cc34647018e02) (w 0x3a0623887468d1b 0x3a0e0a383c90a1d 0x217a742c2451b61 0x384c40e4e87833a))) (q (q (w 0x14d629a878c9c27 0x3a261e1813d17d1 0x243c4898d77122d 0x6740d1880e9d17) (w 0x14d629a8a529d1b 0x9d60ee81e104e9 0x2ec67468bb11021 0x2d8a746c13b17f1)) (q (w 0x10d46e14e8f833a 0x3a463b8847e9b87 0x2412749c19b10d1 0x11142b84e099c12) (w 0x32f444c881109ce 0x1c4574e95912a 0x272a74bc00d0016 0x6744184e99888a))))))))) (q (q (q (q (q (q (q (q (w 0x69c42a4e9b8342 0x39f274dce9b1066 0xddc4c24e7d92f2 0x20fc27c893c9d3b) (w 0x257c0a489169d3f 0x3a5e4aa8e969d43 0x10d441784f91019 0x3a8e2b985751d3e)) (q (w 0x203a6e9c8251ba5 0x6a60d488310356 0x21ca752c53710ed 0x14947514ea78a6e) (w 0x3aae10d8c2c9d53 0x3ab60d181ab1065 0x3ab440881a11019 0x3abe59c8bce9d5b))) (q (q (w 0x1ac2758ce3119d1 0x35143574eb39cf2 0x1bd46fa4eb5929e 0x37d609d80cf05b2) (w 0x2cbe2928b2f16a9 0x27ba75bc8b31025 0x27be4028a8b1456 0x10ac4f74eb981da)) (q (w 0x2cbc49649ef9396 0x10cc4e54b2f9206 0x39646108e4c9d77 0x2cba610cea31d52) (w 0x19445fe4b2f9d3e 0x134c2dc8c2c9c9b 0x2ff2726ce4d198a 0x171a726ce4d0ca6)))) (q (q (q (w 0x73a74fc2d309a2 0x34f2754c105020e 0xd1c6244eaf9d5e 0x24ec21a882c9893) (w 0x25fc02188769d7b 0x3afe48b8929118e 0x38ea760cb391321 0x21ba761c9c50a6e)) (q (w 0x3a92762ce3b1372 0x310a761c5731d86 0x380c5114c4387ba 0x27746658bf5189a) (w 0x16ac1c689e11736 0x7740fb4e038bea 0x20ac63489b883ef 0x25c2763c82f139e))) (q (q (w 0x34f46b08d5b13b6 0x3232764c2871cfa 0x3b2e1c68bf5095a 0x358e00580071ac5) (w 0x2eea766c5cb06b5 0x39f2767c2d70422 0x241a768cb0d068e 0x2cd2769c85f027a)) (q (w 0x40c6814b3581f6 0x2a3444e8ce89dab 0x21dc0ce8ebe9daf 0x2eec1018ce89d7f) (w 0x16403181788407 0x20ac30a8cac80b3 0x172c2db41799052 0x262c6b58ad89db3))))) (q (q (q (q (w 0x18546334edb9322 0x260c3318ad698cf 0x39ea56bc985130e 0x2d544334edd84de) (w 0x2be44264edf96c6 0x3b8e30a8b929dc3 0x24aa772c21b0b7d 0x26fc3c88a351c26)) (q (w 0x384e4368e7a946b 0x272c76384451d4d 0x39ee4df87e31676 0x20744a5871910c9) (w 0x19f42b38e7b09ce 0x39ee4e78b008e33 0xd4419e833f1db9 0x395276ecb9110da))) (q (q (w 0xf6c72a4ee787ba 0x272c29b8d0a9dd3 0x14dc60f4d0b9676 0x1e440d48d0b1d46) (w 0x13a44a54c1f937e 0x11144394d0b909e 0x2be44ad4ea3901e 0x10ac2138e449dd7)) (q (w 0x339667289489ddb 0x3bbe41e84e91209 0x2cec4e585371d45 0x3bce33189da9de3) (w 0x1d343b98ecd0ea5 0x2654136895e9deb 0x377a77bc91710ee 0xb047284ddf8382)))) (q (q (q (w 0x18a66f186289ca3 0x34e22f0c3650bc1 0x15846f34d3992e2 0x309e2ae8c268ac3) (w 0x3a3a3f7c5530fdd 0x157c7414de78ab2 0x34ae17a8d2a9d07 0x297a6cec3071b39)) (q (w 0x155c5c14a5f8d76 0x2b3e35e8ace9707 0x32b271cc5eb1c71 0x154c62d4cad8d7e) (w 0x389e3608e2698b7 0x1c1a5a6c3651699 0x70c6b747078386 0x313e2cf8c4e9adf))) (q (q (w 0x383a5a4c5631691 0x246c7274e8f835a 0x3a260cd8e889c9f 0x1c9a76ec1b91db9) (w 0x156c6f245598ab2 0x1c9e35c8aa48ab7 0x30f2021c19d0085 0x15547244aa58d7a)) (q (w 0x1df62a9877c8aab 0x2de244eca8d1139 0x2a343c04b798aba 0x1bf62b286fc8f03) (w 0x389a5c1c6c11705 0x1af472045578aae 0x32de2ae8cb6987b 0x30526f2c6c31cad)))))) (q (q (q (q (q (w 0x154c5524c158d76 0x181e2ae86068aa7 0x2b3a2aec55d1b5d 0x39f46ad8e130c2a) (w 0x3b6c4c24aa59b5a 0x11147634daf9326 0x111430a88289c4f 0x20f2720c6370c66)) (q (w 0x10a2724c8190356 0xc6a547c427151e 0x259a72bc78d0dba 0x226c3564ec78c2a) (w 0x26bc51e85390d02 0x20145c58d9505d6 0x3b6e33183351672 0x19b433582ed1aad))) (q (q (w 0x1a0434386330c6e 0x3be630b81d29aaf 0x212a77dc26d1111 0x2a244ab886f1862) (w 0x36666cc88909863 0x2e52202c3350809 0x28442b04efd8a3e 0x3c0613689509dff)) (q (w 0x2c8c781c4690b05 0x3c1e136895a9e0b 0x217a784c7cb1959 0x1d8a785c9070a5a) (w 0x257c6b6891708ea 0x22ac27689c48ec7 0x3c3641b8d5b1a7a 0x21da666cccd1de9)))) (q (q (q (w 0x67c42147638ec6 0x21d277ac889103e 0x21444a688971846 0x3c3e0cf880e9847) (w 0x21ca5b2cb651065 0x34f2788c8950332 0x9bc1a882f104d2 0xcfc19e8d3c9e27)) (q (w 0xcfc19e8bce9e2b 0x3c661a28dc49e2f 0x34f278dc19916c5 0x3c7e1348f1d868a) (w 0x3c3e5b281991e1d 0x2c00681c91989 0xcf47558eb7000e 0x92417d8a8d0cfa))) (q (q (w 0x3c8e1bb89569e43 0x36da792c4cd03de 0x32b2793c9eb0db6 0x10dc2b04f298c2a) (w 0x3cb629d887c9e57 0x3cbe66889a506b5 0x14ee0e9853b0e95 0x3cc64a484ed1099)) (q (w 0x1c005800d1999 0x97c0094ccd9156 0x32b43f389b89e67 0x1e4474a888a8fcf) (w 0x35f274ac9bf1516 0x263c4178555088a 0x15564b6894f1326 0x361c16b8ce105b1))))) (q (q (q (q (w 0x198c3f34ca19942 0x25a44b389650c2a 0x3b246504ce192d6 0x225475c884e9afb) (w 0x10ac7228e271296 0x33844df89cb0fc6 0x3ae6131819719b6 0x259c4b287c51e51)) (q (w 0x2d5c38c89bf12d2 0x340413181971d72 0x2e40d78cd29d73 0x20bc2aa86151d4a) (w 0x25b44a78993131e 0x34040cb82631d72 0x3b043f18e268173 0xb7c0cb89bf1396))) (q (q (w 0x1e447614eb999b6 0x65c75c81b3137e 0x3ae617c8cdb05be 0x3ae4760cb3912d5) (w 0x3ae617c8cdb05be 0x1f8c75281b31c4d 0x264c4df8b3b1396 0xbe466d8eb912da)) (q (w 0x163c6af81970172 0x256a05ccd011e66 0x272c3f185251c4e 0x336c0cb89bf1676) (w 0x25a477989649d73 0x336c75c8ec392d6 0x241427389089d93 0x24245d088689de7)))) (q (q (q (w 0x1c644a0896b12a2 0x65c7648b571743 0x272c0d78cd09d93 0x28d60cb8e45146a) (w 0x3a92668c69b1d91 0x272c5f08cd316ae 0x253c4c9882f088a 0x98c34e8cd112da)) (q (w 0x1a6c75c4cd1832e 0x336c5498b3a99a7 0x3b0466981b30d36 0xbe466d82df032e) (w 0x334e68080b919a2 0x334c4b6879d1a5d 0x65c66882f919b6 0x2502668c0b91a02))) (q (q (w 0x334e0cb8a351d2a 0x334c4b68ebf1131 0x73c085808b16ae 0xa469480e704ee) (w 0xd3c6ae854305ae 0x29ac03a80a104b2 0x7ec2fa869b0c1a 0x340405c8cd10d3a)) (q (w 0x13b43f340b99e66 0x20e43f3c6630c2a 0x239446f88d311ba 0x189a668c8e311c2) (w 0x13b442746278002 0x3ca44b84cd39296 0x328413b8d611b5e 0x3a567948d389a53))))))) (q (q (q (q (q (q (w 0xd3c6be8d291e61 0x2ae44df87c504b2 0x2ce46984d299716 0x13b44254d7d86b6) (w 0x308c4ae4eb9928e 0x3ccc6944c238cc6 0x34a605c81bd19a2 0x260412c8d611941)) (q (w 0x3ccc6688d29069e 0x243a650c0b9037a 0x241448a89130fce 0x2b5a3f3c911107a) (w 0x319c4ed4cd1866a 0x319e7628cd1195a 0x319c7988f291d71 0x2d3c598889498cf))) (q (q (w 0x1b6c633894b109e 0x27ac3e287e30fe2 0x2dea3f3c7e7137e 0x34a60768c678276) (w 0x245c760c89910ee 0x1f9c764c94f10a6 0x6f40db81971942 0x1a6c4834ca18172)) (q (w 0x26e43f1877903de 0x243c6e684ed0cc6 0x20f448289151226 0x1a6c6114779922e) (w 0x308e4ed89eb0db6 0x22444a3869b1861 0x3c1a618cc23130e 0x1cdc5268a3d0d36)))) (q (q (q (w 0x22544398c5d0dea 0x252c415884f169e 0x2142618cc311322 0x3ad262ec8311a5a) (w 0x31742768865066a 0x18dc215857d0a3e 0x172c4df87c50fe2 0x30c475c8cd31e0f)) (q (w 0x3b044294c318ef2 0x1a743bc8c31129e 0x6dc0cb8ca10ef3 0x30c605c81bf037a) (w 0x32862c78d5f0025 0xb5c01480c30215 0x1834535834f0a86 0x328400981fb1abe))) (q (q (w 0x3ccc05c81bd1862 0xcfc38c8dc48173 0x3b6c4844c31867a 0x25ac4b4884510d2) (w 0x30c438c891d1162 0x1a6c5d04c3199b6 0x265434d87629743 0x26e46ea4763929e)) (q (w 0x13b435687f7135e 0x356c73e88370c2a 0xcf419f8dad1156 0x1f9e3f38ca1865a) (w 0x3b478a8c67122d 0x253c43b88531132 0x13ec61d47e78fce 0x3b0634d895a99a7))))) (q (q (q (q (w 0x2e23bcc7790fcd 0x99400940b9869a 0x13b419a88309db7 0xcd44824f33998e) (w 0x38ea799cf3310ca 0x31ac35886ad0a5a 0x3b6c05c4c6b8d5a 0xb7c1788eae8173)) (q (w 0x3abe12c825f06a2 0x328634e8ca11e29 0x3abe66d825f1d5e 0x34e43fb84e7170d) (w 0x37145528d3d1ab6 0xcf434e872f1cfa 0xbe41a8825904be 0x2a961878d011d5e))) (q (q (w 0x7ec2c78d891925 0x28046d64b878d3a 0x34ec66d869d1cfa 0xbc410b8d3f04b2) (w 0xd041a88bfb05be 0x340405c8b87154a 0xb7c1788f0c954b 0x3382649c25904be)) (q (w 0x30c666d8c310352 0x21dc42981a70aa9 0x69e618896d1d4a 0x1d8c76181a91741) (w 0x97c6498351034e 0xd420d3ccdb04c6 0x168c6ae834b05e2 0x6a612c825f1abe)))) (q (q (q (w 0x21a448486db16c5 0xd2e38c89eb1116 0x2ec44108e931115 0x25b475285548e33) (w 0x2e821a5c7190696 0x39c1a587630e32 0xbe41a883490de2 0x98c12c81a9034e)) (q (w 0x356c4ed8d38834f 0xd441a28e7d1a7a 0x97c0d38cdb1926 0x276a1a5c1a904b2) (w 0x34f46ad8d3909ce 0x387c5868ed11b8a 0x9640d4834b17f6 0x340455281a704be))) (q (q (w 0x13b450041a78172 0x36b441b8e7d1156 0xb7c1788d3f1a76 0x96412f83510d3a) (w 0x4c12f8ca10697 0x1a7c63245558172 0x2c8c2aa8b870be6 0x32b22aac1a70172)) (q (w 0x1a746d6861516ba 0x97c73e832d1a72 0x356c5c38249067a 0xcf4009825f1e2a) (w 0x155417c83510492 0x2e1c1a545558172 0x15541a08bfb0026 0x147c39f434b8172)))))) (q (q (q (q (q (w 0x1556783857f1322 0x2d940cf81a510a9 0x1fc456b81790fce 0x1d8e19689bf0f8a) (w 0x308c43781991121 0x1d8c3bc8b651e22 0x324c1a8825f04c6 0x2e40d380130352)) (q (w 0x15546638eb48ec7 0x3ae4401857f0a3e 0xd4419681a70ec6 0xd2c00981a91926) (w 0x6943bc45558172 0x155443b8853105e 0xd44131825f034e 0x2e400981a91926))) (q (q (w 0x34f46ad8d928aab 0x246469c88371cfa 0x324c1a88555068a 0x4c0d4825904be) (w 0x33ac09945558172 0x1bc407f87638b06 0x98c12f83490572 0x3fe17c835104b2)) (q (w 0x3fc1a28e33179d 0x4c12c825f034e 0xbe41a8832d0696 0x319a07fc0b90aaa) (w 0x21dc07388990336 0x34f441783450de2 0xbe41a880ff177e 0x98c12c85550226)))) (q (q (q (w 0x159c05c82c104be 0x3b6c1a58013034e 0x97c7788dc48173 0x3fe009825904c6) (w 0x1f143f189a51aad 0x22c44b48821108a 0x2a4c59d89bf123a 0x336c00982630d2e)) (q (w 0x27bc51a41a78172 0x20dc5f180ed0697 0x96412f8dc51156 0x15560cb8cdb04c6) (w 0x256c3bccb8f1129 0x172c0bc8913109e 0x25941a588908fcf 0x1b6c34087e7128e))) (q (q (w 0x27ac33087c50fc6 0x1a5406d82bf137e 0x7e4073810b0d2e 0x155414582d705b2) (w 0x98c1a78197034e 0x336c05c86990026 0x264c74c882e8697 0x65c66d834b12da)) (q (w 0x2f8a1a5c01304c6 0x22ac41b8e131a52 0x3b7c44a455597ce 0x1abc3568f0b0c2a) (w 0x1f9c3408f331e62 0x1f143f187f10db6 0x197c4df89eb0cc2 0x1a5c34a80c50b26))))) (q (q (q (q (w 0xb640fc80e70216 0x15562aa828b05ae 0x212c5448c251121 0x3b242aac555128e) (w 0xd3c0cb834b036e 0x4c12c826304be 0x3fa1a5c0b90d32 0x97c6e288ab09ce)) (q (w 0x348a07fc01304b2 0x11141b783b9151e 0x172c31b85b30856 0x21cc6fa88948773) (w 0xee40bc47e79226 0x200c77189829007 0x20143e287a90fce 0xafc5498661137e))) (q (q (w 0x48c08f86970d2a 0xb5c16c81e904a6 0xd3c0cb80ff0516 0x4c12f85ef04c6) (w 0x6f40d780b90d32 0xa2c6fa40ff8696 0x34f475288771132 0x6f407f896d122e)) (q (w 0xd3c0cb834b035e 0x1a64009825904be 0x196c16b40ff8172 0x97c07f8d5f03f6) (w 0xd3405c8013069e 0x273c0d9886e81ff 0x2be208fc9cb171a 0x3cc479985b71dfa)))) (q (q (q (w 0x256a091cecd0b96 0xd2e4b4879d0d2e 0x47e0cb811f12c9 0x2cea3f3c2631031) (w 0x336c0d3896d1d4a 0x34e42e58e40834f 0x98c12c83451b8a 0x74a401c35104be)) (q (w 0x2cec6f58ccd0476 0x175445b892112e2 0x3b34797866d0bae 0xbc417b87890d0e) (w 0x1f1472f880305be 0x1e2666d89bf0fc6 0x1e74455c69712bd 0x1a540d3878912da))) (q (q (w 0x336c07f80b90026 0x69e66d80b90696 0x1f144b389a517b5 0x3b3469d434b937e) (w 0x26fc3e2880305be 0x9bc78f478999b6 0x214c4f9882f1e26 0x4c1a58e9b0f12)) (q (w 0x1a5466d89bf0f22 0xd2e0d380b901fe 0x25a40d582631055 0x4c0d3834b109e) (w 0x98c12c8554834f 0x2e434c801304be 0x21f411d853a8697 0x243c4378489199a)))))))) (q (q (q (q (q (q (q (w 0x19ac45b892112e2 0x3b342eb85d50cda 0xbc417b86870d0a 0x1f8c72f834b05be) (w 0x2e434c89bf0fe2 0x21f434b8d6c8a77 0x263c43b86150aab 0x48c75c4789922e)) (q (w 0x1e241a5853b05be 0x1a644df87f10d2a 0x36b229dc1a70172 0x97c12c83451d2a) (w 0x10ac2db480386a2 0x172c7668f310b06 0x4c40182df1a76 0x3c7248cc9bf0f8a))) (q (q (w 0x24861a8825f04b2 0x14ec48c89cf9a7e 0x3fc05c80130d2a 0x1864796453b834e) (w 0x19b4335823b1556 0xbdc5878ccd0d0e 0x21cc1a582df05e2 0x22fc4df87f10fc6)) (q (w 0x244c4c28979124a 0x2e434c86951316 0x252c4c9884f09da 0xd1473e423b8a76) (w 0xd2e1a8825f04b2 0xbc417b82591999 0x8ec335c34b05be 0x3fc009853b12f2)))) (q (q (q (w 0x31455884948477 0xa2c16c865f0d2e 0xd4412c83490576 0x4c34a859301fe) (w 0x14ee0d380b90d32 0x1a543c481231a75 0x1a6400989bf0fe2 0x14ec16f81a70172)) (q (w 0x14ee788884e8247 0x69a091c23b0246 0x3fc09189cf1232 0x69e05c80130d2a) (w 0x48c0d389790cd5 0x39b2091c0ff0026 0x197c34b849506c6 0xa2c15c8b3517fe))) (q (q (w 0x98c12f83510576 0x1f2c40141a785f2 0x39f469e83491bb2 0xd4412f8259034e) (w 0x6a42c9812305f2 0x1a64009869501fe 0x35ba05ccedb0172 0x1a0c10480510546)) (q (w 0x16c42ff86010d5a 0x26843dc8a3d135e 0x18cc3e287c70f92 0x172c30a85890cc6) (w 0x239446e88e311be 0xc3c07fc8e111b2 0x16c400f84628247 0x8ee0cc8868834f))))) (q (q (q (q (w 0x25b433189a513b1 0x48a335c96b12d2 0x1fe2091c6990d3a 0x1e942da466d9e12) (w 0x10a4215836f1602 0x162466f4789884a 0x4f424047a58cc6 0x1f1e34f8c8c8903)) (q (w 0x34e46d68f291cf9 0x365c44847f984be 0x65c5bd4803912a 0xcf41958351026a) (w 0x39c0f4824f1006 0x1fe414382d905ae 0x20143d489bf0f8a 0x39c65348d984b2))) (q (q (w 0x20bc16c832b033e 0x97c1318d611e2a 0x185430082231302 0x214c4c788990b12) (w 0x23644ca89931312 0x2e2c3dd812304b2 0x1fe612c87f891b3 0x356c34185cb1ba9)) (q (w 0x1f143fc48dd9cfa 0x48c4df88d905e2 0x24661b78c3e91bf 0x48c46c88df1a7d) (w 0x3fa091c69d0d32 0xbe46a8830f0522 0x131a07fc0b90246 0x35844b885cb0b12)))) (q (q (q (w 0x36b45e78e7d1ab6 0x3fc12c81f31a7a 0xb6c0f4828704ee 0xbe46a882910206) (w 0x3fe34e80b90246 0x48e67482110405 0x97c73e87390ff1 0x269c08f44c784b2)) (q (w 0x32b47208ec6823f 0x26fc3e2811f0b96 0x243c668886e8e73 0x21c45b188928ff3) (w 0x1fe465686151222 0x1adc4f38739036e 0x65c4df87f10f8a 0x2ae46d780e711b3))) (q (q (w 0x10ac70248df9716 0x32b457086371cf2 0x6dc3fc81790b96 0x26fc3f887c50e72) (w 0x7e412981cd0d42 0xa246d788df168e 0x2ae4263826304ee 0xdfa0e6c0ff1716)) (q (w 0x23342d883a10eae 0x16244eb8b7d00f2 0x262c4c2882b1226 0x20143d48991124a) (w 0x2364144cb7b1516 0x237c0f48803038a 0x73416c82d701ce 0x4c13184b7032e)))))) (q (q (q (q (q (w 0x3fc05c88050f52 0x10ac702878e839b 0x2b8431b86151cf2 0xa2239cc5cb195a) (w 0x200c39c88bf0a76 0x94c0bc86a101ce 0x30dc16c8d8d03d2 0xab41a28e3115ae)) (q (w 0x1ea40e68351065a 0x26fc40287c50fe2 0x4c13184b7098e 0xf2a0e6c0b901fe) (w 0x1b84350875d0a02 0x10f411282270b9e 0x1f143de86330bfe 0x30546f4829b1c16))) (q (q (w 0x16244df8dd90c2a 0x245c4c78d3d105e 0x231c4bf89931312 0x98c12c81cd132a) (w 0x73607f801304be 0x1fe46d7873902f1 0x2e2c3e287f11572 0x131c59a8b0d137e)) (q (w 0x7e46a8827704c6 0x40c16d86a104a6 0x3fc05c8013039a 0x3afc710896c8513) (w 0x34f444c8b0d055a 0x7346a882770512 0x2e4009825f04b2 0x131c00941cd81fe)))) (q (q (q (w 0x1b860e6828985e2 0x7343708d3f11c9 0x1b861a28dfa839b 0xc6a39cc4451cb1) (w 0x224a401c0e715f6 0x256442680e7171e 0x1a5c737817905b2 0x244426382630516)) (q (w 0x279c3e280131e52 0x3fc05c86b7137e 0x2e3c44848d9839a 0xb644ab884b01ce) (w 0xa2c34b8e6f104e 0x279c0098d3904c6 0x2e446c890f0d6e 0x3c6a46cc1cd01fe))) (q (q (w 0x212c4488a891006 0x200e437890f037a 0x256c42780e70ef1 0x1a5c737882b05b2) (w 0x244c26382630516 0x236435b89e70026 0xa240e680ff0172 0x13e4222880c8513)) (q (w 0x47e0db811e898f 0x39f43bcc2590025 0x15562aa887691b3 0x25b44178c5b1155) (w 0x264c0cb81b70366 0x4a455c9bf0f22 0x34f2455c8ab1242 0x237e17882f70ef2))))) (q (q (q (q (w 0x26fc3f885551156 0x264c4c78615122e 0x73607f81cd0512 0x20642228a0718b5) (w 0x4c34d890704c6 0x94421242898b96 0x41477345559932 0x15541e98aff13be)) (q (w 0x18dc570842b1206 0xbb466943d3921a 0x2fac74589b908e6 0x1f143e48785135e) (w 0x228c480861307a6 0x244c48785cb0cc6 0x1aaa1e9c69b120e 0x2f9c14d83d30cda))) (q (q (w 0x243c489825904be 0x1a6c1e9cf0b0cc6 0x20f444088190026 0xa2448481bd037e) (w 0x217c0e680b9032e 0x3fc4878913122a 0x1a6c1e989088aab 0x98c0cc88190512)) (q (w 0xab46a88bbb107a 0x3ac412482110692 0x217c2aa83511102 0x2e448a8913121e) (w 0x207a0ccc0ff039a 0x111419a8c690aa6 0x3c0443442899d46 0x6e462e43d392d6)))) (q (q (q (w 0x15d42b9828909f2 0x73434d8a9307a6 0x1e4435b86dd032e 0x2e2c52689bf0fe2) (w 0x9d409142898332 0x20b4136881e8aab 0x4fc0678bce8cdb 0x22ae526826d0a5a)) (q (w 0x2d8c6ab81150d05 0x257444488430cc6 0x37643e5866d1156 0x4545c7466d949a) (w 0x219c40788550d06 0x4567628e3b1062 0xd3412c825f0cd9 0x155434d8115032e))) (q (q (w 0x27542e589991336 0x1adc36e89e71bb2 0x2e2c4df87f10fc6 0x21bc19a8802822b) (w 0xa240de81bf022a 0x73435b89e70dba 0xf4a08ac19901fe 0x76460f83d718fa)) (q (w 0x31ac30986111dce 0x2e2c36e87f1149a 0x93c34d86b7137e 0x36345dd8c3704c6) (w 0x8441a482ad1aa2 0xd441968eb10492 0x3fc2ca81cd0172 0x2fe441542898332))))))) (q (q (q (q (w 0x3b021a4c895169e 0xcd44398d950a5a 0xa2408a899110e6 0x73434a81cd0332) (w 0x1f8c3bc88dc822b 0xb7c17b82f1137e 0x6fc1a44115822a 0x1a5408a4199832e)) (q (w 0x77471a4115839a 0x18dc2638e268513 0xd264df87e30b96 0x13ec2798c3b1939) (w 0x211476182ed05d6 0x26644cd83490cd6 0x47c3e589d50b96 0x6dc0d981af1bb2))) (q (q (w 0xfc2bf83b8823f 0x3b543e589d50a3e 0x37646ca8365104a 0x2f3c6ea85ef1a6e) (w 0x98c12f81e904a6 0x3ac41a383450246 0x45408f8351065a 0x2f9a01fc0b901fe)) (q (w 0x96441b434984d2 0xee60098d7d09f2 0x151c0f18c2f06d9 0x160c2bf88dd0a82) (w 0x26fc33587e31646 0x2e408a811f0772 0xbdc17c82f105be 0x1e744ad403f807e)))) (q (q (q (w 0x6bc4b489a90d36 0x47e0e68197036e 0xd2c091c3450245 0x47e07f811f06a2) (w 0x47c17882f711b1 0x73434a8115007e 0x73434d8ef6807f 0x26fc3f886b70dba)) (q (w 0xfc07f8b8b149a 0x20bc62d8d2e822b 0x65c0db81b312da 0x24840918350823f) (w 0x1e4408a811f11be 0x3fc4c981cd137e 0xfe0e68695007e 0x1c244fc82151c05))) (q (q (w 0x362c00940ff9736 0x45601f869d0b1e 0x48e4408efb10a9 0x225a0e6c2f703ed) (w 0x1b743f88a4d0246 0x1adc4df8b8b1516 0x1d41a7854301ce 0x163c306869b14d6)) (q (w 0x7340cb80131abe 0xc6a08ac03f022a 0x17d2091c3350276 0x7ec16b865b04be) (w 0x454009834f03ef 0x6a40094115807e 0x8ac03f022a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,1425502),(13,1324114368224616471),(16,127242025229758921382625287),(17,900812294585450633),(20,101167351849095),(27,3122240455364105195389349438561857214248787978),(31,9150666050926625685598),(33,247617326743437667335059791901),(41,126033247002113479417102347),(44,6936745975222539288715),(47,936862535503929483),(52,68010231737543660301041803),(56,6383294111765882896523),(57,544755279439118145865691332752),(61,7627077366491404415415201427030088),(67,968388282986668167),(71,1121529362954780832),(73,113261375783055),(74,117659959230615),(86,29319808793396580555415574),(92,1117010367614025822),(103,69289822828910869462288994706491940890),(110,1835103),(113,98416425255046),(127,74962330121229603585056975),(134,13577312604388663763017),(135,12618090910408166268998),(138,9150666025086290493534),(142,837769598262837394),(143,106394622769582360966922353),(144,579425458483194356600140841094),(145,1414162721943052317),(165,1825580289944514897476308764278790),(170,707150362641645626),(175,119859250954395),(176,1026944424327389391),(188,911196413096941575295514501136),(204,708174246322286986213926502479),(211,487301631484064890391735115939970007236679),(212,9150666051476381884576),(228,91819019944070),(229,94018043199622),(230,1089998115900416169),(231,124804368777350),(233,14905419600110310195234),(234,92918531571846),(235,95117554827398),(236,99515601338502),(243,194621209362531),(247,12618090910408166268950),(248,1324114368224616454),(251,74962367014717748185325743),(256,69823804979453883109982342),(257,599232499111769452597506064552),(258,1035927981128999046),(259,1035927981531652230),(261,12322848430735546228806),(265,599232499111764944048062873734),(271,9187577558973267345608),(276,1342104577746755594),(277,1342130966025822218),(283,1053944579064430763),(284,1053944578930204810),(285,8264843959342521901081),(293,614091105900292577526392905928),(310,7708172398800219968447085843800093),(314,131953543463056),(321,11289668611578937106450),(322,282270278373146871828672757766),(324,8929061902373466005673),(329,136355885326525),(330,1089973376620331187),(331,1089971177462849682),(332,7674777890850203615367),(340,124523639335178673135697940),(347,1121529363693338836),(353,930969599633468175430514532391),(354,127008761258150),(390,9150431837357522288792),(392,70730683825120790760251596),(393,1026942225236975816),(417,6899906541816393212043),(420,837768498012889146),(429,4722911475605470642232),(431,14794739153262386675778),(446,127008023109779),(447,12027664488512367419398),(448,12027736546106405347334),(449,13208413748962376736809),(456,1040455772629491847),(468,117660227911766),(469,67963555842068352477073370509482319890),(475,1049431081818857606),(478,2028466291749516073564784185065478),(479,1121523863249158325),(485,12175256455500821782538),(486,12175328513094859710474),(487,12175328519691929477130),(492,1058466322915647686),(496,579422437386256546727319519370),(501,10551929453568162258958),(511,15906644173),(512,1013430876196044941),(514,3209999204295301636121),(549,14020102020550418202669),(550,35063091988392191936053318),(552,1085496166949920910),(553,75264561576132711257112776),(556,13688060625574446301264),(558,1026944424327389329),(561,247614002861602096447494873094),(562,16712007849),(565,72543814313632103021019278),(574,12470404365078758055954),(575,12470512451469814947858),(576,17780331215455261638169468966566805518),(580,299616854756740847033538379810),(595,517250467801930458530140274575428035346498),(596,16309207135),(606,2596388618048186549767325564010527),(608,36574249222369283047620663),(618,986406529182908563),(639,2434136767347830231678982132613144),(653,115154907229775632706363448),(664,123314123386407213708361757),(666,32342123337914710390710286),(669,1080949682677350433),(673,1040432681274695830),(674,1026942225773822109),(678,123160135155868),(679,106389641527148872540094481),(681,63778184716348),(683,12987052816778924777545),(684,316941969902744220258676195350),(685,827014676888993628745944915982),(686,38688983890906357032017937),(688,12322888959833724805134),(692,788210208669253766),(694,12322934001327489499150),(695,1040449725315375251),(700,7933036814229268979851),(709,194620672491619),(710,194621209395299),(711,16242262243),(713,15705358563),(714,16242229475),(715,10551929453568162258970),(726,1040449725516931207),(731,508965588745044048),(748,1085496168627699915),(749,13282196222757367775272),(750,7302553858654636807934968194465862),(752,1085496168560730313),(753,15200693644017212915800),(755,16711999657),(760,1080992019110232232),(761,1013422079767593088),(762,9150666051479267508390),(765,63145347830451359732031829871780257818),(771,57491443542417847953778846112267059206),(772,1544798451580682290),(785,4722888963654916227154),(786,118211594543305),(787,1338782651207984607975840436797446),(788,136904768708820),(789,131957301805228),(802,108203104070562660382826534),(807,13208332681419164295238),(810,70730204196260227071967433),(811,1121514517198987414),(818,114363101986891),(819,549957784193497929607120731413282958934050),(823,8855486620551492485288),(826,8966135550450710519986),(828,9187433414645045977267),(829,136355885252788),(831,8634058129426297249993),(836,118211392749703),(838,1121529913448792245),(841,136904298651801),(859,28992077918),(866,14351864145614343323654),(867,8486466158039661658246),(868,14499438098204019736582),(869,14647012050793696149510),(870,14315123789751604543522),(871,14942159955973048975366),(872,15089733908562725388294),(873,15089887040847405711394),(874,56220437682920203387068467),(875,3449143),(876,31133455732197912253612054),(877,3514655),(878,3547451),(879,15237533085669964701778),(880,123707407638685),(881,14794739135668052885538),(883,3481873),(884,2351385),(885,3449113),(886,26296202859679909463449626),(887,3416349),(888,851279846114009238),(889,15101296797),(893,1121529910227468455),(894,4722722284834474115089),(895,14499591248083033849922),(896,297135834677144667480610062360),(897,3187043),(898,3187015),(899,30225285546889652440727562),(900,1040455773166624934),(902,916177787583101432530488442964),(904,3350823),(905,3252579),(908,123155772473377),(909,3186995),(910,1103514961828012178),(911,1117012562409168989),(912,3252563),(913,3023159),(915,4464634542775094181944),(916,13651113095330943262802),(918,3547447),(919,117660428451898),(921,3350841),(922,3383611),(923,3416379),(924,8043428996612623147089),(927,1711434386572542012),(928,3350845),(929,80273610948638),(930,38690090763120168722120729),(931,2028448957264014187361744988487686),(932,14647165200672710262850),(933,14942313105852063088706),(934,1035908187906162790),(935,1089951383434608754),(936,15052993570294320398402),(937,1080944184179867760),(940,702641815480746012),(941,3187019),(944,16712007841),(945,557128634464950065476003823750),(946,38689795628729639025369120),(947,3514703),(952,3187027),(953,1116972981198831736),(957,2170450587824091512782729209135118),(958,2596433184796295188168745448374294),(959,3514711),(960,75264561576132708304052391),(962,3383643),(963,111611974123661),(964,512568232257422255103750717478),(965,3514715),(967,1053922586415644778),(969,111230362982074064168689772),(970,136901815623840),(971,32644576221327636767703069),(972,27808651491856696322809878),(974,53332421574688),(975,4722762847470307696671),(978,316949224306338277450448338994),(980,3449191),(981,4722789854223926640666),(982,1085485721589465289),(988,3383659),(989,3416427),(990,3481963),(991,38689869442725882091987023),(992,127008022642823),(993,2332704912893443004169322554933270),(995,1089989321552347323),(997,3481969),(998,436899197002973215),(999,3023201),(1001,8412710711340396249223),(1002,1630414672786972770),(1003,3449203),(1007,127006881923177),(1008,316940156329556390618482655263),(1011,102266325909520),(1012,100949254004974105169363023),(1014,1121523315976560841),(1015,12765583798204147130397),(1017,13651113095330338922551),(1018,8486488679886492393677),(1020,63143238737189537170943447564010070118),(1021,118210788909194),(1023,111829918476942290041921591),(1024,1080992019110232231),(1026,28186771550),(1027,24181431293125797785845777),(1028,113808983597127),(1029,8523391177981945307337),(1033,1026919683100868776),(1034,1657452764567838800),(1051,810742502202212376),(1068,1414180314733232157),(1069,116009685147786),(1085,5050919226832315765706500391690439),(1086,14020102016151365050397),(1101,299615645683329272013247643682),(1102,75264561576132708304060583),(1104,819735405792378934),(1106,837749804301860922),(1108,927821796849270862),(1111,981864992377716826),(1113,15369437304),(1116,614091105900292577526392914120),(1118,8560329705972183711912),(1120,995396683457306760),(1122,936862535503962251),(1124,113812742193227),(1126,123615100291544634567647238),(1128,122407096840658888262115334),(1130,1026944424931295389),(1131,1026944424058880157),(1133,101716369547318),(1164,14428987415),(1227,133605361377478),(1230,113813011112078),(1231,75264635376617605081743542),(1232,3383655),(1233,3383583),(1235,9150621011629736509529),(1236,9150666047626010296409),(1237,783720353071489158),(1238,1878064824006098994),(1239,3449209),(1240,1697927435847008336),(1241,8264979067335235330075),(1242,38689094629935189449990175),(1243,284753715345052483775252078606),(1244,13872496542763753201752),(1245,8486484160886587252763),(1246,316941969755170267668999782422),(1247,27717009502),(1248,3088695),(1249,11437499272096421175334),(1250,4722911482202540408888),(1251,16712106145),(1252,133605092679827),(1253,4722803383716452892704),(1254,36574286196931022469922886),(1256,1080943081916342302),(1257,594245071879327059109264850984),(1258,3481959),(1259,38689869460746878073749542),(1261,4464634545523806421080),(1262,74962256293719262832951494),(1263,118211460325511),(1264,125908511481958),(1265,12215181455),(1266,1026937277300465809),(1267,3547423),(1268,1058448728514674830),(1269,28723642462),(1270,4722789852024635015190),(1272,101167351095319),(1274,118210788794503),(1275,10551947470165694996494),(1276,127008023109782),(1277,136355885252793),(1278,118211527385238),(1279,316946806196426614562297086022),(1281,129204830552118),(1282,10551974489564368805902),(1284,1044962122311065775),(1285,132506252337312),(1286,3121523),(1287,3514721),(1288,3481935),(1289,132506252288160),(1290,14631485535),(1291,3121499),(1292,2892123),(1293,2580767),(1294,1008886590141939808),(1295,837770697841574044),(1296,8412728729038447321295),(1297,1040449725382910154),(1298,14362984543),(1299,2810167),(1300,1292563883072208918),(1301,3449175),(1302,2810143),(1303,232759326963731751916523438102),(1304,932341341543014539),(1305,10588949044705714552854),(1307,1040432131183337622),(1308,9150593984536427307062),(1309,2892119),(1310,3416445),(1311,1080987619922919581),(1312,14315123807345938333762),(1313,120410952876179),(1314,16712097973),(1315,18136064257745605194104854),(1316,3383631),(1317,21269615559050743809829540848082346001),(1318,3416411),(1319,2031745),(1320,2744607),(1321,12765628834200219279389),(1322,16644833409),(1323,102810176348190),(1324,932356186829086859),(1325,131951596937240),(1326,13825851487),(1327,1657386792259428429),(1328,14362722399),(1329,819708462119526417),(1330,15369683039),(1331,1044962120432017583),(1332,26599578080260235488075790),(1333,1040432130981970062),(1334,136354072559711),(1335,13208413754460270542886),(1336,136353267253343),(1337,136353804124255),(1338,1026944424327372960),(1339,1044962121573064870),(1340,128107534688406),(1341,1053905541636317214),(1342,1089999759597133854),(1343,8634085096041432768608),(1344,127248629510947468810272790),(1345,599232499111764944048062873743),(1346,127008760782983),(1347,134702658117778),(1348,1035930179346415643),(1349,4722789838828884639758),(1350,16711983288),(1352,8486322025257252274310),(1353,123159933321309),(1354,16108069073),(1355,1080987070167130256),(1356,1040445877024571527),(1357,8634058125027579117706),(1358,3383667),(1359,8929305058264664907793),(1360,8634058129426230091926),(1361,123709353738368),(1363,8412728729037776216221),(1364,113812742193233),(1366,8412728729037641613469),(1367,38690090862210908685041720),(1369,136123913954110099019494177768791812939782),(1370,13872496542762679066649),(1371,136347294523422),(1372,3416435),(1373,209464549269584),(1374,936862532081139847),(1375,1666398390298755122),(1376,2271877492634163252127011237855298),(1377,8633913992245169733770),(1378,80273879416966),(1379,262466865186225991416331493382),(1380,981870486714032187),(1381,1053963823470960778),(1382,3121467),(1383,1711431637323751453),(1384,1049465171377447046),(1385,96216797241383),(1386,13577380161131920498705),(1388,13651113095330943262770),(1389,13651108582383788974135),(1390,11744968734),(1391,1687726),(1392,13577380161131920351249),(1393,12617969311018801094687),(1394,32644945174212514352021530),(1395,11585073225236054728730),(1396,1103514963975757970),(1397,1094492920844198035),(1398,14020070494803673833564),(1399,13208990254245236981830),(1400,896312544523829383),(1401,1026944424797135008),(1402,132506252443855),(1403,1396207697464320022),(1404,1711429987989159996),(1406,118211393167510),(1408,202317723689040),(1409,1040449725315760270),(1410,1026944424931451080),(1411,123709823770769),(1412,74962293209726508034818248),(1413,1121529363693338845),(1414,12147990681),(1416,927843788289327131),(1417,16711614569),(1418,34155991790803599562948646),(1419,16711614633),(1420,1914089222441615402),(1421,1094501717474189519),(1422,8486326530506415587462),(1423,1085492869623087313),(1424,136905439903956),(1425,15101173920),(1426,7261870236196289693586831184281622),(1427,12349448352),(1428,12215001142),(1429,23287824478),(1430,133605361377430),(1431,2765589165073146123910893214512966570231455766),(1432,10551929440923711389721),(1433,1414162721406165018),(1434,828762948898070675),(1435,2842911),(1436,544998783139381304),(1437,4722803383716721393696),(1438,4722789871818260496410),(1439,4722848418613416312911),(1440,53332421525578),(1441,2028466290842674116885172300431366),(1442,127007620407462),(1443,8929061901822569136274),(1444,26296202859679909463449614),(1445,262466865186225991416331452422),(1446,136905439715529),(1447,1080966175620202523),(1448,1630365194696540234),(1449,38689205287875036433350678),(1450,10551947470165694996502),(1451,103366442328217),(1452,1035943925054292115),(1453,2028466291749516060052333485178886),(1455,8892384613399460028624),(1456,129206845071506),(1457,86441664356061815668711446),(1458,702645114417455128),(1459,101167217770653),(1460,1558298803491651610),(1461,96218677321870),(1462,106390194929471083826642973),(1463,900821639964467334),(1464,851280396406726710),(1465,12987016787981905813536),(1466,28455207006),(1467,15100805213),(1468,4722776353871411855374),(1469,4722789838828884672534),(1470,38689094571355955815170065),(1471,13577312604388730871887),(1472,1049465169229701254),(1473,12987052816778052313120),(1474,126455515504774),(1476,544755278406032920444406988938),(1477,27918336094),(1478,4722803383716452499485),(1480,102816686514329),(1481,576524531226361948),(1482,15101296721),(1483,15827716260403152658446),(1484,1657386792527921232),(1485,1044962122311327951),(1486,4722789854223926706202),(1487,4722789853673566847002),(1489,576949579437753854169768378502),(1490,14430126215),(1491,113813011087441),(1492,113813010128967),(1493,6774919088359350094984720541106190),(1494,13872784779737511657576),(1495,932356186828890247),(1496,85771571437601),(1497,123707676098713),(1498,1035946125889749192),(1499,38884584388056541050793358869004468358),(1500,100949106390483070995275783),(1502,1950089428668399638),(1504,6937391252185562137352696987500616),(1505,86441553801710807428620317),(1506,13208413754460270772294),(1507,19949416044135956002979846),(1508,133052651946000),(1509,136904701657257),(1510,4280153591239116816464),(1511,1089970077414260850),(1512,13577853047339735679056),(1513,125356406595719),(1514,1026919683100893330),(1515,136901479940246),(1516,124524082223690521716064288),(1518,86441664338046867269173273),(1519,12765561280205473407007),(1520,4722803383716721328160),(1521,98967590600734),(1522,11437373169657520209951),(1523,837768498281513018),(1524,34155069322960886986653713),(1525,1558295504352436253),(1526,23879015370781403396653070),(1527,56826413423925238221193362),(1528,842269349062525062),(1529,1089992620489990290),(1530,127008023134415),(1531,968376736504135827),(1532,10551893412126692425745),(1534,16712106167),(1536,8523413693231168536710),(1537,8634058125577939419334),(1538,1089990971021189321),(1539,1085496168627699916),(1540,127008760971335),(1541,1080977166776803345),(1542,824254950485901447),(1543,316945295002213565533790887965),(1544,111228813266397598472609900),(1545,38689611147776452572176413),(1546,62129588387920),(1547,262473514573395310948597170186),(1548,75264524655623515829674192),(1549,13577312603838975057999),(1550,15101198429),(1552,58491062391922126438627389958469173280),(1555,12322906976431257542726),(1556,14631157855),(1557,6774904225824438227951665614864398),(1558,16712007863),(1559,1089990971021205705),(1561,12617777209),(1562,8301958174457740894356),(1564,127008023060630),(1565,279807395206457740615961870370),(1566,1711431636585504828),(1568,12349341757),(1569,1058459725174284427),(1570,1855553422805008464),(1571,113643749955257345633607705),(1572,1026924630164873355),(1573,2028466291749552967052931537059858),(1574,1089998118048161993),(1575,277331515939597768003812868140),(1576,517250467720795867750913541548476402827330),(1577,1657439570428305512),(1578,8486488680436583743688),(1579,113813011087375),(1580,14429085719),(1581,12987016787981838319633),(1583,2068998919981883390543564107759622),(1584,14429634643),(1585,38689906381259372707315772),(1586,1013429776415981724),(1588,1089950282781990928),(1590,282280555275775397087943393298),(1591,1666466566462398514),(1592,127008760471591),(1593,1013429777154179228),(1594,7600878270131204579382),(1595,8486321992267675230262),(1596,102816686710944),(1597,8412557566959477219471),(1599,134706416484531),(1600,1878071421143187548),(1601,1657391190909780009),(1602,121510666248348),(1603,14020102020550821240924),(1604,14429085767),(1605,104580015920006067334496327),(1606,1089990971021230278),(1607,128650444644382),(1608,968389380820631698),(1610,136903493353653),(1611,9187568552323835527389),(1612,1062978720112394410),(1613,136905439977673),(1614,202317723697256),(1615,16712007833),(1617,4722875448457920495695),(1618,134706416484541),(1620,16712106137),(1621,193138594659002634868287946758),(1622,1657391190910009447),(1623,4722848418062922276878),(1624,1896078671618916402),(1625,1085492869623152852),(1626,981843547941068830),(1627,12765628834750780792858),(1628,316946806159533126414877982790),(1629,599232500292500700848365093064),(1630,119853277749278),(1631,14697316382),(1632,8560117965864955469854),(1633,14697709598),(1634,136901480038566),(1635,9150422813659485626426),(1636,14429773959),(1637,1117024664621293736),(1639,121510733471942),(1642,136901748301977),(1643,128108541386920),(1644,1080981022584717456),(1646,1103483076057931942),(1647,38689906390266571559239730),(1649,1049465171444646094),(1650,8634085150470546735193),(1651,8929233021562488823895),(1652,8929061902373466046630),(1654,103915124400158),(1655,16174710814),(1656,136901614207006),(1657,15771516958),(1658,73146875099735434166681735),(1659,8634058125027780444298),(1660,136904298692761),(1661,1121514518809747640),(1662,2596403474235204747070761100115990),(1663,2711851),(1664,1835182),(1665,532369833679273989024039223440),(1666,8855364996965891448886),(1667,13208386729564038815782),(1668,128106460790951),(1669,8855401009271242760281),(1670,70428415458710739180142726),(1671,13208337187767973437478),(1672,224308023345251),(1673,4746653365566915461945481910894726),(1674,69521130766643865874161798),(1675,16242204843),(1676,6774896791232620848010111700557838),(1677,88517128732688),(1678,725141667850084382),(1679,8855450582408893153424),(1680,15771320350),(1681,8265069165717538734161),(1682,932341339932188702),(1683,936862533691826311),(1685,1121523862846480534),(1686,14020070494802264154141),(1688,9150675058121249792105),(1689,9150639029324163661929),(1690,8412526041763293757582),(1691,125356406595726),(1692,126455918223462),(1694,1116991675178483832),(1696,1062225701984066208323351543830),(1697,16309338339),(1698,1089988765688963158),(1699,13355924648408021327914),(1700,1094498968359288949),(1701,981870491076845706),(1702,8892344073854645821638),(1703,16242204859),(1705,13651113095330339184727),(1706,995415928602190022),(1708,136355684065397),(1709,9150675030637351862389),(1710,124806650757288),(1711,74962256293718160435437736),(1712,8412557571359201657000),(1713,1026919682631073959),(1714,8412526040113757872262),(1715,134706416476340),(1716,8929151952371149840465),(1717,1090003059340124272),(1719,30225396254380090508771338),(1720,1116992770998689846),(1721,108203325485551235583762502),(1722,616568195199875894981846343880),(1723,113643749955257346237980728),(1724,123615100178952994481725446),(1725,117659489140822),(1727,15771058206),(1728,16307929118),(1729,103367622207080622914215958),(1730,131957033582792),(1731,6936818046012461760659),(1734,968375087236792467),(1735,1040432681274720431),(1736,69823878640316744065187990),(1738,544998783139414076),(1740,1035941169831927838),(1741,7651278878),(1742,15100879001),(1743,511804786775567017320404041085301027045410),(1744,11437499272096421175318),(1745,121506236194840),(1746,117657945497624),(1747,8154447287109476278470),(1748,119856968753176),(1749,113259898986520),(1750,1053941280395296874),(1751,916150591401302634678472015922),(1752,1026919682631098536),(1753,927840490828922958),(1754,981870484633411611),(1755,708167594684214036332414230542),(1756,75264524642109965081100456),(1757,8486484121854260568154),(1758,8265123242997524987979),(1759,963853886832238615),(1760,14430126103),(1761,36573585135081779997442065),(1762,1008905284121591904),(1763,85768014356507),(1764,13825204315),(1765,6862891406993494630427),(1766,963872585039691799),(1767,963870386016215063),(1768,1008885483583037465),(1769,810742502202146832),(1770,1035926881885814886),(1771,1094495120404390089),(1772,28455084126),(1773,11437373169657520111647),(1774,86441664356074460052430873),(1775,1819518574713471015),(1776,1292583126337576989),(1777,2040037),(1778,4169432588352093806624),(1779,10551974491763392094230),(1780,508965588073832465),(1781,14942313113000029519938),(1782,14362484822),(1783,15052993577442286829634),(1784,1117024664487215270),(1785,123617129618052973334986786),(1787,114363102445583),(1788,109415461452963107158966287),(1790,1914089222441812010),(1791,117570471175457090184601610),(1792,70729798237268071574225031),(1795,117570471193471488694116358),(1796,7896044218846057586715),(1797,508965588342390826),(1798,123708950970513),(1799,1026944420837302417),(1800,1026944424864284879),(1801,810742502202245148),(1802,1396207703839662130),(1803,123707675877433),(1804,8412728728488221343889),(1805,557139515535290946125298901136),(1806,963869288049213526),(1807,963866538062061654),(1808,123707676074137),(1809,13872496542763753201720),(1810,38689205319406831364472861),(1812,136901815607456),(1813,75263528324245513034793046),(1814,963870386016665623),(1815,13651108587333000773682),(1816,103916131229862),(1819,123709823328401),(1820,1121528814004265138),(1822,13651113095329869389874),(1823,9187527987483609186358),(1825,932341341542989959),(1826,1080977169931051089),(1827,12765664862997775114269),(1828,6862873421734660751393),(1829,131956428775520),(1830,1121529913381937335),(1831,539769060099315557196938428422),(1832,83568722632727),(1833,68916815309192502525001883),(1834,828762946549137542),(1835,1562782060006227994),(1836,981863890114289680),(1837,8855419025868774957083),(1838,38689094625413994817773590),(1839,1693423836756484184),(1840,136905372786872),(1841,8043744286519219970071),(1842,136128068440738034159215693611858126782470),(1843,38689205319406831163146266),(1844,119857237680263),(1845,6863008500583537827867),(1848,38689869402176441069002778),(1849,8523413693231168274471),(1850,8154420235271450837128),(1851,13208332681419566997542),(1852,1080992567254687822),(1853,911196412949367614458561347681),(1854,1080962878159519856),(1855,1053962166686457949),(1856,156546505898354161178027518096747805097990),(1857,12765628834200420605963),(1858,125356406562984),(1859,6862891410292029530143),(1860,34156102417216046910119953),(1862,86441110953739604382162961),(1863,1026944420635943057),(1864,14352080346988189212690),(1867,981883686357368922),(1869,85772108308513),(1870,8855473044873370263623),(1871,69823804979456082334638231),(1872,9150566947541339070491),(1873,8855139796093801996316),(1874,1116978477548707933),(1875,1080949679992873053),(1876,1022435325195247754),(1877,16711606441),(1878,83572548182049),(1881,940906974040069925068044091452),(1883,6789212565475876470904),(1884,8486466127797655748697),(1885,38689795628729638756933664),(1886,8929151952371149709393),(1891,1053965465691201632),(1893,9039994594235728453839),(1895,1035929081647349934),(1897,8043618171433854951451),(1899,616567288431679147526644490420),(1900,4464621031426389426256),(1901,1974366),(1902,842274295656882204),(1903,708167594684214036332414230550),(1904,114856586624225539609034776),(1905,4722888962556008579164),(1906,127008760996006),(1908,66196326490279354777616518),(1909,114856808282388700995469372),(1910,8855328947281171587153),(1911,7896044216647773003834),(1913,8265105217604838694970),(1914,981868291314892833),(1915,517286693199934869029998259543935298764894),(1916,1000289707918863523600560095266),(1919,15680196381248863199246),(1921,72543851139564606628036752),(1922,8855450578559863881872),(1927,702645114417455135),(1930,1116996623987441784),(1931,1089975026223218802),(1932,8264992619920727711840),(1933,86441664356061265778647062),(1936,136901882765495),(1937,8486484108109022879815),(1938,6937153602757642903437406078885910),(1939,539789009958180624066190499854),(1940,1657391190910001255),(1941,100949475365900790123339790)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2456429 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x222c4088dc31109 0x37945248d18842b 0x30847228b2f0f22 0x25442ae892e85f3) (w 0xbe617c89091042 0x256c72281491379 0xbe448989691352 0x1540bf851f042a)) (q (w 0x3aa4157808b00ba 0x150c16b8ce901ce 0x98c0cb81b7035e 0x1d40d4834f069a) (w 0x183434e869b14d6 0x97c6af81150b1e 0x4c01f80b903f6 0x7dc1a781a88173))) (q (q (w 0xfc00980b9022b 0x3bda0bfc8e50173 0x293451e8791023e 0x27dc37a89a30e6e) (w 0x1d40d481971132 0x1a6c535891712be 0x264c2c78d170d3a 0x2e412f81fb0bea)) (q (w 0x5fc08a803f02fe 0xbc45b3403f807e 0x4562968d2c8173 0x14f429f85e106d9) (w 0xbdc144411f8d36 0xfe76d803e82ff 0x2d9442a81a51021 0x3bcc48b41a99e1e)))) (q (q (q (w 0x8560f48ac283ef 0xa266e38db51111 0x21ba0ccc1b70331 0x153a157c89116c6) (w 0x8b46d842f98346 0x172c56a81788697 0x5e473d898282f3 0xf4e0828a428773)) (q (w 0x22c64c8a950849 0x30ea1ebc23507ba 0x2d1a263c8bb1246 0x24b216ec2dd0196) (w 0x2a22a7c9031cba 0x318428540a98076 0x2dec07389eb0f16 0x17be1bb893a8aab))) (q (q (w 0x196e0e281c70c99 0x38ba02fc06700bd 0x17bc4c3466b88ea 0x18422f7c1ef099a) (w 0xf7404584250c72 0x2cfc4494235846a 0xfe45844611910a 0x300c210836106d2)) (q (w 0xfe61dd8ba686c3 0x18e64498cb71109 0x3a02336c5891a8d 0x9c561447988f2) (w 0x1a5c34f869b168e 0x29840fc80050006 0x200e57980dc8ef3 0x22ae44985631291))))) (q (q (q (q (w 0x372444485651259 0x12e425f844c91b3 0xf445418422889b 0x37435a85f28973) (w 0x12fc22484b8897f 0x37457e8697000a 0x12e63bc8107071e 0xc25c81f91c01)) (q (w 0x223c2b289328973 0x22442b28934897f 0x12e467a8a5c8be7 0x1a5c3bc8107000a) (w 0x159449c44b98d3e 0x85c1a548dd912a 0x163c2e3434b84ae 0x7fc2d68393091a))) (q (q (w 0x7fe34d87790972 0x157c44844b9942a 0x41c34445ad92ae 0x7fe0ff88d90972) (w 0x12e6447855f12a9 0x22ba344c62b1931 0x20023bcc7430abe 0x6dc6168cc5190a)) (q (w 0x256c2af88949003 0x23960b0842091bf 0x2392490c061084d 0x239606e848509a2) (w 0x23924ccc3d71851 0x12140b084d11242 0x22c61448e581ba 0x95c614499b91b2)))) (q (q (q (w 0x1544258865f05aa 0xe1446b899b00d2 0x37402f84d30afa 0x1de425c88e50d32) (w 0x17e46c81ff020a 0x30a233ac28b0ce9 0x87a4cdc4b91a6e 0x19d44cd46718ce2)) (q (w 0x17c0b084d3083a 0x12e434a859311ca 0x37408288d90ef2 0x17e34b8a1503fe) (w 0x58433ac48509ad 0x2c741ea88c491cb 0x135c242865d06da 0x12e447289c90ef2))) (q (q (w 0x37402f8afd03fe 0x1a5c46c8697142a 0x251c2b1889080bf 0x252c2b188948cbb) (w 0x1f8c26286de918b 0x2adc22689b9139a 0x158c2e5889714fa 0x1f1464e444d94e6)) (q (w 0x18542e58b510f72 0x113445544c58b12 0x2f146448728889b 0x16243f889a1153a) (w 0x25642af88928dbf 0x266e36f8aec8f73 0x25f44ba8d591302 0x1b7c35549a592f2)))))) (q (q (q (q (q (w 0x25f435a8d591302 0x159449d46df8c2a 0x224c2b289369373 0x26e64dc8896937b) (w 0x114a4e4c46d0e51 0x198c4cd49cd98aa 0x1aac50687289337 0x272426949cf8d6a)) (q (w 0x25742af88969393 0xb64073818a93b3 0x9dc16f86f500ea 0x1ab43938a3d0d8e) (w 0x131419a83bb0f4a 0x65c0db8e0910ca 0x253444389051006 0x113430a85cb1a8a))) (q (q (w 0x197446288ab14e6 0x37435a8a65144a 0x1a6c34f805f03fe 0x3740db815a8317) (w 0x7a412b8aa282b7 0x131635a8c62889b 0x1ad42e5844d1629 0xbb44e9472781ba)) (q (w 0xa74120861909f6 0xc7435686810d06 0x1b7451e87e30246 0x16bc3d787a71342) (w 0x1c32176c3350d6a 0x8943718a9d0eea 0x1ab4572827b0fe2 0x13ee2c486b50f4a)))) (q (q (q (w 0x34c3868a9d0551 0x274c3b882eb04f6 0x13ec30d86191482 0x162417685d30ba2) (w 0x35ac4c88913066a 0x25dc427898b112a 0x1c9c43988bf124a 0x4d40ad815300c6)) (q (w 0xdbc20c841d0a3a 0x120c26b84d30206 0x1a7c280805f093a 0x62c1e984b70d36) (w 0x3742bf857d0856 0xcd40db886c8207 0x35642e58615098a 0x3744bc8975121a))) (q (q (w 0x56c081816082b7 0x3742bf857d0856 0x40e02f869f0d36 0x134c1c289a506d9) (w 0x147c29f853d0a26 0x1e2213dc69b01ba 0x147420e8063089a 0x16241ed848309a6)) (q (w 0x263c4ca877302c2 0x15f408189811326 0x7fc06e86b504f6 0x62c1e9869b00be) (w 0x54c55d87f88207 0x10ac0b084830a3a 0x1a7c06e86b50afa 0x261434d898312e2))))) (q (q (q (q (w 0x18941b6427b87b6 0x9ec29f853d0a26 0x40c4c489710e9a 0x17c0ff80dd07a6) (w 0x2a744e441038316 0x18c44ff87c506de 0x185428f857d0856 0x172c2c486631336)) (q (w 0x23744de89b914e2 0x1ad40c581030be6 0x40e34d805f01ba 0x87c33b82fb1dad) (w 0x15f46f1844f02c2 0x40c34f805f01ba 0x58468682b68317 0x21ea13dc0dd14ca))) (q (q (w 0x145413d84d31bc6 0x3740c5853d0a26 0x62e081805f03fe 0x15f413dc51319c5) (w 0x27341b18b4d056e 0x40c0c58a25097e 0x30a2081c05f01ba 0x26bc5d6418b94b2)) (q (w 0x7840ed87c90406 0x3264309862b0c62 0xf741eb84291356 0x172c0ff86b50d42) (w 0x112422b842b0b5a 0x37446c88df0afa 0x17c08189d90cc6 0x185422c872883b7)))) (q (q (q (w 0x134410942038d6a 0x1ee434e83d703b6 0x11b424387790406 0x10ac2d685cb142a) (w 0x236446f857d02c2 0x198c25c81ff01ba 0x76e02f810313b2 0x2364101c9990d41)) (q (w 0x135c0ff81050ef2 0x40c50a805f03b6 0x1ee42c48cb88427 0x134c1b782130d3a) (w 0x1ad42be842b03b6 0x17c4ec8a1501ba 0x40c2d688df0b96 0xb7412a8c9883b7))) (q (q (w 0xdb40828b5907fe 0xc4c2558b61084a 0x1de2109c69d01ba 0x95626b81051332) (w 0x147c4cd87b90426 0x276460281ff03b6 0x16b446c88df0972 0xaa602f8103142a)) (q (w 0xaa40b084ab04a9 0x76c28f899b0f72 0x276425c88df0b5a 0x37402f8a1511b2) (w 0x1de20edc1ff0206 0x12b426b81050406 0x2364602821f08a6 0x76c53684b900be))))))) (q (q (q (q (q (q (w 0x80e0ff8103142a 0x27fc12ac5c91859 0x1a743dc85890c2a 0x134c215836f0406) (w 0x114c25884ad0afa 0x30140ed8a6d043e 0x236446f84b913b2 0x1ad40818a150b5a)) (q (w 0x11a202fc05f01ba 0x2b446a64103969a 0x28543fa869b180e 0x17c06e845503fe) (w 0x92c2d285d883b7 0x1eb41c28d548407 0x169445c424b86da 0xe145848403180e))) (q (q (w 0x16941b642a986c2 0x14f428a8c070f5a 0x115434d8af50a7e 0xbae0ed805f01ba) (w 0x235c2a884b117f9 0x115457a8b5f0bd2 0x31fa176c4b901ba 0xd9c5fe8e390ca6)) (q (w 0x11541548b5f05da 0x2bd417584b903b6 0x30a2176c0dd00be 0x135c0828779046a) (w 0x1a542ca8c050426 0xbac25c8af505da 0x37422a81ff03b6 0x169c31e41db80be)))) (q (q (q (w 0x99452e42138b4a 0x17e0ed805f046b 0x218c481852d10f9 0x15f406e41db925a) (w 0x14f4405836c85d7 0x285406e82eb0a7e 0xbb602f8a2514ca 0xdf43fd81cf0e11)) (q (w 0x109c0308361871a 0x17c0ff8a23071a 0x357c56f406185da 0x1a5c2c7869f039a) (w 0x22020e6c06100be 0x732226c9030aca 0x265c58541cd8d36 0x14f41b6838b0bca))) (q (q (w 0x7346f1857d0a7e 0x736176805f01ba 0x23620edce7903b5 0x29720e6c061039a) (w 0x47c17542ed83f6 0x1840e6821311b2 0x17a030c05f01ba 0x18406e845505da)) (q (w 0x47c31d85be823f 0x236402f869b0b1e 0x1a5c03080dd08aa 0x18406e845511b2) (w 0x3314543868e823f 0x28240bf8ccb069e 0x47c02f8adf03f6 0xf4c34d858f0d3e))))) (q (q (q (q (w 0x15fc46c8a2500c2 0x5fe46c869701ba 0xe2c1d98a6714b9 0x5fc29f853d06da) (w 0x37451284bf11b2 0x5820bfc06100be 0x3745fa81cd8906 0x17c2d589e100c2)) (q (w 0x3a7c34742ed82fe 0x62a1e9cbf501fe 0x136c1e9858f0c16 0xe341768ecb06c2) (w 0x5fc02f811f03fe 0x24142b1888085db 0x2b0c031851c87a7 0x171c20e841914d6))) (q (q (w 0x5fc0308a6103f6 0x11662c78a1500be 0x42c092868f1abd 0x7ec50482dd0436) (w 0x116424584ad14c2 0x1a6c0b0858f0afe 0xbb450a8a650d3e 0x47c03081ff01ba)) (q (w 0x62a08fc05f02fe 0x28845f9418b87ba 0x16ac4f0837d17ea 0x7fe03080dd00be) (w 0x7fc50a8a651441 0x47c0bf806101ba 0x278458d8160823f 0x1840bf805f0b56)))) (q (q (q (w 0x47c254811f01ba 0x21fc2b288ea80bf 0x3041f0406180be 0x6f4084411f8012) (w 0x120c5d284d7023e 0x12fc512805f1966 0x3742bf80dd08b6 0x47c1fa851c82ff)) (q (w 0x17c26b8c910182 0x31c4318411f944a 0x1f6439687cb0592 0x1ad41748abf0fba) (w 0x192c33089c683ff 0x172431887c5153a 0x11b40ff8a710c52 0x6f466c8dab023e))) (q (q (w 0x18413e86b5037e 0x5fc46e86150856 0x163c17589bd089a 0x3744dc869f0d36) (w 0x2c020ffc0dd0afe 0x11b432687d90f96 0x18413e81bd023e 0x26f42c4842b089a)) (q (w 0x15fc2f988dd01ba 0x1a6c175817f03fe 0x47e4dc80dd0d3e 0x5fe2e481e90b85) (w 0x37417481bd1b55 0x6f441941ff80c2 0x21fc06e84c105d2 0x2a8a16ec05f0ac6)))))) (q (q (q (q (q (w 0x107420c851d0242 0x120c5d2812189a6 0x1a6c34f805f0d6a 0xbb606e811f0afa) (w 0xbb40b0815b12e1 0x15f4215857f0d3e 0x2bd434d858f01fe 0x14720adc0dd023e)) (q (w 0x6f420c8c910182 0x58424184d709a6 0x15f402f815b1302 0x56e06e857f023e) (w 0x120c5d28bf50241 0x1ad40ad8de302c2 0x15f434d869f00be 0x16fa090c0dd023e))) (q (q (w 0x1cec0f487cb17a2 0x56e35a831b148e 0x7a43188723059d 0x10642de85c70b92) (w 0x1ad40ad81350a3a 0x198466f415b8856 0x1ad432e821f14fa 0x22ac462861514ca)) (q (w 0x1f245e842ed912e 0x122c5748a810d16 0xcd4176815b08da 0x6dc0de88551ca2) (w 0x225c13e82dd14e6 0x158c0b0861510fe 0x29941e988ab118a 0x10ac22781210752)))) (q (q (q (w 0x163c2be857f15ea 0x37435a869f0d36 0x23b208fc11f00be 0x48602f887f0ac6) (w 0x225a0adc563112d 0xea41e9856305ba 0x198c0ad42dd80be 0x157c477415b9a8a)) (q (w 0x2b62176c05f10fe 0x2a744d785b10586 0x18c43e287c91342 0x18542d685cb0b12) (w 0x10ac22a88df01fe 0x1ad43dc858f05d6 0xbb446c8a1501ba 0x47c4ec8a6d0cc6))) (q (q (w 0xf744ef83608587 0x157c440431b9446 0x172462343d3920e 0x1fec4fa85c51b52) (w 0xe3417686b50ef2 0x62c50a88d906fa 0x11b43238a9d0fc6 0x3fc1c68bf50b0e)) (q (w 0x236453689d9142a 0x6f46d4418b823e 0xf8617680dd05d2 0x15fc1f089b10d05) (w 0x62c2d685cb0d6a 0x276433182c30856 0xbac22a88df14da 0x62e08f88d901ba))))) (q (q (q (q (w 0x1a3c01681250211 0x3b2c1be870909b6 0x285446c805f071a 0x7a41a58c288587) (w 0xb7c36c86a10972 0x10744ff85c90d22 0x135c26980e706de 0x87c2c484ad0cee)) (q (w 0x163c30a82c30b5a 0xbb44ec86b50f72 0x58446f842b169a 0x236406e84b9142a) (w 0x9c3058b02889b 0x136c34781250212 0xe34765837d0586 0x49646c8a1500be))) (q (q (w 0xb0e46c821b0cdd 0x2a4411782171b61 0x17c16186911852 0x2e9420e84190972) (w 0x87c256867709a6 0x2bd40b0844d024a 0x62c2be8b4d0afe 0x12e446c8a1501ba)) (q (w 0x6f46d2411f823e 0x48609080dd05d2 0x38b2092c697023d 0x994614418b9ca2) (w 0xc441ea8360845f 0x9dc6a442c39446 0x106635a82cb0d06 0x26bc20c83e10afd)))) (q (q (q (w 0x18c43e887c90e5a 0x19c430a8a6d0b96 0x39c5fa85ad0b26 0x58447288df090a) (w 0xbac2158455089e 0x236406e86b50f72 0x49450a82ed0972 0x47e08f8695023e)) (q (w 0x179430a89cf0be5 0x1a4446e846d0cc2 0x29c464d8cfb0d1e 0x147c06e858303fe) (w 0x49616f89b9023e 0x26bc166817f0d05 0x39c3fe87f70e5a 0xe2c46e84db15da))) (q (q (w 0x147c06e86b50bc2 0x198c4de8061023e 0x5fe1328ade80c3 0x8d446e851b15d9) (w 0x1ad433180610be6 0x26f429e836d0a3e 0x37408f853f097e 0xadc2f2827a80c3)) (q (w 0x163c4dc806114e2 0x14f41b689bd024a 0x47c06e853f097e 0x84c12540618d36) (w 0x49606e853d0a7e 0x7fe4ba86df12e1 0x8d61b683851b4d 0x7fa125c38d1b4d)))))))) (q (q (q (q (q (q (q (w 0x1a6c11a89791bc6 0x14fc28f81250496 0x37408f80610a7a 0xeb466740618d2e) (w 0x47c29e853f06da 0x49603084bf01ba 0x278434d86df1b59 0x77c0f189791bc6)) (q (w 0x115428f8a2103ca 0x18408f812501ba 0x1a7c16e40618d2e 0x18406e8a251416) (w 0x28840908582824b 0x184512811f14ca 0x1854640412181ba 0x1a6c34188ab0fca))) (q (q (w 0x147c35a865d0b96 0x184462811f02b6 0x18542e48aae83ff 0xf642c788ab0b7a) (w 0x231409081ff070e 0x147c35a815b024a 0x29941b68a251442 0x37408f853d0a7e)) (q (w 0x1454337412180c2 0xadc2f28c9b0bda 0x14fc1b6812114e6 0x289408f8a650a7a) (w 0x18634b806101ba 0xaa451183f70621 0x285408f80dd08aa 0x48603084b911b2)))) (q (q (q (w 0x237c07f899b0b59 0x147c3dc858f0242 0x285446c89d914da 0x2c22092c061023e) (w 0x56e1fb84031446 0x1cb46d0869d07a5 0x39c30986ab0ffa 0xc6c26b83e11612)) (q (w 0x56c1b684ab0b06 0x285428f86b508aa 0x47c25c866305da 0x18446c8a6d01ba) (w 0xb2c62c8abe82b7 0x1fac3f1872d153a 0x9f42c183e10d06 0x285435a869d07a6))) (q (q (w 0x172c06e866305da 0xc6c03088df0b5a 0x3014092815b14da 0x1844ec8a1511b2) (w 0x368c6ce876283ff 0x47c06e82df05d2 0x368211ac06105da 0x8d4341824b9382)) (q (w 0x16b434e85cb07a6 0x12cc26b8bf501ce 0x115c0b087d30956 0x237c0ff84490af6) (w 0x3014331812502b6 0x285408f80dd0d6a 0x29b417684b911b2 0x30a2092c06113b2))))) (q (q (q (q (w 0x1ad4557415b80c2 0x2edc071865e83ff 0x56c2bc87790922 0x7fc330859300be) (w 0xb0c2d685cb07c2 0x185450a88d9024a 0x37409088df0f72 0x47c28f806114da)) (q (w 0x18450a88d913be 0x285433f80dd0b06 0x2ef2090c06111b2 0x18c413b87d1046a) (w 0x16b42c985cb0cbe 0x12c40738bf50c2a 0x1f4c46f84850966 0x115c227816111ca))) (q (q (w 0x10ac224857b08aa 0x37435a87b90242 0xbb425c88d9023e 0x18450a812514da) (w 0x48434a81248243 0x496030822e8243 0x4940adcd75043d 0x277c161811f0972)) (q (w 0x18450a88d90242 0x1214258899e83ff 0x2854090811f00be 0x97c337422f80c2) (w 0x494614834f0d22 0x7fc117836d07ee 0x23644ef82c30b26 0x12e450a81210b06)))) (q (q (q (w 0x7fe03080dd023e 0x87c258869508a5 0x47c0ff831b024a 0x18450a84b911b2) (w 0x6c464241258242 0x7fc4ef810883ff 0x4946028aeb15fa 0x236408f805f0b06)) (q (w 0x17e0308a1501ba 0x12ac2588bf5043d 0x7fe2278161024b 0x12e4090805f08aa) (w 0x47c0308a1511b2 0x1854263405f81ba 0x376276883e80c3 0x47e0e481d50be9))) (q (q (w 0x36e42ef82110b7d 0x12ac258865e8243 0x4966f18124845f 0xdb211ac2311521) (w 0xad4072427b92f2 0x2cfa072c12b0262 0x194426942a98d72 0xade1d983ad0d16)) (q (w 0x2562161cb2b196d 0xbae28582dd9dd6 0xbb602f8a3d149a 0x2c22188cd090ff5) (w 0x19642a885c707fe 0x84c64284d30956 0x1e3c15487728637 0x2c243e088a9115e)))))) (q (q (q (q (q (w 0x1244255855107fe 0x1a5428f84d708da 0x242154c213190a 0xbc56f8ac30142) (w 0xc4434c831b0552 0x15ec34a821316be 0x2ed432889c68143 0x1a5410980a11832)) (q (w 0x3052050c57b190a 0x221444988951a3a 0x1bf440742a980be 0x1bd451e80cf03b6) (w 0x293c1548edf1b6a 0x19ec0df805f032e 0x197c117829313f6 0x16ec26b80e701c6))) (q (q (w 0x33240e483970922 0x1a5428f8ac30ff6 0x2b7c0508699190a 0x294c35d8b2a83b7) (w 0x240c488885f1226 0xa4e02f8881120e 0xaa6015802709b5 0x76c18dc1bf0122)) (q (w 0x28434c86950526 0x76e5618ade8143 0x225430a86bb181d 0x2224442889310aa) (w 0xc443b0429380be 0x2b7c34c86951586 0x2f7441e43118636 0x20643c681bb13ce)))) (q (q (q (w 0x28618880a08377 0x1a41228265046d 0x6f464884ab0aa2 0x91634c86950012) (w 0x9140df82650125 0x91635c8b2a8127 0x2b22049c0930141 0x17c52682ed0a16)) (q (w 0x1e2c3f882ea85db 0x17c18e873d0e6a 0x218c03e880e85d7 0x1bd46db82eb066a) (w 0x1544034822305da 0x6fc648846d0956 0x65c34c851f037a 0x1a541498db50012))) (q (q (w 0x11b4648406980be 0x36dc37a81bd05da 0xa4c6da806900ea 0x240cb86950a3e) (w 0x4f40dd406980be 0x217c4898e8914a6 0x239c48389031222 0x28404980691102)) (q (w 0x1a602f86990d2a 0x264a049c245196d 0xfc050c6b90d76 0x194c40041bb80be) (w 0x5fc0dd8e4d17fa 0x17c76d406980d2 0xa4e1318012848b 0x1aec49c42eb80be))))) (q (q (q (q (w 0x914175846885db 0x1a464285831646 0x332401381da80d3 0x134c24881090006) (w 0x2d7c46a83af14f2 0x1a542bd81b10426 0x24a0edc69900d2 0x378c4ba89810292)) (q (w 0x2c7c4aa8933111e 0x147c0ed85830127 0x17c03485470d2a 0x2a2c03e881e83b7) (w 0x2122188c05f1cba 0x1a218dc8f501d6 0x18444444397836e 0x17c188854e87a7))) (q (q (w 0x17c0a4850a8623 0x257c76c895687c3 0xf4c1f0895912b6 0x19642de89eb0f16) (w 0xadc26980a108da 0x10ac34a83b3075a 0x52416143ff80be 0x24cc44789750d76)) (q (w 0xffc46a827b12aa 0x1a5428f83970b06 0x76c03485490a8e 0x6dc50941db80be) (w 0x2cfa13dc90d11aa 0x160c1d684d308da 0x9ec48986bb036e 0x241c481891111aa)))) (q (q (q (w 0x1a5428f81db121a 0xf820edc0690d32 0x24a161cb55166e 0x6dc2c1409380be) (w 0x151c28f809307ff 0xade15b81ba8127 0x378c0dd440388d2 0xe5c2c1840308ba)) (q (w 0x24c0ed85490a8e 0x160a049c69500d2 0x235413d81b7056e 0x1a40ed8093121a) (w 0x322c61340698d32 0x17c1e18a490f0a 0x76e0a485548127 0x3ab44228dd11115))) (q (q (w 0x17c0498bd884f7 0xe5e3b2895a856f 0x135c3c2846d07c1 0x2b42ba80e70f22) (w 0x76a201c05f0d7a 0x24bc442892d0d7a 0xa4c41041db80be 0x36f4445814917d2)) (q (w 0x17c4b4895112ce 0xadc1498e448833 0x147c1cb805f0a3e 0x100a1cbc05f0d7a) (w 0x224c4ac898b0866 0x147c0ed8419072e 0xc1c46041db8d2a 0x9a46d980398072))))))) (q (q (q (q (q (q (w 0x68c41f881b161a 0x65c49788850342 0x100e30a8c44872f 0x1e1420182931a45) (w 0x36f444586bb17be 0x17c4b4895112ce 0x17c4da88948527 0x10cc04984028833)) (q (w 0x1af41e184190127 0x1064651895a8833 0x36b220cc05f0d7a 0x20a458682690072) (w 0x224c0d081a3109a 0x65c1cb82930832 0x153434a851f03b6 0x2f9a01cc06902fe))) (q (q (w 0x39241358b0d04e2 0x9cc40c8435056e 0x240c483854d0a3e 0x242435e86951222) (w 0x5fe34c803900d2 0x1af40bf80931225 0x242448389031222 0x1a5428f80690072)) (q (w 0x17c59540398d32 0x2be2049ccb700d3 0x1fc43018cb7062a 0x27ac4df87bd0f16) (w 0x17c30a86bb1bb2 0x1af459d417f8786 0x11842c141db80be 0xade6f1821e8527)))) (q (q (q (w 0xe5e57c8a17196d 0x225220cc05f137d 0xc2458b444d991e 0x116e02f8be088b3) (w 0x256a24ecec712d1 0x3572254c92d0866 0x12e6586825904be 0x63a25fc3c316a1)) (q (w 0x4aa260c05f1452 0x2252262c0d701fa 0xc7a263c8850866 0x66c007431f9436) (w 0xa4e0df829289f7 0x221228ac26304f5 0x1dea28dc86317d6 0x17c4c588951cb6))) (q (q (w 0x4a29fc07d0a7b 0x10d4525401380be 0x13bc636454d80be 0xe4c0fe85c68a9f) (w 0x224c25f88948727 0x5440a688a88aab 0x15360d1854c8abf 0x392a2b1c4ab1769)) (q (w 0x17c59e45658d7a 0x165665a88928b27 0xe45da85631975 0x45456688588ac7) (w 0x169e62688d4822b 0x64a0c7c05f031d 0x17c264419380be 0x15de02f85768993))))) (q (q (q (q (w 0x6422b9c05f0ae5 0x17c0c6419180be 0x65602f8194831b 0x142a286c05f0a19) (w 0x17c284450b80be 0x15d602f85748a13 0x13322b8c05f0ae1 0x17c26744cd80be)) (q (w 0x132e02f84ca899f 0x104a287c05f0a1d 0x17c20a441380be 0x104602f8410882b) (w 0x2a2a20bc05f082d 0x17c59c45ad80be 0x170e02f8b628b77 0x1d122e9c05f13d9))) (q (q (w 0x17c4e245d980be 0x17a602f86b68bbf 0x2e2a2f9c05f1009 0x17c4f5460b80be) (w 0x184e02f8b748c23 0x2e7a1d5c05f0755 0x17c5bd462580be 0x9b602f826c8c57)) (q (w 0x2ee2318c05f1825 0x17c105463d80be 0x194602f87968417 0x2eaa32ec05f1781) (w 0x17c4e5467b80be 0x16de02f85b68cff 0x188a345c05f13ad 0x17c4ed462380be)))) (q (q (q (w 0x1ade02f8bdc8d6b 0x2e4a36cc05f1855 0x17c6ca46df80be 0x1c8e02f8b9c8dc7) (w 0x37a2393c05f1bb9 0x17c705473580be 0x17ee02f85fa8e77 0x389239ec05f1829)) (q (w 0x17c25e474580be 0x1d8602f8e66897b 0x2df23b2c05f0f55 0x17c738477980be) (w 0x1e1602f8ee28ef7 0x3c9a240c05f0901 0x17c792478980be 0x1e5e02f8ede8f1b))) (q (q (w 0x2db23d2c05f1e35 0x17c61047a780be 0xd6e02f835a8f57 0xfa3d7c05f1719) (w 0x17c2f7403f80be 0x1ee602f8eba8bdf 0x39723e4c05f145d 0x17c17c47d180be)) (q (w 0x17e02f82ae85f3 0x1842157c0271819 0x1a452947d9972e 0x1f7613288e280d3) (w 0x25723e4c0ed0f91 0x1fae09e87e58d3e 0x32522b1cb050ac5 0x1dfc26647f58606)))))) (q (q (q (q (q (w 0x373c0c5887e8fef 0xa2e1458eb68317 0x133a3fcca2d099d 0x2c142be47fd86ee) (w 0x1bd4526850a9003 0x24b423a851a9007 0x156c4a4451b9256 0x2d546e5455b8786)) (q (w 0x1aec73e4805831e 0x206e18483031017 0x252c23a8de11785 0x256c439889511f6) (w 0x1f40c948598d76 0x24e429f895a90f7 0x1aec43988951056 0x1aec42c89908a7f))) (q (q (w 0x1a640db81970d3e 0xaa41b04859848a 0x22ae48c84149153 0x1d422d3c5410b4d) (w 0x22e646684f109ee 0x1a3a462cbc911c5 0x18d217ac2f519ba 0x1e443e2857507e6)) (q (w 0x148c2ba48d98872 0x29e42f848dd885a 0x23b609d819091bf 0x104c6f7804f0da1) (w 0x2dc3a349198aea 0x283c2b840b78942 0x24ae36084e70c22 0x2f3a4ccc26311c5)))) (q (q (q (w 0x6024cdc3070602 0x279c2f440a5814a 0x238a4d0c195133f 0x30b401f49a584be) (w 0x20b40cf88969357 0x238a4ccc8511332 0x66c46249b184b2 0x26945e7834510ea)) (q (w 0x225c0cb83510492 0x23144d8899a918b 0x28f430548c59332 0x26965288f2a9333) (w 0x2a6a4d8c36f1535 0x11d42c949b58062 0x1fe63fc81949373 0x1ada130c2610025))) (q (q (w 0x11d428749bd966e 0x270659b850e937f 0x8e4001808b1a29 0x7ec0094237846e) (w 0x271e12b8012938b 0x132a4e4c08b0025 0x1e2c65b49cb945a 0x90c120831c939b)) (q (w 0x104c5288bf8939f 0x5244e089f693af 0x276e23a850a93b3 0x133a4f5ca910025) (w 0x201448349ed88ea 0x10643e247978f2e 0xdd42d748058c6e 0x27be07c862a86eb))))) (q (q (q (q (w 0x27ce1e68cff0455 0x1ab24fac77f099d 0x156c20949999332 0x26b64d6860a8ab7) (w 0x14a42878e831cc9 0xde41b88a4d0a56 0xf0c3f0860b167e 0x16842cd862286e3)) (q (w 0x70c0e3860493f7 0x27ec1a9837093ff 0x1eec4ff84750fc2 0x2e21a9c3c30c16) (w 0x103c26740b9836e 0x1ada1b8c50f032a 0x67c420440f827a 0x1a744828e1f13ee))) (q (q (w 0x104c1e189490026 0x184a4fdc07d086e 0x387c46949ff9632 0x21940cd88869403) (w 0x281e6f6881d1402 0x281c420819f110d 0x15fa420cded103a 0x15ca503ca1311aa)) (q (w 0xf0c2a64a098a4a 0xefe15983be8a9b 0x184a346c3030d19 0x1aec4cc4a0d8f7a) (w 0x7d477249998c2a 0x2856222857483eb 0x1a2a50bc69d0751 0x149c2864a2586de)))) (q (q (q (w 0x28b60fe8e429453 0x6dc12c8e1b0619 0x25044328e1f04c6 0x2bb428f85250a5a) (w 0x25344a488d3129e 0x10643f8869f127e 0xea434c86bb142e 0x6dc12c8e2a861b)) (q (w 0x1494296894110ca 0xc0c70e4a2f84be 0x28bc3c286610f26 0x1f1430a830d04be) (w 0x1a7c35d8419127e 0x285c4a483a911a6 0x35ec1d4830f0e5e 0xea60d88a06861b))) (q (q (w 0x234a397c7670c21 0x278c213430d861a 0x27fa4f1c5c111a7 0x3d46bc49ff8786) (w 0x116a50bc1910326 0x1ae444c4a2f8a4a 0x290e1e1850e946b 0x23ac47c8a4788ea)) (q (w 0x291c44b4a4b91de 0x291e44288891126 0x21fc40b8e8d10b9 0x29460cb81bf036e) (w 0x4a1e5c3e70795 0x13943a84a5d9c86 0x1f44eb4a6189be 0x63c374811a93af))))))))) (q (q (q (q (q (q (q (q (w 0x2be23f80b3015e 0x3a1208dc72f0fd1 0x7ba23fc351042e 0x1ba627485771476) (w 0x1fa635e853708b5 0x1842514c13f1451 0x28ee1bb87f78fee 0x2902532c6630dbd)) (q (w 0x2382220c43b0882 0x1012533c82b04c6 0x216454889130446 0xe144a580a1185a) (w 0x21cc1c383af0712 0xe160de884f036e 0x21640c587991225 0x2844ad8bfd024a))) (q (q (w 0xe141b68b050962 0x22544bc851f07ee 0x4961dd81bd032e 0x2d3c1c2c69f1cb5) (w 0x15f2202c8950713 0x24e42128427024a 0x6fc415807d11c2 0x1d421588950b06)) (q (w 0x25a42158582824b 0x354250816c8963 0x274c01a809a8943 0x5b419b833901aa) (w 0x1a7c489403582e2 0x23864ad83350137 0x65c535c50d02e2 0x26a536c1b710e6)))) (q (q (q (w 0x256c34d898b044e 0x225409c8a6d0a5a 0x20ac0db887300d6 0x1bbc5268053037e) (w 0x4e403581910dea 0x20ac44a8197024a 0x12c40db8873037e 0xe74534405392d2)) (q (w 0x138c08c4a698746 0x23840b74a6d81da 0x21cc29c80d50a1a 0x1bbc0de884f036e) (w 0x65c0c886f5149a 0x2612470c895024a 0x3442f286d106f6 0xb7c58281190d22))) (q (q (w 0xd401b895b0132 0x136c28f80e70a1a 0x22fc4a584fd0afa 0x6fc415842b12f2) (w 0x6f442781b710e6 0x293437780530cfa 0x1b9c37b86eb0dea 0x1e0c3a881910df2)) (q (w 0x111c5f6836f06be 0x28447086ff0eda 0x22540cb8977124a 0x29c64b481250962) (w 0x1a444ad85e51001 0x45c25d82df17d6 0x45e07689790232 0x2640b686a302d5))))) (q (q (q (q (w 0x19ec36280d1022e 0x101c5f68a7106f2 0x1bfc520876d088e 0x10ac4bb88bf124a) (w 0x6dc43981bf1056 0x1bbc02981bd109e 0x1bdc37586f5149a 0x65c0c886f91422)) (q (w 0x2844708895024a 0x256a029c9690962 0x15f428f8b050a1a 0x293421589790736) (w 0x29aa08bc1910dea 0x45c02983ed07e2 0x64437a86ef149a 0x21cc44a8197024a))) (q (q (w 0x14e4b484b1036e 0x1d2401980d514d9 0x45e3b5876f0d8a 0x5ae19b83390d99) (w 0x6dc44a838900a5 0x1012029c9690962 0xde64b484b1036e 0x26421f8c0ed0ff1)) (q (w 0x140434b83cf0b12 0x24e420485af190a 0xeec2e485ed0cde 0x3212202c98507ce) (w 0x101225dc3630c52 0x14c0db84bb0bca 0xde40c886f70f52 0x12c444a8125032e)))) (q (q (q (w 0x25a4050842b0afa 0x17dc400853e880b 0x1ecc3d085dd0b1a 0x1f2427186ff0e96) (w 0x25a44bc8977124a 0x158c2be44bb912a 0x18fc25d894b0bdb 0x261433e896912f2)) (q (w 0x1ecc2c485dc8977 0x138c23a86ff079e 0x252c07687c90ff2 0x102425d89910bda) (w 0x25dc49284070862 0x20ac0db842b12f2 0x19f40de884f037e 0x1ea402983e70142))) (q (q (w 0x65c1bc81910dee 0x25a42588895024a 0x2faa1e7c985080a 0x29a4223811708ee) (w 0x127c04c8118822f 0x5aa25dc0d50942 0x82406886b31d22 0x16bc01b81190bf2)) (q (w 0xe941d183a70b66 0xdbc07384bb1582 0x11b431f84d309ae 0x147c330850b02b6) (w 0x45c4a5857d043e 0x26141e783cb079a 0x25e44bb88bf124a 0x21cc0df882b0856)))))) (q (q (q (q (q (w 0x2840de884f036e 0x2934377805307ce 0x1ea437586f5147a 0x65c1bc81910dee) (w 0x25a42588895024a 0x288c4a540d1880a 0x10ac2188a691272 0x288c08b894a874f)) (q (w 0x22fc49289390796 0x6fc415842b12ee 0x6f442781b710e6 0x293402983e70776) (w 0x64437b86eb0dea 0x2254092819706f2 0x45e06889690962 0x844c885911ce5))) (q (q (w 0x11d429e80110066 0x25dc45f850116b6 0x252c076840710e6 0x20044ad43cd912a) (w 0x252c07687f9079a 0x64437b896912f2 0x34c4e943cd912a 0xdc08c806d0412)) (q (w 0xd7c3c184fd006a 0x11cc07480330042 0xe428589910c0e 0x15f428f8b0512b6) (w 0x101c20483cd096e 0x101406883a7022e 0x25e44bb88bf124a 0x21cc0df882b0856)))) (q (q (q (w 0x19f40de884f036e 0x14c1f383bb0142 0x1bac37a8a4d0dde 0x64437c86e70dee) (w 0x2254092819706f2 0x14fa010c9690962 0xcd4489869d0d3e 0x35429c840702de)) (q (w 0x24941d38749088e 0x21cc0df882b12ee 0xeec0de884f036e 0x1bd4377805307ce) (w 0x4940cb83790322 0x1d744b484b1112a 0x3212019c75b0ed6 0x252c2be85ed0d3e))) (q (q (w 0x26419a8a6d1226 0x35429c816d02de 0x249420384310e92 0x21cc215897912ee) (w 0x1bdc37586f50dde 0x5aa01ac1250322 0x17e405786b30412 0x18fc4ad858d0a16)) (q (w 0x147c0ad8b050cc2 0x16cc2d7857d043e 0xe941d1839d14d2 0xd4223839b06ba) (w 0x1c843b58033130a 0x22fc3ae875b0e26 0x20ac215897912ee 0x213c0db8873037e))))) (q (q (q (q (w 0x14c1f380a1037a 0x1ea437a8a3d149a 0x65c1bc81910dee 0x25a42588895024a) (w 0x256c1e4898a8067 0xe6c0ad8b050d2a 0x147c0b680d51582 0x25e44bb89250afa)) (q (w 0xf9c05081bd109e 0xde40c886f50dde 0x1ac44a8125032e 0x8441581b710e6) (w 0x12c40df842b0066 0x262a01ac05312d2 0xf141e3895b0d36 0x840298035006f))) (q (q (w 0xdbc1f840358066 0x288c25084211296 0xe9c01b89391582 0xcc010806b006a) (w 0xde40c886f50dde 0x213c02983bb07ce 0x6f444a882b10e6 0x12c40cb81bf036e)) (q (w 0x10ac4bb8925024a 0xf0c4eb402192d2 0x20ac4c589391c8a 0x39f417882d88067) (w 0x7cc4bc82591ac2 0x5340a88752806b 0x14e1278d86806f 0xacc10b82491cf9)))) (q (q (q (w 0xd45eb81ba80d7 0xbc417b8e7c806b 0xdc02e8d4a80db 0xd2c03582af0656) (w 0xb4416989790d3e 0x1b411681e1006a 0x17cc3d48aee806f 0x1d4a035c3770b12)) (q (w 0x39f2036c105020e 0x7cc34780530576 0xd4071875305ae 0x14e01b81bb04b2) (w 0xb416b828717a9 0xd44bc8053000a 0x25e45ea4053806e 0xb5c14380530012))) (q (q (w 0xdbc52c4099806e 0x1ea452985b51272 0x2be37a86f7149a 0x1f449c899d08a5) (w 0x20ac2c480af031a 0x4d4032819712b6 0x21cc12982631316 0xcac3ca89910d3e)) (q (w 0x19dc33983430d3a 0x9643478e7d067a 0xb540fd81f3130a 0x8c444a809903d2) (w 0x39c01b81bb00a6 0x16c201ac979006a 0x16242f987a91626 0x16c42e48628806f))))))) (q (q (q (q (q (q (w 0x21cc3d286f70f52 0x159471081b7109e 0xaec0738795006e 0x1a3c33b878105b2) (w 0x244c0dd82fb1dae 0x26144c88589006a 0x262c01a86a103d2 0x14e2968870806f)) (q (w 0x222204cca0d0c09 0x2be08784cd1cc6 0x23f444b88c507d5 0x256c0a4891281a3) (w 0x35613e862481a7 0x48a074cf210f29 0x9f439381059436 0x45e35d8610820f))) (q (q (w 0x4662668a271b41 0x5243cc83f90ab1 0x5ae1228990824b 0x1c5c115416d8d76) (w 0x25ac0de885082df 0xace07587d0831b 0x170a052c0a70149 0xd8c33c40a7933e)) (q (w 0x1cf2169c6910be2 0x182426542f78866 0xd7653f89648697 0x25ac4a0806b12cd) (w 0xde65ea8d0080d7 0xb445468bd50025 0x27b2147c28f050e 0x342c4b442d186ee)))) (q (q (q (w 0xf1e2568498874f 0x32f444543c98d1e 0x39146918968879b 0xfc6315888a879f) (w 0xfe617e85eb0d21 0xfe416d8d910f01 0xa1c148881305fa 0x39c2d64287851e)) (q (w 0xbf64d785f28523 0x27da1fcc6631c79 0xee46d74405933e 0x184c2f987cb0fae) (w 0x1026292854c8773 0x1052218c5250979 0x29d44754447886e 0x13a407784cc8943))) (q (q (w 0x114c6028ba2895b 0xb40fd82531356 0x9645f344b1807e 0x9640f98d608977) (w 0x1e0227ec2db05b2 0xb6434785430ca6 0x142e01f82fb05b6 0x24dc4978e450e79)) (q (w 0xc44431869b036e 0x65c49c89030b86 0x98c44286110db6 0x1a3c6d982bb0f2a) (w 0x39c01f82fb03e6 0x2f5229cc2590a16 0xbec546853d85ea 0x14e401f8cc50186))))) (q (q (q (q (w 0x2e8c4d545398a16 0x12c4774866e8a7f 0x19dc29f8d8d1356 0x1a3c12782531dae) (w 0x2a3401682d503f6 0x14fe12f803f05f6 0xbec29f82f519d1 0x19cc69b453f807e)) (q (w 0xa2c662868f04a6 0x14e412f82590a7e 0xbec546867d0a16 0xfd4213428b807e) (w 0x4142e143f58852 0x142e32b803e820b 0x3832145c28b0025 0xa2c1768565037e))) (q (q (w 0x14fe12f80128a73 0x4a2a6c0a10515 0x2e8c616455984b2 0xf5c127825300da) (w 0xac433982d9006e 0xbec34781fb03f2 0x9dc073810480db 0xf5e17d8cc505b6)) (q (w 0x22541eb806d04e9 0x20ac05c8873034a 0x156473e8693109e 0xa2c49c89130aca) (w 0x1aec2a6853f0a72 0x38c41a8406d8516 0x295401f41a585e2 0x18ac4f887228517)))) (q (q (q (w 0x1b6122806c85e3 0xbec7678eab05a5 0x185429286de85a7 0xfc42588937125a) (w 0x93c34f832b026a 0x359419e8a450cee 0x7cc34781f90cc2 0x13f414380e705ae)) (q (w 0x4c01a869d04b2 0xbec54680e9032e 0xa1e036828b0aca 0xf240858cfb08a5) (w 0x19dc127869f1b0e 0x7ec6b2833d148a 0xb5c0f9868f03f2 0x1a4c12c84fd051e))) (q (q (w 0x6ec145c2fb151a 0xb6a036c28700da 0xbec0ddccc5051e 0x1b60368012850f) (w 0x1b2109c4550425 0x2c04449406d848a 0x8c4009428f912a 0x12c6273857287e3)) (q (w 0x1e9a27ec08d0025 0xbcc59a45398d7a 0x15363618a1485e7 0x23622c8c6bd1411) (w 0x378c58545b38d86 0x17e61b186708bd7 0x1e12302c2ed1d65 0x1af43d746078d76)))))) (q (q (q (q (q (w 0x2de1ab80b68c13 0x11e2057c4b7015d 0x23d4250447986ae 0x114e6f184528943) (w 0x100a0adcde302b5 0x1b040bc44038d76 0xee636083b882f3 0x282329c6bd1231)) (q (w 0xdac2fc40a19036 0x19be35c8a648bf3 0xee2338c6c30f71 0x339467e43b98cfa) (w 0x1ff2339c9371306 0x1d454d467981f2 0x2c340d7847e8cf7 0x112e199844a8d47))) (q (q (w 0x20ba359ca4f007d 0x3c8c49f46b98d72 0x2f8a2adc55b082a 0x219a360cdd300fa) (w 0x27ec3c446c38336 0x252c4828841110e 0x255a375c93f103a 0x24fc40f895b1e56)) (q (w 0x3adc6b182d68dff 0x1acc17d867d1166 0x1c4e15d868e85af 0x4a38bc795143e) (w 0xe140c84721806a 0x20ac03e81970332 0xe1644a806d037e 0x1aec44a81650711)))) (q (q (q (w 0x27431e8ab28713 0x7ec1408985013e 0xa6c37d827502da 0x22fc4bb892505ae) (w 0x8443738693109e 0x244c091819707ae 0xbec37a87370e42 0x5941c286f91422)) (q (w 0x22540df882b00fa 0x159435e802100da 0x262a04ec6b30d76 0x26142d885fd0d2a) (w 0x1acc17d81fb113a 0x1af4010806d0826 0x2740f0801303d2 0xf5c18e86910b92))) (q (q (w 0xe243908913066a 0x1be439b87a91422 0x1f41c286f50dee 0x15940df88951056) (w 0x1acc17d806d032e 0x1c5a04ec6bb02ca 0xbec0b2809d01d2 0x1aec439409d8d66)) (q (w 0x14fc59382d6813f 0x159404f81b70172 0x27635982fb013a 0xbec124871305ad) (w 0x2e629f86b30f2a 0xbec34883b31b09 0x156416b40e98d66 0xbec3488a450436))))) (q (q (q (q (w 0x343c02f41658d66 0x7a436d89d501ce 0xbd4308861305b2 0x1b404e8ed70562) (w 0xbec34885c917fa 0x6dc0cb81650d66 0xa44285405f8172 0x6dc0cb8e0902cb)) (q (w 0x65c036807d0dfa 0x9d619a82f08437 0xbec10d880f0276 0x65c0df81b700be) (w 0x86e359809d0172 0x17b467185131909 0x22cc10d88870afa 0xbec34884070cfa))) (q (q (w 0x2e40db80e900be 0x59202fc06d0d66 0x3a605c8197013a 0x373448289a510f5) (w 0x243c440807d01d2 0x1a4c036805f1032 0x2e40df81970d66 0x22545a7827480bf)) (q (w 0xbec02f88731226 0x6dc0cb809d0d66 0x27141eb405f8172 0x21cc489889501d3) (w 0x2e40db81970d66 0x9b4690416580be 0x182c3f88737149a 0x27434a88970832)))) (q (q (q (w 0x224a10dc1b710aa 0x10dc05c821b0e7a 0x150a0b2c06d02ca 0x1acc17d821b8522) (w 0x2740b2807d0026 0x1b402f80b9032e 0x1f410d801282cb 0x1acc17d81651102)) (q (w 0x17c05c8197013a 0x1834561416580da 0x346a10dc2af0b8e 0x594407881901d2) (w 0x65c359856700be 0x17e05c81b7037e 0xbec02f89c50375 0xa2c16940b98d66))) (q (q (w 0x17e05c805f0d66 0xbc10d40b99a02 0x150c14380e30052 0x1acc17d81fb1b1e) (w 0xbec17a8ed68053 0x1acc14380b90052 0x19f44598bd281d3 0x2e40748a4505f6)) (q (w 0xb6c0618e550d66 0x30e35982fb198a 0xb5a074c6150ca1 0x7cc3598a4504b2) (w 0x25220b2c0b90186 0xdc44a421b8ce6 0x30c05c802902ca 0x391439e821a806f)))))))) (q (q (q (q (q (q (w 0x1ac4b2421b880e 0x363417980370436 0x39c0cb82630392 0x1e0415d82d90f2a) (w 0x1b404e8165113a 0x17c01482fb0d1e 0x2e406181f90d66 0x25442ae888a806f)) (q (w 0x1ae0cb88211212 0xc440b2ccbd08b5 0x241437489068437 0xbcc10d883d122a) (w 0x39140cb80e71b1a 0x1e0416c879500d6 0xaec131809d0d36 0xdc34a869d1dae))) (q (q (w 0x17c01480c30d1e 0x101c05c86b305f6 0xc443a1406b80da 0x101c04e806b114a) (w 0x39c34d81f900da 0x1e540cb878105b2 0x1a7476b82bb04c6 0x30c34780370d2a)) (q (w 0x2e435982fb0052 0xde3978f2a8053 0x16b407388df1a55 0x1acc17d8ed703ba) (w 0x5244eb406b813a 0x1a5c20389511b7a 0x2504035869512ce 0x348c445807d006e)))) (q (q (q (w 0x25a4410890912ca 0x1b4203805f013a 0x77634b806a8187 0x212a0fcc06d00fa) (w 0x3b5c58685ad01da 0x251c04e86b305f6 0x86c5228d388437 0x340435980e910de)) (q (w 0x1bec44e427580be 0x2ff416c82db0562 0x219450082590216 0x7e413a803701d2) (w 0x2400186b305f6 0x34042038e450052 0x1f402f809d0186 0x7744a4410b80da))) (q (q (w 0x2740858983006e 0x42e34d806d00fa 0x1b6c10d85610dd5 0x184c30887891422) (w 0x30c722809d00d6 0x156a0fcc06d080e 0x39c32b421b8e5e 0x1b43b489e710f6)) (q (w 0x195c35942758d66 0x1a442e48c1a8503 0x1f2c3c8854d1cfe 0x39c0c986f91346) (w 0x7e434a821b0502 0x391435982fb0216 0x1f404e80c3080e 0x1a54019410b80da))))) (q (q (q (q (w 0x101c0fc895b01a6 0x42c036807d0186 0x252c77f861283f3 0x42c0fc81dd130a) (w 0x1b42038e4500fa 0x16da085c09d0186 0x20a40eec6b304aa 0x30c03684071c8a)) (q (w 0x20720fcc69b1056 0x2b425e80e70502 0x42c0fc881f1cb2 0x30c03684071c8a) (w 0x2740b240ad813a 0x42c0ee8cc28217 0x30c72280ad112a 0x241a056c06d080e))) (q (q (w 0x1a5c2b689110786 0x241403582750d2a 0x244c04e80c3006e 0x1b440c807d121e) (w 0x2f32035c0ad1102 0x17246f28d23093a 0xd0c34f8a930d22 0x96434e81f305ae)) (q (w 0xa405c8231006a 0x198402f806d080e 0xbec03581bb0d1e 0x98c05c40358d66) (w 0xaec69b4035806a 0x22cc3478b8504a6 0xde2035c0030cfa 0x1e540358cc5034a)))) (q (q (q (w 0x19f44598035032e 0x2402f86b305f6 0x14f405c40358052 0xbec33e88b3198a) (w 0xa601480090d66 0xd401481fb1a01 0x2112014c24500be 0x23ba01ace9b0476)) (q (w 0x60202fc84301d6 0x15e0b1815f00ae 0x4bc09681b90079 0x1b617485de80d7) (w 0x221449681491205 0x2b60a48a42813b 0x2e600280090121 0x27fa061c3cd08b5))) (q (q (w 0x25444978967093a 0x127c636410b8aca 0x22446bb8898825f 0x58e6e3876482bf) (w 0x222a0b2c2fd02bd 0x11b45f540c38186 0x69607e80cc8303 0x132202bc05702f9)) (q (w 0x10cc73c41bb86ee 0x1c620eec6370c66 0x133a0f9c27b161a 0x24e20fcc2cf144e) (w 0x3e444841fb9d3a 0x7a44e3421b91ee 0x956014830c8477 0x86a13ac4331225)))))) (q (q (q (q (w 0x132c2648ae318ea 0x37ba140c4c91b32 0xa1e2b98577085e 0x12ac0b089211445) (w 0x17ea145c38d17ea 0x182c0b187f1149a 0x36020b1cdc70832 0x1aec20c87f110fa)) (q (w 0x1a541228895089a 0x223c46a88550a3e 0xf4c32084be8523 0x224c35d8889110a) (w 0xc341be8c90855f 0x133a158c46d08ea 0x221c0c585b71752 0xb4e2f58bf50b92))) (q (q (w 0x12ac24c837d0925 0xac428483bb05a6 0x1eec3bf8ca9055e 0x18443308ab7149a) (w 0x147c44986070c16 0xa4444b8b051112 0x223c44a86bb0052 0x5845118492855f)) (q (w 0xac658284ab0626 0x35fa08ac27d0229 0x225c3058a4d04da 0x2c1444484190fe2) (w 0x225435d85e90dba 0x235442a829105a7 0x33ba157c2af111e 0x91415742d7867a)))) (q (q (q (w 0x9140b28894855f 0x2264157883305d2 0x21fc44b8ab7146a 0x1a0c16f8bb282cb) (w 0x106437187e3065a 0x33ba16dc8970b96 0xb6c44a82d71c42 0x21fc08a888102ca)) (q (w 0x215458288890a3e 0x2264157889111aa 0x225c4478ab7146a 0xb4c42a41658052) (w 0x87a169c88f11aa 0xb4c44986070cc2 0xabc447851f112a 0xa440b2c24502ca))) (q (q (w 0xa4627d8758843f 0x217440b8e8911f1 0xf1c64842af91f6 0x95c01583950172) (w 0x32344a6402b8b8e 0xb4e1e184128173 0x36ca16bc3771ae5 0x371c42f42db8d82)) (w 0x36d476942f1827a 0x5e7 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,174),(13,1324114368224616471),(16,1080934836585889873),(17,900812294585450633),(20,183),(21,22381942526256935288297499281702856898083088957584),(25,39881586467469552325583787078661169178),(26,1008892088638775327),(27,38689795655747387625971726),(28,1094496220117393614),(31,16644497536),(33,247617326743437667335059791901),(41,1053928081825964123),(43,544759510679549847462585991314),(44,6936745975222539288715),(47,8043600154838469697559),(48,70726329902555008782991400),(52,4722848418062854774813),(53,60453080139239443955613830),(54,4722911482202137485337),(56,6383294111765882896523),(57,544755279439118145865691332752),(61,7627077366491404415415201427030088),(67,968388282986668167),(71,1121529362954780832),(73,4722848418613416288282),(74,117659959230615),(76,576519582752784426),(77,131956093091898),(78,981897980947316763),(79,131951865372700),(80,131953811882113),(82,8117508748118953459857),(83,4722632212841926729750),(84,62871558931738411075223692),(86,104576031409769848825667615),(87,103371201177185291808202822),(91,2028471242300489109506482273075206),(92,8929206032955710783574),(97,8265123200114759041054),(103,69289822828910869462288994706491940890),(104,10552627581334896435214),(105,8855419042361449373723),(106,4722884429266077171738),(110,7600743172038122463310),(113,98416425255046),(114,64078972100324597892792456),(116,34156102444238196309229597),(127,74962330121229603585056975),(129,75264561576121164908560528),(130,2176940998273362272278),(131,4243016879569862107161),(133,72544183262030423676157994),(134,13577312604388663763017),(135,12618090910408166268998),(138,4464630029826598035485),(139,3506289),(140,284752808613717738307371589654),(141,38689574294820702671994959),(142,837769598262837394),(143,74962256293718157952106630),(144,9187564043226314096814),(145,1414162721943052317),(146,34397790624978191144923723938559942678),(151,282280555386464868729455443986),(165,1825580289944514897476308764278790),(170,707150362641645626),(173,9187568551774012547272),(175,931005871429500872170928537630),(176,1026944424327389391),(177,47152829813389151229673531),(178,1089994819714482206),(181,16241279088),(182,16241401970),(183,1819512526527094794),(188,911196413096941571446686933089),(191,4169446096402129739835),(192,1558361475654082589),(197,117659959230487),(198,1089959628160892952),(199,1288047087694594070),(200,1288047087694594062),(201,1288047087694561294),(202,1288046537603203086),(204,86447051553013548121456719),(210,64987511238522682488291475),(211,487301631484064890391735115939970007236679),(212,85772108693537),(221,12618036865563303231567),(228,91819019944070),(229,94018043199622),(230,68917073739273562312286415),(231,124804368777350),(233,14905419600110310195234),(234,92918531571846),(235,95117554827398),(236,99515601338502),(237,53332488683552),(238,911196413097220798471874609249),(243,194621209362531),(247,12618090910408166268950),(248,1324114368224616454),(249,123157450194977),(250,127008761045161),(251,9150593984536695742522),(252,26297162157928486757777430),(253,8855473096552094556231),(255,616566683526024983688425119951),(256,69823804979453883109982342),(257,74962293200719307437859016),(258,1035927981128999046),(259,1035927981531652230),(261,1504253408134668358),(265,132506520920271),(266,8633913992243559088167),(269,1035927976699158551),(271,123709890822174),(276,1342104577746755594),(277,1342130966025822218),(279,1094498969097773234),(282,69520134529876093897367686),(283,70730646913613845308473515),(284,1053944578930204810),(285,11409670183),(290,241),(293,13909362977973501091862),(298,1753174),(304,1974441),(310,940939013525417476616874319901),(314,8855274878243026100282),(317,123155504037921),(320,103371644007166285533864018),(321,11289668611578937106450),(322,282270278373146871828672757766),(323,8276094666766854454064430677770272),(324,119857236893723),(325,69823878811473873018151051),(327,1657456619971805214),(328,47153494062834282639138847),(329,15101141137),(330,1089973376620331187),(331,1089971177462849682),(332,7674777890850203615367),(340,14429577351),(343,4868357715826667284900997350473759),(344,599232802892935526923925840072),(345,38688983800832165461352473),(347,1121530463741853896),(353,27808651527885493341773846),(354,127008761258150),(360,103367400792108542871592982),(361,12322906976431257542670),(363,886401642377635721902182555727),(365,7600869300870537412623),(366,114856808354507317928738876),(373,145),(374,131955220815950),(376,837755298705039387),(377,981886983817388059),(379,62129588412495),(380,12987016787981636984849),(382,3088512),(390,14362787926),(392,4422075381112613579960434238414870),(393,1026942225236975816),(397,1031424380426772503),(399,1292565532004139034),(420,837768498012889146),(421,35063091916325800731099158),(425,38689869460740280534294559),(429,576527279736946744),(430,8634112177563386011744),(431,14794739153262386675778),(432,1040449725315235974),(440,57496048109911269118111202800784588822),(442,13208337187768711700553),(446,127008023109779),(447,12027664488512367419398),(448,12027736546106405347334),(449,13208413748962376736809),(456,1040455772629491847),(457,1040455773166362759),(459,34156102421726246828736538),(467,8855446079355061403737),(468,1085492869622636697),(469,8296332496021207130562548075782162),(475,1049431081818857606),(476,599235523197413064384982032434),(478,2028466291749516073564784185065478),(479,136904768463029),(483,1103514964244193426),(484,9187568539678109270162),(485,12175256457150223441930),(487,1080987069696835665),(492,1058466322915647686),(496,12765561280206010277919),(501,10551929453568162258958),(504,12550758539),(506,113813212414094),(508,13651135613328006242354),(511,15101198493),(512,1013430876196044941),(513,226506979500112),(514,4722776342873476685838),(516,38689574267799104370499601),(519,10551947467966604615705),(520,1504246261309063238),(521,1504246261309063182),(522,1504246261309030414),(523,1504245711217672206),(524,3383424),(536,38689205305893832049819679),(544,117269494288329120636485649),(547,12322933991431280402446),(549,14020102020550418194477),(550,131957099700254),(552,1085496166949920910),(553,9187568551774012473544),(556,2039977),(557,576514084792041504),(558,1026944424327389329),(561,247614002861602096447494873094),(562,16712007849),(565,72543814313632103021019278),(572,2332724718724998253256490438705158),(574,12470404365078758055954),(575,1026924081214480544),(576,2170443156859309796560849583915022),(580,299616854756740847033538379810),(590,1080992568462647392),(592,8301989696356596957238),(595,517250467801930458530140274575428035346498),(596,8855419053355559501905),(598,12618009843414642122777),(600,106390195037559124419862560),(604,124806315090073),(605,837768498482839610),(607,13355951674954057736271),(608,16926990787607296603275286),(610,7932820613957418115208),(611,1080977166776803358),(612,1540279456911474758),(613,1540279456911474710),(614,1540279456911376406),(615,1540278906820018198),(618,986406529182908563),(638,13892706439),(639,2434136767347830231678982132613144),(644,1558296054712647754),(646,1558296054712582170),(647,1558295504352788506),(650,123157047607329),(653,104580127140965141401460814),(664,123314123386407213708361757),(666,32342123337914710390710286),(668,1585320401054203933),(669,1080949682677350433),(671,169),(674,1026942225773822109),(678,12987016787981905428497),(679,20106885878558996460207921833785753618),(681,63778184716348),(682,109416642166175515877695518),(683,12987052816778924777545),(684,173),(685,827014676889565655717609332750),(687,7600900817820719300686),(688,12322888959833724805134),(689,69521647356570215724466376),(690,16107962497),(692,788210208669253766),(695,1040449725315375251),(696,12987084341976316444752),(697,12987084341976316444704),(698,12987084341976316379168),(699,12987084341976047943712),(700,7933036814229268979851),(709,194620672491619),(710,194621209395299),(711,16242262243),(712,1585320401255989280),(713,576511335945879578),(714,1053962164874338334),(715,10551929453568162258970),(723,73148535509391543813988509),(726,576478346570022926),(729,1855545175393804320),(731,62129588469840),(733,66528171720760),(737,10551803340134145040406),(745,576491542320398358),(748,4722911466257004249113),(749,13282196222757367775272),(750,7302553858654636807934968194465862),(752,1085496168560730313),(753,15200693644017212915800),(755,16711999657),(756,3539072),(757,136905439903965),(759,846824135369716858559388114966),(760,1080992019110232232),(761,3440768),(762,9150666051479267508390),(764,1121529913986040021),(765,7708172342584394489531290641326106),(770,114856808354500720858873916),(771,63779258589276),(772,53332219789341),(773,3408000),(776,3506304),(777,3473536),(785,576524531696156754),(786,576493191252230170),(787,1338782651207984607975840436797446),(788,136904768708820),(789,576478346570055702),(792,4722852921662146830365),(796,104580717400684026562592794),(802,108203104070562660382826534),(807,13208332681419164295238),(809,263428181048173232907537324904113444965298153034203142),(810,70730204196260227071967433),(813,203417369329699),(814,846849518089030855946956030024),(818,114363101986891),(819,549957784193497929607120731413282958934050),(821,111829881547431942942285874),(822,109412029908202684592807978),(823,66528171884636),(824,508960090113040416),(826,133605092925590),(828,103366957998188231465033759),(829,8634058125027579084815),(831,576514084523606048),(836,72544220182532472010277034),(837,4722884455657577693222),(838,136905507012789),(849,1026924080610386073),(857,2031799),(858,544999334170386520),(859,10551785325185745502233),(860,136349106577424),(864,6641602578039987363855),(865,8043483027159472398353),(866,14351864145614343323654),(867,8486466158039661658246),(868,14499438098204019736582),(869,14647012050793696149510),(870,14315123789751604543522),(871,14942159955973048975366),(872,15089733908562725388294),(873,15089887040847405711394),(874,56220437682920203387068467),(875,3449143),(876,827014676003959742973000204302),(877,3514655),(878,3547451),(879,70376529690716),(880,123707407638685),(881,66528171753532),(886,26296202859679909463449626),(887,3416349),(888,851279846114009238),(889,15101296797),(894,4722722284834474115089),(895,6774919088359793276237139554197518),(896,297135834677144667480610062360),(897,3187043),(898,3187015),(899,30225285546889652440727562),(900,1040455773166624934),(902,916177787583101432530488442964),(904,3350823),(908,123155772473377),(909,3186995),(910,1103514961828012178),(911,1117012562409168989),(913,576493741612089370),(915,10551803352778528759833),(916,13651113095330943262802),(918,3547447),(919,2744448),(921,3350841),(922,62129588264977),(923,3416379),(924,8043428996612623147089),(925,62129588420650),(926,7584178256),(927,1711434386572542012),(928,3350845),(929,80273610948638),(930,4722803382066648186909),(931,2028448957264014187361744988487686),(932,14647165200672710262850),(933,14942313105852063088706),(934,1035908187906162790),(935,1089951383434608754),(936,15052993570294320398402),(937,1080944184179867760),(940,702641815480746012),(944,4722803382066446860314),(945,557128634464950065476003823750),(946,576493741612023834),(947,3514703),(952,3187027),(953,1116972981198831736),(956,4722722284834474082321),(957,4722884429816101527578),(958,2596433184796295188168745448374294),(959,3514711),(960,75264561576132708304052391),(963,111611974123661),(965,3514715),(966,846820508149126327687409426454),(967,1053922586415644778),(969,111230362982074064168689772),(971,86446239720617418101612566),(974,53332421574688),(975,4722762847470307696671),(978,10551803339584254976022),(980,3449191),(981,7140022264638931450027757563289632),(982,1085485721589465289),(989,3416427),(990,3481963),(991,38689869442725882091987023),(992,127008022642823),(993,2332704912893443004169322554933270),(995,1089989321552347323),(998,436899197002973215),(999,3023201),(1000,4722776342873476685846),(1001,8412710711340396249223),(1002,1630414672786972770),(1003,3449203),(1004,4722776328030002585614),(1006,16242319474),(1007,127006881923177),(1008,316940156329556390618482655263),(1010,133053457252442),(1011,102266325909520),(1012,53331682918429),(1013,8929066367479984660507),(1014,1121523315976560841),(1015,12765583798204147130397),(1017,13651113095330338922551),(1018,16711852213),(1019,576509136654090262),(1021,118210788909194),(1023,111829918476942290041921591),(1025,1292583676697788442),(1026,70376328331344),(1027,24181431293125797785845777),(1028,113808983597127),(1029,1080962878159519873),(1033,1026919683100868776),(1034,1657452764567838800),(1051,810742502202212376),(1056,14362001441),(1068,8301998706306107842689),(1069,116009685147786),(1085,10551893412126692392977),(1086,14020102016151365050397),(1101,299615645683329272013247643682),(1104,819735405792378934),(1106,837749804301860922),(1108,1040449725315276938),(1109,12323393359143632035854),(1111,981864992377716826),(1113,15369437304),(1116,136129065463146919050731739747913897811974),(1118,8560329705972183711912),(1120,995396683457306760),(1122,16241279009),(1124,113812742193227),(1126,123615100291544634567647238),(1128,122407096840658888262115334),(1129,936862535235584167),(1130,1026944424931295389),(1131,1026944424058880157),(1133,101716369547318),(1134,106390194929469433955590176),(1135,8855486620552029077654),(1138,73450656270314461604733078),(1142,10551803340134145040398),(1173,544988887400505424),(1227,133605361377478),(1228,63779258589244),(1229,1089972826193207410),(1230,113813011112078),(1231,2351232),(1232,576477796478664718),(1233,3383583),(1235,9150621011629736509529),(1236,9150666047626010296409),(1238,576524531696025650),(1239,3449209),(1240,8634058125023820988487),(1241,8264979067335235330075),(1242,70730204160208885702017159),(1243,284753715345052483775252078606),(1244,4722884447410435317786),(1245,8486484160886587252763),(1246,12802288102178310799385),(1247,12765664862997775466522),(1248,1292583126337929242),(1249,11437499272096421175334),(1251,11409866894),(1252,13892706443),(1253,1292581477406097430),(1254,15827788350986566361114),(1255,1414190210337841178),(1256,1080943081916342302),(1257,594245071879327059109264850984),(1258,3481959),(1260,27506087995559712257204238),(1261,12765664863547799822362),(1262,74962256293719262832951494),(1263,118211460325511),(1264,125908511481958),(1265,70126220951338424833982646),(1266,1026937277300465809),(1267,3547423),(1268,1058448728514674830),(1269,1035927981263011974),(1271,4722758326275943948314),(1273,32039412254177978139107338),(1274,1932092074401251350),(1276,127008023109782),(1278,118211527385238),(1279,4722852930459380867114),(1281,129204830552118),(1282,10551974489564368805902),(1283,1085492869622661277),(1285,132506252337312),(1287,3514721),(1289,132506252288160),(1291,8296213649545309759541139105619982),(1292,2892123),(1293,2580767),(1294,1008886590141939808),(1296,8412728729038447321295),(1298,7342380665317805056038),(1300,12765583798203610259485),(1301,3449175),(1302,1040445325121503367),(1303,576514084724932640),(1304,932341341543014539),(1305,10588949044705714552854),(1307,1040432131183337622),(1308,9150593984536427307062),(1309,4722830402015615115286),(1310,3416445),(1311,1080987619922919581),(1312,14315123807345938333762),(1314,16712097973),(1315,856727655831627959765636988954),(1316,3383631),(1317,7018293144695921571928420030791706),(1318,3416411),(1319,2031745),(1320,86446497957022803459268662),(1321,12765628834200219279389),(1323,102810176348190),(1324,932356186829086859),(1325,131951596937240),(1326,113810863341703),(1327,1657386792259428429),(1328,123314123386405015691821122),(1329,819708462119526417),(1331,16107044880),(1335,13208413754460270542886),(1339,1044962121573064870),(1340,128107534688406),(1341,1053905541636317214),(1346,127008760782983),(1348,1035930179346415643),(1350,16711983288),(1352,8486322025257252274310),(1353,123159933321309),(1355,1080987070167130256),(1356,1040445877024571527),(1357,8634058125027579117706),(1359,8929305058264664907793),(1360,8634058129426230091926),(1363,8412728729037776216221),(1364,113812742193233),(1366,8412728729037641613469),(1370,13872496542762679066649),(1371,136347294523422),(1372,3416435),(1374,936862532081139847),(1375,1666398390298755122),(1376,2271877492634163252127011237855298),(1377,8633913992245169733770),(1378,80273879416966),(1379,262466865186225991416331493382),(1381,1053963823470960778),(1383,1711431637323751453),(1385,96216797241383),(1388,13651113095330943262770),(1389,13651108582383788974135),(1390,11744968734),(1392,13577380161131920351249),(1393,12617969311018801094687),(1395,11585073225236054728730),(1398,14020070494803673833564),(1400,896312544523829383),(1402,132506252443855),(1403,1396207697464320022),(1404,1711429987989159996),(1408,202317723689040),(1409,1040449725315760270),(1410,1026944424931451080),(1411,123709823770769),(1414,12147990681),(1416,927843788289327131),(1417,16711614569),(1423,1085492869623087313),(1424,136905439903956),(1425,15101173920),(1426,7261870236196289693586831184281622),(1428,12215001142),(1430,133605361377430),(1432,10551929440923711389721),(1433,1414162721406165018),(1439,4722848418613416312911),(1440,53332421525578),(1441,2028466290842674116885172300431366),(1442,127007620407462),(1444,26296202859679909463449614),(1445,262466865186225991416331452422),(1446,136905439715529),(1447,1080966175620202523),(1448,1630365194696540234),(1449,38689205287875036433350678),(1450,10551947470165694996502),(1451,103366442328217),(1453,2028466291749516060052333485178886),(1460,1558298803491651610),(1461,96218677321870),(1463,900821639964467334),(1464,851280396406726710),(1465,12987016787981905813536),(1467,15100805213),(1468,4722776353871411855374),(1471,13577312604388730871887),(1472,1049465169229701254),(1473,12987052816778052313120),(1476,544755278406032920444406988938),(1480,102816686514329),(1482,15101296721),(1484,1657386792527921232),(1485,1044962122311327951),(1490,14430126215),(1495,932356186828890247),(1496,85771571437601),(1507,19949416044135956002979846),(1508,133052651946000),(1509,136904701657257),(1511,1089970077414260850),(1513,125356406595719),(1519,12765561280205473407007),(1521,98967590600734),(1522,11437373169657520209951),(1523,837768498281513018),(1525,1558295504352436253),(1526,23879015370781403396653070),(1527,56826413423925238221193362),(1528,842269349062525062),(1530,127008023134415),(1531,968376736504135827),(1532,10551893412126692425745),(1536,8523413693231168536710),(1537,8634058125577939419334),(1538,1089990971021189321),(1540,127008760971335),(1541,1080977166776803345),(1544,111228813266397598472609900),(1547,262473514573395310948597170186),(1549,13577312603838975057999),(1550,15101198429),(1555,12322906976431257542726),(1559,1089990971021205705),(1561,12617777209),(1562,8301958174457740894356),(1564,127008023060630),(1566,1711431636585504828),(1568,12349341757),(1569,1058459725174284427),(1572,1026924630164873355),(1573,2028466291749552967052931537059858),(1574,1089998118048161993),(1575,277331515939597768003812868140),(1576,517250467720795867750913541548476402827330),(1577,1657439570428305512),(1579,113813011087375),(1580,14429085719),(1581,12987016787981838319633),(1583,2068998919981883390543564107759622),(1584,14429634643),(1586,1013429776415981724),(1588,1089950282781990928),(1590,282280555275775397087943393298),(1591,1666466566462398514),(1593,1013429777154179228),(1595,8486321992267675230262),(1596,102816686710944),(1597,8412557566959477219471),(1601,1657391190909780009),(1602,121510666248348),(1603,14020102020550821240924),(1606,1089990971021230278),(1608,968389380820631698),(1611,9187568552323835527389),(1614,202317723697256),(1615,16712007833),(1618,134706416484541),(1621,193138594659002634868287946758),(1622,1657391190910009447),(1623,4722848418062922276878),(1624,1896078671618916402),(1627,12765628834750780792858),(1630,119853277749278),(1631,14697316382),(1632,8560117965864955469854),(1635,9150422813659485626426),(1636,14429773959),(1637,1117024664621293736),(1642,136901748301977),(1643,128108541386920),(1644,1080981022584717456),(1650,8634085150470546735193),(1651,8929233021562488823895),(1654,103915124400158),(1656,136901614207006),(1657,15771516958),(1659,8634058125027780444298),(1660,136904298692761),(1661,1121514518809747640),(1665,532369833679273989024039223440),(1666,8855364996965891448886),(1667,13208386729564038815782),(1668,128106460790951),(1672,224308023345251),(1673,4746653365566915461945481910894726),(1677,88517128732688),(1678,725141667850084382),(1679,8855450582408893153424),(1682,932341339932188702),(1683,936862533691826311),(1688,9150675058121249792105),(1689,9150639029324163661929),(1690,8412526041763293757582),(1691,125356406595726),(1692,126455918223462),(1694,1116991675178483832),(1696,1062225701984066208323351543830),(1697,16309338339),(1699,13355924648408021327914),(1701,981870491076845706),(1703,16242204859),(1705,13651113095330339184727),(1708,136355684065397),(1709,9150675030637351862389),(1713,1026919682631073959),(1715,134706416476340),(1716,8929151952371149840465),(1717,1090003059340124272),(1719,30225396254380090508771338),(1720,1116992770998689846),(1723,113643749955257346237980728),(1729,103367622207080622914215958),(1741,7651278878),(1742,15100879001),(1743,511804786775567017320404041085301027045410),(1744,11437499272096421175318),(1750,1053941280395296874),(1751,916150591401302634678472015922),(1752,1026919682631098536),(1753,927840490828922958),(1757,8486484121854260568154),(1759,963853886832238615),(1760,14430126103),(1762,1008905284121591904),(1763,85768014356507),(1769,810742502202146832),(1770,1035926881885814886),(1771,1094495120404390089),(1773,11437373169657520111647),(1775,1819518574713471015),(1777,2040037),(1779,10551974491763392094230),(1781,14942313113000029519938),(1783,15052993577442286829634),(1784,1117024664487215270),(1785,123617129618052973334986786),(1787,114363102445583),(1788,109415461452963107158966287),(1790,1914089222441812010),(1791,117570471175457090184601610),(1792,70729798237268071574225031),(1795,117570471193471488694116358),(1798,123708950970513),(1799,1026944420837302417),(1800,1026944424864284879),(1801,810742502202245148),(1802,1396207703839662130),(1803,123707675877433),(1804,8412728728488221343889),(1808,123707676074137),(1809,13872496542763753201720),(1812,136901815607456),(1819,123709823328401),(1823,9187527987483609186358),(1825,932341341542989959),(1827,12765664862997775114269),(1831,539769060099315557196938428422),(1832,83568722632727),(1833,68916815309192502525001883),(1835,1562782060006227994),(1836,981863890114289680),(1837,8855419025868774957083),(1839,1693423836756484184),(1840,136905372786872),(1841,8043744286519219970071),(1844,119857237680263),(1845,6863008500583537827867),(1850,8154420235271450837128),(1851,13208332681419566997542),(1852,1080992567254687822),(1854,1080962878159519856),(1855,1053962166686457949),(1858,125356406562984),(1859,6862891410292029530143),(1863,1026944420635943057),(1867,981883686357368922),(1869,85772108308513),(1872,9150566947541339070491),(1873,8855139796093801996316),(1874,1116978477548707933),(1875,1080949679992873053),(1884,8486466127797655748697),(1886,8929151952371149709393),(1893,9039994594235728453839),(1902,842274295656882204),(1904,114856586624225539609034776),(1910,8855328947281171587153),(1911,7896044216647773003834),(1914,981868291314892833),(1916,1000289707918863523600560095266),(1921,72543851139564606628036752),(1922,8855450578559863881872),(1930,1116996623987441784),(1931,1089975026223218802),(1932,8264992619920727711840),(1940,1657391190910001255),(1941,100949475365900790123339790)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2456429 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbd6414819b10e1 0x1e9217dc803031d 0x39ac47743439466 0xe1603e848086f3) (w 0x256449f82d712ad 0x332c2c142d792be 0xe56122809e8713 0x21720d3c1a70b5d)) (q (w 0x20c417483cd8052 0x1a6034881087a7 0x31e21ebc8210d7a 0x9c46e984818606) (w 0x1ae435d882b04d6 0x26f4529406980d2 0x6f4408880d027a 0xa440b83d700d2))) (q (q (w 0x4c132882a80d3 0x206419a813f072e 0x17fa034c52d00d2 0x16c2138c3e707de) (w 0x243a1ebc20f0412 0x23e225ec9110b12 0x139c33f44fb98ee 0x105e3b384168a17)) (q (w 0xeda29ec2931609 0xf7452c42218442 0x150e292892a876f 0x6ae21a81ab0cfd) (w 0x2d422aec1490a1d 0xd764b4896706ba 0x254c4bd8d531285 0x20ba2b6c5a10b36)))) (q (q (q (w 0x57a1fcc81f07f2 0x19fc6a0415f956e 0x1a646a7459b8c22 0x177e0138abc8b63) (w 0x8d22f6ca590025 0x4a11ac0030116 0x8d400945fd8112 0x18f60fe8df08c1b)) (q (w 0x1e442b8862f0cdd 0xccc42f46418832 0x1ab415186d31dba 0x215c4358ea30c5e) (w 0x18be10782df0c5a 0x187c44d829d0ccd 0x37ac31786350c2a 0x1a0410785d51bde))) (q (q (w 0x218442b886b0d6a 0x1f141e9852f0cc6 0x1f5c20c87f10fc6 0x2172317c6bf0be6) (w 0x187c328c0291be6 0x13d42b58def0c6a 0x21ac20c87c50c5e 0x18be35f886110ae)) (q (w 0x21ac42f83330ca1 0x16ec43b465190ae 0x1c3439e858a8caf 0x1f8c6bb85f30fae) (w 0x29043d087710832 0x139c27a856b1bd6 0x14bc299862f0cae 0x1afc430886b0a4a))))) (q (q (q (q (w 0x18be43488770cc6 0x175c44d829f0ccd 0x198c35f86831aee 0xc3c19d46578c3e) (w 0x1d0432b82a30ca2 0x187c30e87510e96 0x17cc371866f0fae 0x1afc430885710d6)) (q (w 0x1f8c19dc6630c0e 0x1afc27784f50832 0x1946317886910ee 0x194420c86410bc5) (w 0x198c35f88690c5e 0x1a6c43345e390ee 0x1e8c2c5862308e6 0xa8c30f889b0da6))) (q (q (w 0x215c43586e30cde 0x181c43886bf10c2 0x1a14340820f0cc6 0xbf433186b50d7e) (w 0x18da107c8770d7e 0xbf635f85d50746 0x1c0c2c585cb0c6d 0x160c2158c830d9a)) (q (w 0x6f435f885710d6 0x20c44d68623053e 0xbf419d84f3093e 0x19bc3e287e30c3e) (w 0x181c10784190dc6 0x178c43b86630d7e 0x178c0de8b76841f 0x29dc431429f841e)))) (q (q (q (w 0x3ac166887b03d2 0x65c0df8855101e 0x17a439686110db6 0x1a0c2e48d7710de) (w 0x198c35f84190fc6 0x20c427688650afe 0xf4c2dd820f0a3e 0xf342f18877053e)) (q (w 0xa7e2db8894841f 0x2e6c384863b11a5 0xfd41b642fd871a 0x142219dc38d13c2) (w 0x1a440743cd9432 0xd1c0064069903e 0x351c45d43d3868a 0x24ba1fac1c3038e))) (q (q (w 0x28ba049c9670126 0x1e470344f38d7a 0x383a2ddc193031e 0x71c30041b5836a) (w 0x10ac39e45d58386 0x1a8c19545818b02 0x38a423f45e38682 0x18be0a4889688ff)) (q (w 0x37e2320c32d1865 0x194630985ad0f7a 0x50c31580b30a1d 0x2052059c6110f16) (w 0x15e45cd89910856 0x163c088823505fa 0x2447184190f8a 0xa434e86bd0006)))))) (q (q (q (q (q (w 0x24ec3bc8bc88af3 0x1af407388c50af2 0xcaa2bcc8e3112e 0xb407186579e2e) (w 0x4d403a82570422 0x39c471862b0b5a 0x20b2339c6bd0ccf 0x339c5ad81ad00f2)) (q (w 0xfec24f8c6d02f6 0xf8c30c8b4107ee 0x230c21286510776 0x1d44c6856712f6) (w 0xe8c21585ad008e 0x4f443a879d0f9a 0x231435e862b12ba 0x2cfc5ad812e87f7))) (q (q (w 0xfec49d808111ba 0x1f343ce85250746 0x26344bd88c312ba 0x16b402384190f22) (w 0x1a7c46286bd0c56 0x30405586730446 0x39c2bc874f0176 0x2642055c8c5112e)) (q (w 0x24ec75e8b7304ce 0x238c22d842b1a4e 0x1af420c8791118a 0x10bc1b98c268177) (w 0x1e8404c8a4103ce 0x1484282893b0d8a 0x2a6c0a1852311a2 0x25ec49388c312ba)))) (q (q (q (w 0x1af43088767131a 0x16b405d80470d3e 0x4401780270c56 0x88c35e80e70156) (w 0x231444b85790ce6 0xb401389e88157 0x2ae34e80aa8177 0x4d444b816d0c55)) (q (w 0x225a097c0e7118a 0xb3c47e41e790f6 0x7a4073827705aa 0x1d412b82110cae) (w 0x17a439688970b5a 0x5b4471823101ce 0x225a097c8c5025e 0x4bc462816d0cce))) (q (q (w 0xd9c1fb8e108423 0xb5622a842507c6 0x30421b9c40f10a1 0x264430a86030776) (w 0x4bc4c6897d05aa 0x1f1434f82110446 0x5b430987bd0832 0x2ae34e80ab12d6)) (q (w 0x264413381e71059 0x2ac49d89ff0c2a 0x263407388c511c6 0x1a7c4ae82110446) (w 0x1a740b686110db6 0x1d42d688968157 0x39c462816d0156 0x4be17482cc8157))))) (q (q (q (q (w 0x249c14281470fc9 0x286c47641e7861e 0x14dc0c642118246 0xd3447e80cf0e4e) (w 0x279c0148d37069e 0x238c4be85e90c16 0x225c0b681970276 0x23b2067c91510ea)) (q (w 0x225c0678075133e 0x245443a816d032e 0x11403789f2819f 0x5c418e850d047e) (w 0x1163778737149a 0x2572037c4330fd1 0x5b43b241718d36 0x8fe0de857e831b))) (q (q (w 0x225a16ac1b7019d 0x1ca1fbc93b0dfa 0xad41fb8c35155a 0x96412f8bc9179e) (w 0xcd41a8826310ea 0x25f416a818d065a 0x6360b6830f11c6 0x116c3e286a90c69)) (q (w 0x264422287650832 0x5b447182651792 0xb621fbc18d12d6 0x3cc1b842d985fe) (w 0x99454f42ff88ee 0x24521b8c8e31792 0x238c1118233031a 0x10a40338a9a831b)))) (q (q (q (w 0x34603a80d080cf 0x18dc31a829b1135 0x96412f8991179e 0x238c49388c304ca) (w 0x116c25284190f8a 0x265446286bd0cfe 0x18dc1818b1287f7 0x96412f8991179e)) (q (w 0x10643e288e304ca 0xdc61b883fb0d7a 0x1e4426688090aed 0xfee37b89a31456) (w 0x30d462688d500e5 0x2f3c1a28351056a 0x6d412c81b704be 0xdc44b588e312fa))) (q (q (w 0xd822bcc69b129a 0x15fc234828b0fa6 0x98c591828b8b06 0x238c1b8896b12fa) (w 0x33c63287dd129a 0xdc44b5869b0af2 0x98c5cd8d68819f 0x18543e286330b92)) (q (w 0x163c4c684190e7a 0x26444a688e3019e 0x24ea067c16d0fba 0x2f244c6873513f2) (w 0x2ac4c888e30d3a 0x2ae4a687dd019e 0x23f2067c69d05a9 0xb5459143618052))))))) (q (q (q (q (q (q (w 0x2f3a2bcc37112d6 0x15fc047830304b2 0xdc44b582d50bce 0x130444b463391c6) (w 0x171420e84688caf 0x15e41298263168a 0x160c47182171996 0x18cc1b8896b05aa)) (q (w 0x7a4077865684a7 0x6344cd825710a2 0x2314129862f04b2 0x23f448a80ab11c6) (w 0xb7c1b8896b0052 0xba457b825684a7 0x1c9442880d101de 0x28b402287630dea))) (q (q (w 0x4fc66c818d080e 0xd1415c887518e6 0x96412f832d179e 0x94c1a882631792) (w 0x23142bf85830a3e 0x24542fb80ab11c6 0x25ac16a8633132a 0x140401488fd06e2)) (q (w 0x225a022c69d02e2 0x112068c1e91bb6 0x1fac31540458fba 0x62c0db887510b2) (w 0x3c5c7108351112e 0x25ac05584b7118a 0x9645e7802906e2 0x5c616f88e304be)))) (q (q (q (w 0xd1443a816d014d 0xb541a840a7918a 0x25ac05580f9014e 0x2f3c01488fd06e2) (w 0xb7c471825f04b2 0x5c644b8171122a 0x231403a816d0b59 0xa447e80ab01f2)) (q (w 0xfdc56984c0831b 0x5c447188c50276 0xa447e80ab01f2 0xdc44b581b710ea) (w 0x21644b5418d831a 0x1e40f3425386e2 0x79e31585d30b5a 0x23140c6891504a6))) (q (q (w 0x2f3c14d8bc9096e 0x5c4471825f04b2 0xa447e80ab01f2 0x23140b681e6831b) (w 0x79e14d802911fa 0xdbc39680d10b81 0x13b435f87f70bd2 0x214418189950712)) (q (w 0x24540538e2106a2 0x2ac07c818d03ce 0x2f241b8896b0b1e 0x9645e7802911fa) (w 0x238c132899104be 0x11644b8171008a 0x238c132873d1321 0x225a053c42b131a))))) (q (q (q (q (w 0x45c36d81bd06e6 0x235c582887512ba 0x25ac4be85830afa 0x1f744c880a706e2) (w 0x2ae0de8582814f 0x1e449d8bc70ca1 0x16b43bc8047026e 0x2be407586b70672)) (q (w 0x20b444b8875061e 0xa4c0db82d50a3e 0x231449385830afa 0x17a44f384190fe2) (w 0x238c13289910c2a 0x29c0558851131a 0x34c2068c37112d6 0x34421585b7169a))) (q (q (w 0x11447182651322 0x29e0b680a7131a 0x1f434d80370171 0xd8c0228987112e) (w 0x24ec22f8991075a 0x25ac230882d089e 0x25aa05cc16d06e2 0x29c067c371019e)) (q (w 0x2e605c80a681a3 0x25ac05c80d10b05 0x314c2c140b986e2 0x29c067837112d6) (w 0x1afc2e584190f8a 0x3460b58045130e 0x2f3c18183bf06a1 0x97c12c80cf0be2)))) (q (q (q (w 0x29c02288e304ca 0xd8406889950172 0x29e0cf887a808b 0x2e60b481670e7d) (w 0x112067c6950089 0xcd437140d18d2e 0x59e3318998826f 0x5a630b82250c01)) (q (w 0x20e20b5c6990089 0x350c117416d84ca 0x6363978c2682e3 0x2fd20f3cdd71609) (w 0x2ec009422f8562 0x94e2c484be8177 0x19ba0c0c1811085 0x11442182b18a5a))) (q (q (w 0x213430a86990d3e 0x213c37988310d3a 0x19bc0b542d582da 0x213416a851f0c2a) (w 0x214c0b6884f0d3a 0x1bf4117883e85ab 0x210c642813d02b6 0x213c35d82d51092)) (q (w 0x6dc418819702da 0x8be41981bf101a 0x21ec1548299107d 0x39c06281090a22) (w 0x2c141d78a7909a6 0x17ac2f489e7045e 0x1aec16a80291092 0x15ec0cb816d109e)))))) (q (q (q (q (q (w 0x1a6441981bf101a 0x79e0f38038845f 0x40c1818269106d 0x11640ff81e7011e) (w 0x212411785831646 0x21ea117c2d502da 0x213214cc07d1156 0x5b4427869d0e7a)) (q (w 0x8be117857d0856 0x293426989970301 0x2fe440386f506de 0x20c440688330276) (w 0x15fc3798197037e 0x8bc41e884903ce 0x8420c0c42b107e 0x2034419821180fa))) (q (q (w 0x1bcc0cb81bf1062 0x11413e883f0afe 0x20f4014883b0302 0xff408142d5845e) (w 0xcd409f877a8207 0x2c1441888430d76 0xb540818293036a 0x20ec4248181008a)) (q (w 0x213c117883d0052 0x1aec4d0418182da 0x201c1b784db01ce 0x20cc21b807d0276) (w 0x65c0df8831101a 0x20fc0c0858307fe 0x8bc41e816d109e 0x1aec19a87228303)))) (q (q (q (w 0xce602282d584fa 0xa441d816d109e 0xffc41888330276 0x3b821b0c22f107a) (w 0xcd420c87f10d2a 0x147c41883610d76 0x5b4427857d07fe 0xdc6117883d06c3)) (q (w 0x20ec42785f90671 0x20cc09d81610052 0xdc40ff86f31062 0x20f4424816d0302) (w 0x1b5c6d04339845e 0xf2402286f705be 0x39c24184850f2e 0xce41be89f917ea))) (q (q (w 0x15fc37981971066 0x6041b881ff02c2 0xa441d816d1092 0x20ca0c0c22f107a) (w 0x120c0cb88430fa2 0x27e45fa828b01ce 0x113c0b0844908ae 0x1afc117883d1092)) (q (w 0x604429816d109e 0x2c1408a88428517 0x28fc0df88310afe 0x5b4424836319b2) (w 0x8bc41e80291076 0x171219cc18110a6 0xeb41d989fd1c2a 0xdce14c883286e3))))) (q (q (q (q (w 0xdc42348b23032e 0x1d9c19c845d101a 0x17a430889e70e5a 0x20f4424804504fa) (w 0x60442986bf045e 0x20fc21580291076 0xce60b6884f0516 0x65c0df83731019)) (q (w 0x18442bf89e70ece 0x20fc19c81e70bd2 0x213c35f88490516 0x10ac0c0885302da) (w 0x212c2e588048517 0x213c35f842b0516 0xd840c0885302da 0x26b20b6c22f107a))) (q (q (w 0x9f4371877b0a06 0x148c52041818cc6 0x10b42b8428b8a42 0x1f447543398a46) (w 0x1f449e4361902e 0x13b44af4371905e 0x133426784751086 0xe260018c0086e7)) (q (w 0x378c2b181e7192d 0xfde35d882a877f 0x107601486bb11f5 0x8ba22bc6bb1129) (w 0x3ac0b6422f837a 0x117e22a842488bb 0x11864448dc70c71 0x256a25fc6bb1315)))) (q (q (q (w 0x4ec18f44c18d76 0x77c0f1880a863f 0x1aec489450383ca 0x8621b80208a23) (w 0x3caa22ec45d1b7d 0x99422b452180fa 0xaec3478a4e8a47 0x1af4010456386a2)) (q (w 0x4c132826307ee 0x148e29180128043 0x9640508691149d 0x148a2b8c013048a) (w 0xd0e122841d0686 0xd0c28887c710b1 0x296c22e81b7072a 0x1146528cf906a2))) (q (q (w 0x3424522868f0fea 0x148c01481e90ae2 0x202c050841d0aca 0x4c12f824504b2) (w 0x3b2c0154343949e 0x1a4434f858f0bca 0xd4442c869d0d1e 0x1594014833d19f2)) (q (w 0x96440580a104c6 0x293c009825f048a 0x41c288402b8686 0x296c20e80450056) (w 0x15922bcc523048a 0x96440580a10dc2 0x16de009825f048a 0x2b9c1968cf90af1)))))))) (q (q (q (q (q (q (q (w 0x1d447686f50e6e 0xfdc0cd834304ae 0x27c09d841d04c6 0x148c01585110b6e) (w 0x293c1228565008a 0x202c5278a450026 0x914009825f04b2 0x202c5228a4e8057)) (q (w 0x4c12f824504b2 0x16dc083809e8687 0x148c52d8343008a 0x323204fc245083a) (w 0x21642be8cfb0a26 0x33e41a8809f0a22 0x2842b28a4f0052 0xd8c66b834304b2))) (q (q (w 0x4c12f85f1075e 0x27e2b882450056 0x27c1a6808f0b09 0xac1a1857119ae) (w 0x159412f82590142 0xae5278013048a 0xd3412f85631d09 0xac00982470142)) (q (w 0xc7c3d2409f8a06 0x91e015822304fa 0xe3417680210709 0x13046428c8d0be2) (w 0x65c3fa86910d3e 0xa442c81bf07ee 0x91c2888233097e 0x97c7428a45008a)))) (q (q (q (w 0x6dc1ca845708ba 0x159420e8cf914b6 0x293c281809f08fe 0xbb2010c0130056) (w 0x58421584c1070a 0x1fd4010857d0d3e 0x91c2888233097e 0x97c7428a45008a)) (q (w 0x6dc1ca819714b6 0x115c22e81bf07ee 0x33e4015850308fe 0x4c5278565013e) (w 0x1cdc5994021883a 0x14443d2813b0dea 0x117401080a1045a 0x296c0db839508ae))) (q (q (w 0x140c04f8cf908fe 0x293c0098565083a 0x86122802b0446 0x267a015c69d131d) (w 0x19452c409f8042 0x2862b7838d0ee6 0x2fdc12b82310ee5 0xdbc345802a8463)) (q (w 0xae01080c909ba 0x1a7452c8a25131d 0x7a4015877300ca 0x262434c80450462) (w 0x2a42015c0210142 0xac1cc40a180ea 0x1d45488a9b19ee 0x1a7430886db0322))))) (q (q (q (q (w 0x3040048005026a 0x842d5889902ae 0x25b4706882e8057 0x21dc0cb819d0336) (w 0x53444c802b0463 0x253c4f788fe8057 0xac4c4856f146e 0x31c0a688990462)) (q (w 0xae01081350182 0x30604689b51c85 0x1dcc4c0802b18f5 0x2365b58a31011a) (w 0x96469e40c79e2a 0x234063832b051a 0x98c417402b8056 0x3060608772818f))) (q (q (w 0xfe010803f0469 0x16f4213863b1995 0x1cf413289928463 0x91e34e898f0856) (w 0x2d042848c1d12d9 0x10941dd86110f16 0xe344a78475048e 0x304045803f0462)) (q (w 0x1a744af80450b1e 0x234015869f0d32 0x32bc4af402b8042 0x188a01fc021131e) (w 0x1ef42ff8b3f0d4a 0x23601083c30c26 0xdec3a4864f0319 0x2641148bc70e2a)))) (q (q (q (w 0x842f987a90786 0x147c5ca896c8183 0x12465b8b69007e 0x11ec23980c1009a) (w 0x17fc30c861b011a 0x184c04c878b0f7a 0x16244af83c30c22 0x11434e898f0d3e)) (q (w 0x25fc49489890d32 0x84015893d061e 0x240c17b8912807f 0x84308408d9222) (w 0x262c1a9895a8453 0x2012118c021112a 0x34cc4c542478042 0x11d4331862285db))) (q (q (w 0x187436f431f8042 0xbfa1a1c0210a56 0x312c20942ff8286 0xe160ce80e886c7) (w 0x1121cac48d0089 0x18fc2c743998cbe 0xfde32c8044875f 0x126214bc63f052d)) (q (w 0x842bb441d8c7e 0x11fe010857288af 0x1a1a246c0210d09 0x8434044998042) (w 0x13060108682897f 0x124a242c4850089 0x18fc24b44938c7e 0x126e31f849a892f)))))) (q (q (q (q (q (w 0x18d2248c4910089 0x8435544dd8042 0x144601086b08a07 0x15d2289c0210d59) (w 0x8435745238042 0x158e31f86a08a57 0x18da14ac63f0529 0x842d645658042)) (q (w 0x15c631f8b208adf 0x17622b9c0210ba5 0x843cf45758042 0x15e631f8c8c8aef) (w 0x10622c7c0210fc1 0x8403d44198042 0x16b601085e880f7 0x182a2dbc0210be5))) (q (q (w 0x8430945bd8042 0x17160108b3e8b83 0x18aa2e9c0210c49 0x8413645d98042) (w 0x1796010863084db 0x2d32253c021094d 0x18fc61745e98c7e 0x17c601087be8bd7)) (q (w 0x23a2f9c63f1809 0x8433f408f8c7e 0x114e31f84528bf3 0x1a2a305c021195d) (w 0x8431146118042 0x18660108ae08c27 0x116a30ec63f18d1 0x18fc6ac445b8042)))) (q (q (q (w 0x189631f8d6a8c47 0x1b7a315c63f1ab5 0x84391462f8042 0x18ce0108b788c63) (w 0x1e022fdc0210bf5 0x843a246358c7e 0x18ee0108e5e8c6f 0x1d82327c02118a1)) (q (w 0x843be46518042 0x19660108b528caf 0x1dea32fc0210ef1 0x18fc07f46678042) (w 0x19ce01087aa81ff 0xd6a33fc63f1b5d 0x8443e435b8042 0x17be31f85ee8d03))) (q (q (w 0x112341c0210fa1 0xe4022468591ca 0x164e01085928073 0x56a188c0210621) (w 0x8446e415b8c7e 0x1a2e01089b88d0f 0x1c72349ca450089 0x18fc6b346958c7e)) (q (w 0x35601080d48d2f 0x492159c0210565 0x8451d41258042 0xd4e01083528d33) (w 0x112350c0210fb1 0x8404c468d8d1a 0x1aa601089fe8133 0x1e4a355c63f148d))))) (q (q (q (q (w 0x8408d46ad8042 0x12c601084b08237 0x1fda357c0211341 0x8421846b18042) (w 0xf2631f83c88863 0xda35ac0211359 0x18fc1e340378042 0x112e010844a878f)) (q (w 0x10221dcc63f0771 0x840b144098042 0x1ade0108c8682c7 0x1012036c02100d9) (w 0x8414344058042 0x59631f8164850f 0x772061c0210185 0x8404941dd8042))) (q (q (w 0x15b631f856c8127 0x1120afc02102bd 0x19d402246b9965a 0x6ae01081aa8ceb) (w 0x166e010863f0b35 0xfea059c0210165 0x18fc2d343fb8042 0x142e010850a8b4f)) (q (w 0x6320b8c1710089 0x79c022418d8042 0x40e31f8102808b 0xce20c0c0210301) (w 0x14f471b40218042 0xce668f841c83cf 0x8a220ec4190fe1 0xc7229ec52d139a)))) (q (q (q (w 0x4fc29683350bf6 0x17042c48dfc827f 0x18fe49a89370bf7 0x1ef43548dbb0c01) (w 0x139c4af46bb8b82 0x28dc73146bd92a2 0x184448746bf81ce 0x274426e46df9222)) (q (w 0x1f12370c8951116 0x6f422e46e78832 0x1bae2e58d068dd3 0x240a377c0751551) (w 0x1be648989090ce2 0x65237dc27d0ae5 0x19c447d41958102 0x1c3629b81368dfb))) (q (q (w 0x16da389c1bd0315 0x7be0f787179456 0x23c238ec04b137d 0x2ca440b472194c6) (w 0x217443f819b0e47 0x1c9e259812c8e4b 0x38607081751c31 0xec46a80a30b09)) (q (w 0x68c2bf88f08147 0x2ca440b819710fe 0x236c12c88ca82eb 0x11a41da81330e5f) (w 0x5d41fe8b29032e 0x4cc13588da8e83 0x1d041d48467076a 0x23d45948725032e))))))) (q (q (q (q (q (q (w 0x205a135c17507fa 0x23d41358aa70e42 0x5d60ba8b290e4a 0x205c0ba80ab0e41) (w 0x1cbc1a841759652 0x23c40cb857f02ee 0x2ca440b887f0346 0x4aa0bac72502ea)) (q (w 0x67c39140e181c2 0x4ae0ba883b10fe 0x62c0bac0750add 0x9ae2a086f282ef) (w 0x6dc1fecaad0de5 0x62a390c8f508cf 0xde2392c0e713f2 0xdbc2bc472f8d36))) (q (q (w 0x148421b8415061a 0x151c55684a106c2 0xbac2bf88170a82 0x1d9c47d887f11ea) (w 0x6dc47b88fb022e 0x15f421582988943 0x62c36d87670a43 0x23ac1b0856f0452)) (q (w 0x205c43f812b15ea 0x1b642028a028a8f 0x1b66095840700fa 0x23ac3d6817708bd) (w 0x1d9c43f812b0db2 0x19541ef41778452 0x239c23a869d061a 0x23bc1dd8bdf0a12)))) (q (q (q (w 0x23ac30d80c087bf 0x13ec3d682710bfe 0x11cc34e830d11f2 0x1424473814708ea) (w 0x23cc5ef80b30a1a 0x1e2c47b812b11d2 0x9c62e087bd0452 0xf0c2028a0311f1)) (q (w 0x195609588eb06c2 0xc3403a84e3136d 0x101c3d6845f1582 0x5dc13883e70caa) (w 0x23cc114878b07be 0x21fc2b3812b11d2 0xe6c41d88170c5a 0x15242a0857b11de))) (q (q (w 0x6c42a3851f11aa 0x281c25082eb11ea 0x14820bbc8f50942 0x21ec1d4818b0b4e) (w 0x4ac47a82eb102e 0x1b6c475817710fe 0x189a138c2290ece 0x162c323864d0542)) (q (w 0x7428388d10f42 0xb4c20980b1028e 0x21ec5fc8447080a 0x23a444f881706c2) (w 0x1d9c36d88eb0256 0x10dc2db87d70452 0x23ec17588eb102e 0x16ac43f88ef04e2))))) (q (q (q (q (w 0x15042be401d82ee 0x6c40c54177803a 0x205c43d857f0532 0x1504475887f0256) (w 0x8a417587670db6 0x1c840bb842b003a 0x268c5248298803b 0x150420288ee82ef)) (q (w 0x4ac39083610de6 0x9c617588e710fe 0x9c2169c5410071 0x116a138c01d02d6) (w 0x270c44043df8d4a 0x3e42ec43e79bb6 0x4b45b78e74886f 0x188428844478966))) (q (q (w 0xb2c00d82c88943 0xc04183800a8037 0x28740ce875889c7 0x28740d1800e8a43) (w 0x152612f8be28a8f 0x64a2bdce9b1115 0x1ed403d46219396 0xdd61d2837480f7)) (q (w 0x1ea313c4750cb9 0x23a44798deb1ae2 0x1e74478407b91fe 0x197613388fa8cab) (w 0x23c2156c2ad0529 0x1b6609588eb0dfa 0x1ad237ec9f50451 0x14b44ed474188ea)))) (q (q (q (w 0x1a2c35386b48e8b 0x1a9e13e84750cce 0x25e23a4c41d15f1 0x18542fd474b848a) (w 0xdac2b889808e9f 0x32b44c0436b8b4a 0x185420c87c51bc6 0x100a2b8c0cf12ea)) (q (w 0x22f41318825088a 0x16942d1857112e2 0xa406789750832 0x1592201c74b03be) (w 0x144c222852f1136 0x98c19688250dc6 0x1c34424886d16ae 0x22cc33182e905c6))) (q (q (w 0x23d448f88b505be 0x243420c87f10f8a 0x223a289c0290806 0x3684546830b0636) (w 0x16b439688f50a26 0xc6e48680290806 0xc6c4c086231c45 0x270c0f485bf1baa)) (q (w 0x23d42d285a30a26 0x100c48684190fc6 0xa40f185ad0e5a 0x1d2c00981df03ca) (w 0x181c6f1862a8637 0x25d4292824512f2 0x1a7c0b5869d12aa 0x7940f181df0636)))))) (q (q (q (q (q (w 0x15040db85808637 0x16b436e812310da 0x1a7c068890d04fa 0xa447a869b12ea) (w 0xc6c4b1821312f2 0x27840f586cc8247 0xcbc11389451bfe 0xb245f285730666)) (q (w 0x22d42cc86310ba6 0x16b439688f5123e 0x48c4aa81490052 0xf8428f85808593) (w 0x168c13b839908da 0x4fc43681b70b52 0x16f4526812312aa 0x16b436e84190fe2))) (q (q (w 0xc6c4b1821312f2 0x18c432082c88733 0x158c43681b70732 0x25541878149027e) (w 0x10643f885f70246 0x16f452685ad0dba 0x21b2164c31b12c6 0x19bc28f852d0de6)) (q (w 0x26021ccc31b12c6 0x24340b583991bc6 0x2f8c09189550592 0x18540f281e303be) (w 0xc6c4b1821312f2 0xcb470b84c08593 0x9b4333862b10da 0x78c0ef81e5019e)))) (q (q (q (w 0x260434e890d11ea 0x258c20c87f10fc6 0xdac2e580290636 0x29344a28de313c2) (w 0x16b42de86a70dba 0x84c4bc802911ea 0x258c067869d121a 0x1a7448681490636)) (q (w 0x48c4aa82c912ea 0x7940f181df17c6 0xda41b28f028247 0x18b4091831b12c6) (w 0x15ba109c01304c6 0x65c0de8be308ba 0x78c0ef81e50426 0x9144bc802911ea))) (q (q (w 0x1b02109c31b12c6 0x78c0ef81e504c6 0x84c09189330026 0x2ae05581a88247) (w 0x148a0efcd250025 0x279421141e3879a 0x5244e041e5810a 0x1940bd421396aa)) (q (w 0x84c484406580b6 0x48c0f2421392a2 0xb2662b856e83cb 0x9c01785190851) (w 0xc6e01480c50222 0xc21480cf07c5 0xa40888027005e 0xc6c24a83670936))))) (q (q (q (q (w 0xeec0f14111818a 0xbc2ef84290856 0x68c40f402f804e 0xc6e292802e83c7) (w 0x222c4448cbd005d 0x277c1228a96805f 0x15e406280290212 0xd9608884d1019e)) (q (w 0x4921b4c1af02f5 0xedc50e88a50a4a 0x4a092c69d0026 0x494457836b876e) (w 0x4941b58742824b 0x17402a8368824b 0x1d0a02ac3dd0852 0x1c6402a805d8a8e))) (q (q (w 0x39c1b28101024a 0x15e425584af018a 0x15608884d1019e 0xb0c092c69d1149) (w 0x1d0c50e88af0a4a 0x31423680e70202 0x22e448343658222 0x246c45689531086)) (q (w 0x116c2fc831b0a66 0x84c00880e70bb2 0x21c21580bb01ce 0x9c21483bb00aa) (w 0xd94084802f09a2 0x11b408880c50052 0xf841968e56805f 0x229402b814904fa)))) (q (q (q (w 0x22bc29085250d3a 0x11b40808743143a 0xbc0958197095e 0x33c26885790956) (w 0xbe06280290222 0x20f202bc60f14b9 0x292043c8810342 0x15c21440a58682)) (q (w 0x3140178109004e 0x444268885b0052 0x44426880551886 0x1a7c36a402f8d36) (w 0x22843a685890c9a 0x31423680270f1e 0x1c242db87d70852 0xe541d7802910b6))) (q (q (w 0x17b408884d1005e 0x15628c811109a2 0x3143a180271535 0xbc088805509a2) (w 0x2ee033825680af 0x11b465e88c90a11 0x1e2c444888b09a2 0x272408880550452)) (q (w 0xebc17e405780ae 0xbf60338a908427 0x1fec10982070116 0x98c10082068427) (w 0xb46018213152e 0xd9c01783af0052 0x15408884d10af2 0x4c04580ba8403))))))))) (q (q (q (q (q (q (q (q (w 0x444100805509a2 0x9f465840bb805e 0x1d3445285890b6e 0xf8c5d788a10f1e) (w 0xd9c062846d0176 0x1c2402a84d10af2 0xbc1d781110402 0x39c16440bb8052)) (q (w 0x15e41b383e300ae 0xbc02a811109a2 0x9ec0528034840f 0x29601381010846) (w 0x16243098cd50c55 0x75c0ec874d0a42 0x294084878f03aa 0x15c23683e3040e))) (q (q (w 0x12ac2578367018a 0x1c2402a84d10af2 0xbc1d781110402 0x2ec30680bb0052) (w 0xa41d782010e12 0x15ba052c02f0222 0x4a05dc0e71bee 0xc2b7807505fa)) (q (w 0xecc1fb8b9a83ab 0x7542d5808b0676 0x39c05d8013090a 0x29402b802f00aa) (w 0x2ee014811109a2 0x296403280df1a6d 0x1c6400981230116 0x29424289e500cb)))) (q (q (q (w 0xc084811109a2 0xa405d8197018a 0x65c03241d58246 0x16c054836c80cb) (w 0x19404281e507aa 0x1344052848503aa 0x31400181090222 0x48c01480bb032e)) (q (w 0x1961ea854a80b7 0x21640c83e1103d 0x15402d80650bd9 0x44426880a5090a) (w 0x151c080827a80b7 0x19433d856e80cb 0x15426880c501ce 0x44402d8057005e))) (q (q (w 0x4c0448a9a80af 0xbc02a805b00ae 0x1d62017c11109a2 0x3c2b7819b08ce) (w 0x1d401380891a4a 0x48c01780c501ce 0x2a6c0e68426801f 0xbc08884d1001e)) (q (w 0x492007c0130246 0xeec2c1819713b2 0x11b41ec8421115e 0x1d0c03a811109a2) (w 0x314017800f004e 0x112420d868880ab 0x72c0eb805508aa 0x44406280271152))))) (q (q (q (q (w 0x95a013c00f005e 0x9c00984290c1e 0x444268885b001e 0x160c2558160801f) (w 0x9e09181bd047e 0x109c2278313047d 0x424009808b14b2 0x1344017800f0006)) (q (w 0x48c06280290222 0x125424b80d0801f 0x2c043e78c5a805f 0x14fc0054055888a) (w 0x16e0918c4880af 0x424093821916ae 0x138a032c0290006 0x6bc032813300e2))) (q (q (w 0x48c01480030212 0x37c2ac805680cb 0xa4001810900ca 0x86409940578246) (w 0xd1c02d817309c6 0x2d5a032c123035e 0x4c091825909c6 0xc084805700ca)) (q (w 0x48c0da40578052 0x1c6091836c80cb 0x2772052c12302c1 0x48c58f40a98246) (w 0x36091800c8177 0x1a005c1230015 0x48c2a240078246 0x446091881281bf)))) (q (q (q (w 0x2882092c12317a5 0x48c18941278246 0x5860918c7a8267 0x1f4a0b9c1231a6d) (w 0x48c74741b58246 0x7560918e52839b 0x1a120ebc1231b61 0x48c58241e58246)) (q (w 0x81e09188d48403 0xea2109c1231a69 0x48c4f242198246 0xbf60918d628593) (w 0x383a189c1230d45 0x48c2f1431b8246 0xd960918e108677 0x79a1b4c12307a5))) (q (q (w 0x48c2d341e78246 0x7fe09181fe86d7 0x28a022c1230089 0x48c07040a38246) (w 0xdb6091846681c3 0x138a1ccc12307f9 0x3bc09741238246 0x4be09f895081df)) (q (w 0x9641a8825f1e31 0xece12c8dc48753 0x199a184c3030612 0xcf434689090276) (w 0x21a464e8dc50b92 0xea412f8259065a 0x1274373830906a2 0x25a4445802911e2)))))) (q (q (q (q (q (w 0x1d413d856e8613 0x25921dbc25704c6 0x25b44b48cad1be2 0xedc11186010b0e) (w 0x1eec16681e9093a 0x10642de86d70f8a 0xc0442280eb0b6e 0xa44b3888b11e2)) (q (w 0x85c1d982df0612 0xcb45498162842f 0x3441a883a912a2 0x5ac4b382171212) (w 0x58c620816682c7 0x25a4184896d042e 0x4ba0b1c26512ce 0xd3c0b1412f81a2))) (q (q (w 0x266433086ac82cf 0xd743a780511ade 0x32744b685cf02d6 0xc3c4b0849d195a) (w 0x10643e2829b12ca 0x259c4b485bd0f76 0x59c12c825f1b8a 0xdbc4f1416784ca)) (q (w 0x11c03c84790dfa 0xc3407c859707d6 0x10f40b583af1736 0xf3c2e4842b074a) (w 0x98c64e873d1042 0x8a420c86db0f8a 0xa447889611162 0x25a40b181971116)))) (q (q (q (w 0x99424e816712ce 0x1b342c4816882cf 0xb3c17282e103e2 0x1c2c068827d1b42) (w 0x20842dd80790d92 0x21a40d781b3108a 0x170c0a2814112a2 0x22c42ec86830ade)) (q (w 0xa44788961123a 0x8a436d8909032e 0x16f43dd85b70dae 0x24220b4c96712d2) (w 0x21a409d812f05aa 0x5a40758845035e 0x10643c586dd0fe2 0xa447882290b5a))) (q (q (w 0x222c484896712d2 0x4be0b1826502ce 0x15220b1c3630829 0x13ca0b3c259161a) (w 0x222438c826513a2 0x59c445869f04c6 0x13cc13189d082d3 0x222c34f888904ca)) (q (w 0x5a644081690a2a 0x27e210bc265119d 0x5f2007cbf5001e 0x2b6a16ac0df029e) (w 0x2402170c35706b2 0xd542ae43098d3a 0x1a6c48d888306ae 0x33c17087db0f16))))) (q (q (q (q (w 0x1ef45a842e18612 0xd5417089230b82 0x85e10b892506b2 0x85e10b802911d1) (w 0xb8603f81470321 0x132a184c0751589 0x15dc1864355816e 0x317a1abc36f071a)) (q (w 0x139402381430032 0x7bc2b785d90dfa 0xb2a1acc21708ea 0x2f1c38380f507ae) (w 0x141c04c85ff0482 0x16f43dd85890c86 0x51c2db87a90dae 0x2c92165c2170286))) (q (q (w 0x12fa1aec0f503da 0xd8e2e885af073e 0x1d1a1c6c5cb0931 0x142428780470416) (w 0x13ac2708b430c66 0x22da1d9c21708ea 0xede0e081c71cee 0xa2a1e6c4e908ad)) (q (w 0x1b6c21782e11bfe 0x85c11485f903b6 0xa2c1cf818c87a7 0x4b21eac2170ad6) (w 0x35c0d884c5043a 0xf6601488fa843b 0x244c43981071129 0x9f419a8630820f)))) (q (q (q (w 0x21cc0ab8913026a 0x34401488fb029e 0x25a40f3882a829f 0x225429d819d0336) (w 0x15044b4419d90e6 0xf7644a819d0342 0xf8e10b85bb0881 0xfde358840d0bf1)) (q (w 0x244c43982111129 0x6bc0cb882b1272 0x4144394211825a 0x4120d6c197035a) (w 0xb541fec873033a 0x9dc0d681290076 0x1400480e3017a 0x84444a80f9112a))) (q (q (w 0x2407180bd04ee 0xab447d8913000a 0xa406882950556 0x6ac415403b9296) (w 0x6641318969074e 0x213c11486db06a2 0xa5415580131272 0xa401d80d1055a)) (q (w 0x1400480e309ae 0x32c26b403b8196 0x2f6002800901c6 0xb3c6ef81ed0d9d) (w 0x38e10b80f917ca 0xe020ccc3fd1129 0x1d5c25683cd073a 0x1cac466877f141e))))))) (q (q (q (q (q (q (w 0x2cc41f582cf00f2 0x95c1fd85ab03d2 0x3e401484071522 0x25a41d38175042e) (w 0x6645ab81b7109e 0x98c44a882b01f2 0x23ec4a588bf000a 0x4c1a881970052)) (q (w 0xa540f082ab0472 0x1a6c05e8029055a 0x9dc06889130076 0x4b4427403b8012) (w 0x15cc0cb83dd05be 0x25a205ec8950ade 0xe9a0d5c1a3047e 0x213c0cf862106ca))) (q (q (w 0x7a40fc41ad9296 0x10a434f836f1586 0x23ec13e81e181f2 0x1b1c34f8a371226) (w 0x1403a869b0a32 0x32c23680d10012 0x31444a848f1296 0x28dc0f088fa83f3)) (q (w 0x2400285190d8e 0x123c4a580cb08da 0x32e34d80c5112a 0x32c068827d0135) (w 0x6ac0d6409b87b2 0x244c13e80bd0ade 0x2fc245846d01a2 0x26c044882b03f2)))) (q (q (q (w 0x225401488fb01f2 0x1a7c247894b018a 0x97c73e409b8026 0x53c06680db04b2) (w 0x2f6009803b0136 0xdf4269841f1521 0x96406f82390a3a 0x254174899319f6)) (q (w 0x1a6c0048005109e 0x4c160814f0136 0xda204dc2df017a 0x26c065cb5704be) (w 0x39c37d801305be 0x26e48980d1017a 0x1b6c11180a111d9 0x412050c2290ba6))) (q (q (w 0x284007894b01f2 0x21cc489827d0582 0x225404d819d169e 0xf6400980d1000a) (w 0x28607e84d68137 0xea04dc69f0135 0x16244c5403b8d3e 0x28e05180e0817b)) (q (w 0x5ec05184011711 0x2406b81b10a82 0x14740e687868147 0x5f40bd80c5049a) (w 0x35c0d885410146 0x1a7c489814f0332 0x29c18d882a8147 0x24e407c82290db6))))) (q (q (q (q (w 0x213c08381b711f6 0x23ec13e80f90146 0x1a7c489809b0052 0x28e4a5889501a2) (w 0x23ec04f83f71409 0xe9c07681a10052 0x252c44a8939109e 0x32c009409f92d2)) (q (w 0xb7c6f38873018b 0x25a411485730db6 0x9f404d80a3013e 0x3e4068869f1226) (w 0x1aca06fc8951296 0x37c47d80fb05b2 0xec04d80a3013e 0x3ac0538a66813f))) (q (q (w 0x8a436d8895109e 0x2fe453340a391f6 0x69406b819d169e 0x8a436d80290146) (w 0x1a7c04d8939029e 0x27c247803b112a 0x8a43b381628077 0x194415409b8856)) (q (w 0x5ac48982b3033e 0x27e44a803b12b6 0x252c07e849109ad 0x1abc0b580d28147) (w 0x3e41cc893900fa 0x213c051882b112a 0x213c0e6803b013e 0x27e0db83d9013e)))) (q (q (q (w 0x8c2051c1b10731 0x24e2053c03b0d3a 0x27c05381b10732 0x1f0c16f80c4814f) (w 0x3e44ad809f0a3e 0x34c489802911f6 0x15fc01d8895014e 0xed42c1409f8362)) (q (w 0x3f4262821d007a 0x6c40e6809f1296 0x197c49c4005800a 0xa447d845d0732) (w 0x14427882b033e 0x160db8065112a 0xec0028e5b0bb1 0x66c533409f912a))) (q (q (w 0x22540028873013e 0x14b46308592813f 0x3e44a580e712b6 0xec0028e5b10e6) (w 0x161ec8895013e 0x201dc2170d95 0x85c3674001842e 0x29e10b86d0813f)) (q (w 0x2902062c21706bd 0x85c3a840df842e 0x3b610b86c481c3 0xeaa07dc2170d91) (w 0x85c2534105842e 0x53e10b889a820f 0x23320b1c2170911 0x85c5e3417b842e)))))) (q (q (q (q (q (w 0x66610b8c4e82fb 0x37ba0d0c2171b3d 0x85c02141a5842e 0x6ae10b8dfe8087) (w 0x14c20d6c2171c0d 0x85c0a541b1842e 0x73610b864e8297 0x194a0f0c2170509)) (q (w 0x85c50b41f9842e 0x87610b84fe8423 0x32aa11cc21714c1 0x85c143424d842e) (w 0xa1e10b85ba850b 0xa2a060c2170181 0x2fc40094217842e 0xa560148b708517))) (q (q (w 0x15ea02bc00900ad 0xa43894035806a 0x476014811c855b 0x7fa159c02914a1) (w 0x18b40bc41ff88aa 0xb06187831082f3 0x2c0c00180631521 0xb66014808b07b6)) (q (w 0x22c1ed826308d5 0x243c074886e8623 0x3a942b281791a66 0x1c64097845b1d4e) (w 0x182074c4190f8a 0x13742b285cd0b9e 0x115c25289a9134e 0x4bc14d81f308b6)))) (q (q (q (w 0x8a45078173161a 0x114c07484190f8a 0xc4428e84830592 0x1094215899d04ca) (w 0x2c0c11a80d10d36 0x22c1ed82d90052 0x294241851c81d3 0x22c212899d0402)) (q (w 0x3a616c80e907b6 0x239c42e838511e1 0x1f14147423591f2 0x8d2147c4190bb2) (w 0x1b6c7538cc10b2e 0x4bc114845b0bf2 0xa3c0c58123047e 0x15fc0f9428f861a))) (q (q (w 0x9640b9828f032e 0x95c684826504c6 0x54c0ac869b0a2e 0x2964014813500c6) (w 0xf6c04584250856 0xbc28e406381d2 0x10940048a9708d6 0x18c07483db0116)) (q (w 0x11b437e402f84c6 0x80411f851d0316 0x29641b7899d005e 0xc3404583db00c6) (w 0xbe132802901d2 0x18e2a081270155 0x1a5a017c02f0025 0x9040be408b857a))))) (q (q (q (q (w 0x3a61e18d470bfe 0x4a0a9cac30025 0x49c2c142338466 0xfdc2b741278afe) (w 0xccc4e78510851f 0x24f4174883e857b 0x20ac0d188948593 0x96412f8dd285b3)) (q (w 0x9ec0d18311961a 0x4c0b380130ace 0x374a13dc56704f6 0x2ec21a3c347068a) (w 0x26bc2db427b84f6 0xda628f868a86bf 0x163c27284df1685 0xddc2f8847505fe))) (q (q (w 0x8a43c5877f0db6 0xddc20b822886fb 0x104c1f4845a8703 0xe161148767085a) (w 0x641cf80ed042d 0x50c28284110826 0x149433743a785c2 0x37c27781da8757)) (q (w 0xf4c27780de879b 0x8a436d82e10356 0xf66743888087a7 0xf6e2b385150025) (w 0x9f433386410ae5 0xfa60b6884487bb 0x40a1fbc2ab0221 0x83a081c5e9077e)))) (q (q (q (w 0x97c1a343bf822a 0x209c2e58246868f 0x1cc21582d306d6 0xad44178c350b06) (w 0x9946e9882b0606 0x67c1a3835104be 0xfa41b6819704b2 0x91e13181a907b6)) (q (w 0xb4c1b5835f02bd 0x225415a8c3500e6 0x99416f8cf117c6 0xdb412c835104be) (w 0xd7e12f8cec80e7 0x98c0d4824700e6 0x33c0974073832e 0x1bec16f83a8848f))) (q (q (w 0x3ac34e8909048e 0x1cc01a888b025e 0xfa4014812b032e 0x3ec3aa403587b6) (w 0xd601a801280e7 0xb3404881cb0475 0x1364073810100ae 0x16b419c82df0e5a)) (q (w 0xeb41da84c51182 0xdb410c820705a6 0x4062bf85410b06 0xbd20e5c20f10e5) (w 0x1a7417a420f8e7a 0x187408a88190c0e 0x66c415882f103e 0x87c23481ff0396)))))))) (q (q (q (q (q (q (w 0x147c2c18b23190a 0x4ac01a81010afe 0x206208ac1970052 0x181c09b82f50d3a) (w 0x7fe0cd882f0c3a 0x7fc44c8137197d 0x18c0ce81030396 0x15fc28f8583022a)) (q (w 0xa409580350202 0x9740094063832e 0x2843b182910246 0x12cc2558b23036a) (w 0x4ac08085830176 0x18c509821f0052 0xd46ce81970afe 0x5c40b5811c80c7))) (q (q (w 0x794052800f01fa 0x18c2c1857f008a 0x1161758197006a 0x3682031c12f0025) (w 0xcdc37140a19b82 0x1c6458680348177 0x4b2081c04505d6 0x15c02e4115832e)) (q (w 0xbac38c803501fa 0x45401a411d808a 0xec426d4115823a 0xf418381148247) (w 0x47417580350246 0xc1c2ac8dc4807b 0x65c08e803d0252 0x9ec0228103006a)))) (q (q (q (w 0x494009403d85d6 0xf601e8103022b 0x1e003800b00b9 0x88202ec38b00e1) (w 0x9609884db004a 0x1a042ce590109 0xf406b81030ab2 0x11417580350e32)) (q (w 0x57c44a40358a7e 0xe42f58206807b 0x199a01cc3990afe 0x82438040458512) (w 0x47633082b68207 0x160a091c3050d1d 0x58c64e40398072 0x24ac3528b988253))) (q (q (w 0xb9c25f8129087e 0x10641ad87c50fc6 0x68c449412989ce 0x36b2098c2eb1052) (w 0xd4434784590576 0x187c6f984c0826f 0x13d45cc83df034a 0x25cc45d898f05da)) (q (w 0x24420afc98b0262 0x2fac1f088711722 0xfbc3c5821d093e 0x13cc114862f0746) (w 0x44c09889730f3a 0x3444ac8e7f1126 0x1a3c330867d096e 0x316435a41638616))))) (q (q (q (q (w 0x23e4488827d0d06 0x5c64ac86610052 0x6d62ec8c590b25 0x3354438813d0a4e) (w 0x224c098895902e2 0x1a7c0b1830b0d1e 0x1e3c02b887082e3 0x2e9407380fd0b86)) (q (w 0x1ad423684d703cb 0x1b6c0b8891104fa 0x1a3c33081630452 0xa447c81310616) (w 0x15c3c741639126 0x15e26b8ba501fa 0x2ae402b846d157d 0x23e4488827d0b7a))) (q (q (w 0x27c0b740fd8052 0x199c024833102df 0x4ec07a80f101aa 0x21c20b8cde711da) (w 0x22ec488817101fa 0x224c01488f90262 0x58c4c785ad13ce 0x13c5b98c1681fb)) (q (w 0x13bc1f782430332 0x140c5a081b509ea 0x198c3ce84f30aa6 0x11b434f89591cfe) (w 0x224c098897300ae 0x1fc43c88163131e 0x130202bc0fd0832 0x1840a780fd85ce)))) (q (q (q (w 0x14dc27a84ef039a 0x198c30487e9159e 0x1f8c09889731176 0x14dc05d84190fe2) (w 0xa447c805710e2 0x39fa02bc163131e 0x18609881db01a2 0x69c219815f16e5)) (q (w 0x13bc06f87030b1a 0x25cc0308a5f09ea 0x263c25b88f90262 0x1f143c882ed1316) (w 0x16dc3d484190fc6 0x58c01482451306 0x1a1c1e940bb80ae 0x53e20c87910d06))) (q (q (w 0x1ae2030c05700c1 0x53c4ac839503ca 0x18427a800f126e 0x25cc45d82290db6) (w 0x224c01488f90262 0x2ec02b8163131e 0x15e02b816b1222 0x2442030c0f90d05)) (q (w 0x23e4098806102d6 0x15c4a488930052 0x3354438406192b2 0xbec273813d131e) (w 0x3e40988e7f0cae 0x11d4449802911f2 0x15c4a4895900c2 0x244473f82c28177)))))) (q (q (q (q (w 0x256403084750176 0x15c4a480f90262 0x186449802911f2 0xb3c258832f0205) (w 0x1b5c3c88ae7057a 0x1bdc4d18737147a 0x3e42cb86ed0dea 0x128406240bb84fa)) (q (w 0xbbc38087310666 0xa8c152852a818b 0x137c27280c5818a 0xb3c258847f0412) (w 0x28f436b87911b42 0x9f437a86f71346 0x19a426f834a8207 0x7a40a9414f88e2))) (q (q (w 0x1e6c017872d059e 0x139432c847f126e 0x15c4a480f90262 0x184449802911f2) (w 0xbac414415380ea 0x283c29183e302bf 0x82416781638e56 0xfac20e8153018a)) (q (w 0x9f40a781130206 0x15c4a480f91222 0x4c401488f91126 0x27a062c8bb12e6) (w 0x1cb40e982cf002e 0xb8c39f879b0666 0x107406284b105ce 0x5040a2810307d6)))) (q (q (q (w 0x244413e81130176 0x224c02b894901f2 0x25cc098802911f2 0x58c5f240bb9176) (w 0x25cc45d81030176 0x9f40a781130262 0xa447c80f91222 0x2ee02b89491126)) (q (w 0x139406f828702bd 0x3e409889731176 0xa447c80571292 0x6405b40c59126) (w 0x2b8c05bc457073a 0x2d2402380f90232 0x1cac507877f0dda 0x1b6c062827d17ca))) (q (q (w 0x25cc45d8be50e56 0x244413e814f0262 0x224c01488f901f2 0x2ec29980571292) (w 0x4c14d81728207 0x1b5c167820905de 0x8e439980c50dee 0x53c089897309ce)) (w 0x23e407c891104fa 0x15c4a488930052 0x1d408180bb0a66 0x18b)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1805962143481282566),(2,131956496031856),(3,67706487500997273905659937),(5,98967590600843),(6,98967590600851),(7,15503909071),(9,174),(13,93702598165047054264844328),(14,1013409982253522998),(16,12986944727089064566861),(17,900812294585450633),(18,70427861921254147169108112),(19,123709219791001),(20,183),(21,9150517408498885935224),(23,14698537099),(25,39881586467469552325583787078661169178),(26,1761313),(27,4169428079254035374094),(28,1013429777355505821),(29,1787947744971800582),(30,113648177709826064484073502),(31,9150620991290315456632),(33,30226724424455897108176925),(34,8043483040905179914295),(41,1053928081825964123),(42,4169446099150908424209),(43,1053960520573206625),(44,6936745975222539288715),(45,103915124400267),(46,1040449725651321031),(47,8043600154838469697559),(48,1053962169840648289),(49,15705309280),(50,15100780689),(51,8634058125027579355278),(52,8043483056851252797456),(53,60453080139239443955613830),(54,544999332492271641),(55,508960089508675613),(56,14228750536),(57,1472695771055865862),(61,511825889608644089368301604118825305440310),(66,856720400505489514618327130128),(67,837753100084658209),(69,134704335593587),(70,8855491110955570176058),(71,1121517815599464563),(73,70730425516595134570651674),(74,117659959230615),(76,58830449360938),(77,4239271222677328702707396220436494),(78,981897980947316763),(79,1823976541990764550),(80,93699684065904603773206583),(81,123708950945945),(82,123709286916303),(83,1841990940500246534),(84,9150666051479267770566),(85,1013424275837812769),(86,104576031409769848825667615),(87,103371201177185291808202822),(89,409868250168680467),(91,32154151190584803157470832716562247200501412257802),(92,14020070494798304485403),(93,70729023325365198694129756),(94,8855491060922825105507),(96,1193230081073897613502191620003070664092303370),(97,1008926168667389982),(98,579412159081391707702310936591),(99,136351186878480),(101,828758549240946835),(103,1925234),(104,1794162),(105,8855419042361449373723),(106,517946396431958042),(110,7600743172038122463310),(111,1747451636638908488),(112,1837523629186318408),(113,421969577030705656456758333513648002187274),(114,64078972100324597892792456),(116,7342497225312352008643820904333318),(118,1751918947952836614),(119,11437526309087280939033),(125,1769933346462318598),(126,13872496542763148828713),(127,74962256293718162583183475),(128,68010010173936848495312951),(129,70729023325365198694129720),(130,1012735900393213761052850970642),(131,7707612789455434058513330266013768),(133,72544183262030423676157994),(134,13577312604388663763017),(135,12618090910408166268998),(136,98968060395688),(138,1474695),(139,3506289),(141,3948067152569081397327),(142,1121528264047263861),(143,74962256293718157952106630),(144,9187564043226314096814),(145,136905573703833),(146,12081029255),(147,123709756661920),(148,36574175475930884292927522),(149,12214255649),(151,128657894269024),(152,128649974784033),(153,121510196502728),(155,9187532492186775191658),(159,114860719424477891580616733),(165,222846737750257574251306500102),(170,707150362641645626),(173,9187559539076595515507),(176,842269347921682575),(178,1013431425615945758),(179,96217804775454),(180,123157046837278),(181,1532018),(182,123709487775768),(183,32038157726939636452900870),(185,12081029262),(186,78617229123606),(187,124829523335493560442282001),(188,111229809129357254522101857),(189,15089702383366206349318),(190,2140020494574620327942),(191,4169446096402129739835),(192,4464630029826665177143),(197,117659959230487),(198,481935193277063238),(199,1288047087694594070),(200,1288047087694594062),(201,1288047087694561294),(202,10551893411576601034759),(206,1080984317562060833),(208,62476170260689333168994633920605913122),(210,1837523630058872904),(211,59485062437019639940397353020015870024),(212,85772108693537),(213,14351814606019314769930),(214,14351832620417824284678),(216,15052993577442286829597),(218,7932514332890752081946),(221,12618036865563303231567),(228,91819019944070),(229,1117024659453141020),(231,124804368777350),(233,14905419600110310195234),(234,8043591158639566749851),(235,98967590625448),(236,99515601338502),(237,53332488683552),(238,111230030895656834744254561),(239,113809252540446),(240,34456525915544701768908806),(241,8043428987816059871263),(243,123709756219537),(247,517963990832963606),(248,1324114368224616454),(249,123157450194977),(250,127008761045161),(251,9150593984536695742522),(252,32156760381857084095158364855278560131699448070150),(253,8855473096552094556231),(256,123709890977992),(257,74962293200719307437859016),(258,1035927981128999046),(259,123709890822301),(261,1504253408134668358),(263,70727916480187278217715743),(264,1012721392360838498943123038222),(265,810744151738220686),(266,8633913992243559088167),(267,14315123814493904920648),(268,132506251927705),(269,1035927976699158551),(276,428),(277,1342130966025822218),(279,1013428126209024024),(280,72544183234952194754797647),(281,15772115115),(282,4746638500613856659113568155123743),(283,70730646913613845308473515),(284,15052993577442018517068),(287,15101296793),(290,241),(293,13909362977973501091862),(294,23575307942155871548686342),(297,109412029935226482185691215),(298,1753174),(304,1974441),(309,15101288605),(310,114860719424482289627127837),(312,123707273224246),(314,8855274878243026100282),(320,103371644007166285533864018),(321,11289668611578937106450),(322,123323420558933362301591584),(325,102815814008966),(327,29319698144468330805977110),(329,15101141137),(330,103915124400182),(331,819754100241612915),(332,827030392371196752716760342545),(335,1080922741420982302),(340,14429577351),(342,123709420740631),(343,4868357715826667284900997350473759),(344,544998784078929949),(345,10552551008594010005558),(352,65894057876106442438860822),(354,127008761258150),(356,9150512885651294593079),(357,1304750141783338864900972575304476807391338523),(360,103367400792108542871592982),(362,66196068168295132548989075),(363,59487983428382150590640564383324520527),(364,1080943082923106337),(365,7600869300870537412623),(366,114856808354507317928738876),(368,10551947481160811274251),(373,145),(376,837755298705039387),(377,981886983817388059),(378,8633778867209890963487),(379,62129588412495),(380,12987016787981636984849),(382,98967590600871),(383,856757880895007686586643243027),(388,80273610948623),(390,14362787926),(392,788216256721453072),(393,103365569912985),(397,123705796829329),(399,544998783407841367),(412,594279228978066643760893263987),(413,842270997390508185),(417,63779258458189),(419,851276547377725456),(420,837768498012889146),(425,4243233072146943696927),(426,3813563557349565451057300626683036591835922438),(427,69823103931107737904537631),(428,19109721485375612037220243545558081558),(429,66527433523256),(430,7261870236196289693586831184224263),(431,103915594162206),(432,7600878292668978028559),(433,113652235457531251960594505),(434,123709823811791),(436,995358745675096090),(438,15101190301),(440,9150512881256066441231),(441,846825948315481241548315213846),(442,13208332681419567013961),(444,8043618185727237677083),(446,19109741775214669460946880811434762246),(447,12027664488512367419398),(448,463918595677175822),(449,13208413748962376736809),(450,436892599731879950),(452,8523413693231168536715),(454,13872496541113814548536),(456,1040455772629491847),(457,1040455773166362759),(459,34156102421726246828736538),(460,123708950970525),(467,30512035821975053840924863109280808301809214152731),(469,544998784078979163),(471,15705333875),(473,31608697296444705490859237808514012121835503763462),(475,1612415116274950179),(476,594281949503580846539206828082),(478,2028466291749516073564784185065478),(479,614065412057143628811152613431),(483,1103501769634365555),(484,9187460449436949430387),(485,12175256457150223441930),(486,960678044181284150342656262176),(487,1080987069696835665),(489,1349331213576606419231832020547063060069867543),(490,960673812940915499691307376719),(491,1612345298024603689),(492,837755299107913761),(494,5903476049983488344086),(496,12765561280206010277919),(499,93698613726890970654892070),(501,10551929453568162258958),(504,12550758539),(506,1630431714076123171),(507,101716839465128),(508,916150590515426508145647042576),(511,15101198493),(514,409860003831472142),(516,3948040130970779901969),(519,10551947467966604615705),(522,1504246261309030414),(524,413),(536,3579078225698459222047),(539,391843406298734618),(547,547233880043450850055872970886),(549,1711431637256331309),(550,131957099700254),(552,1085496166949920910),(555,1585320401054597152),(556,2039977),(557,53332488618016),(558,1013393482733314071),(559,1085491219147604110),(560,856725237389638849465598566430),(561,247614002861602096447494873094),(562,16712007849),(572,2332724718724998253256490438705158),(574,12470404365078758055954),(576,136901748498592),(582,1693419988130136120),(585,981902380739747955),(590,1080992568462647392),(596,8855419053355559501905),(600,12987052816778924843040),(604,124806315090073),(605,837768498482839610),(606,8634112156672665083962),(607,1693419988130267224),(608,1693419988130267192),(611,1080977166776803358),(612,1540279456911474758),(614,1540279456911376406),(615,1540278906820018198),(618,986406529182908563),(633,53332421509152),(637,8634112154473641828406),(638,13892706439),(641,208914994790492),(644,1558296054712647754),(645,544988887064903712),(646,1558296054712582170),(647,1558295504352788506),(653,104580127140965141401460814),(657,1585320401323032608),(666,32342123337914710390710286),(668,1585320401054203933),(670,481935193209544730),(671,169),(673,544988887333396560),(678,12987016787981905428497),(679,20106885878558996460207921833785753618),(682,109416642166175515877695518),(683,12987052816778924777545),(684,173),(685,827014676889565655717609332750),(687,7600900817820719300686),(688,12322888959833724805134),(690,202317723664464),(692,788210208669253766),(694,1666451723256750181),(695,17594266599438),(697,30790016974870),(698,544983387359035417),(709,194620672491619),(712,1585320401255989280),(713,50583642456090),(714,1053962164874338334),(715,10551929453568162258970),(717,554663031952743786333545431062),(726,432),(728,1859771),(729,1855545175393804320),(731,420),(734,416),(736,424),(737,10551803340134145040406),(738,481935743771099215),(746,199018853261347),(748,17594266632214),(749,13282196222757367775272),(750,7302553858654636807934968194465862),(752,1085496168560730313),(754,486438792501616669),(755,16711999657),(756,136903225057395),(759,846820507706404471567714803734),(760,4243215057748501389391),(761,981902930159935603),(762,9150666051479267508390),(764,53332220182560),(765,517973337956999210),(766,13892722831),(770,114856808354500720858873916),(771,63779258589276),(773,481935193277063182),(774,1035941726299537547),(776,517972787932479526),(780,1657386792259280913),(782,648584874647511056),(786,1080930438875078768),(787,6937391256114866212516770131591240),(788,136904768708820),(791,7785513052),(794,75264487744095128089059443),(795,436899197002973213),(796,104580717400684026562592794),(797,206716307021912),(798,9150666051479267565703),(799,70730646877534465519370282),(802,108203104070562660382826534),(808,436899196801646618),(810,8264961050187745640480),(813,203417369329699),(814,819751349180563510),(815,355801964828868625),(818,114363101986891),(819,517946946456313882),(821,111829881547431942942285874),(822,109412029908202684592807978),(824,508960090113040416),(825,871584749101432061770966245408),(826,118211795402866),(828,103366957998188231465033759),(831,916150591327488634579128811570),(832,1711427238203187229),(833,409860003831472150),(835,12986944727088460570656),(837,517964540790104090),(841,16711590002),(842,1103481976277581939),(844,463919145969901590),(848,409845160357371918),(852,486447589735653418),(853,856725237389638826925274415130),(854,13577925168710212788332),(855,17044175241230),(856,48384350666774),(859,1711431637659377756),(861,69521277926230652866912298),(862,9150593986729276547159),(863,571994192503022884788084400151),(864,6641602578039987363855),(865,8043483027159472398353),(870,14315123789751604543522),(873,15089887040847405711394),(875,3449143),(876,8855446074959027961910),(877,3514655),(878,3547451),(879,70730646787462470421659686),(880,13577884625315765780510),(884,1013398430535639063),(885,108203325485551235583762470),(887,113812741693455),(888,851279846114009238),(889,15101296797),(892,72543814246066556087255072),(894,47834259308566),(895,6774919088359793276237139554197518),(898,3187015),(899,30225285546889652440727562),(902,544998783340470301),(904,3350823),(907,343),(909,3186995),(910,104576326557677773400432651),(911,1117012562409168989),(912,1013423727826935862),(913,12214255632),(914,1040445325591117847),(915,8154420248466060157078),(916,13651113095330943262802),(918,3547447),(919,8670807484233362432027),(922,62129588264977),(923,3416379),(924,8043428996612623147089),(925,62129588420650),(928,522480784801194034),(929,80273610948638),(930,12765664862997775097882),(932,62129588371516),(934,1035908187906162790),(935,517976086736068650),(937,1080944184179867760),(945,557128634464950065476003823750),(947,3514703),(959,3514711),(965,3514715),(966,846820508149126327687409426454),(967,1053922586415644778),(971,86446239720617418101612566),(974,53332421574688),(980,3449191),(989,3416427),(990,3481963),(992,127008022642823),(1002,1630414672786972770),(1003,3449203),(1007,127006881923177),(1011,102266325909520),(1012,53331682918429),(1014,1121523315976560841),(1015,12765583798204147130397),(1017,13651113095330338922551),(1023,111829918476942290041921591),(1051,810742502202212376),(1056,14362001441),(1085,10551893412126692392977),(1104,819735405792378934),(1120,995396683457306760),(1135,8855486620552029077654),(1142,10551803340134145040398),(1228,63779258589244),(1233,3383583),(1240,8634058125023820988487),(1241,8264979067335235330075),(1242,70730204160208885702017159),(1245,8486484160886587252763),(1247,12765664862997775466522),(1249,11437499272096421175334),(1251,11409866894),(1252,13892706443),(1256,1080943081916342302),(1257,594245071879327059109264850984),(1258,3481959),(1267,3547423),(1269,1035927981263011974),(1276,127008023109782),(1285,132506252337312),(1287,3514721),(1300,12765583798203610259485),(1301,3449175),(1302,1040445325121503367),(1308,9150593984536427307062),(1310,3416445),(1317,7018293144695921571928420030791706),(1318,3416411),(1321,12765628834200219279389),(1323,102810176348190),(1326,113810863341703),(1335,13208413754460270542886),(1340,128107534688406),(1341,1053905541636317214),(1346,127008760782983),(1348,1035930179346415643),(1352,8486322025257252274310),(1353,123159933321309),(1356,1040445877024571527),(1357,8634058125027579117706),(1360,8634058129426230091926),(1370,13872496542762679066649),(1371,136347294523422),(1372,3416435),(1375,1666398390298755122),(1377,8633913992245169733770),(1378,80273879416966),(1379,262466865186225991416331493382),(1381,1053963823470960778),(1383,1711431637323751453),(1388,13651113095330943262770),(1390,11744968734),(1393,12617969311018801094687),(1395,11585073225236054728730),(1398,14020070494803673833564),(1400,896312544523829383),(1402,132506252443855),(1404,1711429987989159996),(1408,202317723689040),(1411,123709823770769),(1414,12147990681),(1416,927843788289327131),(1425,15101173920),(1440,53332421525578),(1441,2028466290842674116885172300431366),(1445,262466865186225991416331452422),(1448,1630365194696540234),(1450,10551947470165694996502),(1451,103366442328217),(1453,2028466291749516060052333485178886),(1460,1558298803491651610),(1461,96218677321870),(1465,12987016787981905813536),(1471,13577312604388730871887),(1472,1049465169229701254),(1473,12987052816778052313120),(1496,85771571437601),(1509,136904701657257),(1519,12765561280205473407007),(1523,837768498281513018),(1526,23879015370781403396653070),(1527,56826413423925238221193362),(1536,8523413693231168536710),(1540,127008760971335),(1541,1080977166776803345),(1547,262473514573395310948597170186),(1549,13577312603838975057999),(1555,12322906976431257542726),(1564,127008023060630),(1566,1711431636585504828),(1581,12987016787981838319633),(1584,14429634643),(1586,1013429776415981724),(1591,1666466566462398514),(1593,1013429777154179228),(1601,1657391190909780009),(1608,968389380820631698),(1614,202317723697256),(1615,16712007833),(1627,12765628834750780792858),(1635,9150422813659485626426),(1636,14429773959),(1642,136901748301977),(1644,1080981022584717456),(1650,8634085150470546735193),(1656,136901614207006),(1657,15771516958),(1660,136904298692761),(1665,532369833679273989024039223440),(1666,8855364996965891448886),(1667,13208386729564038815782),(1672,224308023345251),(1673,4746653365566915461945481910894726),(1677,88517128732688),(1678,725141667850084382),(1692,126455918223462),(1701,981870491076845706),(1720,1116992770998689846),(1729,103367622207080622914215958),(1741,7651278878),(1744,11437499272096421175318),(1750,1053941280395296874),(1753,927840490828922958),(1760,14430126103),(1763,85768014356507),(1773,11437373169657520111647),(1775,1819518574713471015),(1784,1117024664487215270),(1785,123617129618052973334986786),(1792,70729798237268071574225031),(1798,123708950970513),(1801,810742502202245148),(1808,123707676074137),(1823,9187527987483609186358),(1827,12765664862997775114269),(1831,539769060099315557196938428422),(1832,83568722632727),(1836,981863890114289680),(1837,8855419025868774957083),(1840,136905372786872),(1841,8043744286519219970071),(1844,119857237680263),(1852,1080992567254687822),(1854,1080962878159519856),(1867,981883686357368922),(1872,9150566947541339070491),(1884,8486466127797655748697),(1910,8855328947281171587153),(1911,7896044216647773003834),(1914,981868291314892833),(1916,1000289707918863523600560095266),(1922,8855450578559863881872),(1940,1657391190910001255)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2456429 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10342158427126d 0x1e44266845706de 0x4c437b89a31456 0x2dc266411980ea) (w 0x8a43bf8a0f15c6 0x31408c8597028a 0x15c4a480f90262 0x24444b988bb1126)) (q (w 0x2ec299802911f2 0x13341ce8456816f 0x31629981a50472 0x139c4c78259026d) (w 0x3e400f84cd0026 0xa447c80571292 0x1b4a08cc1af1126 0x5ec5738333065e))) (q (q (w 0xb3c10480c50232 0x1cdc36b8a2b0f22 0xfac37a86f71346 0x2ec08182df016e) (w 0x244413e804310e2 0x3e409889731176 0xa447c80571292 0x15e030869f1126)) (q (w 0x8e205bc1fd1c01 0x15c06840bb814e 0xaa4561405780c2 0x5ea001c0031992) (w 0x176407080618102 0x1c449b83e50ade 0x4243c78a79005e 0x22ec64884830c52)))) (q (q (q (w 0x3ac34f891112e6 0x31642688f91126 0x1cb403a8215059d 0x24081c5ad0ade) (w 0x4c444980eb018a 0x244413e84f709e2 0xc01488f901a2 0x213427c898f0d3e)) (q (w 0xe2b3805719ca 0x17e422282631051 0x994001898b0262 0x2e0423282048007) (w 0x20a2004c0291992 0x10643c8826318b6 0x256409882651316 0x1762001c0130006))) (q (q (w 0x6430840578286 0x13c04c40c5802e 0x9f4167404d809a 0x3cc2618104809f) (w 0x4261168012820b 0xdd208cc63d0025 0x4de1de80a71a22 0x6402383ed06a9)) (q (w 0x15bc0ed877f073a 0x254411486b10bb2 0x7bc45689530b36 0x54e00c824c829f) (w 0xe743138705042d 0x76c2fc877f021e 0x17c4444410f8452 0x57e4438891110a))))) (q (q (q (q (w 0x58e0f7878d1259 0x1c3a001c00312cd 0x5c0b8c1f1013e 0x40c0f483888333) (w 0x7964d98950839b 0x19444df8ac70321 0x7be114878b0db6 0x3ec03f81450d5d)) (q (w 0xb3c17381f10e16 0x16b4396827d1b42 0x7fe43d881883e3 0x29a027c0f9009d) (w 0x194411c80f301ee 0xd62087c10f06b2 0x224445b89570436 0x86e2d98478842b))) (q (q (w 0x87647c835311dd 0x9c44778e4710b9 0x60c1b48584843f 0x60e23a81970dfa) (w 0xde4087871d0809 0x8a43c588f111ce 0x11d42de8ab90cb6 0x165c1ac81e4821f)) (q (w 0x15b432d810f01f2 0x8a42de86db1572 0x1b62087c30d08ea 0xbf460042219472) (w 0x1e0068006845b 0x4a211dc5971495 0x10cc08d41298b96 0x257c4c98989131e)))) (q (q (q (w 0x18ec4bf411b927a 0x116c205850c8487 0x239c5c183d2848f 0x283c343890b122e) (w 0x1494123425d8452 0x91e11486db0322 0x242213dc4ef01c1 0x153c2e2425d84ba)) (q (w 0x245c48884b10aae 0x1a1c29285911216 0xa1e0f281490286 0xa265b4840b0a85) (w 0x524114878b048d 0xa4600781f6848f 0x148a151c01d10b9 0xa62152c42d0a66))) (q (q (w 0x16b411489e70ece 0x167c5bf4299886a 0x13bc14242b78b3a 0xa161528b8301c2) (w 0x13044e1820d0035 0x112c14287111be6 0x64a00dc27d0cc6 0x1842ec420d81ea)) (q (w 0x3c405340618ade 0x23b215dc06101ea 0x24c4a842bd86c2 0xb0e03f81908127) (w 0xb4e112861b0c01 0xb8e21983a716e5 0x1154228820308bd 0x6d629281b48407)))))) (q (q (q (q (q (w 0xbfc16880f70765 0x1d9c36d85f106ee 0xbb6114878b0efe 0xbbe4c482d112bd) (w 0x60c25281870135 0x1a2c16882ff0be2 0x26244af893d06ee 0x1dfc36d8841118e)) (q (w 0x1f5c2b682290f16 0x2d6a04dc0350b6e 0x20403f869909d6 0x21042878381030e) (w 0xf0c1058183806a 0xd44208377196e 0x3dc09b856085f7 0xbec34c83c5030e))) (q (q (w 0x8a43c58767076e 0x210423b85b70f52 0x99c0094137806a 0x6ec09b8182830f) (w 0x210427382ed0042 0x1dfc20c8791006a 0x256a010c2290f16 0x13cc48340338066)) (q (w 0x60e13a8902826f 0x6d20ddc0810419 0xb84076420d8292 0x1b6c1ea837b0166) (w 0x17e40c6845b0786 0x240c0c189110452 0x2ce48588a3121e 0x95209bc183026d)))) (q (q (q (w 0x147c28e418d836a 0x71c39d88ba84cf 0x1ba43cb41c78386 0x154213ac57f0de6) (w 0x15fc59180390956 0xbee07386e909ae 0xbec3cb81b70071 0xb0201cc2290db6)) (q (w 0x19440c430584c6 0x274009887b060a 0x95407c85970f2e 0xe611486db0072) (w 0x136c2bf838b0401 0x5c2182c0e70dd2 0x5040b8c2090382 0x17646d082cf00fe))) (q (q (w 0x9f42d583050ade 0x1b6c0dd85b70dae 0x9ac58842098452 0x1f9a198c3050bb2) (w 0xcde2b7801300fa 0xa4c100434b9206 0xacc1b082938afe 0x8a442e86db11da)) (q (w 0xace00e88eb11ce 0x9b2149c1bf0525 0x16b43f8878b0dba 0x217447784190452) (w 0x239c0148355803a 0x218a1acc0290072 0xd821b4c937027e 0x14b429a83970cba))))) (q (q (q (q (w 0x23e442e8013066a 0x23ac1bc88e704e2 0xd64067803911de 0xd6606880398052) (w 0xc1419882090695 0x13a104c3590072 0x16dc36b827d039a 0x7361d7825501f2)) (q (w 0x240c182c87b0fcd 0x3e4009869b039a 0x8a436d820904aa 0xd6415983590072) (w 0x12a201cc0290072 0x207a0e6c4570b22 0xd22104cb5504c6 0x2062159c6930bce))) (q (q (w 0xacc40c433185d6 0x240c06780030812 0xace01c8909120e 0xb0404b82090025) (w 0x21204bc2290db6 0x254474b829904d2 0x179c26b846d015a 0x39c114878b0d26)) (q (w 0x24bc29283e0810b 0x135c042846d125a 0x25c07380cf0006 0xe415982290f16) (w 0x15c34380ba810b 0x228c483828f0376 0x11c3c886db1216 0x8a404b81e5013a)))) (q (q (q (w 0x3e42b785d90832 0x21601c808504aa 0x106403087910509 0x24b43418953115a) (w 0xe4341895f12a2 0x1e441434061810a 0x240c06784190bb2 0x21401c8061120e)) (q (w 0xaec0bd82c280c3 0x257c4568953050a 0x1b6c20c8791048e 0x33c03180ad8452) (w 0x2740da40bb81ea 0xe405d892d125e 0x240a05dc061010a 0x2ec451890704ba))) (q (q (w 0x21401c802900c2 0x1af4147892c80c3 0x240a05dc68312a2 0x2ec0fb8909051e) (w 0x214030825501f2 0x91c47340618072 0x21647888ef11d6 0x18601c802900c2)) (q (w 0xc2c02f820d1089 0x11b432586610d1e 0x16dc3eb802909ae 0x3ac12a80bb81ce) (w 0xe413e809701f2 0x21ec198409780c2 0x1ac05f83c883ef 0xc2c2f384d70f82))))))) (q (q (q (q (q (q (w 0x3ac12a883d1872 0x240c19b80e701f2 0x7c204bc061012e 0x2740a088ad002e) (w 0x176434182cf1d42 0x9f42db86d70ade 0x2b42fb812e817f 0x199c11e80130456)) (q (w 0x1014024803b0e2a 0x3540e180f101ea 0x6d4497420d8292 0x24b2106c149041a) (w 0x9541068951015a 0x16ac05f80f901ea 0x18604b80610072 0x15c07682170799))) (q (q (w 0x1a1c0dd82e104ba 0x242448389031706 0x18448588a3122e 0x8a43c886db012e) (w 0x18601c80290832 0x205a042c0290109 0x23ac682843504e6 0x18404240978052)) (q (w 0x1a6c03140618072 0x6a042c0610072 0x98c11583711046 0x8f4024803b0e2a) (w 0x35433381910386 0x1f8c3c880f501e2 0x8a436d84190fe2 0x6e00985b70dae)))) (q (q (q (w 0x1684217866901bd 0x196c3258415035a 0x135c26d846d06de 0x16dc3eb82290ece) (w 0x16ac00d8189070a 0xa6413e80f501ce 0x7e413281828037 0xa14053807f0322)) (q (w 0x4c5c188a31216 0x8a43c886db0ece 0x245c07a80f10832 0x21407c82550036) (w 0x136c241805c8037 0x7c4063405d89ae 0x50400982cf0382 0x176436b807d0102))) (q (q (w 0x16ac13e85b70ade 0x2afa00dc01b066e 0x240c13e893d18c2 0x3e412a85b70fae) (w 0x662040c01b01ce 0xb3c023814105ce 0x2042b785d90ae6 0x229c13e85b70dae)) (q (w 0x16ac00d893d1206 0x6c06880608037 0x1a3c63784d68037 0x211413e80818616) (w 0xc4440640859212 0x20c205fc263015b 0x10e42388350086 0x1a3c26b808b00d5))))) (q (q (q (q (w 0xe4c05f80430616 0x30e434d85e7075e 0x95414c827d0026 0x95404282990662) (w 0xe407380f901d6 0x6c2db87d700c2 0x5040b882ce8087 0x1f9c035c27d1b42)) (q (w 0x176443d807f0026 0x16ac0dd80430ade 0x16dc36b82290db6 0x954040883e8087) (w 0x9f407380f901d6 0x5c035407f9206 0x176416780470103 0x240c13e807f0ade))) (q (q (w 0x16dc36b87d70086 0x184068801b0b56 0x23ac14c87228037 0x18b403d40438052) (w 0x9541108a390962 0x2e0c3f185ab0086 0xe447884190f22 0x6c01488ff11d6)) (q (w 0x98c0bb88168087 0x172471f8c1b0f8a 0xa434d88f90c52 0x1741b380130b56) (w 0x17604b802911d6 0x130c082820b01c1 0x17e43b384df09ca 0x17412a822908b6)))) (q (q (q (w 0x23cc475806101ce 0x23c40218097113e 0xe600d80290072 0x23ac01c865f0e45) (w 0x18406880290036 0x3e44fc82548037 0x10e00d803981ce 0x53a02ec36d05e5)) (q (w 0x9542ec81e509ce 0x1764750800f00ba 0x17e2030c0430036 0x6a03dc56f0dde) (w 0x6f4093407f801e 0x245c077883d010b 0x40c561827d03d2 0x1b5c03a869b025e))) (q (q (w 0x95401785b70ade 0x25e1ab807a8117 0x1a6c081827d0522 0xa40458567005e) (w 0x10c030807f0036 0x20402740618026 0x9541b6810f120e 0x17643cb8047001e)) (q (w 0x16ac01480390ade 0x8a436d801b080e 0x176a01cc5b70dae 0x1edc5808c9d0886) (w 0x18541728079014e 0x244441e881907ce 0x9f413f81e91226 0x40c5618265038a)))))) (q (q (q (q (q (w 0x804583823f0026 0x10643e2867d0b56 0x11c01785b70dae 0xebc3f6800f04aa) (w 0x1d401c85d90d36 0x6c03080430ade 0x1984567885e80ff 0xc2c777868f0196)) (q (w 0x9f44898eef0c2a 0x2dc081856904ca 0x3c01784190fe2 0x1fc03180970006) (w 0xe42b780750d36 0xa400d80610086 0x87c08740398026 0x954114878b11de))) (q (q (w 0x1dc40b40438052 0xe9409684790372 0x198424684bf05be 0x132424580d9096a) (w 0xf441b7838700e2 0x2a6421284271142 0xa444f88f300ea 0xa52030c42b005e)) (q (w 0x35c16a812d060e 0x2a6421388a1070e 0x1de0d7802f0052 0x99440b82f911f5) (w 0x217403b80130112 0x147c1f6806111da 0x28e428584b10856 0x1c94021808511e2)))) (q (q (q (w 0x101c2d580e701ee 0x239c20c87e30f22 0x954114877f0db6 0xa447f801b001e) (w 0xdbc03d40618072 0x23c451c80778d62 0x1842e1885d04e2 0x95411486db11ce)) (q (w 0xa401c801b001e 0x1ee14a8b5680c3 0x2b0c11a85b91dd9 0x16ac71f88cb04c6) (w 0x1d401488f1005e 0x1ec42e88ed0d36 0x327c02180851cc2 0x101c2d587250616))) (q (q (w 0x3c11486db11ce 0xe403085e70036 0xc2c03d40438052 0x20ec274807680f7) (w 0x217413888f100f6 0x1842f380430b86 0x3c12a82290db6 0x6c014803911ce)) (q (w 0x239c21888ee8073 0x4fc47c40438052 0x23c439080cf10ba 0x1b7406888ef0086) (w 0x8a42d687f10f16 0x239c01c801b0832 0x39c4fc82550052 0x3441bc40438036))))) (q (q (q (q (w 0xa401c80430bb2 0x18601c80d08087 0x6c01484e7012d 0x1ee021807781f2) (w 0xd5c0f487df06b5 0x210c27680ef05d2 0x176436b82f30146 0x257c03d89510b6e)) (q (w 0xa4030801b0d06 0x1ee021825501f2 0x245c021807704a9 0x5c0f0407780f6) (w 0x15d403680ef0542 0xbc4051883d198e 0x15bc2ec86d7008e 0x241c03b89090b6e))) (q (q (w 0x95407c807b122e 0x18402180390036 0x3a5a036c01b001e 0x15645f340778ab2) (w 0x1a4c2f380770292 0xe412a80f90bb2 0x3c030806d0086 0x37449e401b8036)) (q (w 0xba41258ab48073 0x17c4af88430cc6 0x18622a83fe8087 0x28f4526873706d1) (w 0xebc132812080db 0x7cc00340778052 0x1e12f826304b2 0x49a03dc0130036)))) (q (q (q (w 0x1fe00d807b032e 0x217a040c1970731 0x67c0cd883d0146 0x1741ee40859032) (w 0x1ec042ce0d010a 0x4ac07c819700fe 0x6c01a88410052 0x105402d886280ff)) (q (w 0x160c12b842b0122 0x97c19683190446 0xd440f48011003e 0xb7c027806b04c6) (w 0x1b740c2813b028a 0xf742b987670dae 0x65c11485b70b5a 0x4c01a884101f2))) (q (q (w 0x16ac014812b04fa 0x7e03d807f0036 0x217c12f8b0d0975 0x16e0cf819b107a) (w 0x4c00f807f8fce 0x1c009401f8036 0x22e09889668113 0x25e0a481e303c9)) (q (w 0x9a4586826f17cd 0xf6404381a31032 0x23040118726810f 0x5cc2c18301014a) (w 0x3194357823f00ea 0x3e4051825f05e6 0xa401a88410256 0x1ec706801f01a2)))))))) (q (q (q (q (q (q (q (w 0x6a2011c01b032e 0x1ec70680230102 0x8e00d81970026 0xd141a3819f106d) (w 0x494116408184b2 0x97c12c8b0d0972 0x95c0fe8762816f 0xcb415c831d0446)) (q (w 0x84c13183011c42 0xbcc357807504b2 0x3e40cb825f016e 0x16b436e801f01a2) (w 0x6c09580351082 0x16203dc07b0052 0x84c5618257056a 0x1abc6ed807503d2))) (q (q (w 0x3bd41a8814905be 0x96412f82630102 0x7c06880f9032e 0xd442085b70dae) (w 0x166014801b0256 0x1ec02c82630351 0x33c00d80130046 0x1fc009401f803e)) (q (w 0x99a00dc01f0036 0xeec3268af908da 0x1d3c5a88317062a 0x34409a88f709f6) (w 0x10643f888fb0006 0x16f43dd85b70fae 0x2a4200fc0290036 0xd82011c42915e2)))) (q (q (q (w 0xeec011805984c6 0x13ec3a78b510446 0x23ec47b80130006 0x6c2de87bb0052) (w 0x7c0c880d100ea 0x63200fc2290db6 0xde4009812f0862 0x7e014801f11de)) (q (w 0x1a4203dcb0d1a71 0x1ec4254025804a 0x11f203fc01b1512 0x20632686490946) (w 0x5ec3bb807f0b12 0x1f5c07c80f501d6 0x9f40a081490b6e 0x8942fd407f838e))) (q (q (w 0x16243248ddf0c2e 0xb3c00b809f00d6 0x71c03f856f1b42 0x5142db87d70dae) (w 0x2035c27d0282 0x128c23e877506ba 0x193432480e30cc2 0x22fc33f858905a6)) (q (w 0x1b5c13e806b130a 0x1eec2db87d70f52 0x5140a4801b0b7a 0x4c00180d10282) (w 0xf2c301406b803e 0xb7422d8b73062a 0x1fc43c8875f034a 0x254c2de87bb0832))))) (q (q (q (q (w 0x1e4104407f8c2a 0x1fc0bd80f50ade 0x34c4568615021a 0x5240a2806b1376) (w 0x1f14009812f0006 0x7c11486db0832 0x237c64f406b8036 0x175c07e407f9312)) (q (w 0x1b3412f807f0cc6 0x9544b7884b065e 0x1dd40408589130a 0x70c11380ed0002) (w 0x199c13e80d5047a 0x10643f1850101a2 0x255a03fc5b70fae 0x153404140b7836a))) (q (q (w 0x29c37281a516e6 0x124301403b8076 0x4344a9803b0096 0x1f143c88615036a) (w 0x6442de87bb0832 0x92041c2290db6 0x39c012c30b04c6 0xc0e38082817f)) (q (w 0x176407a80f1025e 0x31c0da895a818f 0x3d4075807f016e 0x176412a80e701e2) (w 0x4bc001806b0b2e 0x7c11486db0026 0x3e41ee401f8036 0x4c003801e80d7)))) (q (q (q (w 0x6c34d89ba800f 0x1a6c003401f800e 0x9f407580ba80ff 0xec2e68564816f) (w 0xb3c1048017088a 0x1f143c880b70ade 0x1b5c11486db0832 0x3a5a05bc27d0b6e)) (q (w 0x2dc0218b0d04be 0x9644a988ad0052 0x34c00f8141028a 0x7e0a4807f05e6) (w 0x13c27280170075 0x954731814f07d6 0x34c4568953003e 0x5040a2814900fe))) (q (q (w 0x8a436d84190f22 0x1cbc01485b70dae 0x29ba00bc0070052 0x3d40f6856f0032) (w 0x33a00cc5b70f52 0x79200bc007002e 0x5e00380170d36 0x70c024823d02dd)) (q (w 0x5433380d501e2 0x23c40c688ee803f 0x8a436d8191003e 0x10e01485f70bb2) (w 0x10c079837d03dd 0x23cc44f88f111de 0x64400a801f11ee 0xa411485d90db6)))))) (q (q (q (q (q (w 0x5c00385f70036 0x4c00380cf00fe 0x1ac1318096802b 0x4ac42081970026) (w 0xa400a803500fe 0xd40948840802b 0x1c00a80ce802f 0x6c2003c01304ca)) (q (w 0x2dcc0a58415073e 0x240c05981830df2 0x10643c889091216 0x62448982290ece) (w 0x239c07880f5014e 0x228c48884bd009a 0x341c1d0837e802b 0x7e488890f0dbe))) (q (q (w 0x141c0e8817d0131 0x192432680810596 0x54203801f058e 0x407d87750eaa) (w 0x242c07c80f501e2 0x1ea4473890f1146 0x12f402685b70fae 0x23448440019222)) (q (w 0xe840d84015800e 0x52c36f8d070a9a 0x9fc0f4824d014e 0x140401781031586) (w 0x10643c888a31216 0x12f402685b70f52 0x24442b780c500ea 0x93200fc407121e)))) (q (q (q (w 0x7c483805718b6 0x15bc0628015080e 0x228c25e804d0002 0x244448488e7121e) (w 0x6c01484190f22 0x9ea000c0071226 0x18543ce8917021a 0x6c487890b017e)) (q (w 0x20f407c82551212 0x241c01488e701d6 0x2a8403883e5000e 0x6bc0a380a7026e) (w 0x20f448382f30cea 0x3ac06880f104aa 0x228c07380f901ea 0x1f14488890911ce))) (q (q (w 0x1c48980290832 0x34448340158002 0x242c481867105c6 0x1b6c20c87911146) (w 0x7e48982290ece 0x93421c8019020d 0x13cc3ce8525021a 0x1f143c8861518b6)) (q (w 0x241c02b84190fe2 0x11c00f840701a2 0x242c00080150ade 0xa4473890f1146) (w 0x244c488801b1212 0xdbc26d4001800e 0x27c77c40158dbe 0x88c020829b0bf6))))) (q (q (q (q (w 0x7ac12b8ac302e6 0x228c485801503d2 0x39c4898911121e 0x9542ec80f101ea) (w 0x64403a88e70b2e 0x1c11486db0002 0x20a00ac01b0052 0x3c412a801501a2)) (q (w 0x42ec859701ea 0x2424473890f1146 0xa411486db1222 0x600389130036) (w 0x3d4078807306fd 0x4009401581f2 0x9140038909010e 0x242462d87e68003))) (q (q (w 0x434d89070f22 0x4c00389130832 0x9940038909010e 0xe3c22340018026) (w 0x31cc01384d918ca 0x28c11f82eb024e 0x3e422e86e904aa 0x239c003c00101ce)) (q (w 0xdb43cb40198052 0x1b6c00080190d36 0x1bc4710401f8452 0x39c12f825917ce) (w 0xa4473845d0dd2 0x240c0fb80130002 0x7e11486db003e 0x7c000800706a9)))) (q (q (q (w 0x2013c69b0052 0x1a6c01385d900ba 0x13540724027819e 0x336423483b5075a) (w 0x79c08085831646 0x3e422e86e904aa 0xaf2020c0e70002 0x10400e885d0526)) (q (w 0x10e00f80010052 0x407c82fb04a9 0x9c11486db0086 0x23bc136885c809b) (w 0x1b74021804d003a 0x16b43f886db0f16 0x401484190452 0x760678027003e))) (q (q (w 0x6dc431887b101d 0x88c18c832d06a2 0x98c16f81e904ae 0x1b6c13e8da1059e) (w 0x1b742db86d70452 0x1d42ec813b0b5a 0x4ec15180438ade 0x401485d90026)) (q (w 0x194179404d81a2 0x13400085d90582 0x7600f8027003a 0x24f416480390719) (w 0x7200fc939126a 0x1a6c042401d848a 0x210407c81970002 0xa400e812b006a))))))) (q (q (q (q (q (q (w 0x241c1688902804f 0x1bfc04e404d921e 0x1ac13181850292 0x1dfc34d804d0026) (w 0x65c01382290ece 0xd442080f90036 0x914014801d0256 0x207c05186c2803b)) (q (w 0x7406740279dea 0x13602d8818803b 0x1f423788231685 0x1abc0ca859317be) (w 0xbfc1db839b0a3e 0x7c782857f0292 0x210407c81971dea 0x1e2c3bf86db006a))) (q (q (w 0x1ea420c87e30452 0x9ac000401f8b6e 0x10a430b87d4809f 0x1b7c1eb836f03a6) (w 0x1e404f81e1097a 0xb3414e82631032 0x4e403a8ac303d2 0x40c2ec856f016a)) (q (w 0x16b4396802f000e 0x16f43dd85b70f52 0x6c48788a31216 0x74488802911ce) (w 0x240c020830480af 0x244c027885f00ae 0xa411486db11ce 0x10402180d080af)))) (q (q (q (w 0x40c13e80d08083 0x10e017801d000e 0x23fa02dc1270001 0x2b0c0f480090dd6) (w 0x23b40c5807501a2 0x23e447d885d0b86 0x16c0de804311ee 0x1ea411486db005e)) (q (w 0xa400e801b0b6e 0x2602780570002 0x2402b80410001 0x217402c88ec805f) (w 0x15c0278009005e 0x2601482290db6 0x98c055842b041d 0x65c2bf8541033a))) (q (q (w 0x4c00e80010012 0xdb40004009848a 0x1e00385d8805f 0x23e4477813f10b9) (w 0x1b743f88019000e 0x16b420c85d90f16 0xbcc014801d0452 0x3832003c02f0012)) (q (w 0x8a00cc001032e 0x143412c83bb046e 0x6a411f851f0026 0x1d43c58019004e) (w 0x4ac07c86af0452 0xbcc00380351082 0x240008029005e 0x2003c01d0036))))) (q (q (q (q (w 0x40412a401980ca 0xa4138845d01f2 0x272013c001036e 0x9c0c782c103fe) (w 0x1b6c00380090032 0x13400940198452 0x36cc3608036804f 0x2b403d8b0d1cfa)) (q (w 0xbe089825904be 0x1ac22c869305b5 0x3bd400f81490d5e 0x9c0098259005e) (w 0xd442080f905d6 0xa413881b70032 0x1c00d80090002 0x2c8c66c85508033))) (q (q (w 0x8a436d82750b06 0x2400c80070002 0xabc475401b85d6 0xbac00d801f91de) (w 0x1c004801d0052 0x1ba42ec401b8032 0x6c0df801f0002 0x1c00e80010052)) (q (w 0x6004801905e6 0x1a200dc06d1259 0xbd4013801b00fa 0x3e42de86af05d6) (w 0x401a88410256 0x74003801905e6 0x612280090052 0x4c22d826513a1)))) (q (q (q (w 0x1f5428e40078002 0x11b4003851f0d4a 0x22442c486490c9a 0x16f43dd85b70fae) (w 0x59c41940078002 0x2adc3868ab510aa 0x113437040099132 0x4c003800900ee)) (q (w 0x222c20c87e30f8a 0x4440827d0006 0xbac34d80d1026a 0x9646788008800f) (w 0x199c009832d06a2 0x1c06884190fc6 0x1e00088811116 0x283c0098c5b15b9))) (q (q (w 0x440888890452 0xbac00080071116 0x204462d8894800f 0x1c43f40099112) (w 0x30a003c0010052 0x37cc0504019898e 0x11b412a858b0f46 0x2afc3a086490666)) (q (w 0x9f42d586630302 0x16dc3eb85ad0e5a 0x24f43318ad88037 0xbdc001401d926a) (w 0x9e27988ee803f 0x10fc0288473182d 0x28a43f780d50ca2 0x223442a8dc70c6e)))))) (q (q (q (q (q (w 0x22017c2290f16 0x8a4507802f0366 0x22042fb8407000e 0x444488951116) (w 0x14dc340402f8d36 0x21540d986e0806f 0x1f143f8844d006e 0x4440888b0832)) (q (w 0xda017c02f000e 0x1a6c00c40378c2a 0x7c01780011116 0x44458885112a) (w 0xbe067801f805e 0x21540d980d10011 0x44408895006e 0x8a420c8a0f0fe2))) (q (q (w 0xbc001801f000e 0x1e122802f00c6 0x95441980650201 0xf40db87ff05d2) (w 0x226444083bf156e 0x16dc3eb84190fc6 0x22240678001112a 0x1c00fc0010d36)) (q (w 0x29ec55b87f2805f 0x1f5c00088811122 0x215201bc0d10b6e 0x10609f803d86da) (w 0x220444980439112 0x1b74114878b0002 0xdc20c87f10b5a 0x10ac68e8582806f)))) (q (q (q (w 0x224c44285cb053e 0x13644a88911132 0x1c0178001006e 0xde02280ce805f) (w 0x11642a83350d36 0x964678835f06a1 0x9b4027c8550026 0x2204067869b1112)) (q (w 0x16b436e81170f16 0x444a84190fe2 0x215419a803680af 0x1160db8044806f) (w 0x15e000888100ae 0x215409f81271111 0x1cd4408405986da 0x118202dc885112a))) (q (q (w 0xc6c2bf82930a3e 0x166449805900b6 0x4d41dd846d0a39 0x9f43338b510c9a) (w 0x1eec2db87d714f6 0x147c06888930b7a 0x4fc19a86811112 0x113402c81b710aa)) (q (w 0x220444a88911126 0x1b74114878b0002 0x16620c87f10b5a 0x914003802f00ae) (w 0x1a6c00d8888805f 0x22644408879111a 0x6e0008cf30bee 0xa4c4084057805e))))) (q (q (q (q (w 0x49c442805b8e6a 0x1760008893112a 0x5fc42a851f0de5 0x22240208885027e) (w 0x224c44a888100ba 0x16b436e82290f16 0x10600084190fe2 0xebc4e181e91be1)) (q (w 0x16b4396888101a2 0x1040de883305d2 0x222202ec0011132 0x6dc42a805d027e) (w 0x1e2c36e87f10082 0x224c11485ad0832 0xbc003888100ae 0x73c08f40578002))) (q (q (w 0x1a60fe801280cb 0x4a035c2510025 0x2dac009406d849e 0x1ce0b0801280e3) (w 0x4a03bc1730025 0xe4c009407984b6 0x1f6109801280f7 0x4a03fca2d0025)) (q (w 0xfc009408183ea 0xae0158012807f 0x4a041c6bf0025 0x5a400940858722) (w 0x960128012810f 0x2102009c0230025 0x2240034023806a 0x1e000802910fe)))) (q (q (q (w 0x1f146d082df0d59 0x3442d6872d0832 0x394419a89990cc2 0x49c1868855037a) (w 0x2254226800f06da 0x2204003802900ba 0x17634d80011126 0x1742f0820115e9)) (q (w 0xbc02ec0070d36 0x22041b68036805f 0xde01780070002 0x106429687f10d01) (w 0x2224226836d10aa 0x1c01b8881005e 0x1b7409f408d8002 0x16b442a87f10f16))) (q (q (w 0x23403084190452 0x444088931112 0xbe0038037005e 0x366c444826d0079) (w 0x1fc43c586dd0d36 0x220420c82290b5a 0xde2fb80070002 0xf60038a0b00b1)) (q (w 0x224c01e805d0085 0x1fc40cb80011102 0x1b74114878b0832 0xbc00380370b5a) (w 0x1c122801e805f 0x5942bf401b8036 0x467985830bd2 0x1c022801b000e))))))))) (q (q (q (q (q (q (q (q (w 0x10200dc0011102 0x6c0038057032e 0x1794027401f848a 0x224c02d88890b2a) (w 0x225201bc44d112a 0x221401b8d1b0e6a 0x159c00088811126 0x7c003801b005e)) (q (w 0x14b43a44007848a 0x4003887e8037 0x17a40ad40018052 0x2612003c5830afe) (w 0x344c54d401f817a 0x2a42278426805f 0xf630d89d2806f 0xe649680390bdd))) (q (q (w 0x106449887b1051 0xdcc3c683771d71 0xb4442540398072 0x58a021c83f1086) (w 0x2022c2290efe 0x1a74000404f861e 0x1663a7898880af 0x1d3c02dc06f1269)) (q (w 0x264205821080bb 0x225400f82850fd2 0x23ec45f89771272 0x279c20c879100ba) (w 0x1644c9405d8b5a 0x1861758bb080b3 0x1be4b2849d0bf5 0x7a44e385fd02f1)))) (q (q (q (w 0x172c0ee408d8dd6 0x16e02d84190f8a 0x2b3c01ec4ef0079 0x2e0c29c838304f2) (w 0x7c33f8625054a 0x16c47d8939130a 0x275420c87f10f22 0x16e2db87d70b82)) (q (w 0x259a04bc69f0001 0xa34000406f80de 0x27619e80008133 0x204fc2330001) (w 0x56400040a1864e 0x2a60ab80008147 0x2055c1510001 0xd0400040ad8652))) (q (q (w 0x2d60a680008167 0xa0a05bc32b0001 0x5ac00040bb809e 0x2fe1928000817b) (w 0x2063c1090001 0xcfc00040cb87e2 0x3461908000819f 0x552069c3230001)) (q (w 0x295c00040d5809e 0x366027817c81af 0x2039c0730001 0x13c38340dd99aa) (w 0x38e2d8800081c3 0x2072c04f1c9d 0xcec00040ef8abe 0x3ee306800081e3))))) (q (q (q (q (w 0x207ec22f0001 0xfc00041018902 0x30602780c0807f 0x2015c02b0001) (w 0x13c04341038516 0x13e02780e8810f 0x1f2000cbef0001 0x19e449e407180e2)) (q (w 0x28e427388991312 0x191a03ec30d0502 0x224a074c4fb1ae2 0x396457641058e52) (w 0x41c02a8956820f 0x10ec01e405582f2 0x1e7427981eb06c6 0x20ac00f85fb0c22))) (q (q (w 0x26144ad88fb0c4a 0x2a6c14d836f00aa 0xbac29f806b03ae 0x1f8c3e2800300b2) (w 0x17044ea84190fe2 0x88c03780cb018e 0x18541d5403d80ae 0x1d3c47b410792ae)) (q (w 0xf604b803c8213 0x2bc1b7806b1535 0x8c045805909ce 0x25c114877f007a) (w 0x15c111806f0196 0x7430a86ba807b 0x762db87d70cfe 0x2be0d781b30ce5)))) (q (q (q (w 0x9dc07882eb0ce5 0x1e4402e81cb003a 0x7602c80570832 0x11d40af8e630089) (w 0xd4011807d09ce 0xc02c801d00bb 0x15c03782290efe 0x7604b8223007a)) (q (w 0x2da01ec08d020d 0x19fc61e8277065a 0x18c01e895b0c4a 0x1f1401f80570006) (w 0x17044ea84190fe2 0xee202cc5b70fae 0x2cc05b82eb04ee 0xfc02b805b0396))) (q (q (w 0x1dfc001806300ba 0x16401f80570452 0x109200ec097003a 0xadc49840598bfa) (w 0x9e682802680b7 0x176111809f0215 0x2b400ec01d0179 0x3d424f846280df)) (q (w 0x191c16385b50f3a 0x1764328859706c6 0x23ec312867f003e 0x25dc4c2889512b6) (w 0x101c09a8003007a 0x1f1401585ad13ce 0x17044ea84190fc6 0x1bc02b85b70fae)))))) (q (q (q (q (q (w 0x1f605e8097003a 0x2754175803d05b1 0xc20c85c10f8a 0x1f405e802b00ae) (w 0x24e201ec09700de 0x1be4c2895b0cda 0x1f1417580550065 0x2dca019c4190fe2)) (q (w 0xcc4c9893d0e3e 0x1e4409a80030032 0x7401e80570832 0x256a001c0bd012e) (w 0x11d402b892d05ae 0x255c14489348067 0x1abc30a85d5002e 0x1ef4114878b01f2))) (q (q (w 0x224202ac0230b82 0x5e02a8879002e 0x22544ad80211271 0x90c00b88bf130a) (w 0x15c045811b09ce 0x8c09a84190fc6 0x25c01e80030256 0x15c0314003803a)) (q (w 0x398a001c003002f 0x8a42ec878b137e 0x86c4ad401d861a 0xdbc37e8475115a) (w 0x13940178a9b0022 0xfac0a78075008e 0x16b44f3841901f2 0x462db87d70ada)))) (q (q (q (w 0x29c328823905f1 0x3dc44f88fb049a 0x6440258e6301e6 0xc3400e818f0b2e) (w 0x10643c885ad13ce 0x762db87d70ada 0x19c45b983f5074d 0x1e442d689e70866)) (q (w 0x1ef411487670832 0x10643e2805b0b82 0x11143f480e48043 0x15bc40f80b101ea) (w 0x4c03a85fd0322 0x2d4411180510776 0x255c4ac85890e9e 0x16b44f388ef12b6))) (q (q (w 0x4e02b85c10f7a 0x1d3c3a4823d01b1 0x11b45a0865b1696 0x13cc292843909ae) (w 0x101c2b780e701ea 0x51c0a185b70fae 0x2d0432282ce807b 0x109401d83bb03da)) (q (w 0x10ac21f88bb12e6 0x27ac11184f30e9e 0x62454d836f071e 0x1cb407d803d00ea) (w 0x275420c87910b5a 0x51c0a180570b82 0x474317403b8026 0xf64c186150a4a))))) (q (q (q (q (w 0xeec2158059102d 0x13ec5a884f318b6 0x1e4401e803b11f2 0x15c2e087bd0832) (w 0x177201dc5f30026 0x6ac00a803d8f62 0x3b41b7803c802b 0x15bc03a80c51536)) (q (w 0x13cc3ce83a3002a 0x261447d801f1316 0x51c01d88bf12ee 0x3ec203867d0286) (w 0x4c02b85c113aa 0x37a00ac013036a 0xa8405d83c10e36 0x2d4432384e509be))) (q (q (w 0x23e427d86550cd6 0x11d4008814311f6 0xc342b6801d042a 0x3ec2038013002a) (w 0x16dc3eb85c10f7a 0x17f4332401180ae 0x2453d842b0bfe 0x22440618893089a)) (q (w 0x17043de84190f22 0xc04b801100ae 0xbdc4ac4003817a 0x18fa004c92d12b6) (w 0x1bc4c540119cf2 0x69a009c0110866 0xa9c33480e10b9e 0x18143178589047a)))) (q (q (q (w 0x10e449a8e79126e 0x1f1402b805b0042 0x17044ea84190fe2 0x560a3852509e6) (w 0x24e44c581bb009d 0x50c0a38015003e 0x279c02b84b7036a 0x562e087bd0b5a)) (q (w 0x1424267840b02a5 0x3e41f58143028e 0x54186823b08ea 0x302c1d180130386) (w 0x73400484f30a4a 0x1e443bf878b0f7a 0x8a42e0802713ce 0x6402b85ad0832))) (q (q (w 0x22404b8003017a 0xe0148245002e 0x2605580b503b1 0x17a009c5270d15) (w 0x8a436d81930d42 0x22443a78892802b 0xd940998424802f 0x256200cc487014a)) (q (w 0x370200ec9570e9e 0x4f403a85d90032 0xdb42f981cb0d42 0x1d41f580e88033) (w 0x1b6c186802f08ea 0x7e2db87d70452 0xc00280190039 0x5c00e801f0446))))))) (q (q (q (q (q (q (w 0x32c1118103000a 0x6604b800300ae 0x7e186818b06e5 0x454010c09d1c41) (w 0xdbc1c7801f004f 0x1dfc00c84fd00ce 0xc04b80570452 0x6403582028033)) (q (w 0x209a00cc00300ae 0xbec020887b04a6 0x17043de82290db6 0xee13882ae805f) (w 0x6400882eb005e 0x40c002801d002e 0x25c00180570446 0x11e22e885c807b))) (q (q (w 0xc4c1778d830085 0x3a40e580f90166 0xc3411d8475027a 0x1e2c3bf86db007a) (w 0x442db87d70452 0x1400e80170032 0xc02b82230206 0x256a01ec245012e)) (q (w 0xbc037401d803a 0x9c01d845d0082 0x1ef411486db05d6 0x88c00e80110b82) (w 0x260a017c057009a 0x15b41a9898f05da 0x1f5c026802f061a 0x4400e83f50b6e)))) (q (q (q (w 0x15c2e087bd0446 0x64c00a8046805f 0x222200ac2290db6 0x224444988850cda) (w 0xf4122802e8077 0x6600180970032 0x1d343c78f290ea5 0x10643e289eb00e6)) (q (w 0x26d452e402f81f6 0x3ec01784fd007b 0x2c010818a805f 0xbac19c809109ae) (w 0x39c03985590a7e 0x1b6c4f580750326 0x62c01c400b8452 0xc401384db061a))) (q (q (w 0x62a010c9c7005a 0x1d41548193004e 0xbc026800b0042 0x1dfc36d8019007e) (w 0x25c00180570452 0x1134354400b848a 0x6644988851112 0x23e442e8a5311d5)) (q (w 0x2f2010c8ef04e2 0x42447d400b8016 0x5c44a402d91f2 0xbe06483c6802f) (w 0x27aa018c0ad0015 0x69a01ec0fb007a 0xd0c1b1831f0a52 0x222453d85cb15da))))) (q (q (q (q (w 0x22444498ab7112a 0x1b6c4ea8191111a 0x8a42e087e30fe2 0x1d401584070832) (w 0x4d402b8245007a 0x10e04b80310016 0x842ec82fb0619 0x2c09a80030476)) (q (w 0x15c114878b0db6 0xc02680970086 0x39a2023c04300ae 0x98422e82050432) (w 0x1d40c389c706c2 0x4d400185d90322 0x182a025c2290db6 0x304024857d0856))) (q (q (w 0xfcc239847b0482 0x29ec28785ff0a3e 0x22242ca803b0c72 0x22344488893110a) (w 0x1e2c3de80470096 0x10c02b82290b82 0x4d40018031012e 0x82005c0bd0016)) (q (w 0x8a43c586db0b2e 0x26c42674031861a 0x7407c847500d6 0x8a43bf8223002e) (w 0xe640e5403b848a 0x8c07c86af0172 0x10e20c87f1032e 0x224455b80d70209)))) (q (q (q (w 0xac01e80750086 0x9142db87d70076 0x25c07d812b0046 0x2f4001800b00ae) (w 0x10e0c2868a8077 0xd4008801d0ab6 0x2c3408840118046 0x11e29f855901e2)) (q (w 0x8c42ad804305ad 0xfc01c80470a36 0x147c21580110446 0x3e404b857f0b06) (w 0x65c0018245009a 0x2c01a812b0046 0x8a43c5877f0ece 0x15c01d85c113aa))) (q (q (w 0x320c13c81a08023 0x2afc28f842b0a06 0x7ec2bf85830cc6 0x11432d86fd09c2) (w 0x3e404b809b0066 0x65c0018245009a 0x2c0958023006a 0x10643f887e30f8a)) (q (w 0x16dc3eb85c113aa 0x4409a80570076 0x9c0d4400b817a 0x40429f81d68023) (w 0x1d3c4384027818e 0x176472d813d10de 0x7400b802d0dd2 0x88c01381b7048a)))))) (q (q (q (q (q (w 0x1a00ec00b0006 0x1cc0ef4033848a 0x6f401e8075002a 0x2da01cc033036e) (w 0x271c1a6834f0c6a 0x6dc0de801500ea 0x222453d8554802b 0x5401dc891110a)) (q (w 0x17043de80330072 0x15c04b801d048a 0x5605e80030016 0x5c016845d0bb1) (w 0x27c0698cf9048a 0x4d400580030446 0x1d141864017802a 0x64426b888910aa))) (q (q (w 0x5746a580750192 0xc07d836d007a 0x8a43c586db026a 0x25c00a801700ae) (w 0x11743748024802f 0x842ec803101ce 0x5c01d82290f16 0x4d400185c10f7a)) (q (w 0x2c00a809700ae 0x21c200ac0bd048a 0x1a00bce5b0d6e 0x2c00a8245032e) (w 0x14a001c0bd0006 0x1e34589bf0786 0xa005c3f91039 0x1b46f840038052)))) (q (q (q (w 0x2f40018057075e 0x7617583ce802b 0x17d404e80cf05f9 0x5405b80e30102) (w 0x1ce44ad40218006 0x139c28581db0f3a 0xdbc38b801e804b 0x940318e21006e)) (q (w 0x19414b89c905d6 0x46401080d1012e 0xebc07f830d0056 0x5600a800300ae) (w 0x264006c5590019 0x8429f8015003f 0x148c0578a92802b 0x102012c063079e))) (q (q (w 0x2c15682310e6a 0xce4648830d0a36 0xd440128e21036e 0x9dc14b82ab05d6) (w 0x8a4507878b0db6 0x5400f85b70fae 0x15c01080d1012e 0x15641fb400b8a7e)) (q (w 0x344005819706a2 0x91405e80210a7e 0x5610e88ea8017 0x23bc42e813d0a79) (w 0x7e43f88f911d6 0x86444852d0d15 0x23c2016c0ad0015 0x3e4041885d0026))))) (q (q (q (q (w 0xc32009c30d0bb2 0x3fc4508743086e 0x2d405583af00fe 0x18541584031826a) (w 0x10dc47d88f911de 0xc3401881cb0042 0x4d4001802b01fe 0x15c1d7802d0016)) (q (w 0xc046814031812e 0xbec03180250ce6 0x283c175807706c2 0x9603a80e70452) (w 0xc05a80ab00c9 0x271c04080248067 0x8ec0c8830d00ea 0x2c09a80030bb2))) (q (q (w 0x1b6c04b83af005a 0x15c01882290f16 0x1ec0198854804b 0x2214355830d0a7a) (w 0x1e2c01288931112 0xebc04b80310452 0x2c09a800300ae 0xc60488ac4804b)) (q (w 0x181a012c2450049 0x187417a882b0a5a 0x18c0cd8e0d103e 0xcc0e580610042) (w 0x25c0118197026a 0xc03f802b00ae 0xae0058025005a 0xb600181190065)))) (q (q (q (w 0x2a405182eb0061 0x1c175881e8063 0x4d4355851b0336 0x8a43c58023006a) (w 0xc41758010800f 0x72c0308063000e 0x9401583af005a 0x2f4122800b00ae)) (q (w 0x19dc24940078052 0x2e04c82bf019a 0x36c00580dd0129 0x2e05f80970606) (w 0x5c09e860712b1 0x1fc472d868f0cc2 0x25c54984190026 0x2f2c0eb80870606))) (q (q (w 0x46063809f075e 0x10ac2128acb0af9 0x1420c87c50aca 0x32c04b800b0022) (w 0x2f2c0eb81030132 0x1b42df85c9018e 0x1c007809f075e 0x309a005c00300d6)) (q (w 0x262c49c895b003a 0x1743b387c503ba 0x4604f82290832 0x207a00bc2070de5) (w 0xbac07e880f081e 0x10ac73c85830c32 0x1b6c3e28565193a 0x8a420c8019003e)))))))) (q (q (q (q (w 0x25c0088005002e 0x17241b7800b1802 0x1b42df82c50b8e 0x27c1d782230206) (w 0x185464e40058006 0x1bf423a895912b6 0x643e2801501f2 0xc342e4836f0832)) (q (w 0x1ec2df85c7012e 0x88c0018069010a 0x9a005c09f075e 0x1c0058005032e) (w 0xc340098020800b 0x1605680048017 0x36b474b801b1c25 0xcb405982491cfa))) (q (q (w 0x38c04080570002 0x60018097000a 0xc0c05b86950d1d 0x140038001013a) (w 0xebc040800c8003 0x36000800300ae 0x3404c809d016d 0x5d2000c0050002)) (q (w 0x2b143a1830d01f2 0x2d4055800f1142 0x2152006c0010006 0x87a005c00b0026) (w 0x8442a40118b2e 0x1b6c3c5800b0022 0x3c18680a10452 0x4d40018097001a)))) (q (q (q (w 0x30245f6400b8002 0x1d0c3c783090786 0x2ac06a80ef0392 0x3609a8003016a) (w 0x222442a852d0c71 0x342ac81d4801f 0xc02b83af0102 0x3600080970016)) (q (w 0x24c22d81b50951 0xbc09140119526 0x3ac00884d702da 0xc3409a85d901ce) (w 0x1b6c3c5800f0b2e 0x15c09a801f0452 0x2c04b800d0012 0x2a12000c0070002))) (q (q (w 0x2603489c701c6 0x2e03c85fd00e1 0x6a4185808f047d 0x1c005808906da) (w 0x156417e400b832e 0xebc040800b1802 0x24000803500ae 0x65c0808003000a)) (q (w 0x1c00280090002 0xa412280bd0006 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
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
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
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
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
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
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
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
  intro h23 h31 h55 h59 h61 h62 h79 h88 h95 h96 h97 h108 h119 h125 h126 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2456429 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3881,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z964,(R u98 Z1944 98),(R (R Z2722 u55 55) u61 61)⟩,⟨⟨Z318,(R Z3965 u79 79),Z318,Z318⟩,Z1254,Z2089,(R Z3092 u59 59)⟩,⟨⟨Z547,Z4051,Z547,Z547⟩,(R u96 Z1432 96),Z2276,Z3489⟩,⟨⟨Z723,Z4150,Z723,Z723⟩,Z1769,(R (R Z2485 u111 111) u128 128),Z3726⟩⟩,⟨⟨⟨Z113,Z3909,Z113,Z113⟩,(R u82 Z1012 82),(R (R Z2005 u111 111) u119 119),(R u62 Z2773 62)⟩,⟨⟨(R u88 Z387 88),Z3984,(R u88 Z387 88),(R u88 Z387 88)⟩,(R u18 Z1297 18),(R u34 Z2122 34),(R (R u125 Z3175 125) u126 126)⟩,⟨⟨Z594,Z4091,Z594,Z594⟩,(R u125 Z1480 125),Z2330,Z3563⟩,⟨Z784,(R u34 Z1802 34),(R u34 (R u18 Z2561 18) 34),Z3773⟩⟩,⟨⟨⟨Z194,Z3929,Z194,Z194⟩,(R u18 Z1083 18),Z2029,Z2920⟩,⟨⟨(R u65 Z443 65),Z4010,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1341,Z2177,(R u63 Z3270 63)⟩,⟨⟨Z630,Z4115,Z630,Z630⟩,(R u96 Z1529 96),Z2359,Z3604⟩,⟨(R u18 (R u1 Z833 1) 18),Z1860,(R Z2643 u119 119),Z3816⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3947,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u88 Z1215 88),Z2055,Z2965⟩,⟨⟨Z498,(R Z4030 u23 23),Z498,Z498⟩,Z1397,Z2226,Z3343⟩,⟨⟨(R Z668 u79 79),Z4133,(R Z668 u79 79),(R Z668 u79 79)⟩,(R u98 Z1735 98),(R u63 Z2399 63),Z3680⟩,⟨(R u82 Z910 82),(R Z1901 u97 97),Z2679,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3885,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z972 18),Z1959,(R u125 Z2734 125)⟩,⟨⟨Z336,(R Z3971 u79 79),Z336,Z336⟩,Z1264,Z2096,Z3112⟩,⟨⟨(R Z559 u79 79),Z4056,(R Z559 u79 79),(R Z559 u79 79)⟩,(R u96 Z1438 96),(R Z2297 u61 61),Z3496⟩,⟨⟨Z735,Z4156,Z735,Z735⟩,Z1779,Z2499,Z3738⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3913,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1044 u23 23),(R (R Z2010 u111 111) u119 119),(R Z2804 u126 126)⟩,⟨⟨Z401,Z3994,Z401,Z401⟩,Z1311,(R u34 Z2137 34),(R u62 Z3197 62)⟩,⟨⟨Z612,Z4099,Z612,Z612⟩,(R u125 Z1493 125),(R u62 Z2335 62),Z3577⟩,⟨Z792,(R u34 Z1813 34),(R u98 (R u82 Z2587 82) 98),Z3787⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3933,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u88 (R u82 Z1113 82) 88),Z2039,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u65 Z450 65),Z4014,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1363 u31 31) u59 59),(R Z2191 u59 59),Z3319⟩,⟨⟨Z634,Z4119,Z634,Z634⟩,(R Z1551 u126 126),Z2370,Z3633⟩,⟨(R u82 (R u65 Z859 65) 82),Z1872,Z2647,Z3828⟩⟩,⟨⟨⟨Z244,Z3952,Z244,Z244⟩,(R u96 (R u88 Z1222 88) 96),Z2060,(R u62 Z2971 62)⟩,⟨⟨Z517,Z4036,Z517,Z517⟩,Z1404,Z2230,Z3432⟩,⟨⟨Z675,Z4137,Z675,Z675⟩,(R u98 Z1740 98),Z2440,Z3688⟩,⟨Z917,(R u34 Z1910 34),Z2690,Z3861⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z3897 u79 79),Z88,Z88⟩,(R u88 (R u82 Z997 82) 88),(R Z1979 u55 55),(R Z2749 u119 119)⟩,⟨⟨(R Z348 u79 79),(R Z3975 u79 79),(R Z348 u79 79),(R Z348 u79 79)⟩,Z1274,Z2106,(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨⟨(R Z564 u79 79),Z4060,(R Z564 u79 79),(R Z564 u79 79)⟩,Z1452,Z2307,Z3506⟩,⟨⟨(R Z748 u31 31),Z4162,(R Z748 u31 31),(R Z748 u31 31)⟩,Z1791,Z2525,Z3758⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3918,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1063,Z2018,(R Z2880 u55 55)⟩,⟨⟨(R u1 Z417 1),Z3999,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1323 82),(R u98 Z2160 98),(R u62 (R Z3201 u61 61) 62)⟩,⟨⟨(R Z616 u108 108),Z4106,(R Z616 u108 108),(R Z616 u108 108)⟩,Z1508,Z2342,Z3585⟩,⟨Z816,(R u98 Z1829 98),(R (R Z2616 u55 55) u59 59),Z3793⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3937,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u88 Z1158 88),Z2043,(R u125 Z2944 125)⟩,⟨⟨Z460,(R Z4022 u23 23),Z460,Z460⟩,Z1370,Z2211,Z3327⟩,⟨⟨Z652,Z4124,Z652,Z652⟩,(R (R u96 (R Z1655 u95 95) 96) u128 128),(R Z2380 u126 126),Z3641⟩,⟨(R u18 Z894 18),Z1880,Z2655,Z3832⟩⟩,⟨⟨⟨Z281,Z3956,Z281,Z281⟩,(R u96 (R u88 Z1226 88) 96),Z2067,Z2994⟩,⟨⟨Z524,Z4041,Z524,Z524⟩,(R u96 Z1421 96),Z2236,Z3456⟩,⟨⟨Z695,Z4142,Z695,Z695⟩,Z1751,Z2456,Z3697⟩,⟨(R Z940 u23 23),(R u34 Z1918 34),Z2696,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3902,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u88 (R u82 Z1008 82) 88),Z1985,(R u62 Z2761 62)⟩,⟨⟨Z366,(R Z3979 u79 79),Z366,Z366⟩,Z1286,(R Z2115 u97 97),(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨Z587,Z4081,Z587,Z587⟩,(R (R Z1469 u31 31) u61 61),(R u125 Z2319 125),Z3525⟩,⟨Z778,(R Z1796 u97 97),Z2541,Z3763⟩⟩,⟨⟨⟨Z184,(R Z3922 u23 23),Z184,Z184⟩,Z1074,Z2025,(R u88 Z2901 88)⟩,⟨⟨(R u1 Z426 1),Z4006,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1331 82),Z2171,(R u63 (R u62 Z3265 62) 63)⟩,⟨⟨Z620,Z4110,Z620,Z620⟩,(R u62 Z1520 62),(R u62 Z2348 62),Z3593⟩,⟨(R u96 Z820 96),(R Z1850 u108 108),Z2630,Z3801⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3942,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u96 (R u88 Z1210 88) 96),Z2047,(R u125 Z2955 125)⟩,⟨⟨Z489,(R Z4026 u23 23),Z489,Z489⟩,(R (R Z1390 u95 95) u123 123),(R (R Z2220 u108 108) u123 123),Z3335⟩,⟨⟨Z664,Z4128,Z664,Z664⟩,(R u34 (R u1 Z1669 1) 34),(R u63 Z2392 63),Z3654⟩,⟨(R u82 Z903 82),Z1892,Z2670,Z3839⟩⟩,⟨⟨⟨Z305,(R Z3961 u79 79),Z305,Z305⟩,Z1239,Z2080,(R Z3016 u126 126)⟩,⟨⟨Z531,Z4045,Z531,Z531⟩,(R u96 Z1426 96),Z2242,Z3464⟩,⟨⟨Z718,Z4146,Z718,Z718⟩,Z1764,Z2461,Z3716⟩,⟨Z960,(R u98 Z1937 98),Z2706,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3882,(R u65 Z24 65),(R u65 Z24 65)⟩,Z966,(R u98 Z1948 98),(R (R Z2724 u55 55) u61 61)⟩,⟨⟨(R Z323 u23 23),(R Z3967 u79 79),(R Z323 u23 23),(R Z323 u23 23)⟩,Z1256,Z2091,(R Z3093 u59 59)⟩,⟨⟨Z548,Z4053,Z548,Z548⟩,(R u96 Z1433 96),Z2283,Z3491⟩,⟨⟨Z725,Z4153,Z725,Z725⟩,Z1770,(R (R (R Z2486 u108 108) u111 111) u128 128),Z3729⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3910,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1023,(R Z2007 u119 119),Z2776⟩,⟨⟨Z392,Z3985,Z392,Z392⟩,(R u18 Z1299 18),(R u34 Z2125 34),(R u62 Z3193 62)⟩,⟨⟨Z596,Z4093,Z596,Z596⟩,Z1481,Z2331,Z3572⟩,⟨Z786,(R u34 Z1810 34),(R u98 (R u82 Z2577 82) 98),Z3774⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3930,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u18 Z1094 18),Z2030,Z2922⟩,⟨⟨(R u65 Z446 65),Z4011,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1343,Z2179,(R u63 Z3272 63)⟩,⟨⟨Z631,Z4116,Z631,Z631⟩,Z1532,Z2362,Z3613⟩,⟨(R u18 (R u1 Z836 1) 18),Z1866,(R Z2644 u123 123),Z3823⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3949,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u96 (R u88 Z1216 88) 96),Z2056,(R u62 Z2966 62)⟩,⟨⟨(R Z506 u66 66),(R Z4031 u23 23),(R Z506 u66 66),(R Z506 u66 66)⟩,Z1398,Z2227,Z3363⟩,⟨⟨(R Z670 u79 79),Z4134,(R Z670 u79 79),(R Z670 u79 79)⟩,(R u98 Z1736 98),(R u63 Z2401 63),Z3682⟩,⟨(R u82 Z912 82),(R Z1903 u97 97),Z2680,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3886,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z973 18),Z1962,(R u125 Z2743 125)⟩,⟨⟨Z342,(R Z3972 u79 79),Z342,Z342⟩,Z1265,Z2097,(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨⟨(R Z560 u79 79),Z4057,(R Z560 u79 79),(R Z560 u79 79)⟩,(R u96 Z1439 96),(R Z2299 u61 61),Z3500⟩,⟨⟨(R Z745 u31 31),Z4158,(R Z745 u31 31),(R Z745 u31 31)⟩,Z1780,Z2511,Z3739⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3914,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1046 u23 23),Z2011,(R Z2805 u126 126)⟩,⟨⟨Z406,Z3996,Z406,Z406⟩,(R u82 Z1316 82),(R u98 Z2148 98),(R u62 (R Z3198 u61 61) 62)⟩,⟨⟨(R Z613 u108 108),Z4103,(R Z613 u108 108),(R Z613 u108 108)⟩,(R Z1494 u95 95),(R u62 Z2337 62),Z3578⟩,⟨Z795,Z1824,Z2594,Z3789⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3934,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u88 (R u82 Z1115 82) 88),Z2040,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u65 Z452 65),(R Z4017 u23 23),(R u65 Z452 65),(R u65 Z452 65)⟩,(R (R Z1364 u31 31) u59 59),(R Z2193 u59 59),Z3321⟩,⟨⟨Z643,Z4120,Z643,Z643⟩,(R u96 (R u88 Z1643 88) 96),(R Z2376 u126 126),Z3635⟩,⟨(R u82 (R u65 Z862 65) 82),Z1874,Z2652,Z3829⟩⟩,⟨⟨⟨Z249,Z3953,Z249,Z249⟩,(R u96 (R u88 Z1223 88) 96),Z2063,(R u62 Z2977 62)⟩,⟨⟨Z518,Z4038,Z518,Z518⟩,Z1410,Z2231,Z3434⟩,⟨⟨Z692,Z4138,Z692,Z692⟩,(R u98 Z1742 98),Z2446,Z3689⟩,⟨Z926,(R u34 Z1911 34),Z2691,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3899,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z998 82),(R Z1982 u55 55),Z2753⟩,⟨⟨(R Z350 u79 79),(R Z3976 u79 79),(R Z350 u79 79),(R Z350 u79 79)⟩,Z1282,(R Z2111 u97 97),(R (R Z3123 u108 108) u128 128)⟩,⟨⟨Z565,Z4061,Z565,Z565⟩,Z1453,(R u125 Z2308 125),Z3517⟩,⟨⟨(R Z749 u31 31),Z4163,(R Z749 u31 31),(R Z749 u31 31)⟩,Z1792,(R Z2537 u97 97),Z3759⟩⟩,⟨⟨⟨Z146,(R Z3919 u79 79),Z146,Z146⟩,Z1064,Z2019,(R (R Z2881 u24 24) u55 55)⟩,⟨⟨(R u1 Z421 1),Z4000,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1325 82),(R u98 Z2161 98),(R u62 (R Z3202 u61 61) 62)⟩,⟨⟨(R Z617 u108 108),Z4107,(R Z617 u108 108),(R Z617 u108 108)⟩,(R u62 Z1509 62),(R u62 Z2343 62),Z3587⟩,⟨(R u96 Z817 96),(R u98 Z1837 98),(R (R Z2619 u55 55) u59 59),Z3794⟩⟩,⟨⟨⟨Z218,Z3938,Z218,Z218⟩,(R u88 Z1161 88),Z2044,(R u125 Z2945 125)⟩,⟨⟨Z471,(R Z4023 u23 23),Z471,Z471⟩,Z1375,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3328⟩,⟨⟨Z653,Z4125,Z653,Z653⟩,(R u34 (R u1 Z1663 1) 34),(R u63 Z2385 63),Z3642⟩,⟨(R u18 (R Z900 u2 2) 18),Z1881,Z2656,Z3833⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3957,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u96 (R u88 Z1228 88) 96),Z2070,Z2995⟩,⟨⟨Z525,Z4042,Z525,Z525⟩,Z1423,Z2239,Z3460⟩,⟨⟨Z703,Z4143,Z703,Z703⟩,Z1752,Z2458,Z3701⟩,⟨Z948,(R u34 Z1922 34),Z2697,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3906,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u88 (R u82 Z1009 82) 88),Z1988,(R u62 Z2762 62)⟩,⟨⟨(R Z374 u24 24),(R Z3981 u23 23),(R Z374 u24 24),(R Z374 u24 24)⟩,Z1288,(R Z2116 u97 97),(R u127 (R u125 Z3164 125) 127)⟩,⟨⟨Z588,Z4083,Z588,Z588⟩,(R (R Z1470 u31 31) u61 61),(R u125 Z2322 125),Z3553⟩,⟨Z779,Z1799,(R u34 (R u18 Z2551 18) 34),Z3764⟩⟩,⟨⟨⟨Z185,Z3923,Z185,Z185⟩,Z1076,Z2026,(R u88 Z2904 88)⟩,⟨⟨(R u65 Z434 65),Z4007,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u82 Z1332 82),Z2172,(R u63 (R u62 Z3266 62) 63)⟩,⟨⟨Z621,Z4111,Z621,Z621⟩,(R Z1521 u32 32),(R u62 Z2349 62),Z3594⟩,⟨Z821,Z1852,Z2636,Z3803⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z3943 u23 23),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u88 Z1211 88),Z2051,(R u125 Z2956 125)⟩,⟨⟨Z491,(R Z4027 u23 23),Z491,Z491⟩,(R (R Z1392 u95 95) u123 123),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3337⟩,⟨⟨(R Z665 u79 79),Z4129,(R Z665 u79 79),(R Z665 u79 79)⟩,(R u34 Z1719 34),(R u63 Z2394 63),Z3661⟩,⟨(R u82 Z906 82),Z1893,Z2671,Z3840⟩⟩,⟨⟨⟨Z307,(R Z3962 u79 79),Z307,Z307⟩,Z1242,Z2083,(R Z3017 u126 126)⟩,⟨⟨Z541,Z4046,Z541,Z541⟩,(R u96 Z1427 96),Z2243,Z3465⟩,⟨⟨Z719,Z4147,Z719,Z719⟩,Z1765,Z2476,Z3718⟩,⟨Z961,(R u98 Z1938 98),Z2710,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3883,(R u65 Z25 65),(R u65 Z25 65)⟩,Z967,(R u98 Z1949 98),(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z330,(R Z3969 u79 79),Z330,Z330⟩,Z1260,Z2093,(R Z3094 u59 59)⟩,⟨⟨Z554,Z4054,Z554,Z554⟩,Z1436,Z2285,Z3493⟩,⟨⟨Z726,Z4154,Z726,Z726⟩,Z1777,(R (R Z2487 u108 108) u128 128),Z3733⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3911,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1032,(R (R Z2008 u111 111) u119 119),Z2783⟩,⟨⟨(R u88 Z395 88),Z3986,(R u88 Z395 88),(R u88 Z395 88)⟩,(R u18 Z1303 18),(R u34 Z2128 34),(R u62 Z3194 62)⟩,⟨⟨Z597,Z4095,Z597,Z597⟩,(R u125 Z1482 125),(R u62 Z2332 62),Z3574⟩,⟨Z788,(R u34 Z1811 34),(R u98 (R u82 Z2583 82) 98),Z3784⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3931,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u88 (R u82 Z1103 82) 88),Z2031,Z2932⟩,⟨⟨(R u65 Z447 65),Z4012,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1349,Z2181,Z3317⟩,⟨⟨Z632,Z4117,Z632,Z632⟩,(R u96 Z1538 96),Z2364,Z3620⟩,⟨(R u18 (R u1 Z838 1) 18),Z1867,(R (R Z2645 u119 119) u123 123),Z3826⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3950,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u96 (R u88 Z1217 88) 96),Z2057,Z2968⟩,⟨⟨(R Z510 u66 66),(R Z4032 u23 23),(R Z510 u66 66),(R Z510 u66 66)⟩,Z1402,Z2228,Z3385⟩,⟨⟨Z671,Z4135,Z671,Z671⟩,(R u98 Z1737 98),(R u63 Z2402 63),Z3684⟩,⟨(R u82 Z914 82),Z1905,Z2681,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3895,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z974 18),Z1965,(R u125 Z2744 125)⟩,⟨⟨Z345,(R Z3973 u79 79),Z345,Z345⟩,Z1267,Z2102,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R Z561 u79 79),Z4058,(R Z561 u79 79),(R Z561 u79 79)⟩,Z1444,(R Z2300 u61 61),Z3503⟩,⟨⟨Z746,Z4159,Z746,Z746⟩,Z1789,Z2512,Z3741⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3915,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1051,Z2013,Z2859⟩,⟨⟨(R u1 Z408 1),Z3997,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u82 Z1319 82),(R u98 Z2151 98),(R u62 (R Z3199 u61 61) 62)⟩,⟨⟨(R Z614 u108 108),Z4104,(R Z614 u108 108),(R Z614 u108 108)⟩,Z1500,(R u62 Z2339 62),Z3579⟩,⟨Z814,(R u98 Z1826 98),Z2597,Z3791⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3935,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1119 82),Z2041,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z455,(R Z4018 u23 23),Z455,Z455⟩,(R (R Z1366 u31 31) u59 59),(R Z2195 u59 59),Z3323⟩,⟨⟨Z650,Z4121,Z650,Z650⟩,(R u96 (R u88 Z1646 88) 96),(R Z2378 u126 126),Z3637⟩,⟨(R u82 (R u65 Z864 65) 82),Z1875,Z2653,Z3830⟩⟩,⟨⟨⟨Z261,Z3954,Z261,Z261⟩,(R u88 Z1224 88),Z2064,(R u62 Z2978 62)⟩,⟨⟨Z519,Z4039,Z519,Z519⟩,Z1414,Z2233,Z3445⟩,⟨⟨Z693,Z4139,Z693,Z693⟩,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2450,Z3690⟩,⟨Z937,(R u34 Z1916 34),Z2693,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z3900 u23 23),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1000 82),(R Z1983 u55 55),(R u62 Z2755 62)⟩,⟨⟨(R Z351 u79 79),(R Z3977 u79 79),(R Z351 u79 79),(R Z351 u79 79)⟩,Z1283,(R Z2112 u97 97),(R u127 (R u125 Z3161 125) 127)⟩,⟨⟨Z575,Z4062,Z575,Z575⟩,Z1455,(R u125 Z2310 125),Z3521⟩,⟨⟨(R Z750 u31 31),Z4165,(R Z750 u31 31),(R Z750 u31 31)⟩,(R Z1794 u97 97),(R Z2538 u97 97),Z3760⟩⟩,⟨⟨⟨Z158,Z3920,Z158,Z158⟩,Z1065,Z2020,(R (R Z2883 u24 24) u55 55)⟩,⟨⟨(R u1 Z423 1),Z4002,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1328 82),(R Z2166 u108 108),(R u63 Z3235 63)⟩,⟨⟨Z618,Z4108,Z618,Z618⟩,(R u62 Z1510 62),Z2344,Z3589⟩,⟨Z818,(R u98 Z1838 98),(R (R Z2620 u55 55) u59 59),Z3799⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z3940 u79 79),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1167,Z2045,Z2946⟩,⟨⟨Z472,(R Z4024 u23 23),Z472,Z472⟩,Z1381,(R (R Z2218 u108 108) u111 111),Z3331⟩,⟨⟨Z654,Z4126,Z654,Z654⟩,(R u34 (R u1 Z1666 1) 34),(R u63 Z2388 63),Z3644⟩,⟨(R u82 Z901 82),Z1882,Z2664,Z3835⟩⟩,⟨⟨⟨Z300,Z3958,Z300,Z300⟩,(R u88 Z1231 88),Z2076,Z3001⟩,⟨⟨Z529,Z4043,Z529,Z529⟩,Z1424,Z2240,Z3462⟩,⟨⟨Z715,Z4144,Z715,Z715⟩,Z1754,Z2459,Z3703⟩,⟨Z950,(R u98 Z1932 98),Z2699,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3907,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1010 82),Z1991,(R u62 Z2767 62)⟩,⟨⟨(R Z377 u24 24),(R Z3982 u23 23),(R Z377 u24 24),(R Z377 u24 24)⟩,(R u18 Z1290 18),Z2117,(R u127 (R u125 Z3165 125) 127)⟩,⟨⟨Z590,Z4085,Z590,Z590⟩,(R (R Z1471 u31 31) u61 61),(R Z2324 u111 111),Z3559⟩,⟨Z781,(R u34 Z1800 34),(R u34 (R u18 Z2557 18) 34),Z3765⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3924,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z1081 18),Z2027,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u65 Z440 65),Z4008,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1334 82),Z2174,(R u63 (R u62 Z3267 62) 63)⟩,⟨⟨Z622,Z4112,Z622,Z622⟩,(R u96 Z1527 96),Z2356,Z3595⟩,⟨(R u96 Z822 96),Z1854,(R (R Z2641 u119 119) u123 123),Z3806⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3944,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u88 Z1212 88),Z2052,(R u125 Z2957 125)⟩,⟨⟨Z492,(R Z4028 u23 23),Z492,Z492⟩,(R (R Z1393 u95 95) u123 123),(R (R Z2222 u111 111) u123 123),Z3339⟩,⟨⟨(R Z666 u79 79),Z4130,(R Z666 u79 79),(R Z666 u79 79)⟩,(R u34 Z1720 34),(R u63 Z2396 63),Z3665⟩,⟨(R u82 Z907 82),Z1894,Z2673,Z3841⟩⟩,⟨⟨⟨Z309,(R (R Z3963 u23 23) u79 79),Z309,Z309⟩,Z1248,Z2086,Z3071⟩,⟨⟨Z542,Z4047,Z542,Z542⟩,Z1429,Z2244,Z3467⟩,⟨⟨Z720,Z4148,Z720,Z720⟩,Z1766,(R (R (R Z2482 u108 108) u111 111) u128 128),Z3719⟩,⟨Z962,(R u98 Z1942 98),Z2719,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3884,(R u65 Z26 65),(R u65 Z26 65)⟩,Z969,Z1958,(R u125 Z2731 125)⟩,⟨⟨Z333,(R Z3970 u79 79),Z333,Z333⟩,Z1262,Z2094,(R Z3096 u59 59)⟩,⟨⟨Z558,Z4055,Z558,Z558⟩,(R u96 Z1437 96),Z2294,Z3495⟩,⟨⟨Z729,Z4155,Z729,Z729⟩,Z1778,Z2488,Z3735⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3912,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1043,(R (R Z2009 u111 111) u119 119),Z2795⟩,⟨⟨(R u88 Z399 88),Z3993,(R u88 Z399 88),(R u88 Z399 88)⟩,(R u18 Z1306 18),(R u34 Z2131 34),(R u62 Z3196 62)⟩,⟨⟨Z599,Z4097,Z599,Z599⟩,(R u125 Z1492 125),Z2333,Z3575⟩,⟨Z790,(R u34 Z1812 34),(R u98 (R u82 Z2586 82) 98),Z3786⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3932,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1107 82),Z2032,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u65 Z449 65),Z4013,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1355,Z2183,Z3318⟩,⟨⟨Z633,Z4118,Z633,Z633⟩,(R u96 Z1540 96),Z2368,Z3632⟩,⟨(R u18 (R u1 Z840 1) 18),Z1868,(R (R Z2646 u119 119) u123 123),Z3827⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3951,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u88 Z1218 88),Z2059,Z2969⟩,⟨⟨Z512,Z4034,Z512,Z512⟩,Z1403,Z2229,Z3395⟩,⟨⟨Z674,Z4136,Z674,Z674⟩,(R u98 Z1739 98),Z2435,Z3686⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1906 34),Z2682,Z3860⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3896,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z985 18),Z1971,(R u125 Z2746 125)⟩,⟨⟨(R Z347 u79 79),(R Z3974 u79 79),(R Z347 u79 79),(R Z347 u79 79)⟩,Z1273,Z2103,(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨⟨(R Z563 u79 79),Z4059,(R Z563 u79 79),(R Z563 u79 79)⟩,Z1447,(R Z2302 u61 61),Z3505⟩,⟨⟨(R Z747 u31 31),Z4160,(R Z747 u31 31),(R Z747 u31 31)⟩,Z1790,Z2513,Z3756⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3916,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1053,Z2016,Z2871⟩,⟨⟨(R u1 Z415 1),Z3998,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u82 Z1322 82),(R u98 Z2152 98),(R u62 (R Z3200 u61 61) 62)⟩,⟨⟨(R Z615 u108 108),Z4105,(R Z615 u108 108),(R Z615 u108 108)⟩,(R u62 Z1507 62),(R u62 Z2341 62),Z3582⟩,⟨(R u96 Z815 96),(R u98 Z1828 98),(R (R Z2615 u55 55) u59 59),Z3792⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3936,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u88 Z1156 88),Z2042,(R u125 Z2943 125)⟩,⟨⟨Z459,(R Z4020 u23 23),Z459,Z459⟩,(R (R Z1367 u31 31) u59 59),(R Z2196 u59 59),Z3325⟩,⟨⟨Z651,Z4122,Z651,Z651⟩,(R u96 (R u88 Z1649 88) 96),(R Z2379 u126 126),Z3639⟩,⟨(R u82 (R u65 Z866 65) 82),Z1877,Z2654,Z3831⟩⟩,⟨⟨⟨Z262,Z3955,Z262,Z262⟩,(R u96 (R u88 Z1225 88) 96),Z2065,Z2989⟩,⟨⟨Z522,Z4040,Z522,Z522⟩,(R Z1420 u32 32),Z2235,Z3452⟩,⟨⟨Z694,Z4141,Z694,Z694⟩,Z1746,Z2453,Z3691⟩,⟨(R Z938 u23 23),(R u34 Z1917 34),Z2695,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3901,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u88 (R u82 Z1007 82) 88),(R Z1984 u55 55),Z2757⟩,⟨⟨Z353,(R Z3978 u79 79),Z353,Z353⟩,Z1285,(R Z2114 u97 97),(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨Z586,Z4063,Z586,Z586⟩,Z1464,(R u125 Z2312 125),Z3524⟩,⟨Z777,(R Z1795 u97 97),(R Z2539 u97 97),Z3762⟩⟩,⟨⟨⟨Z159,Z3921,Z159,Z159⟩,Z1071,Z2021,(R (R Z2884 u24 24) u55 55)⟩,⟨⟨(R u1 Z424 1),Z4005,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1329 82),Z2170,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z619,Z4109,Z619,Z619⟩,(R u62 Z1519 62),(R u62 Z2345 62),Z3591⟩,⟨(R u96 Z819 96),(R u98 Z1841 98),Z2623,Z3800⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3941,(R u65 Z225 65),(R u65 Z225 65)⟩,(R (R Z1181 u95 95) u119 119),Z2046,Z2948⟩,⟨⟨Z486,(R Z4025 u23 23),Z486,Z486⟩,(R (R Z1389 u95 95) u123 123),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3333⟩,⟨⟨Z663,Z4127,Z663,Z663⟩,(R u34 (R u1 Z1668 1) 34),(R u63 Z2390 63),Z3651⟩,⟨(R u82 Z902 82),Z1888,Z2665,Z3837⟩⟩,⟨⟨⟨Z302,Z3959,Z302,Z302⟩,Z1235,Z2077,Z3007⟩,⟨⟨Z530,Z4044,Z530,Z530⟩,(R u96 Z1425 96),Z2241,Z3463⟩,⟨⟨Z716,Z4145,Z716,Z716⟩,Z1763,Z2460,Z3706⟩,⟨Z952,(R u98 Z1936 98),Z2700,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3908,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1011 82),Z1997,(R u62 Z2768 62)⟩,⟨⟨(R Z378 u24 24),Z3983,(R Z378 u24 24),(R Z378 u24 24)⟩,(R u18 Z1293 18),(R u34 Z2119 34),(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨Z592,Z4088,Z592,Z592⟩,(R (R Z1473 u31 31) u61 61),Z2329,Z3560⟩,⟨Z782,(R u34 Z1801 34),(R u34 (R u18 Z2560 18) 34),Z3769⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3928,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u18 Z1082 18),Z2028,Z2912⟩,⟨⟨(R u65 Z441 65),Z4009,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1337,Z2175,(R u63 Z3269 63)⟩,⟨⟨Z628,Z4114,Z628,Z628⟩,(R u96 Z1528 96),Z2357,Z3596⟩,⟨(R u96 Z823 96),Z1855,(R (R Z2642 u119 119) u123 123),Z3813⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3945,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u96 (R u88 Z1213 88) 96),Z2054,(R Z2962 u123 123)⟩,⟨⟨Z497,(R Z4029 u23 23),Z497,Z497⟩,Z1394,Z2224,Z3341⟩,⟨⟨(R Z667 u79 79),Z4131,(R Z667 u79 79),(R Z667 u79 79)⟩,(R u34 (R Z1729 u2 2) 34),(R u63 Z2398 63),Z3670⟩,⟨(R u82 Z909 82),(R Z1899 u97 97),Z2678,Z3848⟩⟩,⟨⟨⟨Z315,(R Z3964 u79 79),Z315,Z315⟩,Z1251,Z2088,Z3085⟩,⟨⟨Z546,Z4048,Z546,Z546⟩,Z1430,Z2247,Z3488⟩,⟨⟨Z722,Z4149,Z722,Z722⟩,Z1768,(R (R (R Z2484 u108 108) u111 111) u128 128),Z3722⟩,⟨Z963,(R u98 Z1943 98),(R (R Z2721 u55 55) u61 61),Z3880⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
