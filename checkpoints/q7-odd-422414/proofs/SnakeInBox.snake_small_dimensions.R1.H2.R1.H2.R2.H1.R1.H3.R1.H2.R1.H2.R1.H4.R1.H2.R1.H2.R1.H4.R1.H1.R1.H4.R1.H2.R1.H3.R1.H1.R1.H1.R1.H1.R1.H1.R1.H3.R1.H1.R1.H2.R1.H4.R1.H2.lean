import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s2457315 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 128655075131446) (lf 90119) (lf 90119)) (lf 96218677297294) (lf 12617996333166656798742) (lf 8658067577)) (node (node (lf 783705509597364358) (lf 16242221170) (lf 783705509597364358) (lf 783705509597364358)) (lf 66524279136297) (lf 68725718605853) (lf 3342661)) (node (lf 7896026202252887867526) (lf 1876169) (lf 57731273252903) (lf 3506547)) (node (lf 1400995) (lf 12322848423588720623630) (lf 16309182643) (lf 10940022812))) (node (node (node (lf 4764917767) (lf 639043) (lf 4764917767) (lf 4764917767)) (lf 100617462112403) (lf 53332287348761) (lf 3375377)) (node (lf 5570224147) (lf 1531963) (lf 139103053717661) (lf 3195219)) (node (lf 50029725442067) (lf 127008023060679) (lf 7047274569) (lf 3391869)) (node (lf 10847144904496058220550) (lf 114912656949392) (lf 136905641320629) (lf 1425443))) (node (node (node (lf 900812294652502150) (lf 16241279054) (lf 900812294652502150) (lf 900812294652502150)) (lf 7852236853) (lf 119311441666201) (lf 3522845)) (node (lf 46731190542357) (lf 33539064504349) (lf 70925010313249) (lf 3375457)) (node (lf 14698373275) (lf 14027399305) (lf 1630362445917470794) (lf 11678122000)) (node (lf 12416524455) (lf 118211795902611) (lf 136905641107641) (lf 15435874339))) (node (node (node (lf 15944059559947) (lf 128657491050586) (lf 15944059559947) (lf 15944059559947)) (lf 30239992635415) (lf 12765570287955624935450) (lf 3424567)) (node (lf 10256632912558071889926) (lf 12684992669) (lf 133606435250403) (lf 3309929)) (node (lf 10403111055) (lf 5436448843) (lf 7315726417) (lf 11678187544)) (node (lf 8633859947400709554314) (lf 14832804051) (lf 1794235) (lf 1425509)))) (node (node (node (node (lf 1138823) (lf 12482797626) (lf 1138823) (lf 1138823)) (lf 1417361) (lf 119311441649815) (lf 8658034785)) (node (node (lf 10035389081661512728584) (lf 16913309820) (lf 10035389081661512728584) (lf 10035389081661512728584)) (lf 11511308765289750364200) (lf 68725718556701) (lf 3490121)) (node (lf 84628054144109948558278664) (lf 125358554317000) (lf 1612345298024710182) (lf 3342709)) (node (lf 1384611) (lf 53331750412365) (lf 68727597867123) (lf 10469531676))) (node (node (node (lf 10134610055) (lf 1876035) (lf 10134610055) (lf 10134610055)) (lf 133603213631667) (lf 66526426865689) (lf 3178773)) (node (lf 10134659219) (lf 33539064422427) (lf 9298167940976811344028) (lf 3424599)) (node (lf 50031738707979) (lf 126457260597382) (lf 8121032745) (lf 3506557)) (node (lf 100617059360903) (lf 47834460741651) (lf 9150688575524852891828) (lf 12482723875))) (node (node (node (lf 2885804043) (lf 123159664394326) (lf 2885804043) (lf 2885804043)) (lf 16443154611) (lf 136904298930377) (lf 3260709)) (node (lf 99516339626131) (lf 68723570860061) (lf 106390194929471084095471648) (lf 3490145)) (node (lf 85835946946058649289785356) (lf 1663051) (lf 1062978719843958954) (lf 117657408552976)) (node (lf 1908905) (lf 981902380739747986) (lf 136905573990584) (lf 16241279011))) (node (node (node (lf 42334217707533) (lf 15033213024) (lf 42334217707533) (lf 42334217707533)) (lf 11437260579666835849238) (lf 14832853147) (lf 3359035)) (node (lf 12282175639) (lf 139100905906333) (lf 1876069) (lf 3457387)) (node (lf 1261710) (lf 7315628109) (lf 202318730297424) (lf 10201186328)) (node (lf 7315234859) (lf 14564368533) (lf 14020102025498824900700) (lf 16241770610)))) (node (node (node (node (lf 1335435) (lf 123157785346106) (lf 1335435) (lf 1335435)) (lf 32439284441139) (lf 118761685827734) (lf 3293443)) (node (node (lf 9731956873) (lf 138553901154406) (lf 9731956873) (lf 9731956873)) (lf 12416639129) (lf 139103322218715) (lf 3457357)) (node (lf 119309428007061) (lf 56630687899719) (lf 127558852821190) (lf 3424633)) (node (lf 1876137) (lf 53331750412305) (lf 68727329415221) (lf 123155772080156))) (node (node (node (lf 13355901063) (lf 16912449603) (lf 13355901063) (lf 13355901063)) (lf 8929061900174174208146) (lf 103972048137830297449857048) (lf 3375385)) (node (lf 10403111059) (lf 11584834534455803985946) (lf 6510338135) (lf 3178841)) (node (lf 14698127515) (lf 5973352521) (lf 136904835915945) (lf 3408255)) (node (lf 6715398561535624495238) (lf 50033618214931) (lf 66528306077785) (lf 14362001443))) (node (node (node (lf 5033517067) (lf 128657222615126) (lf 5033517067) (lf 5033517067)) (lf 12685058197) (lf 8265118743802991411352) (lf 3211559)) (node (lf 1237015) (lf 12685107381) (lf 15101296856) (lf 3260771)) (node (lf 103914386186389) (lf 58829979639883) (lf 7315742765) (lf 126453501706256)) (node (lf 58827831877675) (lf 5973385299) (lf 2072811) (lf 16912769148))) (node (node (node (lf 1171471) (lf 133055940280416) (lf 1171471) (lf 1171471)) (lf 828762948696850582) (lf 53332555817045) (lf 3326269)) (node (lf 118209782161559) (lf 1540280) (lf 958565) (lf 3441009)) (node (lf 53328528777241) (lf 14832771277) (lf 1666395641519816786) (lf 10201374744)) (node (lf 12684992683) (lf 9003002018649834406036) (lf 16980549853) (lf 12214362166)))) (node (node (node (node (lf 1543626759) (lf 128655343566906) (lf 1543626759) (lf 1543626759)) (lf 92484965266054652776169490) (lf 66526426882133) (lf 3482023)) (node (node (lf 1204243) (lf 136355683172466) (lf 1204243) (lf 1204243)) (lf 12416524441) (lf 123709890928797) (lf 3457359)) (node (lf 972878684850667656) (lf 56630151012359) (lf 127558852591782) (lf 3539321)) (node (lf 1026919682631073954) (lf 5436416017) (lf 112434676543674628493180980) (lf 128653330300956))) (node (node (node (lf 22541666230281) (lf 827470) (lf 22541666230281) (lf 22541666230281)) (lf 7852171315) (lf 123709622509769) (lf 3490073)) (node (lf 14161240211) (lf 102816351084699) (lf 6376054863) (lf 3473755)) (node (lf 12550627475) (lf 14564270279) (lf 1925227) (lf 3539327)) (node (lf 3825541159) (lf 102158438002440724053245970) (lf 13872528070710125068344) (lf 15033172003))) (node (node (node (lf 11476787339) (lf 123159932829786) (lf 11476787339) (lf 11476787339)) (lf 34638441930803) (lf 51133398278219) (lf 3309875)) (node (lf 47830433718279) (lf 103916399665309) (lf 63229100089443) (lf 3408231)) (node (lf 990878240020267148) (lf 99740291233316286277107722) (lf 7315497005) (lf 138548129792016)) (node (lf 102816082649227) (lf 7852466261) (lf 1990875) (lf 1425486))) (node (node (node (lf 9731956871) (lf 15436914790) (lf 9731956871) (lf 9731956871)) (lf 100617260679318) (lf 68725718605909) (lf 3195205)) (node (lf 12282159239) (lf 811075) (lf 2007269) (lf 3539313)) (node (lf 352291) (lf 14832738445) (lf 16443662547) (lf 133051108442136)) (node (lf 12684992653) (lf 48934106488855) (lf 1056863) (lf 123157516910646))))) (node (node (node (node (node (lf 286727) (lf 133053121708086) (lf 286727) (lf 286727)) (lf 1433773) (lf 12617996332616565440534) (lf 1056893)) (node (node (lf 1187857) (lf 16643981413) (lf 1187857) (lf 1187857)) (lf 66524279136281) (lf 68725987057749) (lf 3211591)) (node (lf 1253401) (lf 1745101) (lf 1612345848116297798) (lf 3178869)) (node (lf 1466531) (lf 12322848423588720590862) (lf 133605898215603) (lf 11678220316))) (node (node (node (lf 4765048839) (lf 14362001475) (lf 4765048839) (lf 4765048839)) (lf 133602945179827) (lf 66526426882121) (lf 3457297)) (node (lf 3422773267) (lf 34638710399027) (lf 139103053652125) (lf 3277139)) (node (lf 50029725442059) (lf 118210990497927) (lf 66527500755017) (lf 3416479)) (node (lf 100617059377319) (lf 1728595) (lf 139104933028053) (lf 1425571))) (node (node (node (lf 1138699) (lf 16643981390) (lf 1138699) (lf 1138699)) (lf 93091568025198314593337364) (lf 136903762043033) (lf 3178789)) (node (lf 10182981059645284720658) (lf 68723570860085) (lf 53332287299617) (lf 3408225)) (node (lf 8043618171440365453450) (lf 15638143177) (lf 1630362445917470762) (lf 100065222246416)) (node (lf 15637749927) (lf 133605361377491) (lf 136904835801273) (lf 15436374118))) (node (node (node (lf 24740957888523) (lf 133055537627226) (lf 24740957888523) (lf 24740957888523)) (lf 34638307581975) (lf 12765570287405265141786) (lf 3506487)) (node (lf 10268893331) (lf 16980091053) (lf 1053968771944571042) (lf 3342697)) (node (lf 10335993998) (lf 6241755211) (lf 1657395038865129552) (lf 100065759117336)) (node (lf 8633913990596238000266) (lf 14295916693) (lf 1135040162709586106) (lf 1876142)))) (node (node (node (node (lf 1204359) (lf 12482887738) (lf 1204359) (lf 1204359)) (lf 1384593) (lf 118761685926086) (lf 1056865)) (node (node (lf 10035389081661512712200) (lf 128658296356966) (lf 10035389081661512712200) (lf 10035389081661512712200)) (lf 12416639157) (lf 68725718491165) (lf 3162443)) (node (lf 84628054252200188107210772) (lf 1630279) (lf 128108608643271) (lf 3252619)) (node (lf 1482915) (lf 5436465229) (lf 66528306159701) (lf 10469621788))) (node (node (node (lf 11208351879) (lf 15435874371) (lf 11208351879) (lf 11208351879)) (lf 133602945163411) (lf 66526963769417) (lf 3277077)) (node (lf 10403094675) (lf 32439015923739) (lf 9298167940976811278492) (lf 3473751)) (node (lf 10537361555) (lf 1646665) (lf 7047028777) (lf 3539325)) (node (lf 127005875364007) (lf 63228026200147) (lf 9298262528114529304756) (lf 12483584058))) (node (node (node (lf 5033287691) (lf 14362124374) (lf 5033287691) (lf 5033287691)) (lf 12685090997) (lf 123709622395033) (lf 3309861)) (node (lf 954848893111279762) (lf 68723570810909) (lf 106390194929471083827036192) (lf 3514795)) (node (lf 85837127537679366701088780) (lf 50033081294923) (lf 1941613) (lf 119856431841296)) (node (lf 15637881001) (lf 1089988771796639890) (lf 136904768684216) (lf 16241680498))) (node (node (node (lf 112710479093899) (lf 15369764960) (lf 112710479093899) (lf 112710479093899)) (lf 11437260579116744491030) (lf 14698569883) (lf 3391803)) (node (lf 14429659287) (lf 9298010295745849426076) (lf 827491) (lf 3285391)) (node (lf 1228942) (lf 100344827939109294114947084) (lf 1990771) (lf 117657945423896)) (node (lf 7315365933) (lf 16443482325) (lf 14020102025498824900668) (lf 16644423800)))) (node (node (node (node (lf 1335443) (lf 12483076154) (lf 1335443) (lf 1335443)) (lf 32439284424723) (lf 118211594469526) (lf 3326211)) (node (node (lf 114908697059465) (lf 133056611369066) (lf 114908697059465) (lf 114908697059465)) (lf 16711622839) (lf 123709890977949) (lf 3359055)) (node (lf 828746454143238280) (lf 47833655336967) (lf 127558852821158) (lf 3449251)) (node (lf 1482925) (lf 5436465169) (lf 68727597867093) (lf 10469810204))) (node (node (node (lf 13356032135) (lf 14362001486) (lf 13356032135) (lf 13356032135)) (lf 1482805) (lf 123709622509781) (lf 3408153)) (node (lf 12013723795) (lf 11584825526706189451290) (lf 6510338127) (lf 3359067)) (node (lf 102814874558611) (lf 7047094345) (lf 1117020816129425576) (lf 3441023)) (node (lf 8486285992611741450374) (lf 63227757748243) (lf 66528306077753) (lf 14362632278))) (node (node (node (lf 9597722763) (lf 133055269191766) (lf 9597722763) (lf 9597722763)) (lf 16443220149) (lf 9150562459341049888920) (lf 3162411)) (node (lf 30238247673875) (lf 12685107373) (lf 15101296848) (lf 3309923)) (node (lf 121508719730843) (lf 50033081278475) (lf 68726792478765) (lf 128652524994576)) (node (lf 58827831861259) (lf 6241820755) (lf 2072795) (lf 12215238710))) (node (node (node (lf 43431850270731) (lf 136354475212896) (lf 43431850270731) (lf 43431850270731)) (lf 101167352135846) (lf 53332555817037) (lf 3350935)) (node (lf 12282159251) (lf 581699) (lf 1876195) (lf 3457393)) (node (lf 53328528777233) (lf 15906513101) (lf 1666395641519816754) (lf 15369175064)) (node (lf 1548461) (lf 1761367) (lf 16980549821) (lf 12214452278)))) (node (node (node (node (lf 2617368583) (lf 133053390143546) (lf 2617368583) (lf 2617368583)) (lf 92487031301390908245950482) (lf 48934106603545) (lf 3514795)) (node (node (lf 5570207763) (lf 138554706460786) (lf 5570207763) (lf 5570207763)) (lf 16711622825) (lf 139103322218701) (lf 3490127)) (node (lf 972878684850651272) (lf 56630687883271) (lf 127008761233574) (lf 3187075)) (node (lf 1368103) (lf 6510223377) (lf 112434676557187076642734132) (lf 133051376877596))) (node (node (node (lf 40133852274697) (lf 1876046) (lf 40133852274697) (lf 40133852274697)) (lf 4094107701) (lf 136904298930391) (lf 3522841)) (node (lf 14161436819) (lf 12550758555) (lf 1843297) (lf 3490139)) (node (lf 14698111123) (lf 15638012103) (lf 59930565173323) (lf 83572547584016)) (node (lf 7046897705) (lf 102158438020455122562727954) (lf 13872528070709319761976) (lf 15033720928))) (node (node (node (lf 13624270987) (lf 14630559834) (lf 13624270987) (lf 13624270987)) (lf 31339772796951) (lf 51133398278171) (lf 3506485)) (node (lf 47832447000599) (lf 139100906021021) (lf 106993846205060452603936802) (lf 3424615)) (node (lf 990895282651873428) (lf 129207314768011) (lf 139104127393965) (lf 85772107743256)) (node (lf 129205167055019) (lf 7852499029) (lf 1990843) (lf 14362722390))) (node (node (node (lf 11745239183) (lf 15704342629) (lf 11745239183) (lf 11745239183)) (lf 1515577) (lf 51133398294557) (lf 3227973)) (node (lf 14429642887) (lf 11953940565911115726914) (lf 1892455) (lf 3359091)) (node (lf 417827) (lf 15906480269) (lf 16443662515) (lf 136349643374616)) (node (lf 11745452199) (lf 47834326425623) (lf 1056831) (lf 12214640694))))) (node (node (node (node (node (lf 548871) (lf 136351656640566) (lf 548871) (lf 548871)) (lf 1433769) (lf 119311441748167) (lf 8658067553)) (node (node (lf 9346855575561) (lf 16644874360) (lf 9346855575561) (lf 9346855575561)) (lf 66524279119897) (lf 68725987057741) (lf 3293511)) (node (lf 48930482233367) (lf 1876173) (lf 1612345848116297766) (lf 3277173)) (node (lf 1859747) (lf 12322848423038629232654) (lf 1099011914909499570) (lf 100066027552796))) (node (node (node (lf 9597689991) (lf 14630469699) (lf 9597689991) (lf 9597689991)) (lf 102816485367955) (lf 66526426882073) (lf 3490065)) (node (lf 5570256915) (lf 34638710399019) (lf 9298167940976811344076) (lf 3359063)) (node (lf 50031738724379) (lf 127008023044231) (lf 66527500754985) (lf 3441021)) (node (lf 127005338443943) (lf 50033618231379) (lf 139104933028021) (lf 12214255651))) (node (node (node (lf 5033271307) (lf 16912449614) (lf 5033271307) (lf 5033271307)) (lf 12416622771) (lf 136904298930389) (lf 3195173)) (node (lf 10182981059645553156114) (lf 33539064438813) (lf 106390194929471084095537232) (lf 3440993)) (node (lf 1286173) (lf 14564270217) (lf 1630362445917274154) (lf 102264245534736)) (node (lf 1515689) (lf 120410953375891) (lf 136905574121688) (lf 15704342563))) (node (node (node (lf 24740957921293) (lf 136354072559706) (lf 24740957921293) (lf 24740957921293)) (lf 11437260579666835947558) (lf 14832853203) (lf 3522871)) (node (lf 100615582834835) (lf 16980091037) (lf 1089997568963535010) (lf 3359083)) (node (lf 10335993998) (lf 7315497035) (lf 202318730330216) (lf 102264782405656)) (node (lf 1417261) (lf 14832836821) (lf 2072701) (lf 15436464230)))) (node (node (node (node (lf 1335431) (lf 117660227125306) (lf 1335431) (lf 1335431)) (lf 95669055717520) (lf 972895731106496662) (lf 3162371)) (node (node (lf 9731956877) (lf 133056342933606) (lf 9731956877) (lf 9731956877)) (lf 136901614297269) (lf 123709890978005) (lf 3342667)) (node (lf 84628054252200188107210760) (lf 47834058006599) (lf 128108608643239) (lf 3375481)) (node (lf 1417385) (lf 53331750412361) (lf 66528306159669) (lf 117658213859356))) (node (node (node (lf 13355835527) (lf 15704342595) (lf 13355835527) (lf 13355835527)) (lf 6863008549520194945170) (lf 66526963769369) (lf 3293461)) (node (lf 12013707411) (lf 11584834534455804051498) (lf 9298154428528259072156) (lf 3490135)) (node (lf 10537361547) (lf 5973286983) (lf 108807751456828358694338600) (lf 3359103)) (node (lf 127005338427527) (lf 63227623530515) (lf 9298276040562678857908) (lf 639011))) (node (node (node (lf 2885902347) (lf 15369683030) (lf 2885902347) (lf 2885902347)) (lf 12416622741) (lf 136904298930329) (lf 3326245)) (node (lf 954862087250813074) (lf 68723570745373) (lf 123709890961617) (lf 3539297)) (node (lf 85837127663781805736280084) (lf 58829174317131) (lf 8389501035) (lf 123154966773776)) (node (lf 15637749897) (lf 1089990970819895442) (lf 1121530463204868280) (lf 16644333688))) (node (node (node (lf 918828891648401546) (lf 126458870415456) (lf 918828891648401546) (lf 918828891648401546)) (lf 101717107859607) (lf 990912328639266970) (lf 3473723)) (node (lf 100615582834823) (lf 4228341815) (lf 860261) (lf 3375473)) (node (lf 10335993998) (lf 14027432139) (lf 64329148555347) (lf 119856968712216)) (node (lf 7315234829) (lf 14832803989) (lf 14020102025498824769596) (lf 16912859260)))) (node (node (node (node (lf 89070240874630) (lf 15369453626) (lf 89070240874630) (lf 89070240874630)) (lf 63225878470707) (lf 1777753) (lf 3350935)) (node (node (lf 14026940553) (lf 136355146301546) (lf 14026940553) (lf 14026940553)) (lf 12416622745) (lf 139103053766813) (lf 3408207)) (node (lf 972861642219094152) (lf 56630687948871) (lf 1044962122311188646) (lf 3473785)) (node (lf 1876141) (lf 6510223437) (lf 68727597867061) (lf 15369207836))) (node (node (node (lf 7305658333200028598407) (lf 14630469710) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3825639475) (lf 136903762043093) (lf 3424537)) (node (lf 14161207443) (lf 11584834533905444192282) (lf 6376087639) (lf 3391835)) (node (lf 102814874558603) (lf 99135754527527676485877768) (lf 1049465172316979368) (lf 3473791)) (node (lf 8486322021408760414342) (lf 63228026183699) (lf 13872528070710125199448) (lf 14630469667))) (node (node (node (lf 10403029131) (lf 136353804124246) (lf 10403029131) (lf 10403029131)) (lf 9002857885867424759956) (lf 9150593986187708924056) (lf 3244331)) (node (lf 47830433718291) (lf 12685107357) (lf 15101264080) (lf 3342691)) (node (lf 121508719730837) (lf 58829174300683) (lf 8389501005) (lf 133050571571216)) (node (lf 10994520700901422022666) (lf 7852433491) (lf 2072763) (lf 12483674170))) (node (node (node (lf 43431850270727) (lf 138553498501216) (lf 43431850270727) (lf 43431850270727)) (lf 101167352135830) (lf 68725987057755) (lf 3547567)) (node (lf 14429642899) (lf 614467) (lf 1908965) (lf 3482023)) (node (lf 53328528744465) (lf 14027432077) (lf 1666395641519685682) (lf 126454038577176)) (node (lf 1417357) (lf 48934106587207) (lf 16980353213) (lf 117659958689846)))) (node (node (node (node (lf 4764852231) (lf 136351925076026) (lf 4764852231) (lf 4764852231)) (lf 92487031319405306755432466) (lf 53332287348809) (lf 3547567)) (node (node (lf 1812127763) (lf 138555109113976) (lf 1812127763) (lf 1812127763)) (lf 16711622809) (lf 123709890863261) (lf 3539279)) (node (lf 1269787) (lf 98530627489893313900199942) (lf 1908841) (lf 3219847)) (node (lf 56628540153895) (lf 123709085556881) (lf 139104933028083) (lf 136349911810076))) (node (node (node (lf 110512261243017) (lf 15435874382) (lf 110512261243017) (lf 110512261243017)) (lf 3825639445) (lf 123709622509721) (lf 3375389)) (node (lf 15944596496403) (lf 846779546229620890) (lf 53332555800657) (lf 3539291)) (node (lf 12550627467) (lf 14564335817) (lf 59930565173291) (lf 85771570872336)) (node (lf 7046766601) (lf 120410953392339) (lf 136905641238745) (lf 1876003))) (node (node (node (lf 11476885643) (lf 15369715802) (lf 11476885643) (lf 11476885643)) (lf 34638441930775) (lf 12765570287955625001034) (lf 3359031)) (node (lf 47832446984211) (lf 12685058205) (lf 106994141352965631956762658) (lf 3457383)) (node (lf 990895282651873420) (lf 119860459298954) (lf 1067481769849749676) (lf 10200834072)) (node (lf 129204361715851) (lf 7852433429) (lf 1925339) (lf 14631157850))) (node (node (node (lf 11745222795) (lf 15705350250) (lf 11745222795) (lf 11745222795)) (lf 66524279136309) (lf 68725718605901) (lf 3260741)) (node (lf 14429905047) (lf 1679561) (lf 57731273482311) (lf 3391859)) (node (lf 811043) (lf 44535523139655) (lf 134706483585203) (lf 138548666662936)) (node (lf 11745452175) (lf 12617996333166656897094) (lf 778303) (lf 15369420854))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 138550679928886) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1433745) (lf 119311441748119) (lf 1056889)) (node (node (lf 10035389081661512728588) (lf 16912449637) (lf 10035389081661512728588) (lf 10035389081661512728588)) (lf 66524279021593) (lf 68725987057693) (lf 3342663)) (node (lf 48932092911641) (lf 1876181) (lf 1612345848116068390) (lf 3309941)) (node (lf 10773348927599370633250) (lf 1712209) (lf 2007157) (lf 102265050841116))) (node (node (node (lf 11208302727) (lf 15033172035) (lf 11208302727) (lf 11208302727)) (lf 102816619585683) (lf 66526963769429) (lf 3522833)) (node (lf 5570453523) (lf 33539064487963) (lf 8265136760400524181660) (lf 3408215)) (node (lf 50031738707987) (lf 117661167575174) (lf 8121032777) (lf 3473789)) (node (lf 127005875314855) (lf 63227757764691) (lf 136905641074869) (lf 12215148598))) (node (node (node (lf 1812062219) (lf 119861129461846) (lf 1812062219) (lf 1812062219)) (lf 12685058227) (lf 123709622493337) (lf 3227941)) (node (lf 86321931657363) (lf 68723570860077) (lf 106390194929471084095537184) (lf 3473761)) (node (lf 33537319477275) (lf 15638012041) (lf 1630361895557480490) (lf 9664315408)) (node (lf 1384585) (lf 133605092909203) (lf 136905574121656) (lf 15704809578))) (node (node (node (lf 42333143965709) (lf 138553095848026) (lf 42333143965709) (lf 42333143965709)) (lf 11437260579666835947542) (lf 121510733439131) (lf 3211577)) (node (lf 10268893319) (lf 139100905971869) (lf 1089999767986790562) (lf 3391851)) (node (lf 1261718) (lf 6241787981) (lf 202318730330192) (lf 10201096216)) (node (lf 4094009387) (lf 16443449557) (lf 68727329366109) (lf 15704899690)))) (node (node (node (node (lf 1204363) (lf 119859250413626) (lf 1204363) (lf 1204363)) (lf 1466419) (lf 118761685926038) (lf 3187075)) (node (node (lf 114908697059469) (lf 136354877866086) (lf 114908697059469) (lf 114908697059469)) (lf 12416639145) (lf 123709890977997) (lf 3375437)) (node (lf 119307280507029) (lf 56630151028807) (lf 127008828350631) (lf 3408249)) (node (lf 1482921) (lf 6510223439) (lf 68727329415253) (lf 119857237147676))) (node (node (node (lf 11208417415) (lf 16241279043) (lf 11208417415) (lf 11208417415)) (lf 8929043885775664726162) (lf 66526426767385) (lf 3277079)) (node (lf 14161191059) (lf 11584834534455804051482) (lf 6510338139) (lf 3539287)) (node (lf 12550643867) (lf 7047028807) (lf 136904835915977) (lf 3383707)) (node (lf 127005875298439) (lf 63228026216531) (lf 2039929) (lf 1335374))) (node (node (node (lf 5033385995) (lf 126458199326806) (lf 5033385995) (lf 5033385995)) (lf 16443187381) (lf 9150593986187843240136) (lf 3162407)) (node (lf 954862087519248530) (lf 11658617006051033448476) (lf 123709823844560) (lf 3162467)) (node (lf 85837127663781805736280076) (lf 58829979623499) (lf 7315742797) (lf 15369109520)) (node (lf 1400875) (lf 1744981) (lf 2072819) (lf 16912449571))) (node (node (node (lf 918828892453707914) (lf 128657893703776) (lf 918828892453707914) (lf 918828892453707914)) (lf 100617327796375) (lf 1810525) (lf 3522875)) (node (lf 118207768879239) (lf 1548473) (lf 893029) (lf 3408241)) (node (lf 18143888220177) (lf 14832738507) (lf 64329148424243) (lf 123155503644696)) (node (lf 1417387) (lf 16443416725) (lf 14020102025498287898684) (lf 102266795671606)))) (node (node (node (node (lf 1105927) (lf 126456320278586) (lf 1105927) (lf 1105927)) (lf 63225610002451) (lf 53332287348821) (lf 3449251)) (node (node (lf 936828446616682632) (lf 138554169589866) (lf 936828446616682632) (lf 936828446616682632)) (lf 16711622837) (lf 139103322218709) (lf 3440975)) (node (lf 972878684850667668) (lf 47834057990151) (lf 1044962122311188646) (lf 3506553)) (node (lf 1876149) (lf 6510223433) (lf 112434528969722038816768052) (lf 126454307012636))) (node (node (node (lf 13745036271623) (lf 15033172046) (lf 13745036271623) (lf 13745036271623)) (lf 4094074931) (lf 119311441764505) (lf 3473689)) (node (lf 12013756563) (lf 12685107379) (lf 6376087631) (lf 3440987)) (node (lf 120407060603019) (lf 14027399367) (lf 1117020815994978472) (lf 3506559)) (node (lf 1384489) (lf 102157552558725185994768402) (lf 13872528070710125199416) (lf 14631067738))) (node (node (node (lf 10403045515) (lf 138552827412566) (lf 10403045515) (lf 10403045515)) (lf 1499191) (lf 1794139) (lf 3162419)) (node (lf 30238247673863) (lf 16980091067) (lf 1859683) (lf 3359079)) (node (lf 846763051944411276) (lf 99740291179273090748661770) (lf 8389500973) (lf 136349106503696)) (node (lf 10994736873683535806474) (lf 6241853525) (lf 1990891) (lf 1425475))) (node (node (node (lf 9731956875) (lf 15435874405) (lf 9731956875) (lf 9731956875)) (lf 101167352037526) (lf 53332555816989) (lf 3178821)) (node (lf 118209782145171) (lf 680003) (lf 1941733) (lf 3506545)) (node (lf 319523) (lf 15906611405) (lf 1666395090623021106) (lf 128653061865496)) (node (lf 1941677) (lf 48934106587159) (lf 1139544861982818492) (lf 119858981978166)))) (node (node (node (node (lf 2617434119) (lf 138550948364346) (lf 2617434119) (lf 2617434119)) (lf 102816619602099) (lf 66526963769431) (lf 3383707)) (node (lf 3422740499) (lf 9150418326558640242840) (lf 139103322218653) (lf 3162451)) (node (lf 32437539397651) (lf 98531217821732469624815622) (lf 8121032807) (lf 3375485)) (node (lf 56628540137479) (lf 123709085524113) (lf 136905641320661) (lf 138548935098396))) (node (node (node (lf 900812294115631238) (lf 15704342606) (lf 900812294115631238) (lf 900812294115631238)) (lf 7852204085) (lf 136903762043081) (lf 3391773)) (node (lf 29139004497941) (lf 1548349) (lf 53332555800609) (lf 3318163)) (node (lf 14698111115) (lf 15638077641) (lf 59930564976683) (lf 10939924496)) (node (lf 1384615) (lf 133605092925651) (lf 136905641238713) (lf 1876131))) (node (node (node (lf 13624369291) (lf 126458467762266) (lf 13624369291) (lf 13624369291)) (lf 31339772698647) (lf 12765570287955625000986) (lf 3408183)) (node (lf 47832446984199) (lf 16980091061) (lf 106994141370980030466244642) (lf 3506535)) (node (lf 990895282651824268) (lf 1679437) (lf 1135037413527748780) (lf 10939990040)) (node (lf 6862972516324592599178) (lf 14564368595) (lf 1925307) (lf 15033811040))) (node (node (node (lf 11745222791) (lf 16241279077) (lf 11745222791) (lf 11745222791)) (lf 31339772715033) (lf 51133398229021) (lf 3293509)) (node (lf 118209782145159) (lf 1745097) (lf 57731273482279) (lf 3424627)) (node (lf 1368227) (lf 12322848423588720623686) (lf 16309313715) (lf 10469269532)) (node (lf 11745419407) (lf 12617996333166656897046) (lf 210015311609918) (lf 126456051843126))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x227e1c784b306fd 0x1b5a450c33d0611 0x147c43946d78e5e 0x1c4c38848a390da) (w 0x1c4438986f0914b 0x1442454c569114f 0x1c4c36248ab89c2 0x132c457c711115b)) (q (w 0x22ce28f85b49163 0x22d630f872d0bfd 0x1b0245bc72f0e19 0x1cbc39648b98e5e) (w 0x22f62ff86c11177 0x1cbc33448bf8996 0x23061cd87508cd3 0x61c33f86bf0c95))) (q (q (w 0x186436e48c385f6 0x1c32462c5090dbb 0x231e2ff88bb9176 0x22dc32e48c99166) (w 0x232e0e18536916f 0x1bb2466c36d1141 0x234639688cf8e5e 0x1892469c61b0e2d)) (q (w 0x22a445946258d96 0x235639b85fe9153 0x235e2ff861d0e71 0x5ac46cc0b102d1) (w 0x2376073816a91b7 0x237e1cd81750995 0x5b232bc71b0cad 0x93c2d648e181fa)))) (q (q (q (w 0x165416185ea91c7 0xcf420848e58c02 0x229c2b248e7866e 0x18042a6851f0b76) (w 0x23ae122822c91d3 0x46a476c2950331 0x112c26a48ef889a 0x1c8439186c291e3)) (q (w 0x23d6075816a91e7 0x1f6c47bc0eb02cd 0x3a407587f491f3 0x1ecc00a48fb82ce) (w 0x23fe03e801491fb 0x1fb2480c7d30f4e 0x1c7a47fc7d111fe 0x1b2c364461f8c3e))) (q (q (w 0x241637a86989207 0x221414e844d0b99 0x1a6a483c4f509f2 0x185c330469b8d96) (w 0x1ace39786b28cc3 0x1c8c33549098d82 0x1ede3db80148cd7 0x52485c6b30e3d)) (q (w 0x1eec00a490d8fa2 0x24463d58014921f 0xbaa489c12b025a 0x17fa48ac2f103e6) (w 0x235c33247338e66 0x126c24b830891af 0x23b614c88ec922f 0x211a48cc3c30815))))) (q (q (q (q (w 0x20ca48dc4b70972 0x212248ec8370962 0x247648e84b30972 0xc243dfc7bf0029) (w 0x4ec09f8014923f 0x12dc25c87b3108e 0x1976397865c9243 0x198a469c8d30b71)) (q (w 0x1c4c354461b8c36 0x249639786a49247 0x1e9c00a49278e1a 0xa4407481128f4f) (w 0x234e46986ac9253 0x1004495c9230d2d 0x107c402492d8706 0x1b02497c7f90fea))) (q (q (w 0x1c8c3904931924a 0xb4410281989267 0x203442687b30fb6 0x80c0cc493583e6) (w 0x22243e887ed126f 0x23b410187d49273 0x1fb23d5c7ab102a 0x662476c939040a)) (q (w 0xbea3d9c84d0f66 0x1f440cc49398cee 0xa642ea87d19112 0x1854326493b852a) (w 0x1f40b44615830e 0x24f607181668c9b 0x81449b493f8272 0x250603e87d8926f)))) (q (q (q (w 0x250e0bf818304f1 0x50409e81390f6d 0x4f403e816c928b 0x2526335865e928f) (w 0x2536135894b855e 0x59a30fc61f0d25 0x1cbc349494f8276 0x254e39186b492a3)) (q (w 0x255e22f89558d4e 0x21ca477c29d11dd 0x1f7a4acc6070c16 0x1eee3dd886b126e) (w 0x1722355c6dd0d55 0x7240cc495b84f6 0x7cc2e485cb04a6 0x257e301877c92bb))) (q (q (w 0x25860bf818304e5 0x16bc226890712ba 0x33a483c29105e2 0x55612883ed02aa) (w 0x5524aec24704e5 0x46426889638152 0x257449b49658236 0x33a49bc9610356)) (q (w 0x9444aec0ab02a2 0x24a44b2816707d2 0x258614882f101d2 0x217a4b2c1ab0401) (w 0x25a64468967875e 0x141a4b5c1d90401 0x1e8c00a45078a3e 0x250e4a1801492db)))))) (q (q (q (q (q (w 0x21ba3d7c7af0029 0x5fc0d9496f89b2 0x1cde36587368367 0x25c627a84f90b8d) (w 0x1faa30cc6190de5 0x2162379c7db083e 0x25ce3c888750902 0x25d627b83730abd)) (q (w 0x16ea4bbc72f0dc9 0x25ee2b18979914e 0x6360c68193053d 0x1b9237fc7130dfd) (w 0x1cbc37d46e5919e 0x25f602c81688df7 0x25fe25984af1069 0x197a4c0c0f502cd))) (q (q (w 0x4ac0b349838e46 0x261e12582ea930b 0x15124c4c70d0b75 0x1c92372c5670dca) (w 0x185e38885ed0c2e 0x1c4607d80f50029 0x17e42a6851f12f5 0x262e499870e92f7)) (q (w 0x253a4c6c5b70bd2 0x3440b5498f81ea 0x20dc25b88589323 0x265638d860c9327) (w 0x265e0c380070c86 0x16e24ccc58b0b71 0x1c8c37e499b885a 0x267e37d870c933b)))) (q (q (q (w 0x1b6637e87230db1 0xfa37ec0910225 0xa40b349a1868a 0x26962c488449347) (w 0x183400349a79086 0x4c40b4460d8c1e 0x26a649986ee8c1f 0x15d24d5c2bf05e1)) (q (w 0x22dc2dd49ad8b12 0x7bc0f149af84d2 0x8024d9c2011363 0x26cc4dac17f0302) (w 0x25fe4bf89929367 0x264e2fe82150569 0x17b230ec61d0cdd 0x3ec0b5466f8b12))) (q (q (w 0x26e60688166936f 0x5b24cdc2831335 0xc40b549bb81a2 0x61427984e4937b) (w 0x19a6334871e89cb 0x15ca4dfc4870bd1 0x233c34949c18b0e 0x233e4bc85688d27)) (q (w 0x15da4bcc3470b99 0x1744be49c3842a 0x27161f385a892fb 0x1ba24a4c9490559) (w 0x19b633686e98dea 0x8040df802f0369 0x26cc02e8200938f 0x544da87a29393))))) (q (q (q (q (w 0x273610a82ae9397 0x1eba373c7230dcd 0x150a4e7c90f0966 0x1a7a336c2b10cda) (w 0x1c6c345469f8e36 0x27460cd82688d17 0xca24e9c54d0bdd 0x104c20789d58672)) (q (w 0x276612785f693af 0x1b6a4edc54d0acd 0x123c18446db8e26 0xbc019841293bb) (w 0x27861f2830893bf 0x278e1b888e7081e 0x13424f2c13b02d9 0xf9c18449e787c2))) (q (q (w 0x10cc21c830893d3 0x27b6224830893d7 0x9e235ac9830d69 0xdb42694983841e) (w 0x267e4cf857493df 0x16aa4f8c3e10611 0x27ce2e285cb049e 0x16e24fac48d13b9)) (q (w 0x17f433649f7884a 0x27e609f81688cdb 0x27ee28e85870b89 0x17142e481cb0a69) (w 0x27fe0e485ca93fb 0x25d2500c1dd0401 0x7040d9497583ee 0x52501c27904ea)))) (q (q (q (w 0x12dc42e475f8ebe 0x12dc3ee4a059076 0x82c0208096940f 0x265433b404180ee) (w 0xdc4cac2fb000e 0x43406080bd0076 0x1f62504c16f0216 0x91c1784a07940e)) (q (w 0x84410989969417 0x210c25b8864941b 0x279e4f3840e941f 0x1eba0c4c1890029) (w 0x1f62508c7b7096e 0x2e45084a13896e 0xbc40e2829e942b 0x286603b8168942f))) (q (q (w 0x286e3fb84b70fe5 0x28763b484b70ed9 0x287e26a837109a1 0x288617e830308a6) (w 0x246c41a84b51065 0x213425c883a9447 0x1f6425c87da944b 0x1ebc25c88fc944f)) (q (w 0x28ae0f982f09453 0x28b6269833d09a1 0x12e44284a2f8922 0xcfc26a4a31907e) (w 0x211c092878c9467 0x1f6c25a87dc946b 0x28e624085ee946f 0x402271c4f309c5))))))) (q (q (q (q (q (q (w 0xce41934a3b816a 0x12a418184aa947b 0x12ae1cd84ca8953 0x172251fc6cb0ded) (w 0x1392520c5c50396 0x88413a4a438a1e 0x29161ce84d28443 0x22ee2ff88bb0b71)) (q (w 0x22f42634a478b12 0x292e4a987309493 0x11d4526c5ff08ba 0x432527c4af0c0a) (w 0x99a528c039050e 0xebc10a845f0d6a 0xd4c4ca46b585da 0xcdc28c4a538696))) (q (q (w 0xaac2bb4a55867e 0x15342a042ab8a8e 0x100449884ca94af 0xec41d2899494b3) (w 0x112c223830894b7 0x27b622289ec94bb 0x233418483730a91 0x22c42dd4a5f867a)) (q (w 0x1182458c51f085a 0x6fc1004a6188ea 0x117c48484c694c7 0x15c4365870094cb) (w 0x19cc3464a678d76 0xd5e00383570c26 0x158a346ca3f0d91 0x99a51fc521072e)))) (q (q (q (w 0x186c35648d791ae 0x1cd639a85fe8c37 0x1a661c286990dea 0x1aa635488ad098d) (w 0x6ca456c38f0ac5 0xb941784a69837e 0x17fc39b86ac94d7 0x29b639885fe8e6f)) (q (w 0x1e0a537c4871491 0x11d423b87ed05b6 0x29c623a8a4885b7 0x1cc2539c2d505e1) (w 0x17fc398c7210e46 0xbea53bc5e914eb 0x98c20046818d02 0x1cbc36f86a50a12))) (q (q (w 0x98e36486c10d96 0x1312352c387099d 0x1ab236fc72d1172 0x1cc42f746ad8d96) (w 0xe1c26a472d8bfe 0xf9c1f584d08e5f 0x22e61c3837e8e63 0xad453cc61d0e71)) (q (w 0x229c2b142b58bfe 0x229e3f2851f1166 0x235a332c6750cc9 0x1e0a53dc0db0506) (w 0x245c2684a7d8592 0x2a06164872c94ff 0x2a0e2058031081d 0x1312542c2c9055d))))) (q (q (q (q (w 0x1f62543c5630d1a 0x39c0b34a89871e 0x1c8c39085ee9517 0x1b2c39485ee8e43) (w 0x105426846c98d92 0x2a0c194840a951b 0x2a4620a840a951f 0x133a549c43b13f9)) (q (w 0x24242644a958876 0xddc1b984ce952f 0x2a6e0a087d49533 0x19da468c8d10bfd) (w 0x19de17d86cf0e36 0xffa54ec51f0a05 0xbea54fc6c51246 0x26a42f4467b8cf6))) (q (q (w 0xcc1934aa18ac6 0x1474551c5110a26 0x1444465851a954b 0x1c463d187109197) (w 0x1fb23d1c2ed1535 0x2a9e3018a9b8b9e 0x134a0e1c1c30a69 0x24c42624aa9870e)) (q (w 0x19fc17d4aab8802 0x1b7e36f85fe8cff 0x17fa35dc6cb0d75 0x23243f24a7994f2) (w 0x2abe17687d4955b 0xaba558c433151d 0x22f42644a7994f2 0x2ad61c385689567)))) (q (q (q (w 0x292e2ff8a4b08bd 0x2ade26983e509a9 0x227a55cc31506fd 0x15c0b54abb862a) (w 0x1f4a55fc167157b 0x2b0e3d18ac18526 0x138a562c2930b91 0x60c11844e3830a)) (q (w 0x6c60bf81b08463 0x16aa2d4c4f90b51 0x61427345ab89f2 0x8be0c1822e89cf) (w 0x78a0efc18103bd 0x6040f041e38302 0x6d60bf81b483c3 0x238a116c1830459))) (q (q (w 0x13e42d648e389f2 0x157627b855c8b5b 0x14d2299c4f50a65 0x13d429b453589ea) (w 0x157e27b855e8a6f 0x2712475c18311d5 0x6044d849c589f2 0x75e0bc81d69363)) (q (w 0x1662459c6071165 0xbcc18f459989e2 0xd6617a8358863f 0x166a296c4ed0a59) (w 0x13c42cb459b89e2 0x8760bd821c8b2f 0x86210dc17b0435 0xbdc1dd421982f6)))))) (q (q (q (q (q (w 0xede17b83b68777 0x7521dcc2f70771 0x5dc0d041d582f2 0xc76179831c8343) (w 0x136a26ec17d09b9 0x5f426f44db82fa 0x266e304899a89bf 0x2982563c07d1401)) (q (w 0x182c46f4a61895e 0x26d64da89c691bf 0x24da255c60b0955 0x1264268493785de) (w 0xd5e17a8356938f 0x29624a6c2ed1299 0xbd45294a598962 0x29c62578a7094a7))) (q (q (w 0x2aaa52dc2f714b5 0x182c5434aab8962 0x29962578a64950f 0x98a458c6091161) (w 0x184400342638bfa 0x1e30980068c23 0x61a309c643030d 0x191c0c346438c8a)) (q (w 0x191e32481868c8b 0x90a0c3c64b030d 0x19e417d42438cb6 0xbee33e82fa8c93) (w 0xdaa19ac6890669 0x1a3c1b5464b8d22 0x17fe39c85fe86d7 0x18d231fc7230c7d)))) (q (q (q (w 0x1bd431146358e26 0x192e37a864a8c47 0xcd231cc6cb0c71 0x19d431343358d96) (w 0x18ee33a863a8c4f 0x1b3a320c6750c81 0x1c6c327465b8e36 0x194e38d86528c9f)) (q (w 0x190a33ac71d0d41 0x1c7432446438e3a 0x191638586448c93 0x1b4233cc70b0cf5) (w 0x1bac323467b8dd6 0xbee37582fa8c8f 0x1a12316c6bf0c59 0x1afc308467d8d7e))) (q (q (w 0x19fe35f867e8c23 0x1a338c6730ce1 0x5fc00a40078ce6 0x62e0c5801482ff) (w 0x520c2c1850029 0x60c00a41818302 0x19ce3e180148307 0x52342c7cb0029)) (q (w 0x1f3400a46898f02 0x1a463e380148d1f 0x66200ac73f0029 0x440cc400d801a) (w 0x4e00981988023 0x136a0ccc2f909b9 0xbe426f44db85f2 0x666275819889bb))))) (q (q (q (q (w 0x137226dc4eb09b5 0x13cc27344dd89d6 0x139e1b9855c89bf 0x1ad2350c60514e1) (w 0xf7c26846b5896a 0x106433f46bf87c2 0x1b4c26e46cb8846 0x1b461a88ab88d9f)) (q (w 0x147c2b1854d1535 0x1a52375c5d70fce 0x1b4423086f592a6 0x1f9c1c387d906a2) (w 0x1e0c09284d50bae 0x1c2e23783e50932 0x230a389c6d10fb1 0x1654291852503ca))) (q (q (w 0xa3c2dc85bb001a 0x11f4015827704f6 0x47402b84610306 0x1004068816b02ce) (w 0x1a5c4a98923114a 0xd4418a86d10d2a 0xe1c111822b0fb2 0x134426987d3082a)) (q (w 0x1f5c3f087e305da 0x1fb42eb87e70f42 0x2aa437545238faa 0x1c4e1c387128a4b) (w 0x148c39a86190a49 0xc241e787eb0e16 0x28dc3ea87dd0fc6 0x2b02291c7e50fb6)))) (q (q (q (w 0x494542470b85da 0x133c24c87830e37 0x29b4482866b0e26 0x11142e4870b0e6a) (w 0x1f943ed8a370a46 0x1f9c3ee87e30612 0x1f543f6820f0bae 0x1c7607e87d28a47)) (q (w 0x2ac4291472385da 0x173c2c287e30612 0x148e2eb84e30bb6 0x494164894b04cd) (w 0x12643ed878301b6 0x2b405983f1081e 0x9ec3e988eb0ec2 0x11142e48293053a))) (q (q (w 0x148c2fd86010fd6 0x176c10787ed0faa 0xc2427185850b9e 0x1cc42eb87dd0fc6) (w 0xc2435f87e30612 0x6ca056c5d90fc6 0x258413b81c7004e 0xca21f8c29101d2)) (q (w 0x1c8c0b58413005a 0xbb43e983f108a6 0xc0c2ed8a1f0faa 0x2e40b343f1815a) (w 0xac13c4523816a 0x59c02b87d312da 0x16043ea816b05da 0x148c1e484070bb6)))))))) (q (q (q (q (q (q (q (w 0x2b450f830307e2 0x44006818287e3 0x8ac0e481f30d7f 0x1f4c17885c70446) (w 0x176c3ea82ed0e16 0xf22398c7e30b0a 0xfc421d87310a46 0xc0c2eb84e3143e)) (q (w 0xe1c37543f1815a 0x1e0c24e85248a47 0x29b430c866b0e36 0x1f541078a130e6a) (w 0x16142e785db0fda 0x175c3ee80ad09c6 0x1e0a292c7e507e2 0x11bc24e845f024a))) (q (q (w 0x186435d852309a6 0xe8c3f5873511aa 0x14942ed87d51426 0x1f7405687e50fd6) (w 0x1c4c269452387e2 0x1c6c3c1849d0a4b 0x1cd453689050cd6 0x287c21d87db146e)) (q (w 0x176c10787ed0faa 0x138c3f285850b9e 0x175c3f387dd015a 0x29b2375c52307e2) (w 0xd44526471392a6 0x1ce650f80ac8e63 0xffc06d8a030fa5 0x2d405d88d50d5a)))) (q (q (q (w 0x28dc1e487610016 0x105421d844d0fb6 0x148c37583a30e72 0xfc61f880ad0606) (w 0xfc2291c6030fd9 0x284c55643f1954e 0x238c12982f08dd7 0x2b418185cf0b5a)) (q (w 0xa408045ad87e2 0x9cc07c8a688e7f 0xbb43e9878184ea 0x29f42f647c38faa) (w 0x1f2e237849d0f8f 0x1cd438f89050a4a 0x1f6c51b87c3116a 0x1f5439c843b0b82))) (q (q (w 0x16743f685db0af6 0x1f7405687e50b5a 0xfc42c385d70fce 0x14964688566815b) (w 0x1faa2bdc2a90a89 0x167429145ad8c0e 0x184432c45ad8b5a 0xfc42d680ac8cb3)) (q (w 0x249c1ff40ad8bb2 0x4740b443f18b72 0x1cd239cc0710b5b 0x1f0e3f38a570dd2) (w 0x1184359871f13a5 0x12643c182c9024a 0x1f361a887d508de 0x4942f7890b08c1))))) (q (q (q (q (w 0x159a4a5c2c90902 0x26f251bc6e70dde 0x135c4658a3d005a 0x15343f18a3714ae) (w 0x293618588ca946f 0x1f0c34d84d706fe 0x28da534c7e311aa 0x2aa44e3843313da)) (q (w 0x1f542a6894b0f06 0x1f743ec87cd06a2 0x176c2e787ed0bb2 0x1f9c05687e30612) (w 0x6bc0bf47cd8bae 0x59c13c80570256 0x14c0ac4a3782d6 0x612538c12d02d2))) (q (q (w 0x15fc51b80f901e6 0x1f7450987cc8aff 0x23442b147cd8bb2 0xc2c26b88ca91a3) (w 0x28de26b8aa49427 0x57405482510199 0x9da53ec16702b2 0x1f4c14980f9035e)) (q (w 0x4ac3ea896d05da 0x113453e812f025a 0x2a9624e8a44950b 0x159c556c9a90bd5) (w 0x2ae61a887d89563 0x2b26009800d12d9 0x66c28c4acb8022 0x296a566c30b0a3a)))) (q (q (q (w 0x4744dd4acf861a 0x296c23183ff1377 0x1c400e8073061a 0x1a6c356838106fe) (w 0x29b446a835112a6 0xe1c1ce87410fb2 0x1f9c1af87a10fc2 0x2c0a14ad1882a)) (q (w 0x2b56038816a95a7 0x2b5e2eb8ab90fcd 0x2b6607e80e91441 0x2b5c3c1854d1295) (w 0x1fb42eb87e7093a 0x176c3e687d50b9e 0x50c2bf88ca95b7 0x2914040800b005a))) (q (q (w 0x5ac0b3805715b6 0x1f8c17687d315b2 0x1f5422b87cd015a 0x1534396457f8bb6) (w 0x1c4c230472d8fce 0x494237857f15ae 0x176c3ea849d0f06 0xd445344ad78f9a)) (q (w 0x1f9c05683870fb2 0x15fc2e787ed0bae 0x9d22bfcad709a6 0xbaa534c22b01e6) (w 0xdd4542820d031e 0x7cc181839d06e2 0x171c2868272950b 0xbac2d082470b0a)))))) (q (q (q (q (q (w 0xf2454284d3093a 0xa4c17881f314d2 0xbb450f87d30876 0x1f6a542c7d50606) (w 0x2a1450f843b15a2 0x176c05684570afe 0x2b462eb85cf0f9a 0x12743c182c90e59)) (q (w 0x2b443f684d308de 0x176c3ea857f150a 0x2b42eb84570b9e 0x17643ee40ad8f9a) (w 0x1492056c0ad0aff 0xc9420945258a9a 0x2b42ec8a068f9b 0x3d40c040ad954e))) (q (q (w 0x1d418c8382950b 0x2b461da8a52954f 0x117a56bc6f508b9 0x25541ff4adb9216) (w 0x187c1bf4add88be 0x187e2a683510bd2 0x59c18580d10805 0x15c408e84d71196)) (q (w 0x2b7e3f183af08be 0x1bda1f8c0db07e1 0xa6c5654ae18d76 0x15a2571c7e3052e) (w 0x17b43938ae58c32 0x1f9c2ef87d50592 0x1f9428f8aa10a9a 0x293430f4ae78b12)))) (q (q (q (w 0x16243f187e709be 0x17b230fc7e90fd6 0x2936164812515b6 0x249435986fb15bd) (w 0x1f9c2a685e90e3e 0xebc52687d50bbe 0x22d256fc7eb0b12 0xb242f6871f0e46)) (q (w 0x1f6430f85df0faa 0x2b9c56f87db081e 0x1fac2c4846f070e 0x1f5256fc0ad0fd2) (w 0x15343f38ae98bbe 0x2bae2f685e90592 0xf945038adf09a9 0x1f7424c878307c2))) (q (q (w 0xc2424b87ed091a 0x14ec2f44adf8fc6 0x2bb6499845d0ae2 0x1c3438786b30df6) (w 0x1c8c3ea4aef8b12 0x1c6c10a871c95e3 0x17b4395861d15e2 0x1c762c487d50592)) (q (w 0x29b4385c70b0fa9 0x1f54092845f12a6 0x2ae422e4af3875e 0xe1c2b186ed0d66) (w 0x1f9c26a854d08de 0x1fb42378af30bbe 0x125c3ed83af0f06 0x1fa424687dd0932))))) (q (q (q (q (w 0x171428e85c9015a 0xc241f283eb15be 0x15bc22f4ab98fc6 0x254c579c5ed0e36) (w 0x22d4536871f0cd6 0x1c2c57ac1250592 0x1a4c1bf4af78faa 0x15341a8872f0ac6)) (q (w 0x1f6457b85df0fce 0x17243c180ad0fd2 0x102c18585c50a3a 0x1fb41f0846f1572) (w 0x12343ee8499092e 0xc241f283eb15be 0xc242468a070fc6 0x3cc4b6472f8fc6))) (q (q (w 0x232c3f24ab981f2 0x2bde39784d095bf 0x159a57ccaa30fc9 0x15344534afb8dda) (w 0x147457c48a78b12 0xfc614183f095f3 0x294a30bc6170b71 0x2bfe18b8afd861a)) (q (w 0x16d2580c5870ae1 0x5aa51bc571146e 0x2c44b64b0380f2 0x2b7a582c40f1506) (w 0x2b7e3f1830b062a 0x289a583c1c90a6d 0x1c72584c4d10866 0x17442ef87ed0902)))) (q (q (q (w 0x2c2e2408a4c8e3b 0x82c0f982dd1591 0x2b7a564c7e305e2 0x1bec1fe857109ae) (w 0x9ec2dc870d124a 0x1f643f583a11592 0x134c1d783e914e2 0xc2421987db0e5e)) (q (w 0x162457b84150fc6 0x2b263f580ad0fd2 0x2b7e17882bf0bd9 0x16e4359827b0e3e) (w 0x1f9c1a88aef08ba 0x120458587d50bbe 0x1fac2c48ac90f06 0x10cc3ed83af082a))) (q (q (w 0x1fa43f1830915ee 0x2642564c7d9015a 0xe041ff8b0d80e2 0x1ae435b89051246) (w 0x1e0c172815a961f 0x2c3c231811d024a 0x17543f387d506a2 0x105456487ed0ba2)) (q (w 0x1cbc269838707d2 0x2bdc21987db075e 0x2b43f487e30612 0x15544614ac98fb2) (w 0x16cc2b44b0f8aae 0xbc40f9820c9623 0x1c3458885ba9627 0x2c4638685b50dda))))))) (q (q (q (q (q (q (w 0xffc58ac11d1371 0x2c6626f88ca962f 0x1fac4538b071545 0xe0c5868400914f) (w 0x1fa41c388a6961b 0x1f9c26f87ed015a 0x2b243ee85dd0ba6 0x1054056872f09a6)) (q (w 0x1f8c1848af70866 0x1f8c5848308914f 0x158a397c8a70e5e 0x111457b48a78a9a) (w 0x1cbe3f183090e5e 0x2bca564c3a3081d 0x1cba579c481024a 0x1bfc35b4af7943e))) (q (q (w 0x299e533845c9613 0x56258dc29105e1 0x33258ec167021e 0x2c7e0af815d0156) (w 0x299c2da84d915f1 0x1f9c26f835115de 0xebc58587d50bbe 0x1fa42c487d90fb6)) (q (w 0x16e413d827494cf 0x1f4c0a188a5016e 0x1f2c17680570e4a 0x1c743ea816702d6) (w 0x1e0c2c487dd0bbe 0x1c7c57547cb893a 0x2822577c46f0d66 0x1d0438c8af98c76)))) (q (q (q (w 0x25b414180410b72 0x2b6407d80f50fa6 0x474091816701a2 0x1f9c1a88aef08c2) (w 0x299c21e87610f96 0x12741b883790f06 0x1e843eb87e108de 0x1f743ec872f06be)) (q (w 0x1fa42c48af7082a 0x104a3e5c7eb015a 0x1c41d183830616 0x25443ea816b149a) (w 0x187c38f85df0e3a 0x12045338ae715d6 0x1fac3f485890fb2 0x7cc0e3820c8c3f))) (q (q (w 0x1c764b0829105e2 0x29363ea82ed0fa6 0x299e526812f1639 0x5ac573c02d0825) (w 0xf34578896d15df 0x29f4095812f025a 0x187c3c18a671442 0x134c1c3839d06ea)) (q (w 0x1cbc18180ad0f96 0x187e57b84150fba 0x2c01683cd0825 0x59c0b580570102) (w 0x29343e98a2115b2 0x134c3ea839d05da 0x187c3f6849b0baa 0x187e3978303015a))))) (q (q (q (q (w 0x291c499827b15bd 0x28da3e5c58914da 0x105437587db075e 0x1fa439988a50dfe) (w 0x2b43f48589015a 0x1f2e23787ca8dd7 0x17ac23c85571185 0x149c17882bf0bda)) (q (w 0x24cc13d8287050a 0x29b445a8a471622 0x1d843e584d3070e 0x1f842c486eb087a) (w 0x1cbc1af87a10fae 0x105405687e90fd6 0x1f9428f8b108dd7 0x1a6c1bf830b1196))) (q (q (w 0xe1c1a888d5116a 0x174426987e709be 0x126c05687eb0fc6 0x187c37587ed0e5e) (w 0x2bdc20a87dd0fb2 0x1bae1d1840a8c3f 0x28de22e87cb8616 0xb7c526c7e31595)) (q (w 0x27604e800694cf 0xff422e837d0989 0x235449189531206 0xc7a565c73314da) (w 0xe0444f831f803a 0xe3c36f4ad9871e 0x2b7e1d78aca8dbf 0x11c00e80070d0d)))) (q (q (q (w 0x227c1c08ad9076a 0x1a1e1c7845d08c2 0xe8c58ec0eb081d 0x128425183089643) (w 0x2c8659087309647 0xe3c592c51f0ad1 0x227c27e8562964f 0x1a6c376854115b2)) (q (w 0x29b446a88b50dce 0xaae15584629653 0xaac1d583b51329 0x158c2a3854f03a6) (w 0x1f9428f84d9061e 0xe04185801d1196 0x1f843f1838f113e 0xd443f587a10fae))) (q (q (w 0xdfc341831e9657 0x12f4596c6490702 0x2c5c2314b2f8856 0x1a6c30c8b2a962f) (w 0x1cd437f89530dce 0x1f543998a6d11aa 0x17543f487e709be 0x1f7c3f685cf0ba2)) (q (w 0x15a2595c7dd0fb2 0x147c26d4b318a52 0x8dc11d85730b6e 0x19fc3698b31030e) (w 0x17a42f685570aaa 0x24cc30c842b084e 0x1cd436f86ff114a 0xe3c2c4873314da)))))) (q (q (q (q (q (w 0x2cd62a685e89667 0x24cc23a85891666 0x12ec5954b3394da 0x1e843f58b3308ae) (w 0x227a595c7e10fae 0x17443f34b37946e 0x1a1a59dc7ed1673 0x1a6c59d8351164e)) (q (w 0x1f5c3d08b330d76 0x2354595832b0fc2 0x1cd430c86df083e 0x2ccc59d4b278fd6) (w 0x1fac3f087d70f42 0x1c1da82aa9667 0x13642a3804903aa 0xe0459785510632))) (q (q (w 0x2ccc1a88b29113e 0x1aec34d87a1083e 0x29b437387330dfe 0x195432486830d02) (w 0x1f5c3f084730cf2 0xe3c46a8b2b0656 0x19e659384710fd6 0x18641c78b2515b1)) (q (w 0x11c04e4ad98e6a 0x2b641d783ff08c6 0xd4444f8381003a 0x1a0434186791666) (w 0x2c9c23984710c92 0x1ab435d8b2b0656 0x1f841c788d50d36 0x2763f587a10fae)))) (q (q (q (w 0x104420580b50799 0x1fb256cc3210cf3 0x137c2884b278ba2 0xc842884b298ba2) (w 0x2cce14a8a4c9657 0x2c8459dc5d70fcd 0x1fa420a842d0ec2 0x2c863f5809d0de6)) (q (w 0xc7e1c0831f06fd 0x1fa2590cb210dbd 0x641c24b3d8bae 0x66259fc3170802) (w 0x2d061c28547062a 0x2743f484751535 0x8fc2cc409d9642 0x26aa54dc5b50b76))) (q (q (w 0xd8c1bf4b2184f6 0x64003436786ce 0x661c1837f0096 0x14425a1c5d30fb9) (w 0x174c3f64b458616 0x2d2616e8a4c968f 0x8d40c385570acd 0x19fc36984db0ae6)) (q (w 0x291c59885b50a4e 0x1ccc45286ff0b12 0x16d25a5c7350c32 0x2cf25a6c5630bce) (w 0x1f5c3f085391696 0x276c3f34b4f8f42 0x147c39a8619169e 0x22942428483169a))))) (q (q (q (q (w 0xe3c39a86190e66 0x1f743f586f3168e 0x9ec5354b4d813a 0x15c405383b6969f) (w 0xb740084b518ae6 0xdfc025835896a7 0x276c5a5404b8706 0x1fa42c4838f1166)) (q (w 0x1f8424284830bb2 0x1f743f587a10fae 0x186439988a5013a 0x2743ee8b470e6a) (w 0x1f3607f87cc86b3 0x2cbc26d853b15f5 0x19fc36984bd07e6 0x109c3eb87e1090a))) (q (q (w 0x17743f3453b8856 0x1a6c5a8853b09b2 0x1ccc46a88b50dfe 0x12142c489390d3e) (w 0xfcc3ee87d70fc2 0xd645a384270856 0x2743ee8b4d0fd6 0xda41b1854086b3)) (q (w 0x17641ac87e886c7 0x1b7c1acc09d0fba 0x14ee30a86e286d3 0x1b8e2f688f3098d) (w 0x23ce3f6809d1685 0x1f72597c3c31639 0x2d3604e8b4b8bba 0x23cc5aac5891669)))) (q (q (q (w 0x24cc3f48b4d0fce 0x2cbc3f5835914da 0x2743ee86f3082a 0x1fac1b4842d0ec2) (w 0x146c19d8512813b 0xda654f84c686b3 0xc22479c3250821 0x297426843238646)) (q (w 0x2cbe05b8274953f 0x17b25a6c41509a9 0x24cc2ba845f054e 0x1ccc53686ff12a6) (w 0x124c3e342a788de 0x2aa42b347c788de 0x1fb404e87df0a9a 0x17743f387350c32))) (q (q (w 0x29b449987c716af 0x1fa42c4809d0fbe 0x28b23e3c7eb0fda 0x1f741d7861f054e) (w 0x1fac3f485890f8e 0x1f6c3f6809d0fbe 0x1f1e2ec82a78faa 0x11825acc5d7054d)) (q (w 0x1cb41a8854d0af6 0x1f543f68b590fce 0x1b9c4a987c70fba 0x11bc516457b94da) (w 0x1f7c15380ad0af6 0xc541fe42a7813a 0x1cb62ed82a68af7 0x2743ef85e10c3d))))))))) (q (q (q (q (q (q (q (q (w 0x177c3f347c7854e 0x28b42378b5516b3 0xa9c04e87df0f8e 0x1fb43f48a6d1266) (w 0x662153c72d0fd6 0x22ac3f2472d8cb6 0x4644b1811a8f8f 0x15542b1496385e2)) (q (w 0xcdc33c4b5b8716 0xbfc56c4b5d85fe 0x1f7c5ab861e95b3 0x123c30f4b57813a) (w 0x2743ef872f16ae 0x27451687de96af 0x136c2b84b5f96ae 0x185428f83d10daa))) (q (q (w 0x2cc42b48a47161e 0x1354178838704f6 0x186439986ff0b12 0x1e0c16585570e6a) (w 0x1e843eb87e10926 0xa9c5ab84390656 0x2d542f4809d0fbe 0x2d7c23785ed057e)) (q (w 0x1fac2c48a6d1266 0x13525afc7ed0fd2 0x10e45af8b6196ba 0x2743ef82a716ae) (w 0x147c572873496af 0x22ac39887e695cb 0xf0c3ee8ae50fca 0xcfc19b840b0746)))) (q (q (q (w 0x134426a846f070e 0x2d5c05684390fd6 0xa9e04e87df054e 0x187e51685d30c3d) (w 0x100c20c831714a5 0x4840b380d107fe 0x254c22f845d023a 0xebc3998a6d1246)) (q (w 0xcac3f587a10fc2 0x1f6c21c8b6095cb 0x12443c187dd15ca 0x187c2378917093e) (w 0x2743ef82a70fc6 0x27615385cf0fd2 0x9ca153c12314b5 0x2a4067461f8452))) (q (q (w 0x75a054c1190236 0x23ca322c6450caa 0x5d43a0465581f6 0x5a4388876100ee) (w 0x1c463ed816711f2 0x159a572c29d12c5 0xe3c2924b578d26 0xb2436484c896bf)) (q (w 0x2d7c3ef46c9890e 0x29f25afc7ed0fce 0x2d2c5af4b6387c6 0x2d7e03881689697) (w 0x144c28880330361 0x9dc122823096cb 0x3e40d78b6784f2 0x1f742e98b4a96d3))))) (q (q (q (q (w 0x2dae1c784c89697 0x17225b6c8d51206 0xc225b7c27b082a 0x2caa21ac43f086a) (w 0x105c2624b2b8a5e 0xce45514b718906 0xfac4f94b738a22 0xf941b888a096eb)) (q (w 0x2dde29789f29143 0x6c25bcc29d0b95 0x145c01781c104da 0xa342e34b7b8822) (w 0xcfc4f9428d8b4a 0x13445a54b7d85fe 0x2e065be84d496ff 0x756309865303a9))) (q (q (w 0x2dfc2478b810e5d 0x1f8c04e8b4b0fba 0x2dfc24884d096ff 0x15c25bfcb4b0fba) (w 0x14425c0c7330dfe 0x15343f285630a3a 0xe1c586830b062a 0x22d4376841509a6)) (q (w 0x1f9c46a86ad0d36 0x1fb404e843b0fb6 0x27b42ee84df091e 0x2745bf87dd0fc6) (w 0x2c363ee85d31696 0x1f9418a89b90805 0xe3c00c84029373 0x15dc0518a53062e)))) (q (q (q (w 0xebc3d084fb09b6 0xd2c33f86d30d02 0x158a5a5c7d70fc2 0x1b1c30c85e913f6) (w 0x16aa4fdc6c31266 0x2d2c22f4b7f84a6 0x1a6c35686bb0dfe 0x105c46a8733149e)) (q (w 0x1fa41d78adf083a 0x2c343f684750a72 0xe8c5824a4f8fbe 0x1c4408e812d08be) (w 0x1b0435d87830992 0x11d445a88d515ea 0x2c343f48adf8fb6 0x1f7c3f68a4f071e))) (q (q (w 0x100a527c5df0faa 0xebc18a845f162a 0x2c3446a86bb0d5a 0xe3c56f4af58fd2) (w 0x11d43f28af50fd2 0x1f545278b0d0fda 0x172a527c7df0bbe 0x17445274adf8536)) (q (w 0xbfc181872e949f 0x11bc352856895eb 0x1f8c5bb8af6960b 0x26e4527809d15ea) (w 0x1aec582845f023a 0x22d446a86ed0d5a 0x2743f189f30a3a 0x1fa41d78a4f15ea)))))) (q (q (q (q (q (w 0xcec57b49b9961a 0x115c33c87e313e6 0x2744dc87db15ea 0x26e62e88b0d149e) (w 0xe3c2a6856d1541 0x11d439883510f86 0x14743f387e9161a 0x17142c38b34949f)) (q (w 0x1f9c04e88b50e3e 0x1fb45278b0d08ea 0x1a527c9b90fbe 0x118c3408047024e) (w 0x49e00e83af061a 0xb9e17382e91499 0xb9c2fb85a30cf1 0x17543ea81270fb6))) (q (q (w 0x11bc23884770f06 0x1fa43d087d70fc2 0x1a1a093c30b08ae 0x1cc436f83af065a) (w 0xe042a5854f024e 0x14c41c7889f0ac6 0x2743d087d709f6 0x147452787df06a2)) (q (w 0x1aec34d88b50dda 0x2c344dc87e711aa 0xed4003432d8fd2 0x1a043ea82ab03a6) (w 0x1f8423984710baa 0xaae2a387a10fae 0x1f6c15586eb0e61 0xc2c18a8319061e)))) (q (q (q (w 0xcb43f284d90a06 0x1aec36d86ff0dce 0x1fa446a873314da 0x2c344dc87e706a2) (w 0xcb628e8a4f0fbe 0xed62a5838f0acd 0xc2c09381c10a2d 0xed41c7889f0702)) (q (w 0x2b02093c4730b96 0x172c2c38573042a 0x13642ea87d50b8a 0x1aec37f81270fca) (w 0x235439986ed0d36 0xd4426f87e9116a 0x1f7c58689b90fce 0x49e196809d149e))) (q (q (w 0x1aec1d78b370fb5 0x1fa446a87310d36 0x2c344dc87e706a2 0x1a92093c1270fbe) (w 0x15b42f4432d88de 0x1c7c2b1832d0e62 0x1fa445a87c30dda 0x15340938b0d06a2)) (q (w 0x27cc28e89b90fce 0x49c57a809d0fc6 0x19e43ed43b58fda 0xed2343c30b062a) (w 0x14bc09387e314fe 0x2d141bf46eb813a 0xebc398846f0d4a 0x1bac3f488d50d36))))) (q (q (q (q (w 0x1f9c5868351024e 0x2a52352c9b909be 0x2dec48b830b1172 0x1a6c35287db1656) (w 0xd4426f87e311aa 0xed458689b90fce 0x27409386eb0b96 0x140c2b08540876b)) (q (w 0x1a6c36d86e706fe 0x1a1c46a873314da 0x2bd41da87e509b2 0x26e43f38351024e) (w 0x49e3f48b0d08ae 0x294a1dac3ab15a1 0x15c42bb858f0146 0x105436f4687876a))) (q (q (w 0x2c34352c475024e 0x17da3e1cb270dd7 0x11dc2a5878305ce 0xe3c36f856308de) (w 0x16f429888b50dda 0x49c20a8b0d0a3a 0xb9e04e86eb0fda 0xb9c288830b113d)) (q (w 0x1f0c26f88d50d36 0xb9c1a88b3885cf 0xb9e37587ed161a 0x1f7a375c0711375) (w 0x1a943ef42e785ce 0x1f0e59386a5961a 0x1f7a2bdc3af0af5 0x227e09384150dbe)))) (q (q (q (w 0xd4418c830f0555 0x6c155431989b2 0xdfc1c28509071a 0x1a943f6889f0632) (w 0x1f0c3f3835109b2 0x1aec36d86ff0dce 0x23543998a6d0d36 0x2c343ef82e70fca)) (q (w 0x163c33b42ab8fd2 0x83c2bb857509b6 0x36c18687d304ea 0x15ec1ff83fd01a2) (w 0x235439986ad0dfe 0x10543eb87e10b86 0x1d843f189ed06be 0x10ec3ed83af089a))) (q (q (w 0x1fa4093809d0556 0xc3434342e7961a 0xff422e845f01b2 0x1ab435d86ff07fe) (w 0xc661d788d50e66 0x118c33bc11d02cd 0x35406c830d14a6 0x11e41ff83fd01a2)) (q (w 0x235418c86ad0d76 0x1e843f08b7309ae 0xebc2268761082a 0x274155843b0fb6) (w 0xb9c58687e9024e 0x1cdc2bd40d98a72 0x1f9406c8b2685cf 0xaac21d87db05ce))))))) (q (q (q (q (q (q (w 0x1fa45868127082a 0x1aec58b40d9813a 0x1f9c1a888d50d5a 0x10ec3ed83af01b2) (w 0x2c3409384150556 0x17ba06cc09d0fd2 0x474388412788de 0x235435086bb14c2)) (q (w 0xfcc2eb87e706a2 0xaae20a87df01b2 0x2d0218cc5d701b1 0x19fc02680470da6) (w 0x29841c6838914b6 0x1aec37384c5167e 0x29b4360869b0d5a 0x1f9c1a888b511aa))) (q (q (w 0x1f6c56583a50632 0x1f5c3f084750556 0x1f7c06c856b0f42 0xe3c45342ab882a) (w 0x364155857e8713 0xaae06c85cf0fda 0x1bb43ef83891675 0x36428e87ed116a)) (q (w 0x17a42a68b3a871b 0xaac1c685c50b0e 0x1f7c23a809d01b2 0xaae3f688b50e3e) (w 0x17a418c854d0fcd 0x364155857e8633 0xc2c18a87c68557 0x3642e782aa871b)))) (q (q (q (w 0x2b42248a328557 0x15fe04e80d90556 0x161c45a871f0631 0x2b4224857f0b8a) (w 0x1fb404e82ab01b2 0xc6423784d08633 0xaac06c80ad0892 0x173c06c409d813a)) (q (w 0xb24579409d813a 0xaae2c385c681b3 0x261218cc1750ec1 0x169c2e4457f81ea) (w 0xbfc2d189fc8b4f 0x15dc11c859a8d0f 0xa742e446a58ae2 0xe6c0b984c88e23))) (q (q (w 0x1f0e2c385cc8e6f 0x1d023e3c68d0acd 0x22bc263489f82e6 0x22e61d18412915f) (w 0x299a4c2c6490d05 0xbfc25349b985c6 0x26ee14982f0894f 0x28ce33f87070b2d)) (q (w 0x2782527c29d05e1 0x147428c4a6186de 0xf1c07b840e94cf 0x2b2e1e3840e9583) (w 0x16ea568c2dd05e1 0x8245994af3918e 0x2c1633f870695ef 0x59a586c091007d))))) (q (q (q (q (w 0x74c2a34b1781e6 0x2cae1ef83cc964f 0x2cce28883431195 0x1c0259bc70d0b69) (w 0x6fc0d847018d5a 0x1a3634685688363 0xffa5a0c39b0956 0x2bdc3b04b45875e)) (q (w 0x2d2e095816495ef 0xfc25bbc3af07f9 0x134a1f8c589075e 0x1f625bdc449122e) (w 0x26e4178409d813a 0x16962d285c89707 0x1f7a5c2c3eb0611 0x148c04e4b878c16))) (q (q (w 0x2dee5bd84d48a47 0x1fac2918b870fc6 0x26e25c4c09d0c0e 0x2e2e2de85f70392) (w 0x1f942bd892b0da1 0x17443f384df1546 0x2e2c3f487db0fb2 0x10ec45080ad06e6)) (q (w 0x1f8c20a833d13da 0x1f8c53f4b8b870e 0x27430387eb1716 0x17142f884d0971b) (w 0xcfc04e86070fd6 0x1fac5c48b8b171a 0x2745c387dd0c0e 0x187415845238a46)))) (q (q (q (w 0x1ad606d86b4970f 0x148c04e8603168d 0x148e2ec89f2813b 0x2dfa4f9c6110e0d) (w 0x2d1e2e482f107d6 0x17c02e85490bc5 0x5a42af8585027e 0x114403b830307be)) (q (w 0x2bc407980e912da 0x9cc13a850d035e 0x91c3ea82ed0fa6 0x14d45268b1305a2) (w 0xd0c17881c903e6 0x17e04e85bd0b86 0x17c228c343160d 0x171c2c38aea80bf))) (q (q (w 0xf9c2d5450d8bf6 0x12aa2dec5c70b57 0x171a3e3c39b0f8e 0x3cc1184aeb84a6) (w 0x1f4c583c27304ee 0x2e2e3ea82ed1713 0x131c36189330a19 0xb543c1848702e6)) (q (w 0x6fc1058b8b0e82 0x1fb42fd81f3149a 0x143604e8aeb082a 0x1b8e24381730dc5) (w 0x2502558c5fb1561 0x5a452c87e7071a 0x2ac409681750a9a 0x3a43ed896d0ec2)))))) (q (q (q (q (q (w 0x9dc39180d101f2 0x1f5417687d314d2 0xe6c371878305aa 0x29340df820b0e82) (w 0x14342e3858703e6 0x17ec17882bf15d6 0x10543ef87ed013a 0x177c385405f80be)) (q (w 0x5d43e3854d0fce 0xa743b082090e82 0x17ec02f838d95c6 0x10543ef87ed013a) (w 0xbb40df8b8880bf 0xb5416e87d5149a 0x2a24262450d83e6 0x1ca639489030e47))) (q (q (w 0x14343c184870bda 0x2742fd87e90b12 0x143620a85d7057e 0x1f1a454c51f1151) (w 0x9dc3a080e90632 0xbb40df820b0fa6 0xb5416e87d5149a 0xc660f9809d0bf6)) (q (w 0x186452cca890acd 0x1e0c24385ef0e4e 0x14343f3854d0632 0xafc20a809d0bf6) (w 0xc663f587df05e2 0x15cc1d682590431 0x1b5432b84db0ae2 0x86658786150c26)))) (q (q (q (w 0xa2c3e982ed15d1 0x11bc088815e875b 0xe6c46f84c50ec2 0x293410481f50e82) (w 0x10542fd83ad0a1b 0x29621d6c09d038a 0x16e438a86190a9a 0x9ec04e85fb0b12)) (q (w 0x1e0c243872294b3 0x240c52c87e7075a 0x17ec2c485b90e2e 0xeb604e827b082a) (w 0x176c2a181d10fa9 0x1a0432d86150332 0xe542ca85931272 0x159c2dc85290a4e))) (q (q (w 0x25dc30c88a50aca 0x1f8436086c70d8a 0x15342fd87a10fae 0x1f5252cc7e911d2) (w 0xa2c3e982ed0bb6 0x175c3f38a590a1a 0x71413d84150bf6 0x14361d687e9013a)) (q (w 0x1d02544ca890ad1 0x131c0b9817115ee 0x121c2eb87e714b2 0xeb43f4850d0f06) (w 0x105404e85fb038a 0xa3c3e943ad84f6 0xb843ea8a4d05da 0x185a286c24b05aa))))) (q (q (q (q (w 0x17ba30bc5fb0b12 0x175c3f3854d0e52 0x1e0c24386170fd2 0x17ec1d682bf0a1a) (w 0xc6413d8415013a 0x1f7c3f6805f0fd6 0x16542c98b0e80bf 0x14a429382188633)) (q (w 0x22cc16682cb0592 0x2d542f485b90b6a 0x1bec2fd85890bda 0x229436189330d82) (w 0x17ec54442198d8a 0xa1c2dd43ad8a52 0x15a2286c5fb0a52 0x1ca62fd83970a4e))) (q (q (w 0x1fac39483ad0631 0x17b42f785870b92 0x1b1c36186191266 0x17ec3d087d70fc2) (w 0x1c8c04e82f1057e 0x11b21d6c09d0bf6 0x29c402d80cd07c6 0x2c5c074802912da)) (q (w 0x183c09887d302ce 0xb5416e87d505da 0x11d424387dd0f06 0x27fc5264a8988de) (w 0xbc40f985c904a6 0x71c0488b1295d3 0x1d84075811902d6 0x2ba43f586f3085a)))) (q (q (q (w 0x2741788a89075a 0xeb6092845e8123 0x17c3ef80910fd9 0x2ba62a68b588123) (w 0xe3604e85fb0719 0x1fa42eb8a590fcd 0x1b1445285b90b12 0x1fac391809d0bf6)) (q (w 0x9ec04e85fb071a 0x1c2c1698ae2871b 0x2b0c0fa815c8e47 0x2341064a5995c6) (w 0x4c4307815d03ea 0x2a243ee8783038a 0xe342378475090e 0x2ba44fd408d813a))) (q (q (w 0x1d041cd81750992 0x2b8c14e82090ec2 0xe3604e85fb0e16 0x103408a83e3019d) (w 0x4f44b6802d004a 0x23e449f816b025e 0x1f4c17687d501d6 0x107c3b082950522)) (q (w 0xf8e3f586f3085a 0x121c3ee8a590f05 0x1c8c1c6846f08ea 0x24404e808d07c6) (w 0x17e02f87df0fda 0x23601780b502fd 0x1e9a048c07b0fa5 0xf8e02b838d8256)))))))) (q (q (q (q (q (q (q (w 0x24bc21680eb0ec5 0x17ba206c4bb100a 0x14a458746f38592 0x4b41c648f98a4e) (w 0x127424c8308871b 0x4c00887a693f7 0x173c5944a598ffa 0xac0ff81b09513)) (q (w 0x2b0e23b8a648363 0x1e9a574c00d14b1 0x2bde20980fb01ea 0x8025c4c3df0791) (w 0x7745c5ca63036a 0x2ddc1d78956971b 0x27761f289dc92af 0x5a25c7c8a50b69))) (q (q (w 0x24944c44b91825e 0x2a6e5828a9a9313 0x2962574c7fd15d1 0xbc252cc2e105ba) (w 0x2e4e16e8b05852a 0x2ba25cac2070fa5 0x57a5cbc2e105ba 0x22ca5ccc15d0156)) (q (w 0x16c42f44b9b914a 0x5ac01684108b63 0x2e7e1c787f2973b 0x5640ad81f900d9) (w 0x2e8e1c987429743 0x10325d2c3510fe5 0x131428e841516f2 0x1b041c7860b0ad2)))) (q (q (q (w 0x118435c86b30c32 0x11dc25787f306a2 0x1d8c073838d0f0a 0x2de60b4811d0842) (w 0x1b043598ba508c1 0x5a408e8b79098a 0x161c3884b798c16 0x201c1c687851616)) (q (w 0x177c2e880e70fde 0x105420684210ec6 0x117c35b8923168a 0x20042eb8803075e) (w 0x474068860b16f2 0x194c0eb46b782d2 0xa5414c8ae883af 0x1c460cd82008ca7))) (q (q (w 0x1042585cb750b89 0x26ba046c40b011a 0x144428d851d0336 0x2cc0148182935f) (w 0x1b6636c857296eb 0x24744e7898f12fd 0x27925bcc07d00fe 0x17744d949e581ea)) (q (w 0x273c0a089df174b 0x24744bf89e5027e 0x24764bf846b16f2 0x5a24bfc1cf1325) (w 0x104248ecb79123a 0x3ec48749939656 0x27960598182939f 0x2cae0c0817f0401))))) (q (q (q (q (w 0x2de607d80f50f6d 0x1d7a5d3c91d0fbd 0x1f625d4c76b01ea 0x24765d384b3123a) (w 0x7045d3c23104e9 0x2eae5b381b3031e 0x15d25d6c4d90ae1 0x25c44424baf842a)) (q (w 0xbcc4c2831c9763 0x26164ce8574863b 0x10425d9c21504c9 0x27525dac3430676) (w 0x2756209840f005a 0x2eae5d5802b16cd 0x2ede015802d0a35 0xe6c5dcc393106d))) (q (q (w 0xf041f2840e9777 0x3e407988fc8783 0x240078100977b 0x9cc07c89e4977f) (w 0x262c2f54bc184ee 0x38c07387b69317 0x218c2c488669787 0x1840328996978b)) (q (w 0x48405e814c80c3 0x2f1e26c85728243 0x15a25e4c3150705 0x2b448e4bcb8726) (w 0x2f3e1c78380979b 0x1182456c60b1159 0x17f42fd8477152e 0x2f461038754952f)))) (q (q (q (w 0x2204008800d0d09 0x814101800c97a7 0x8141018bd297ab 0x44006891097af) (w 0x17843db4bd9902a 0x2f76176891097b7 0x39c5efc07d1202 0x5aa5f0c16702d2)) (q (w 0x2f960738be380fe 0x1fda5eecbdd0f4d 0x2f725f3c80f05da 0x2fa65f08be5027e) (w 0x2fa45f5c13b1279 0x118437a838097db 0xd441c98bef8bfa 0x2fce1698a4c97e3))) (q (q (w 0x1f4a5fac01317b1 0x2fe63298bf78406 0xaf25fdc29105da 0x5a40fe807d0306) (w 0x1eba5fec93f17ca 0x2cac348807117e2 0x5434484810bbe 0x4bc09e811d128a)) (q (w 0x24fc5fe8be517ff 0xbbc101893b040e 0x8ba49dcbfb0f56 0x1f62117c2bd0bb6) (w 0x1f9c038848117e2 0x17542ef816b11da 0x1f744b6878301ce 0x4740a0813d025e)))))) (q (q (q (q (q (w 0x8243a0893f045e 0x1eac49d8a4d03de 0xa5414882ef17f6 0x7640c047ab8532) (w 0x119c1f083cc9277 0x276c349838097e3 0x16da5fdc39306a2 0x9e24c5c5fb1316)) (q (w 0x2fea076c1a901da 0x5b25fdc5fd0bf6 0x62a5fec0e30272 0x59a600c07d00fe) (w 0x22bc2dc4c0381d2 0x30161ac8326915f 0x301e13c80b7162d 0x302623a84770f3d))) (q (q (w 0x2752605c13d1655 0xac0b54c0d8f9a 0x30461e18142981f 0x202609c0fd02d5) (w 0x1d8260ac9d50356 0x1e1a60bc78302e2 0x293260cc76502e2 0x6ac60a828b0412)) (q (w 0x9e460981c113aa 0x3f44a180b9016e 0x2b0e2fd8ac2816f 0x30563ce842d0eb5) (w 0x306e432842d0ed9 0x2de07e8abd016d 0x22c255ec03900c1 0x2dc0b348b18736)))) (q (q (q (w 0x5d445840b781fa 0x1d043f287df1163 0x2f6260ec7eb0ec2 0x16046064c1f85c2) (w 0x2c13c8b6702d6 0x3f460780fd016e 0x1fc5ef40b7816e 0x2f641768ae897bf)) (q (w 0xa5c14d820317b3 0x11dc3c34c0d816e 0xbb440a4c0f9022 0x80c610c01315d2) (w 0x2dc14b829b181a 0x308e1018ae8981b 0x201a606cc0d0e15 0x143429383191512))) (q (q (w 0x1c5c2b385690b72 0x282431b86390c32 0x102422889eb06be 0x1fc43fe85fb082a) (w 0x34440287a50ff6 0x2b642e784ac9513 0x287c26a83a105fe 0xe4c3c28a8909a2)) (q (w 0x1b32544c7430fe6 0x2a5c46f834b15f2 0xe4c54487f9085a 0x1fc42fe81b50fe6) (w 0x34440287a50ff6 0x8043c2874302de 0x4fc0e28be7040e 0xe345ee804300ba))))) (q (q (q (q (w 0x5a407a80fb023a 0x1eac3b1827b02d6 0xbb405b87d3181a 0x143401b80609513) (w 0x189c45280870112 0x10541c1869d0d2e 0xe4c57b840f0616 0x1fec3f885fd0466)) (q (w 0x1c460688050f4a 0x2e404c87f300fa 0x59c1f1878502de 0x1d8c03f890101ea) (w 0x2a2403d87430f56 0xf8e05b82ed0fa6 0xf8c544c205053d 0x2dc3e98c0d0f56))) (q (q (w 0x175c40d43e385da 0x2be606b8a0895ef 0x153c2a889991185 0x17442e788191036) (w 0x266c2868319103e 0x1b1430c88a50e52 0x8cc46f87c70d8e 0x17f42fd81c5053e)) (q (w 0x1ea4409880904f6 0x207421680b70fde 0x1eac1f18765181a 0x5a407a8bde8e53) (w 0x11841d1811d081e 0x2f9c40c834f08ba 0x2abc2fe85d90bae 0x27ac268846f0fde)))) (q (q (q (w 0x205a612c81506be 0x245c56c8c278a3e 0x2cb2614c81509a2 0x202c28f852706a2) (w 0x204c40485fd070e 0x30ae2fd89da965b 0x30ac37689511659 0x662596c38707e6)) (q (w 0x1a452b86150daa 0xd3c35c864b0dd2 0xe1c5968c2508fa 0x17645f387a91026) (w 0x143440d85d71032 0x2d5c18f40698a3e 0x202c341839306a2 0x13544f5835f0c92))) (q (q (w 0x147c293831900d2 0x175c5f388190a1a 0x16242c9881b0bb2 0x20241f985fd0b2a) (w 0x1d943d48813102a 0x16ec2dc80b70f56 0x30341f1881d04f6 0x92c2fb40698bf6)) (q (w 0x704269829f06e6 0x10e44f58513122e 0x173c2e88c2909be 0x147440e88150ba6) (w 0x1a440f8c27069f 0x17ec2dd85b90b0e 0x303440e87ab04f6 0x30a2034c0b707c6))))))) (q (q (q (q (q (w 0x174c12785cf138a 0x207428f8817069e 0x19261a8837e869f 0x1444185880b0726) (w 0x17445f3881909be 0x192e2fe85d30b9e 0xe02341c9c902d1 0x202c1c986b986a2)) (q (w 0x14140cd868300e2 0x25442fe881909b2 0x1744da46838dae 0x5a407a80fb17ba) (w 0x1a0c5f349b582d6 0x26d45ef85d1131e 0x2abc32588171036 0x2b62325c9510fde))) (q (q (w 0x174c299853708a2 0xd3c2e7864b0396 0x2dc1f18c0d0f56 0xc242ee8ad88a67) (w 0x23e440b85d7079e 0x276c2b3851f1032 0x20242fd82330ad2 0x2a243d48813102a)) (q (w 0x1eac50f84d5070e 0x1fbc5578c0d103a 0x192e1f1881f016e 0x2abc3d58c0d1511) (w 0x1a0e05b83e30fde 0x14a42ab8037132d 0x15a42b3808906a6 0x263c1c9838117ce)))) (q (q (q (w 0x1c45ef880b0132 0x204c40485fd0bf6 0x26d63f78aaf0f52 0x10c0968a090f0d) (w 0x34407a80fb1222 0xd7c4da816b02d2 0x202413d864b13d6 0x1d943d48813102a)) (q (w 0x189c606881d0f56 0x18644a887190c76 0x1a0c119881f0e2a 0x2044034870d0a66) (w 0x1a605b83e30e52 0x4b425682ff0741 0x3d407d8911027e 0x2f9a4dac16b02d2))) (q (q (w 0x263c01b838114a6 0x2f7c044880b0132 0x189c4a889b500e2 0x17f432586f90dda) (w 0x1fbc55787a91026 0x207421784290106 0x13443d58765181a 0x105426a8387143e)) (q (w 0x1ca440880b700d2 0x2d7448b464b87c6 0x135432585cf0922 0x2044034841509a2) (w 0x1a61f188150e52 0x1c3426884150b75 0x17ec1a78533093e 0x1e1c606881d04f6))))) (q (q (q (q (w 0x1a40ba881102de 0x2dc1f187ab0eca 0x134c1ba815e869f 0x4ac0ab4533893a) (w 0x26d403e8bdf00da 0x14cc4f584d109aa 0xd3c341824d0496 0x5d40b788110f0e)) (q (w 0x2054606818d00d2 0x1fbc55787ab0eca 0x1a604180b707c6 0x1d121a7c3c713ad) (w 0x2abc034864b840e 0x1a605b83e30fde 0x3ec09e82070029 0x1a40b5816901ea))) (q (q (w 0x1a0e09c898087c7 0x1fc03d807d0029 0x1a434183e30e53 0xa5c14d800c87c7) (w 0x5a407d8c0a9303 0x26d6034868302d6 0x20c2ea8bff1219 0x26d403e807f07c6)) (q (w 0x2de2544c0690d06 0x1784486869117f6 0x1c41f185d50bbe 0x26d403e807f0f5e) (w 0x2a240b380690d06 0xaf4122822e87c7 0x10b416d8616936b 0x1fb43ee87e90fbe)))) (q (q (w 0x1eac13d87eb0ec2 0x1e44a142db857e 0xf32544c0fd00ee 0xb40b64b2d8bb6) (w 0xf7c5964b578822 0x5ac01684130822 0x2cb62f0868301f6 0x7bc117813d12da)) (w 0xb4c14b82930d06 0x2b8e03483e315c6 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,15089733908562725388294),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(12,67963555842068352477073370509482319890),(32,62871522002217068255076486),(37,6775141880085588885621298107613254),(47,138553498910814),(48,16616688715103144019930474951534026758),(52,118209983750207),(70,972895730300936330),(72,100065290084406),(78,11677712446),(84,65289816507438526236926088),(86,133605763907758),(91,118209983750327),(108,517286693199637728055689100903967705489437),(118,824256600088977543),(144,703177750965524787600633831443),(147,14020520861914041778236),(170,121508719665298),(191,91819019944070),(192,94018043199622),(193,98416089710726),(194,124804368777350),(195,14905419600110310195234),(196,92918531571846),(197,99515601338502),(198,1116994424628682904),(204,194621209362531),(208,1324114368224616454),(216,12215181455),(217,1035923583082487942),(218,1035927981128999046),(225,1049465172316979367),(234,247605539200120032794440384522),(235,1751958532116537354),(239,837765199746654346),(240,1053937981860438154),(241,1053944578930204810),(268,480499473734255568198226914068165044748317),(269,11289920813158069854226),(270,11289920815357093109778),(272,828762948898046099),(278,837769598330101906),(279,56826413423925238221193362),(280,1089973376486105234),(289,129359342613637189834522644),(305,874016801191291753827765051447),(326,1139547610493149365),(339,16617195862012035563948715911860674566),(341,136904768422005),(346,38689094494809606832078874),(365,41875712504037242514389232885800747071),(371,2596433186609757704566984049025086),(381,14794739153262386675778),(396,2535600817311067929355453626384418),(398,247614002861602096447494873094),(399,6775131975356348764950071230414920),(401,8412683688093364576391),(406,123709554401361),(410,129661131472797063147208712),(423,8966153565944704819334),(427,262466865186225991416331452422),(428,127008761258150),(433,1630361895557636173),(435,12322848430735546228806),(436,2596388618048186536256528225402902),(437,124523344331401877609070604),(452,111225898334037537991696463),(454,819741454247182390),(470,104575551798932480008347677),(474,2332724719933924086383570313297926),(475,12470404365078758055954),(476,12470512451469814947858),(477,12470512453668838203410),(480,995413729444282515),(497,118209916559423),(504,21270183533375360018037615293094092825),(518,9150404798711757217846),(538,1121521666105204940),(552,16644907225),(595,8265136760399987286172),(596,1135030266232520860),(597,12986944728738331623441),(621,194620672491619),(622,194621209395299),(623,16242262243),(625,15705358563),(626,16242229475),(627,130307833077932),(643,1612355193964904486),(646,13872496527367234461721),(657,76171514159230817937326292),(658,4722929491653247500350),(662,13282196222757367775272),(665,1013422628717961364),(666,128108541313192),(667,136355079848104),(669,13318999609771288756258),(686,130307833036972),(687,138554371571884),(701,846785747288966696202599587919),(703,14429692051),(715,13724918087124272185396),(716,13724936101522781667380),(717,13724936103172250435636),(722,1139547609419415733),(723,1121515068766748853),(724,1117027414004367540),(725,1135041812513890484),(726,1163291),(728,940873120095347690419899826265),(734,76171514204269013099806900),(767,237503102304318),(774,14351864145614343323654),(775,14698127502),(776,14942159955973048975366),(777,14315123789751604543522),(778,15089887040847405711394),(779,309521584070553927758970847288),(780,3481969),(781,2810167),(782,3547451),(783,1094477526137757862),(785,3481873),(786,3514641),(787,3547409),(790,3318037),(794,3449113),(796,3514649),(797,3547417),(799,3416349),(800,3547421),(801,14499591230488700059682),(802,262473513392650549699564290058),(803,14794739135668052885538),(804,100949253964441708053258310),(805,102266325909520),(806,11745312907),(807,3186983),(809,833265998165647414),(810,127008090284167),(811,3186995),(812,11326598117525976858630),(813,3187043),(814,3383607),(816,3449143),(818,3547447),(820,3121467),(821,3416379),(822,267427390867306544109615136794),(823,114852675792889122835365948),(824,3350845),(825,1035908187906162790),(826,3219795),(827,1228827),(828,8929206035155875692742),(829,3285347),(830,3318087),(831,14942313105852063088706),(832,15052993570294320398402),(833,14429937811),(834,1089951383434608754),(835,9335174024063388156117),(836,702641815480746012),(837,3187019),(838,194072393089104),(839,1116972981198831736),(840,1053922586415644778),(841,3023183),(844,38689094571379048176926734),(845,3514703),(847,3187027),(848,4612122917624927993888),(850,921139219441970303187357958226),(852,103670111835338168452448288),(853,2941271),(854,3514711),(857,3383643),(858,2332704912893443004169322554933273),(859,30242999899561278587371546541891911734),(860,100949253964441708053258254),(861,3514715),(863,8412526043962317013138),(868,2596457946921811380661609713369117),(869,122408203798455938494070850),(871,222109000089699),(872,826976288808761382545797021775),(875,3383655),(876,1616856045618741298),(877,3449191),(878,3481959),(879,38689205319407381657542718),(881,2596457949339663019895266176376849),(882,4722852930458642628650),(883,3416427),(884,3481963),(885,1812127759),(889,114852675792881974466011165),(890,2842959),(893,3383667),(894,6789090952341408063631),(895,3449203),(896,3039575),(901,1121498574213201983),(904,96218677100583),(905,190773858123838),(909,94905288935628472513347613),(910,1013410533150498960),(912,15385161086952794718268),(913,1121500223480643647),(916,96217066496016),(918,213862662848611),(919,1013422079767593088),(920,316944992291134308760995618878),(921,230906032537662),(922,233105055793214),(923,106390194929471084095053841),(924,221199),(927,7896026202252887867535),(943,684627416971264024),(960,1035929081647349934),(977,986383986308145207),(979,819735405792378934),(981,12416393279),(983,80273610948686),(985,963869287847886934),(987,981864992377716826),(989,15033860192),(991,125903880405126),(993,1121523865061097589),(995,38689611161288901661032465),(997,118761684885575),(998,1040449725516931207),(1000,1135006073687965820),(1103,783705506509496349),(1104,125359158403281),(1105,1117019166458323040),(1106,3449209),(1107,13577380167729191649360),(1108,4722911482203144388688),(1109,1094503917638443206),(1110,1657384043480358991),(1111,2596448045819348736855267885908000),(1112,36573806509522561362239505),(1113,1693419988130259032),(1114,227057741840446),(1115,3088695),(1116,118210788769875),(1117,38690090862203211029659704),(1118,194072393007166),(1119,38689205319405182097276960),(1120,1035907085978312785),(1121,2028448957264014187371642338213922),(1122,1914086473058533414),(1123,207266532540478),(1124,38690090862208159234850878),(1125,9150625517433353994438),(1126,1026940026280878283),(1127,4722911475605067923512),(1128,4722852928810314760254),(1129,12655042961845294661688),(1130,235304079048766),(1131,38689094494807957900247062),(1132,10134642830),(1133,1204366),(1134,10268819591),(1135,12986944728738331566097),(1136,118209782169742),(1137,1135043461982617785),(1138,14020088512500382261301),(1139,118211527385238),(1140,4612231012813084753976),(1141,837771247731761298),(1142,16912908412),(1143,1121520012542247048),(1144,123709018415257),(1145,1040450275608019079),(1146,14429659278),(1147,14429667481),(1148,2535600814893068716180202670424098),(1149,84672663699510),(1150,963850593868234838),(1151,1134987380043858044),(1152,819735406127923254),(1153,3514721),(1154,3481935),(1155,136904298651801),(1156,2892123),(1157,3121499),(1158,1134987379708313724),(1159,1008886590141939808),(1160,837749804301860922),(1161,837755852756664378),(1162,1135009373028253852),(1163,1139536065151606984),(1164,1094495120471548102),(1165,119861129502799),(1166,1835103),(1167,7822338331537795268742),(1168,963855541401804879),(1169,3449175),(1170,3383639),(1171,3088727),(1172,100615582810248),(1173,2810191),(1174,232759326963776813753937608718),(1175,9150593984536427307062),(1176,2892119),(1177,3416445),(1178,117660428451898),(1179,1040456870933225647),(1180,14315123807345938333762),(1181,842269349062525062),(1182,10336018579),(1183,12550611091),(1184,9597706318),(1185,824241204979908742),(1186,102814740168794),(1187,102816082477195),(1188,11474154070013546741802),(1189,316950432973840415854866948125),(1190,18136064257745605194104854),(1191,14698070163),(1192,3383631),(1193,3416411),(1194,2842967),(1195,284754622187009192525403045914),(1196,16644833409),(1197,136905573990457),(1198,954867036932235413),(1199,138548666703896),(1200,123707340300424),(1201,995414277253963912),(1202,1040432130981970062),(1203,8486484121853924925523),(1204,8929260079443331440723),(1205,842269348726947979),(1206,95667310641286),(1207,8634085096041432768608),(1208,16711983288),(1209,9298167939323382202461),(1210,16913375441),(1211,3383659),(1212,9187577545777181294729),(1213,309521583775455566025487679544),(1214,1400971),(1215,94906986144187786790887450),(1216,1121521663957368967),(1217,100616455241779),(1218,1878064824006098994),(1219,9298010295746184970396),(1220,12655042961844489355320),(1221,309521584107519482296520900664),(1222,316950433453554850310979813432),(1223,14698602643),(1224,1163287),(1225,73148055835491134084399250),(1226,2028448957264014187361744988487686),(1227,2028404384168011861222355525255174),(1228,113643749955256794804297784),(1229,13872496542762679066649),(1230,3416435),(1231,1697920838911279154),(1232,977373487780929670),(1233,10335936647),(1234,1134973634403524686),(1235,1135043453391888462),(1236,3121521),(1237,1507389),(1238,13651153631026661179442),(1239,38386042693122816755359914631568482326),(1240,128655344099466),(1241,8633913992245169733770),(1242,56826413437437136614932626),(1243,14429569159),(1244,139100905914536),(1245,16711647415),(1246,13355827335),(1247,114852675792886373586575389),(1248,1666466560019808306),(1249,13651108582383788974135),(1250,1117027414004408500),(1251,123709555384477),(1252,8633913992245169840270),(1253,80273879416966),(1254,94904919870141509616984090),(1255,8265109701964690702432),(1256,11437733460926311882774),(1257,14020102025498220789820),(1258,1035946125889290383),(1259,1035946125889290374),(1260,9335115471767989592245),(1261,1657395040006004816),(1262,8412728729038447386824),(1263,118211594215559),(1264,1026942225639637192),(1265,8412710711340798976150),(1266,98416425255046),(1267,1013428677844312214),(1268,1103507267595632840),(1269,1026944424662982860),(1270,1121521666642092236),(1271,123709823754443),(1272,1026942225236984008),(1273,13761568335255637671942),(1274,1026944424931451080),(1275,113643749955257344492765209),(1276,14698004619),(1277,1026944424931295389),(1278,9187577553475574890696),(1279,136903694680233),(1280,1058442130840731787),(1281,8486326530506415587462),(1282,15369715807),(1283,14631157855),(1284,3122240455364105195389349438561857214248787978),(1285,12349513907),(1286,16616688732438838669006218255830958086),(1287,136354072559711),(1288,981864992377716831),(1289,9150625517431608336455),(1290,8043730760880152952927),(1291,1116996073896181912),(1292,10335953035),(1293,119858982019126),(1294,119856968753176),(1295,15101264077),(1296,1117016417008984216),(1297,14631485535),(1298,15369683039),(1299,14362722399),(1300,963850593868234847),(1301,1507501),(1302,15101296841),(1303,139103322202313),(1304,128657222615135),(1305,2434178864865468816033824912195636),(1306,8043744272225300602907),(1307,856719797112265680849350508615),(1308,114852675792881974398910493),(1309,7896156823134823178374),(1310,119311374540934),(1311,13577380158383074320457),(1312,136905573990569),(1313,133056142303399),(1314,123709823754385),(1315,316950433453550339013697060920),(1316,38689205319407381657403424),(1317,38689094629935189986885658),(1318,98967724851368),(1319,16711647385),(1320,693282995252667918627511648273),(1321,2028466290842674116885172300431366),(1322,127007620407462),(1323,1630371791766306890),(1324,6973689007363905863734),(1325,2028466291749516060052333485178886),(1326,1026944424662892697),(1327,71032804635589902595661994),(1328,1026942225639629000),(1329,96218677321870),(1330,316941969902793790644325449754),(1331,127006881923177),(1332,133603012305043),(1333,16980050077),(1334,228707009282110),(1335,316950432568012044583183843357),(1336,120956816359563),(1337,12550865053),(1338,209465555796030),(1339,38690238436163497690366014),(1340,38689094494810157191938074),(1341,316949223531480426020239458329),(1342,8117522241875204046988),(1343,1139536065151566024),(1344,316950432973840416403817455645),(1345,118761685926023),(1346,968367938263400582),(1347,32644834489263166379982928),(1348,968374534997680271),(1349,10336018567),(1350,15101296729),(1351,1035946675981140168),(1352,118211594469465),(1353,75264635318071910108684488),(1354,1121520017039089872),(1355,240187873635572358946872336410),(1356,130307229155533),(1357,4192714342501109059612010883309064809450373186),(1358,1612355193965133894),(1359,1026944424864219289),(1360,38690238436163498361454672),(1361,1044962122311319752),(1362,123708816728209),(1363,100949106390483070995275783),(1364,15101296721),(1365,316941969902780279295553617942),(1366,13614273655877214765116),(1367,102266258841655),(1368,4612208495363160006716),(1369,38689205319407381120532512),(1370,202324166312040),(1371,15101239504),(1372,100616992120970),(1373,12322888965331752706122),(1374,136123913954110099019494177768791812939782),(1375,1228939),(1376,1094493471136735379),(1377,240187873930756292923244126234),(1378,136905573990583),(1379,129204361674891),(1380,118761685434451),(1381,1094493471136465043),(1382,127000640020519),(1383,16617195862012035674647215093927985158),(1384,12349513885),(1385,8043618171440365387911),(1386,1228815),(1387,12359741918334014865482),(1388,8929264583050610270409),(1389,14056842373115293614106),(1390,232760536037206414168659542038),(1391,136904768684201),(1392,3023195),(1393,136903627579455),(1394,1121517817746890888),(1395,968389378673074311),(1396,819754099772031030),(1397,1121523863249158325),(1398,4650209049288385189583074884517069763633700946),(1399,118211594076295),(1400,968376186144219199),(1401,38690090808160015501213752),(1402,123709353738368),(1403,129205099446330),(1404,25577393810342749760629556947743772732714110763015),(1405,226507986141264),(1406,16617195862012337906097615151594356742),(1407,2028466291749552967052931537059858),(1408,1666466560019808338),(1409,10067517575),(1410,12617949337),(1411,8929061902373466046630),(1412,3039579),(1413,76171514204269013838307544),(1414,900812294048522374),(1415,2535571101611267883558907536539682),(1416,15200693644016407478352),(1417,101166748074128),(1418,221207),(1419,12282183827),(1420,74962330094208005954928838),(1421,12617965721),(1422,118761685926041),(1423,66498742345067553988214924),(1424,499769),(1425,1139536064882999453),(1426,1657395039737536592),(1427,13355924648406880313355),(1428,1139543762202845382),(1429,788210208669253766),(1430,14429937799),(1431,828762947153215635),(1432,1657395039737348137),(1433,9150625517433354133702),(1434,14020102025498824892508),(1435,15200693644017212915800),(1436,16979968106),(1437,16308879466),(1438,15772008562),(1439,846851935645522180025751257095),(1440,38689463587336311984619537),(1441,16979968090),(1442,103367400751576146292432918),(1443,9298280542512569057464),(1444,851275998628741277),(1445,86321730314382),(1446,15101198425),(1447,16979828793),(1448,916177787583101432530488442964),(1449,8412566572510404124811),(1450,114852675792889122835488860),(1451,972895727348007047),(1452,12550783082),(1453,13577380167728990117965),(1454,8929206035155875668169),(1455,1261583),(1456,8929237561452846047433),(1457,66498705311953524133896332),(1458,8560329705972183711912),(1459,8929061901822569136274),(1460,8929264565456209068167),(1461,106390194929471084095463456),(1462,38689205319407381053423648),(1463,136905572950073),(1464,871548477895258300936702566480),(1465,1044962122311344342),(1466,98416425296010),(1467,103367400751576146292432966),(1468,981902926401323098),(1469,1139547610225058000),(1470,76171514204266814009647305),(1471,1135041812513849533),(1472,38689906390261073732845630),(1473,139100570370216),(1474,1103507267864068296),(1475,15975159623998677270554),(1476,981904030141407378),(1477,8486322025257252274310),(1478,71032878224384719387189382),(1479,15532735037343984844888),(1480,12550643854),(1481,12147990681),(1482,12215001142),(1483,851280396406726710),(1484,990895282651816076),(1485,1896081971361931352),(1486,118761685434503),(1487,100062068351030),(1488,66498447057536491931697290),(1489,819734302455095350),(1490,8080511670033883185290),(1491,73146875104243433853862034),(1492,5608490317826732245016),(1493,599232499111764944048062873743),(1494,13651113095330943262802),(1495,13651113095329265180727),(1496,15369437304),(1497,93695994050526330485137446),(1498,128107534688406),(1499,127008760782983),(1500,123151745425425),(1501,15033049105),(1502,963870935705796694),(1503,963870386017198219),(1504,101167352037514),(1505,981868841540862042),(1506,9298249004114326233178),(1507,13651113095330943262770),(1508,100949106390486919353589774),(1509,1657395038596489233),(1510,133604085973087),(1511,12322861942084184129550),(1512,133052651946000),(1513,8929034874177625145458),(1514,125356406595719),(1515,1089970077615407218),(1516,56221766037665589102788671),(1517,842253403929231450),(1518,6863008530825745580095),(1519,6863008546769201127487),(1520,56221766015137694354653247),(1521,11745280135),(1522,11745304711),(1523,981886985562701887),(1524,66195551632447716986077247),(1525,14698094739),(1526,8080511673882777952319),(1527,227808473242741080245412249614),(1528,1089992620019769490),(1529,851283145991241896),(1530,8412553066109837049914),(1531,12215230518),(1532,101717040635958),(1533,37782879876059936581623822),(1534,102814606057614),(1536,99517547561103),(1537,12282183833),(1538,8523413693230698774662),(1539,100616455241875),(1540,1134992874514653275),(1543,8264979100320718872634),(1544,601703846640862854327546560650),(1545,14429905038),(1546,9150287705671201398812),(1547,783712107270774817),(1548,6862891440531216744481),(1549,9150566928848098377817),(1550,614087780985101512457100967992),(1551,57128607976326950898778170),(1552,56221766037665589102796863),(1553,819754099973357622)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457315,get4 s2457315 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457315 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b5e2fe8ad70709 0x30243c7848710cd 0x302e4d2884097ff 0x30363ac85890ea9) (w 0x22ba612c58910c5 0x1a2457c5fd0bf6 0x10e40564c278baa 0x120430b4c2980be)) (q (w 0x1e0c3f687eb0fd2 0x2cb659680689857 0x30b62688a1f0959 0x30ac20a82db15ea) (w 0x9ec2fd82bf05aa 0x1f742ed8ae3184e 0x26d41f180690bc2 0x59c0b480fd00b2))) (q (q (w 0x1a0c596896d027a 0x78216dc06907c6 0x9140c982bd0bbe 0x17f42fd83f083c3) (w 0x17f456e4245884a 0x109424083af07e3 0x1e1440288071006 0x9143f449b58ec6)) (q (w 0x26d43b087eb0fda 0x4bc3ee85d50bb6 0xa5c0f0811d0282 0x1eac5df80d10fb6) (w 0x10541f841e185b6 0x4bc3c18c2d0902 0x2bd43f68457023a 0x2dd415e49b58bf6)))) (q (q (q (w 0x17c4da8add82d2 0x7141d78a4d03de 0x17f42ea85db0fd2 0x26d43ef4ae381a2) (w 0x120408e83f10842 0x26d609787830fda 0xb6c5df8ae30fb5 0x1f720f0c7ab03c2)) (q (w 0x7860f08ae38bc2 0x2ce15e80b3045d 0x26d2354c6a91689 0x176c2ea87e9075e) (w 0x1f6c3d5876101b6 0x1f4c3d187dd05b6 0x10942ed8c2a8f47 0x1c8c16a82d70fd6))) (q (q (w 0x9ec0b381e1057e 0x1eac3b082db0fb6 0xda20f0cae30f46 0x2fca1b4c5fd0bf6) (w 0xc5c567472385a2 0x1f645fd8b588f47 0x82c0b480710e82 0xb5c2f087dd11da)) (q (w 0x784178872305a2 0xe0c197856895c7 0x188431289510dee 0x17f42fd803b0112) (w 0x30a43ed46258726 0x17f41da8a5b0fd2 0xd2c1a987a10fc2 0x17b41ee8a52965b))))) (q (q (q (q (w 0x190438f8121029a 0x2cb422f86bd0d66 0x44c3b0816f0c4a 0xe4c0678c2d17de) (w 0x1d043ec848115ea 0x1f843d0878300be 0x17f42fd816b00e2 0x48647680170fba)) (q (w 0x26d405683af0fd1 0x1f742fe805f0ec2 0x28b24dacae30282 0x26d457a82fd095a) (w 0x4bc2fe85fb00be 0x39c3ed8ae30282 0x82c09080d101f6 0x4bc08e81e1038e))) (q (q (w 0x50409e813912da 0x2b8c16882d7057e 0x4860f082f10e46 0x296a0f0c2d105e1) (w 0x159a4b6c3530696 0x15341c9846115c2 0x76c3bb876906a2 0x1204103873b0402)) (q (w 0x1db43ad877d005e 0x2f940b5811d0282 0x1fc2fe85fb02d2 0x44a0edc5d50242) (w 0x4f40b449b5838e 0x2ff40908b2b15c3 0x1a445fd87b695c7 0xb5c47f85df0bc2)))) (q (q (q (w 0x1ebc39482f100e2 0x4843d58b2d80fa 0xaf2571cae3127e 0x81400982d1044a) (w 0x4e4112c1fd0406 0x48403e875f0ee6 0x5a25acc1db15c6 0x2b843af4b758272)) (q (w 0x2dd45ac81db15c6 0x8943af41db96b2 0x4bc0b4807f00fa 0x2b8e0ed81210ee6) (w 0x48403f8b2d127e 0x1b25accae30f56 0x2fbe0ab815b06f2 0x58c57080e71655))) (q (q (w 0x2b8c5ac812f17fa 0x2cb20b1c12103b6 0x1fc0b3810107c6 0x5a40b181030242) (w 0x76e03f820082c7 0xaee0b5802f0576 0x4842ef869100fe 0x1b921f1c163027a)) (q (w 0x1b962fd83510726 0x48403f82bb02c5 0x2fec2ea88fe8577 0x5459580710f5e) (w 0x1edc1f18121040e 0x58c09e81410576 0xc0427a8aa282c7 0x2dd40b142bb89e6)))))) (q (q (q (q (q (w 0xbf417f84ac87c7 0x25ce5ff8972895b 0x21f2571c4ad1459 0x217441d874f17f6) (w 0xb4403888ed044a 0xf8c03d800f15ba 0x17542f085df0242 0x7f40b1813902ce)) (q (w 0x1a32090c12107c6 0x1f1c46f859311f2 0x58e0b7839b0dc6 0x2d321f1c46f1519) (w 0x1b9c52b468d870e 0x176c26f8512951b 0xe7c1844add8bbe 0x175c2724b2d873a))) (q (q (w 0xd0c0e14b598a92 0x15920e1c5c70b92 0x1a6c1c04b758a3e 0x2fce25b835111aa) (w 0x11825fec6ff0aed 0xfac6164c2786a2 0x15344684c2989a2 0xd0c29b48d18c06)) (q (w 0x170e2e181cb1857 0x17da617c5310a25 0x9ca174cb2305d2 0x231439a4c318526) (w 0x1eac08b48c589b2 0x207421287649867 0x20142128762986b 0x308e14b8c22986f)))) (q (q (q (w 0x135419f85cb0536 0x290461185c89873 0x134461c830907d6 0x2ba2520c7fd143e) (w 0xbc412981c903e6 0x1fd403485c90b96 0x105452087f90842 0x24019808c9847)) (q (w 0xa8461187d28067 0xcfc29b408d85da 0x119c5ef81689847 0x239c256840b01ea) (w 0x2ba416f83a1066e 0x8140f98207172e 0x287c26a84d105e2 0x10b43fa87f900d2))) (q (q (w 0x1d8c0468805186e 0xbb415084150fa6 0x5ac0ff827680d3 0xe82046c0fd016e) (w 0x105450f84d5040e 0x1d7c212868e816f 0x11a40ff816888cf 0xb7416f8273095a)) (q (w 0x30e614582f1048e 0x119a61dc2930b95 0x2f5400887b30026 0xc0417881f31872) (w 0x3e40d48034987b 0x80c009403580fe 0x80c0084c3f8602 0x310423388fc9883))))) (q (q (q (q (w 0x30f41458035187e 0xcdc1a0808d1876 0x134405b8301067e 0x1a4150841509aa) (w 0x2de0bf8bc0806b 0x7cc5ea80110026 0x25c42e482f104a6 0x10943b74c3d8526)) (q (w 0x10844394c3f883e 0x2152621cc3f0ef6 0x10b43b54c45811a 0x31140468c479092) (w 0x105401a8c3d1886 0xd610280690542 0x301a622ca1f0611 0xcfc5c24c0781e6))) (q (q (w 0x2e1626a8a1f09a2 0x9242be80bb0461 0xbfc18183a08177 0x310c62388548463) (w 0x31261a888968afb 0x2ee20780bb04e9 0xcee205833b151d 0x312e43784210eed)) (q (w 0x31363bc842110e1 0x10943ed80fd11cd 0xc2419f8c3b0fd6 0x105457a8a1f09aa) (w 0x3f405d4c4f8fc6 0x1fac3ed870b158a 0x313c3ef842d0842 0x105403480350ec2)))) (q (q (q (w 0x293201ac5fb0542 0xbc40f98251038e 0x1f4c0748c330232 0xfa034c7ab082a) (w 0x30cc08d840d12f2 0x1fe4574825104a6 0x33a05dc7ab082a 0xfc055815105fe)) (q (w 0x30cc08c816704a2 0x81c5f280bb01d2 0x1a417882050406 0xd43d582ed082a) (w 0x2ee1a0803e80d3 0x13444b18205040e 0x4663d58be509aa 0x2584184834109a9))) (q (q (w 0x1f8c3e98af5143e 0x17ec20a80690232 0x9ca01ac03505da 0x250a034cb07056e) (w 0x3f4470813d0272 0x8241058ae8856f 0x25e628f87fe881b 0x832627c9eb09a9)) (q (w 0x10e44ee4c51965a 0x12e450d87f518a7 0x1e9a62ac91d0ffa 0x139a62bc0e301ce) (w 0x2e45f844e783ee 0x2ef607e8bbc97e3 0x311a329c2910ca5 0x3a462b4c3f987e))))))) (q (q (q (q (q (q (w 0x276e30189da988f 0x19ba35fc0130d7d 0x180c4e9466f8c02 0x2d1625a8b4493a7) (w 0x2f6262bc0e71605 0x12dc3684bd99842 0x12c62588b708da3 0x15ea5aec33d16b9)) (q (w 0x247402f457b896e 0x2dae3058b6a80bf 0x2da2343c3070d0d 0x13c45194b698016) (w 0xe2630583889467 0x2e12173c4b705cd 0x25c40e14b7189ea 0xba60ca82e88387))) (q (q (w 0x102464c6071191 0x180452340418012 0x2a863018aa0948f 0x1b7a59fc4b9167d) (w 0x181c59846df8c16 0x2c3e2778b0e9663 0x23e23e3c60b0f8d 0x181437148f989da)) (q (w 0xc6627783188dc7 0x2c425c2c91d1839 0x182c51f4b118c0e 0x12c630284b0947f) (w 0x2dda5adc60316b5 0x12cc5e74b77896a 0x2dae2598b6a979f 0x148a5aac60716a9)))) (q (q (q (w 0x12cc36f45238ba6 0x1b7e25b87308967 0x255a364c6050d91 0x20545fa4731896a) (w 0x2b9e0148ae692af 0x234e5bb858911a5 0x20143ff851f1621 0x2f9c068894e97eb)) (q (w 0x1a5c4918b770802 0x2c3a4a7c5fd0706 0x1e14403866f0912 0x299c2b44c1d85be) (w 0x1bb4533c5fb03fe 0x253c18a87ff0616 0x1fcc01a807117be 0x308617682a10fa6))) (q (q (w 0x29063fa843b1481 0x308617687d31842 0xb7c40384810cdd 0xafc1c680130f0a) (w 0x1fdc0b38203040a 0xb6c4c780f505e2 0x299c3ff4c598ffa 0x1fd44a7830b062a)) (q (w 0xd4610880518b2 0x1fcc038871f0dda 0x1f4c150807f17be 0x81452c494f85da) (w 0x1d8c3c287ab05e2 0x17ec265817502e6 0x1d0c03f80350bfa 0x296617687d300f6))))) (q (q (q (q (w 0x173c400854d100d 0x200c2fd85670bae 0xbb452c87f9129e 0x201a4a7c6c10dda) (w 0x175c2e7880113b6 0x3072610c6ed05da 0x1e943f882bf05ba 0x201429385290466)) (q (w 0x147417882530b8e 0x6b40188518983b 0x147c3ff82db0202 0x30743d58297100a) (w 0x15a42b38bd90a3a 0x30844018203040a 0x17ec0b581690162 0x1c7c37682ed0fa6))) (q (q (w 0x191a4a7c94f0542 0x30c31582fb0a56 0x2b0c0a6809b07aa 0x1e943f88035024a) (w 0x8145ec82330ff6 0x81c3a181730406 0x26e17687d30542 0x15a404d8bed17cd)) (q (w 0x1b3436386410c32 0x121c2ab85550996 0x201c37181730d92 0xafc5cb82df0f0a) (w 0x17ec08187ab05e2 0x81c3a180350bfa 0x1f4c101820517b2 0x201204dc2a105da)))) (q (q (q (w 0x1e1440381630b8e 0xbbc5cb825305be 0x1e943f885fb057e 0x8145ec82330ff6) (w 0x17f401a87630406 0xa843e982070e86 0x1adc3fb40c385da 0x17dc2e9846f02d6)) (q (w 0x14a42dc8319100e 0xa5c3fa88050a4e 0xbc413d82db049e 0x22942b4851d0186) (w 0x1b1c362854b0c32 0x1d8c0ba88df0f8e 0x8143a18bd90136 0x17f42fd82070406))) (q (q (w 0x1e943f887d3006a 0x2b0a061c2ed0542 0x7b44cb4163875e 0xdc022c1bd008a) (w 0x8cc0ba8089010e 0x2f643b185670ad2 0x186410182050136 0x1d0c36686c70c4e)) (q (w 0x1ec52c83810132 0x30c03887f317be 0xa842fe85fb0ff2 0x1fec3d287f10fa6) (w 0x26e4a7895105da 0x1160448045010d 0xd4c40085dd17cd 0x30e17682a106aa)))))) (q (q (q (q (q (w 0x22401b8039132d 0x201c37c85570c4e 0x30c5ac85d114ce 0x1fec3d287f103fa) (w 0x2f6411982070e86 0xbb43e98203040a 0xd241c1830b0542 0x253c4a885fd0702)) (q (w 0x4ac5f740c38a96 0x32600782dd0192 0x6f60448abd010d 0x1ffc53386f90c4e) (w 0x3d43fa8315062e 0x8cc3fd87a50fe2 0x264101820517b2 0xa84103874302de))) (q (q (w 0xe0c18582ed0fa6 0x7b64a789510bfa 0x22404380371579 0x30c2b386f90c4e) (w 0x4ec3fb83511002 0x17ec1c081ed02ce 0x1fec3d287f10bfa 0x264119894f12a2)) (q (w 0x3243c2816f11b6 0x1d0c101820517b2 0xbb43e982a1040e 0xe82043c8db00e2) (w 0x28b4269893906be 0x52401d846f0182 0x189c320808b029e 0x174440340c382de)))) (q (q (q (w 0x15442ab880103db 0xb1406186f90ace 0x1fc42fd861300c2 0x81c3a187fb0f4a) (w 0x80c1028bd90466 0x21c5ef8169023a 0xa8404d82ed0fa6 0x14ae57582f08187)) (q (w 0x1474402862b852e 0x1be438c85690a1a 0x8145ec80350bf6 0xa8417687d30406) (w 0xcd41868a408d6f 0x3045e589390dee 0x42403381bb100a 0x18ec045810d14a2))) (q (q (w 0x30c01c86b70c4e 0x1fc401a85fb0c1a 0x5ac06887fb0f4a 0x1d404d808717be) (w 0x81c3a1816f00e6 0x30e17687d30542 0xe435b863b0211 0x1f4c1038743006a)) (q (w 0x26ac0a4403985da 0x424085808504f6 0xcd60b7863b0c82 0x199c2f683190511) (w 0x155c58786430912 0xbc415f82df100e 0x1e943f885fb04f6 0x8145ec82330ff6))))) (q (q (q (q (w 0xa8417687d30406 0xbc44ec88068513 0x52423782bf0592 0x42c319863f0296) (w 0x2f6401d80850512 0x1cac0b78203040a 0x1f4c1038743066a 0x152c01a82a105da)) (q (w 0x149c1d4867e8077 0xa5c3fa880507fe 0x1fc401a85fd05b6 0x80c1028bd90ff6) (w 0x21615082ed0fa6 0x1224025832f0d01 0x53440389db0902 0x21417882bf05be))) (q (q (w 0x184c0c386150d16 0x18fc045806700ca 0x42431b86330c46 0x1be42b385690076) (w 0x30c05e8039066a 0xd42fe85fb02de 0x25443fd87a50fe2 0x81c3a1894f124a)) (q (w 0x80c1028bd90466 0x5a408e816b01a2 0xbb43e9808717be 0x175c40140398542) (w 0xbc3fa8b451366 0xe3409687f701f6 0xbb43e980350c1e 0xa840b580d102d2)))) (q (q (q (w 0xbc5d281428077 0xb6c025c101177e 0xec0b5816905e2 0xbb43e982a117be) (w 0x2ac41438b0e80cb 0xfcc02540678c2e 0xec0b581690097 0x24943b1808717be)) (q (w 0xbb415087d3129e 0x16241d58066810b 0x20041d685d71006 0x4fc3fb83510902) (w 0x2143fa80fb17ba 0x1e943f88035100a 0x5a40b582330d66 0x81c3a1816f0c4a))) (q (q (w 0x19416f8807057e 0xec3c280390702 0x21c4a885fd17be 0x2f644a789250ec6) (w 0xa843e98203040a 0x12c520403985da 0x5ac0b4803b0072 0x24943e9808717be)) (q (w 0x1d8c150809b129e 0xe617687f305da 0x12043f98aff08c1 0x1fdc08e83a50762) (w 0xffc2008be917c2 0x44c40380d101c6 0x94416f87f50f0a 0x10f4225803f05ba)))))))) (q (q (q (q (q (q (q (w 0x1eac08c8be505e2 0x80c1028bd90072 0x1f4c01a85fd040e 0x249417687fb0f4a) (w 0xa8404d894f0d66 0x1d418b83828073 0x1364282403b8bfa 0x1960048ad28097)) (q (w 0x153c461406782da 0xe41038ba2810b 0xbb43f982ed0fa6 0x21141c887588073) (w 0x1cf41c8878a810f 0x26e4f68ac48117 0x882061c9ed09a9 0xdb41ae410981e6))) (q (q (w 0x52609d8b168233 0x9ec14985bb0fd5 0xa3c1458a4c8297 0xbb629f82b28513) (w 0xcbe42283151121 0x9da194c3290821 0x4ac58b43358052 0x70e0d581c28753)) (q (w 0xd6628983590a6d 0xc5428f89890801 0x2aa2311c5fd0bf6 0x424009462588de) (w 0x224428f889c8c6f 0x3cc5978b168c7f 0x199e09681688c87 0x1ec0b5468b80fa)))) (q (q (q (w 0xf841d084ce8d6f 0x1fa2364c2ff0606 0x15cc59e494f9676 0x8ec309865b09b6) (w 0x155c2f687e70546 0x13ec3f087a113b6 0x230a4c4c5fb0ace 0x5343b0823d0182)) (q (w 0x1d0413b817301d2 0x26e43c1820b037e 0x1f843d082f105ca 0x11211ec27b0fae) (w 0x47c3a0803b050a 0x25043b08c170702 0x1c43c1820b0fb6 0x26e45788ab901d2))) (q (q (w 0xbc40b3816905ca 0x1e8415080390bfa 0x47413d87d70fc2 0x11603a80888077) (w 0x153c2a8803b0479 0x1b3432086270072 0x24cc4c48b210fda 0x14a429385b30df6)) (q (w 0x254436386190ace 0x17f426286c30d82 0x1fb459c80350bf6 0x1b0437d85b31312) (w 0x1b1c30c86c31266 0x17ec01a85fd098a 0xbb43f3403b8a52 0x16642eb82c10472))))) (q (q (q (q (w 0x7a415940898fd2 0x16342b78615058a 0x1a0433f87070112 0xeb423083d506ca) (w 0x1f5c3f087a10bfa 0x18743c18b43024a 0x1fb436086b30d9a 0x1b1445285b90632)) (q (w 0x131436386190ace 0x1e842fd80350bfa 0x163404240898fae 0x7943f487e70b16) (w 0x29ac14485cf0ba2 0x16e418c87ed0112 0xe429485270076 0x22943eb87e10f42))) (q (q (w 0x1b1c30c85670d8a 0x17ec01a85fd098a 0x21629d852c8077 0x167458381a71705) (w 0x1c2c2e3805f051a 0xe4150803b0fd6 0xbc201dc4bb0a3a 0x82c10489b90512)) (q (w 0x1d0408fc05f0113 0x47a11ec4bb0736 0x173c02f411f8976 0x8340c781bf160e) (w 0xe415084bb0512 0x1eac1f780cc8567 0x1e0c535815f1732 0x17dc2e987dd08ee)))) (q (q (q (w 0x7d40fb805f08de 0x47c159819303e6 0xe425d823d0076 0x184c39685428077) (w 0x17bc4728b55054a 0x1bb437789771266 0x1e842fd854d13b6 0xebc4cf42a58fc2)) (q (w 0x185c3ee85b90546 0x175c3f485dd0b12 0x1f6c3f5827b006a 0x28843978a2d08de) (w 0xe414987ab05b6 0xe4c3ec42a38bf6 0x13ec15187e7054a 0x1cbc516846f0fd6))) (q (q (w 0xa4c3d582db1442 0x2ca2151c5fb0072 0x173c3f487310616 0x12443c187dd024a) (w 0x11bc15187ed093e 0x2884294872f145a 0xa4c16d87eb0fb6 0x82417887410f56)) (q (w 0xe401a81e503e6 0x17ec01d87df0a3a 0x6fc2e78b068547 0xe44dc82df054b) (w 0x2d22159c2a105e2 0x176428c8ae3034e 0xa2417880ad0672 0x2772176c38709aa)))))) (q (q (q (q (q (w 0x137c28885e30672 0xe1c26a84d305da 0x274c39386190ace 0x17ec3f187e70a9a) (w 0x1fb415082f1057e 0xbb601c82890566 0xebc13a8af10fb5 0x1e0c17583ad048e)) (q (w 0xe414482a10bfa 0x29340df806887df 0x1c7c35983ef05ba 0x171c3ee87eb0cde) (w 0x175c3f48b7f0bba 0xafc2fd8af505da 0xa2415987ed05e2 0x6fc58340698072))) (q (q (w 0x28b40568c51031e 0xa24034846f09a6 0xec3ef8af50546 0xe43f182a10bf6) (w 0x154020403b8a3a 0xa8e0348a190686 0xbc40f982b305d5 0x8f42b442b38542)) (q (w 0xbb601d80390bf6 0xe401a85fb0295 0x132c08f889e8297 0x8f417686f71206) (w 0xe401a85fd0bf6 0x83208fc7830fbe 0x1354269846f0546 0x9d455c80e918a2)))) (q (q (q (w 0x47c57a82f1048e 0x17ec159818f0326 0x1f6208fc0390fc6 0x1d0411ec6191796) (w 0xa240a582090e2a 0xe42fd811f0547 0x22940a5411f8076 0x17c1768a6b0de2)) (q (w 0xace08f803b0fbe 0x3342378a711571 0x6fc4b0806904ee 0x7cc52681c70392) (w 0xe4568864305e2 0x17ec1598af5023e 0xec01c85fb0546 0xbc412387808077))) (q (q (w 0xec15280698516 0x296a08fc2a10072 0x2aac1b2831b0622 0x11dc53287c7152e) (w 0xd42fe85fb0736 0xec3f287e10f42 0x47c57142a3824a 0x5bc15187df015a)) (q (w 0x3a402187db0ec2 0x9dc5e080d115e2 0x82c0df8741160e 0xe401d80690fba) (w 0x2932056c7830542 0xec03480ad1456 0xc5449640ad8072 0x5a403889410726))))) (q (q (q (q (w 0x344578812d0fb6 0x6fc3a082771782 0xbc40f98a4d0416 0x1f9401a85fd015a) (w 0xa8401c803b00d2 0x52c11e8714815b 0x1fac104851f0e82 0x17ec05682930512)) (q (w 0x2b601d87e50072 0x9ec3d582931709 0x2e9a08fc03b0072 0x6fc0d9800b01f2) (w 0x171c2ce814b960e 0x147428f87eb051a 0x12ac36386190ad2 0x47c535878302e6))) (q (q (w 0x17c04487410736 0xd42fe85fb0fbe 0xec3f282a10072 0xcd402980808113) (w 0x4c4307896114fa 0x82c0e381bf0926 0x1a40f98a4d05d6 0x253a034c2f10ba6)) (q (w 0x1fb4164861711d2 0x11bc24984910f06 0x28843f5872f145a 0x9ec3d5829305b6) (w 0x2b40448af500d2 0xa8401c80350bf6 0x2da01dc03b0fca 0x6a40bf406981f2)))) (q (q (q (w 0x3e459540899782 0x1d1a056c16b01e6 0xec1cd838f040e 0x236c07c8014823f) (w 0x7fc60341b382d6 0x1eba0d9c1b30e52 0x8f603f81ff180e 0x2b2144c6370111)) (q (w 0xe40d98393047a 0x2b601d82070076 0xbc429a8aeb08a5 0xf94102828b1872) (w 0x20ec1c9874e8367 0x1744b281b31882 0x134c046816901d2 0xe4150816b09aa))) (q (q (w 0x814103807d070e 0x1d32046c03b015a 0x81c04680ad9772 0x137a046c11f0076) (w 0xb24337411f8446 0x8f611182728367 0x1bc2146c2df05e1 0x147c44c42a3971e)) (q (w 0x147c44a42a5911a 0x4c59542b39116 0x814176cbd50022 0x17ec45443118406) (w 0x15a218dc08d006a 0x23401a85fb0546 0x4400986728547 0xd96102820317aa))))))) (q (q (q (q (q (q (w 0x23401a85fb119d 0x21e4145836487df 0x44009868e8957 0xa4c29dc885001a) (w 0x15be0e282030516 0xe22cecc050a35 0x2cba30bc03b0ade 0x1f44fc463781e6)) (q (w 0xa22366c03b0d8b 0x25c414446f7910a 0xe436682898dee 0xec10282030c2e) (w 0x185c14480388d9b 0xa2601d82050406 0x14ac29a893705e1 0xa2410189710022))) (q (q (w 0xe401d8617040a 0xbc41a18aea8a57 0x25c4008852b187a 0x81410186170072) (w 0x138a295c2890076 0xebc44c85850bae 0x227424083f10746 0x94c12382df024a)) (q (w 0x2b44178879d126e 0x21940688617006a 0xe407e88550d9a 0x80c29588850022) (w 0xfc601d82050512 0x2214295ca0b0021 0xec14482050406 0x185c01c83f104ea)))) (q (q (q (w 0x70c12480108d9b 0x9dc13a86cd12e2 0x80c102828907e2 0x92601d80390c2e) (w 0xec144c07d02d5 0x144c27986be87e3 0x147c25581ab04f2 0xe413d83ef0a3a)) (q (w 0xec10282030492 0x7fc31b816c8c2f 0xe430b82770112 0x42404446178076) (w 0xe41f886170516 0x161442041098076 0xc5428284d70ada 0x1b5c01c826f0336))) (q (q (w 0x249420083ff0746 0x17f408480d10dda 0x9241518587006a 0x120458785ee87e3) (w 0x20f4197885f061a 0x1e5c15f82df027e 0xc4456882f102d2 0x19cc43c87c10a1a)) (q (w 0xf5411f83f10eea 0x9242fd82a307de 0x7fc07c80f301d2 0xe4136803b0356) (w 0x1bc445286ef1266 0x249420083ff05ee 0x17f408480d10dda 0xc642f742a3806a))))) (q (q (q (q (w 0x217c24085ed07e3 0xafc16f813f065e 0x2b4417881690f2e 0x19cc43c87c10622) (w 0xa8c28f85270a52 0x24cc1ff840105ee 0x17ec37686ef124a 0x34412480350bfa)) (q (w 0x6ac0ff80f901e6 0xe4084826d0076 0x9541f680ca8547 0x18fc53582df0bee) (w 0x149c2d785870632 0x1f04415854b0a52 0x173c4b440cb8a3e 0xd6c42f42558ba6))) (q (q (w 0x23e444583a516b2 0x1f04415854b13b6 0x95431f435b8a3e 0x8cc28f85af06b6) (w 0x23e423d85ec84ab 0xb7c09f863f10be 0xbc40b48797057e 0xffc353893315a2)) (q (w 0xc4411980cb04aa 0x19cc43c882b0f82 0xa8c2b485670a3e 0x23401a85fd0bf6) (w 0x3a406882490b5e 0x6ac0ff80f901e6 0x9bc136803b03f6 0x28e2065c1090072)))) (q (q (q (w 0x215c423830f0632 0xafc16f813f1066 0x2b4417881690f1a 0xa1c36b89330a0e) (w 0x15a41f786ed0dde 0x208c427831b0a3e 0x1ecc47e876b0f62 0x7fc0d5826d0196)) (q (w 0x92404685fb0336 0x3f407c80f301d2 0x81410180390212 0x162442b40cb8076) (w 0x282c13941fb90a6 0x9241f7827b04ab 0x20ea151c0cb0072 0x1ecc43c8401062a))) (q (q (w 0xd42fe82a30d7e 0x80c08480fd01a2 0x1bb4492803b040a 0x9cc2fd808d0ad2) (w 0xe412483ef04f6 0x47c00840358196 0xd6404484f3158e 0x42407985af006a)) (q (w 0x9cc01d82050406 0xe412483ef04f6 0x21e429540358196 0x12ac13982050406) (w 0x3cc07c86730196 0x147c01c803b0212 0x137a01ac249006a 0x44563828b047a)))))) (q (q (q (q (q (w 0xd41ac84f3030a 0x3e410182050196 0x9242d7810901e6 0x9d201ac03b0072) (w 0x3c413a403985b6 0x2361d785708077 0x32e2168487115d 0x15a2084c49d13d5)) (q (w 0xe64587411f8c4a 0x22042c48888847b 0x16245e94249910a 0x44009868f121a) (w 0x612151c249001a 0x13cc00680110026 0xd6e0d583588637 0x5fa1ccc21f0d7d))) (q (q (w 0xe4c42043ef8026 0x1204432450d8eaa 0x1204431452b8f3a 0x1904395454b8f36) (w 0x7560f381d48ae3 0x2d120f3c5891009 0x30dc3fa461781b6 0x190628f85b68c6f)) (q (w 0x53405e80bf00c1 0x17ec39b4061829e 0x26a44ed40bd8bfa 0xce44f0414f93a6) (w 0x2d1219cc40f0826 0xac19a46cd884a 0xcfc19e85ca866b 0x1b6636c85048def)))) (q (q (q (w 0x17f42408adb0cdd 0x53a385c3af0e0f 0x69c1cc472d8726 0x2322398c27504ee) (w 0x29d43374737884a 0x16f461d47418c02 0x171c2d585ca8b7b 0x258a2d5c29b0a62)) (q (w 0x99a3c0c4d1038e 0x4843b24783842a 0x135448e47a1806a 0x1f1e21d84d48f63) (w 0x1dac3b989eb0815 0x1234184833708ca 0x287448e8773091e 0x27ac3d887690972))) (q (q (w 0x24743b98a1d091e 0x1f5e3b484b90ed6 0x1f8e1f980fb1751 0x1dcc00880130ebd) (w 0x1a42411c773001a 0x21f40098011001a 0x4c0068180913f 0x4400687ae9153)) (q (w 0x1f52457c83b0026 0x21623eac09d006a 0x2a0a467c83706a2 0x34420748e593e2) (w 0x253e3048ab2925b 0x1a2448784770f6d 0x4c006890e92d3 0x5cc00a49898022))))) (q (q (q (q (w 0x4c00689978d12 0x5c439d499f8022 0x15403649a982e6 0x22fa02ac15f02b6) (w 0xd45d949b98c12 0x200435c87f293b3 0x278600880148d73 0x19ca4c4c86b1311)) (q (w 0x21e40088013001a 0x282e0098bd293e3 0x246619b833d1231 0x28ae01a86030e69) (w 0x238a51cc03514f1 0x14c456f4a4187ce 0x29961d78bae94b3 0x172a533c591030d))) (q (q (w 0x29e622685c916e2 0x24e1a08093007d 0x2a5e27c84f50b89 0xe0418a83511115) (w 0x17c46144aa98706 0x48440545f189a2 0xe4c2924ab9806a 0x231c2db4abd8c06)) (q (w 0x2b0e241867e918f 0x2b160b4812d11f9 0x1a02569c2070fb5 0x2b0a56dc4850906) (w 0x7241ac4ac3890a 0x1312578c51315bf 0x9f430a45b18b62 0x4cc47e4af58502)))) (q (q (q (w 0x15942d985ea8267 0x24f6095893c8b67 0x253a594c07b02d1 0x1ba42a14b2f88ee) (w 0x2cee5db859c9673 0x172259ec12d1431 0x6946174b43889a 0x153459c8a2a9693)) (q (w 0x2e165c385fe9707 0x2e1e26884991659 0x2a9452e8b8f89aa 0x2d2e0718b4a9733) (w 0x1fc03e8beb11f9 0x3440cd826a9747 0x66c4c88268974b 0x17bc29f84609323))) (q (q (w 0x2e9e17087b28a7f 0x2e4c10282030f65 0x2e9e16e8ba69753 0x21241cd84871565) (w 0x2e8c0b44baf923a 0x2ece08e8a351747 0x12040a783931065 0x17642eb884710a2)) (q (w 0x20345c9878d0592 0x80c3d982070e92 0x15f44dc4bb7840a 0x2ee6424891d10aa) (w 0x26ca5e0c6191455 0x2f860808bd3805e 0x30040b4816b025a 0xd444194be98192))))))))) (q (q (q (q (q (q (q (q (w 0x1e34511894b17db 0x211c428854d17d2 0x20345db85d90bae 0x81410187b3040e) (w 0x180c5d74bb78c06 0x246c4908ba2975f 0x2ecc51c883317ca 0x24865c9878d0592)) (q (w 0x2ee45d1c29715a1 0x21245d7839b0f1a 0x34451188d69767 0x9ec600816b0c1e) (w 0x1ecc3fa8ad10192 0x248630189209773 0x17744288abd1065 0x180c01a8a39146a))) (q (q (w 0x23325f4c78d0592 0x134c268846d0462 0x59c0a780b508de 0x3004419813b0726) (w 0x2f825f7c749109a 0x2fbc0b588db177e 0x2fa451185dd10a2 0x2ecc5dc878d0592)) (q (w 0x2edc42982151242 0x80c3a487b30c06 0x1fd401a8205040e 0x28d451c4921901a) (w 0x30044198beb1236 0x253402e87109237 0x236c08e80d111fa 0x2f9448d816902d6)))) (q (q (q (w 0x246e5c9878d0592 0x1dac0b78bb90f19 0x214c10a891b0e92 0x80c3d98603176e) (w 0x1fd401a8205040e 0x135248dc921101a 0xd445a4921965a 0x44c01389a09767)) (q (w 0x9e1258251022e 0xeb25dbc57d1175 0xf542cd4bb988ee 0x2ede48e8bb697c3) (w 0x27325f4c4d31239 0x111c59649cd806a 0x50a5f7c4d109a6 0x85451c4c05977e))) (q (q (w 0x174c5978846983b 0x1541bd815e965f 0x29ac127824d0bee 0x5cc5974c2185be) (w 0x247442a8c210f1a 0x2cbe3a488490736 0x2ea43b58175129d 0x11bc3a4839b006a)) (q (w 0x5cc01a894e9843 0xe6c48e846f0f1a 0x2cbc61088490e92 0x1ecc01a891d1092) (w 0x21541038203040a 0x17dc2e884e6929f 0x2fb42304b2f89a6 0x174442888d50d76))))) (q (q (q (q (w 0x288c2e98847006a 0x2cbc237849f146a 0x253c178824f0ba6 0x80c3d9860705be) (w 0x246c42b880d040a 0x181c320494f90aa 0x2fb614b82f0946b 0x81410187b305be)) (q (w 0xd423b8ab29843 0x215c610894e9853 0xb8c3d9491b9236 0xd44a48264929f) (w 0x135424e89ec84cb 0x246c3ed494989a6 0x15cc5f085769237 0x253e16f894e97c3))) (q (q (w 0x61c26d858d0ae5 0xa745a1458d8da6 0x308626c85769687 0x16dc2dd83d90b31) (w 0x91c1258272985f 0x1d041f188c8986f 0x30f60d18b069873 0xe74620c9ed09a1)) (q (w 0xe7c48b4c5189a6 0x23c262ccb7b18a2 0x9c13848f1873e 0x1e7a013c247031e) (w 0x872138c79b0b12 0x11d4432421d8cb2 0xebc2ba4659913a 0x5ec051821c98b7)))) (q (q (q (w 0x317623a85ec843b 0x1d1a1a3c347007d 0x22ba62fc39b071e 0x86405e4c61862a) (w 0xe4441a40bd890e 0x86626384cb08ea 0x282a454c0111151 0x11d43a54a0b9102)) (q (w 0x1b7c4164c638eb2 0x1e2a632c2f7104a 0x16d2633c835024a 0x4ca634c4f109da) (w 0x4c4f04133826a 0x168c2e44135801a 0x278601f811a8b47 0xed623083b508bd))) (q (q (w 0x31ae1f283ed0229 0x20fa284c3150a11 0x22840ac4c6d8a9a 0x1e2c16c88ae98df) (w 0x31c612985c885b3 0x4400680130d11 0x8541d7857698e7 0x1ed441288c298eb)) (q (w 0x11d44304c7790b6 0x1b443ff4c79912e 0x16862d085c698f7 0x22a263ec3a71329) (w 0x190440e4c7f83de 0xb7c18d4c81902e 0xb7c5824c8385c6 0x63c0c9820c990b)))))) (q (q (q (q (q (w 0x322609087d4990f 0x1eda645c71f13a5 0x32360098011001a 0x323e3b4842d1085) (w 0x2072646c85d1919 0x10b439d4c91885a 0x132464783910eae 0x5d43a44c93898e)) (q (w 0x1d3c09a4c958ed6 0x1d6c0ba873c826b 0x10b444e49a99352 0x32443b24c978efa) (w 0x3266243879c9923 0x132c2638475010d 0x324c23a8c969937 0x1df42108856993b))) (q (q (w 0x326664c889c993f 0x16f264dcc9d1935 0x63c0df81c90c3e 0xe3c64741bf851e) (w 0x1e2a2dec4c70992 0x1df230fc76902e2 0x318c0ba876d08ea 0x32765238a0a991f)) (q (w 0x210c3a388b11079 0x31b42f748b18ed2 0x7ec2f64ca1908a 0x3320fdc85710aa) (w 0x3360ab815d07da 0x32321f6cbb10d7d 0x2a6a651c2e105ba 0xe3c45f4a9b87b6)))) (q (q (q (w 0x219c60d8218994b 0x8666498c9b18c6 0x306e3e88c9d0a75 0x11b25a9c2e116a5) (w 0xc2c45c4137826e 0x13d428848b981a2 0x230460688b29937 0x18645e548c18eae)) (q (w 0x4400683ee993b 0x329e28f8af287df 0x203a654c51f1079 0xe5c54d4c0f981e) (w 0x2924464870d072a 0x26e628f88b51372 0x2a6e5c982e1113d 0x28f601884091479))) (q (q (w 0x8820fbc1f70419 0x147c46840e581ca 0x32ae1058c728443 0x144a656c54d14ed) (w 0x1e546394caf8392 0x22fc1cd88c098e7 0x215a460c8b50e1a 0x107c3a4878d175e)) (q (w 0x23062d784bb1182 0xbc416882d31955 0xbc2539ca730f2a 0x22a5d7cad1183e) (w 0x292445f8087090e 0x325c2438c14810f 0x1b044d480871926 0x312c4284087916a))))) (q (q (q (q (w 0x1d94210880c982b 0x77e4be81de983f 0x5ac0968335016d 0x2cf4534806902ce) (w 0x2de03b89f880d3 0x304a4bec5891191 0x160c28b4a699512 0x304e02b80808b07)) (q (w 0x2bca625c0570285 0x1a3c488851f006a 0x16240654c938ce6 0x207c40d881d0f0e) (w 0x2192655c0350eca 0x22743ce889901b2 0x304c0b54cb1903a 0x32ce07e8c1382ce))) (q (q (w 0x306601a8c191955 0xe2049c0250125 0x3ac3f1403981fa 0xabe01a82ae8fc7) (w 0xab2158c0350561 0xd438d42ad806a 0x148e54b85228e37 0x2f221b2c87906c9)) (q (w 0x12dc3244bc98972 0x2ee62578bb88c93 0x16aa064c1930191 0xa643c04193831e) (w 0x1e0630289be8b57 0x2df24dfc60716e9 0x13b40424b758602 0x1b261ef86c8810b)))) (q (q (q (w 0x32a0eac17903a9 0x92c01340cb82e2 0xad601a82b4804f 0x2aa25a0c60b1681) (w 0x5ec50644b5896a 0x2aa601a8b84941b 0x362257c4af0d51 0x12dc34c40d9806a)) (q (w 0x16c630485b08d33 0x3222030c16f00c1 0xd43c146a98bfa 0x2df63028c5c8f07) (w 0x2dd25c2c4b7184d 0x18044694b75867a 0x1496301852491a7 0x1e021dac4b70769))) (q (q (w 0x1f441518c730a9a 0x302c4594781913e 0x15343a94c27907a 0x31762b485650736) (w 0xea406681f50419 0xa2c147812f05aa 0xb44c94c898522 0x147c5a0499395ce)) (q (w 0x1d140ba87649957 0x32de145828c996b 0x250a65ccbf10671 0x5ac02b8643066a) (w 0x17aa65dc0fd02ce 0x24cc24485b511f2 0x29b43a08285114a 0xd41648a470e66))))))) (q (q (q (q (q (q (w 0xa1c11e4cbd8b12 0x15942b485950b26 0x2bb211ec5b50b76 0x1df2143c953133a) (w 0x2cf44874aed884a 0x135455b8452997f 0x330e51083a11983 0x1c4a662cc351019)) (q (w 0x4943cf4cc7806a 0x203c24087869993 0xebc66383ac9997 0x331e432852b103a) (w 0x1ecc01a84251175 0x255c41182a30a76 0x119e2338c92999b 0x324e3ce8cc71139))) (q (q (w 0x331e07c833502d5 0x333e5798a470c7d 0xbc414582090a75 0xb4429d4cd18416) (w 0xb445054cd385a6 0xb7429d4cd585a6 0x135266cc20919af 0x5fc6184cdb94ba)) (q (w 0xfb400680110026 0x25c42d782d1037e 0x217a0dfc1f30526 0x10045a28cdd862a) (w 0x13444e28b2e99bf 0x33862a689be938b 0x3302671c3931791 0x332c571814f070e)))) (q (q (q (w 0x228c5794cc1903e 0x122c33f4c3f987e 0x10943bb4ce5830e 0x4c2334ce790a2) (w 0x363d9800d0022 0x463cb812510bd 0x1f4441180cb18e5 0x32ac40840cb8546)) (q (w 0x119e01a88170e8a 0x21d4438897d10d9 0x203420f881092fb 0x338667083649957) (w 0x33a65798ccf0549 0x33ae42784250ee9 0x1df2576caed10ad 0x33b63ad87790366))) (q (q (w 0x215c3c682c903f5 0x133c2378ced084a 0x1bb438f8569070e 0x105401a851f116a) (w 0x1d1405e8786899f 0x204c40487a91022 0x2f601a881f1036 0x1b0464c8b6b1085)) (q (w 0x33b640e8035116a 0x1c9445288b313e1 0x208c2a684250bd6 0x227c3d982a30fa2) (w 0xb4e15f82d105a6 0x1d6a391c7230fa9 0x33be61a84250592 0x33bc3c682c91019))))) (q (q (q (q (w 0x17ac240827099df 0x9c62f58c250bde 0x15bc60d80cb1311 0x814178827b0516) (w 0xb4c66940cb8406 0x81406582d38bbe 0x107c5cd40cb8afa 0x14ec15183650e4a)) (q (w 0x177c49a89890f02 0xbc4101820505a2 0xa8402f80cb0522 0x137c56f8adc8197) (w 0x227a3c0c5df0356 0x15f447685df11d2 0x7142b782030956 0xbc458d827b0516))) (q (q (w 0x17c3c080cb05aa 0x9ec1458ccc8197 0x230256ec203040a 0x2f605e897d1352) (w 0x2f443989a919d9 0xbc205ec57d040e 0x13cc18d89370516 0x2306101820506b6)) (q (w 0xbac013c0e9004d 0x2f414882f1126f 0x2f610382031182 0xa8c1b280351191) (w 0xbc416e89570a76 0x81405e857d15ba 0x23224bec8c10406 0xa8c1b28035083e)))) (q (q (q (w 0x2e4c4ab89890a76 0x80c460897d1752 0x17c06580bd040a 0x1cbc2f08ae2817b) (w 0x1cbe05e8a210197 0x208c3d9842511d1 0x15bc255889f11da 0xbc42ef827b0516)) (q (w 0xb4c4bec203040a 0x32a169c72f040a 0x2f451082d30f02 0x1c8c105871c8197) (w 0xb4e14882f1017a 0x227c2a68aad137d 0x81415f83650bbe 0xa8c3c081f305a2))) (q (q (w 0x23b4169820519a6 0xa4417881f305a2 0x82464440cb8196 0xb4e0e2828b149a) (w 0x2c6c169878112f9 0x32e06582d505e2 0x1bb428f8bcb184d 0x47c33742d38e1a)) (q (w 0x1c3c38a89330c32 0x30d42c4851f1166 0x203440f881b102e 0xb4c606411f806a) (w 0x47c10388b51192 0x230456e82f1057e 0xb4e06580bd0faa 0x1dd43cb8cbd102d)))))) (q (q (q (q (q (w 0x1f044158891111a 0x32c3ea88c105a6 0x133c61a81fa85a7 0x29d420a84d108de) (w 0x2f408f82d319d6 0x230456e82f1057e 0x27e208fc0cb0faa 0x524663868f1802)) (q (w 0x47c44c88551926 0x2b74178820305d6 0x1cda08fc0cb0faa 0x208c29d82a3006a) (w 0xb745d3895706ca 0x81456e82f1023e 0x32c3ea88c10406 0x135405d811a823f))) (q (q (w 0x80c10389368177 0x30e20fdc29105e2 0xd941518a0b006a 0x7ec16e88ed12ae) (w 0x23041018205017a 0xbc415f80cb0faa 0x14ea05ec11f0522 0xa4417880bd004e)) (q (w 0x8141038203023e 0x8f2013c0cb0faa 0x1dbc376870d1146 0x209c3dc88750e9a) (w 0x17644b98a49116a 0x15f43ea820708ce 0x274a05ec0270bb6 0x105467788d1065a)))) (q (q (q (w 0x329c28f8ce715da 0x2a1c1cd864a8197 0x15342ec880f08ea 0x330208fc5d71032) (w 0x206417882bf0bb2 0x190c5d741fb8bae 0x23a413d81fb040a 0x2064662881f103a)) (q (w 0x7ee01a88170bae 0x147c0fd811f1021 0x207c40e87d5102e 0x9c2ed8035198a) (w 0x9c2ed87d51182 0x21cc64c8a48823f 0x2f62be811f017a 0x26241b2851f18b9))) (q (q (w 0x814103820305ba 0x7940c341fb85e2 0x21e45248ac3001a 0x14a429387c11056) (w 0x16ec6538c3f0b2a 0x9ec145828f176e 0x1c343768c6903f6 0x219211ec57d116a)) (q (w 0x8f443986a10bb2 0x176c3ea85d7017a 0x2f62be811f004e 0x227443a89b91121) (w 0x15ac05e8831110e 0x2f62be811f004e 0x159211ec2071351 0x1bb443788a30a9a))))) (q (q (q (q (w 0x329c25542d3916a 0x22d437681fb04f6 0x82c66c41fb8afa 0x1dec46f875719a2) (w 0x1f54169823d03f6 0x7ee2be88b50d82 0x9ec3ac80690f3d 0x1df465388df02e2)) (q (w 0x7ec44e88751122 0x176c45a86c10bae 0x2f42be811f004e 0x4fc36483c880d3) (w 0x30040c5858502d2 0x190c66382530446 0xbc4103820305d6 0x176c3ea85d709c6))) (q (q (w 0x339205ec069004e 0xc6400686f303ca 0x20ac43c88170f2e 0x149c2ca85930f82) (w 0x16ec2dc8ca70a52 0x2f413d828b051e 0x22d438f870d18d2 0x3608f80270bb6)) (q (w 0x153437985d90a55 0x7ee40e88950f3a 0x3413d80cb19d5 0x1c7c2eb81fb017a) (w 0x9c2ed811f116a 0x9ec065400d80d2 0x3444e8891017a 0x176c45a871f0bae)))) (q (q (q (w 0x36034811f004e 0xb7405ecce1113d 0x32e17882050406 0x339c26a838711a1) (w 0x12ac28f8ca7082a 0x1bb43ea80cb04f6 0x80c66b41fb916a 0x15bc11ec2f1040a)) (q (w 0xbc416e88ec85a7 0x18fc2128af304f6 0xb4c0fd88570efa 0x176c3ea85d7001a) (w 0x36034811f004e 0xf245c482ff13c1 0x39407685850bb2 0xbc4129822304a2))) (q (q (w 0x1a61488207040a 0x255c51586190195 0x1a4476853b05d6 0xa4417882050406) (w 0x175c46084e3001a 0x3601385db0faa 0x6e4028823b03a9 0x15042a185eb0b6e)) (q (w 0x25dc49988a50a0a 0x1bb437786f10dae 0x153426c85890aca 0x1f943f487e70a3e) (w 0x9e3f087eb0fda 0x8c18e40518542 0x32e54e80698a0a 0x21d42c488a3118d)))))))) (q (q (q (q (q (q (w 0xf32072c87110e6 0x2a244ea81410d92 0x3940b581670d06 0x9ec00680fd05b6) (w 0x176c2ef805081cb 0x6a403e82b680a3 0xb6c11382770112 0x39201cc0fd0072)) (q (w 0x59c534812f010e 0x3f401c8cbb0d06 0x2f2028c051001a 0x27c2043c203040a) (w 0x22615185b70a3e 0x9a028c5db00a1 0xa4401d82a10452 0x1b62013c00d00a2))) (q (q (w 0xe6443c851f09b2 0x14ec44f8a0b0546 0x83c01382030346 0x3c413b819b043e) (w 0x144148803b0452 0x21a013c5df001a 0x8144ab88ed1782 0x32ec006403b8406)) (q (w 0x9c01d87d480a3 0x1faa01dc0510516 0xee028803b0ade 0xd8c1ed85911185) (w 0x21e16486f30bd6 0x1f5205ec20f0b09 0xa3c29d80e58406 0xe8426a40ed8516)))) (q (q (q (w 0x1c3416d88b4823f 0x9ec40d85891902 0x1c34072808883ab 0x340ea8035116a) (w 0x9ec147828b004e 0x2ad426a408980a2 0x105464b887501cb 0xd45d98ccf0dda)) (q (w 0x22431f881f1136 0x144148827b004e 0x2b8c48c84d480a3 0x175c02840898872) (w 0x63c61e40518076 0x52e16e814a83ab 0x187401d85dd1961 0x254c45a871f0bfe))) (q (q (w 0x9c40e803514da 0x52c17841fb80a2 0x9c0fd80ed047a 0x9e01d85d700a2) (w 0x1f5201dc2db0139 0x287c08f40518bb6 0x1cc428b83210812 0x2c4c0c881a70392)) (q (w 0x1c8c10582f103e6 0x177c26f82f100be 0x17e3ea800d004e 0x3602f803b0019) (w 0x32cc534813b0bc5 0xee5b480fd02ce 0xe7459689eb13cd 0x2c6088ae680bf))))) (q (q (q (q (w 0x29042c240ed80ae 0x2b0411584130a1e 0x3b44a183c7180e 0x3f40b3816b00ae) (w 0x36028800c81db 0xc942e1858304f1 0x250c57388f3035e 0xea40b3812d02d6)) (q (w 0x9a028c0fd1976 0x3b2006c00d1182 0x6ca013ccbb00a2 0xa3c0ea40518902) (w 0x47e2ea800c81db 0x318454e414b8faa 0x136401a87330db6 0x1ecc44f89570a76))) (q (q (w 0x32dc1b282051416 0x52c0068203023e 0x342e7800d0ba2 0x6ce655881c834f) (w 0x22cc26c858b0195 0x27c4505889f0a3e 0xe3c1cb83950b9e 0x13c445286db1622)) (q (w 0x147c4648733116a 0x1eec4f8853b006a 0x32dc101820512ae 0x69c2e883f3023e) (w 0x141a065c00d0296 0x104413b830b0336 0x2e12078c0f10522 0x49423b8b6b1212)))) (q (q (q (w 0x1ccc36d80f083ab 0x14ec21680351046 0x8143dd895713e2 0x32c20a8cb70406) (w 0x340a581a7023e 0x282c0cd804a8197 0xf32078cb07113e 0x134407b8491092e)) (q (w 0xc2c20a84110816 0x136413d8a9d15e6 0x147c44f8a0b01e2 0x255c01a87330db6) (w 0x3de0928b8481e3 0x27c429d85cf01e1 0x47c65b8203040a 0x340a581a70ba2))) (q (q (w 0xb944e240cb8196 0x3b41ad40f1893e 0x52c2e785d509be 0x32e00680cb0ba2) (w 0x2f22076cc010ccd 0x4e458b411f871e 0x69e03e8ae08297 0x19220fdc23b161d)) (q (w 0x11dc257420f871e 0x4e40978688843f 0x4ec5de89428447 0x45c4d08112844f) (w 0x8ae37a86488453 0x1a3a11ec4151259 0xc544204279967a 0xbfc1ef83288523)))))) (q (q (q (q (q (w 0xebc61042b7879a 0x1004148888c85a7 0xadc4eb4291968a 0xfcc09f8226856f) (w 0xc761d98c7c844f 0x3e40b5807f144d 0x2d9c0a088e08653 0x3fc00581a900fe)) (q (w 0x277c23588e0865b 0x3fc0058b671756 0x17642f08329065a 0xe6626f851a865b) (w 0x6bc3e683250786 0x6be2ee8329065a 0x2a0c20883bf0645 0x5aa191c91d13d6))) (q (q (w 0x20f2196c32901fe 0x2f321e4c85f096e 0x3fc19182fd17c6 0x2c4c943df8652) (w 0x6bc1ef832d08cf 0x6bc502832901fe 0x6be25b874a81ff 0xca660584b71789)) (q (w 0x288a196c59f1525 0x280a1efc5d901fa 0xf1c4a185810512 0x176451183df13ae) (w 0xe8c548428981fe 0x2a745d685b50616 0x1c9436b86fb114a 0x147c26c85f90e3e)))) (q (q (q (w 0x2224124888516aa 0xf1e43c888110fa 0x210a1efc43b152d 0x59a255c8550972) (w 0x28a2113c0fd044e 0x12be07f814913f2 0x28a4257807d144d 0x89c07f81498292)) (q (w 0x2dd41d0422781fe 0xadc05c8b16895f 0x89c51180fd13ae 0x203a144c0ff0512) (w 0x211215bc80b096e 0x1bca267c867096e 0x20d43c5880b0902 0x141e64d8b3289c7))) (q (q (w 0x52607f81491445 0xf0e1e184051631 0x101625b83930e95 0x138a0d7c1af0e8d) (w 0x7bc0ef44e398da 0x290c01d854903bf 0x250c60386830356 0x298448b83770826)) (q (w 0x10e44f58bf100ae 0x247426a816702d6 0x89c07e8a0501fe 0xee5f482890292) (w 0x245c4a18683004d 0x5ac21d843900ae 0x247401d84d502ce 0x89c07e8a0501fe))))) (q (q (q (w 0x9e5f482890292 0xee05c80571421 0x1e3a0a4c16702d6 0x28420f7c78b096e) (w 0x32cc02b81ab180e 0x10cc596816702d6 0x3f401380ff123a 0x5220d5ca050512)) (q (w 0x134448e40ff81fe 0x288c0d584d08293 0x278a0d5c227123a 0x281451180fd01fe) (w 0x9e01381ab044e 0x3fe068827b0f05 0x10ec21c88850611 0x16e414187d68357))) (q (q (w 0x24742fc841514ba 0xa2645b8782844f 0x2be228bc5f91319 0x3ec58140018002) (w 0x15be0958a7c8a57 0x1606096806b14f9 0xc940b5802b0a31 0x31543f9402b81f6)) (q (w 0xf1c4ee4583804e 0x59c0688409135e 0x17e42ec846909be 0x124423784150bfa) (w 0x6ac21e87d70506 0x177448e8433091e 0x357 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,3122240455364105195389350213347628507411390471),(3,15089733908562725388294),(6,1135043457821179998),(8,8486484144393913065499),(9,1026919682631073939),(10,657604719695413264),(12,67963555842068352477073370509482319890),(19,1499231),(21,127558852731015),(25,118761685573767),(26,516155),(28,968376736504209471),(29,8043730760880488497247),(32,7674746338161263214731),(34,82209907568648541297508359),(37,13208386729564038815782),(40,114852565094406981922807837),(42,66498447197157976588845200),(47,8412728725739240865937),(48,3166841946425577600608726120151796729356886022),(50,981886983818403975),(51,8043618171440029876359),(52,487301631484064890391735115939970007236679),(66,297137347494716228791800496162),(67,19084608424911073897227272737965378333444705984738815713230877),(68,9298253511568553222300),(69,702640713217220636),(70,13651113095330339184727),(72,100065290084406),(73,114910240563337),(77,9187577552375861838007),(78,11677712446),(84,65289816507438526236926088),(86,123154966773841),(89,56826413423925238221193367),(91,14698029195),(93,557138306461838821665126088838),(94,1099011914909499443),(97,1121521666642018508),(100,99516339609744),(101,136351723815006),(102,56826155056903920744022156),(108,63145348290971402350547985950191345693),(114,1657448372427030632),(118,815247750358777995),(120,9335169527060628930717),(123,104576031414278396255363101),(127,11437814574651831443511),(132,8412728729038313152669),(140,119860794843274),(143,12322888965331752706062),(144,12550848575),(147,14020520861914041778236),(153,7896048723000072126550),(154,810742502202146832),(155,8117553796212875042955),(164,14765719647),(165,12550856851),(167,563008783468068924),(170,121508719665298),(177,2332717292293872877564855278870554),(191,91819019944070),(192,94018043199622),(193,98416089710726),(194,124804368777350),(195,14905419600110310195234),(196,92918531571846),(197,99515601338502),(198,1116994424628682904),(201,1135044011537260713),(204,194621209362531),(208,1324114368224616454),(211,12550791307),(213,614085060717733628226713673783),(215,119856431882256),(216,12215181455),(217,9150593984536695742522),(218,1035927981128999046),(222,24846642980786600741054741791356623115785481601030),(223,1135044007980130487),(225,9187577528183787217063),(234,32342344752912630836101149),(235,1751958532116537354),(237,96218677297287),(239,12483674283),(240,12550865077),(241,1053944578930204810),(243,9150404784419448447030),(246,129204831092790),(247,119857237188636),(251,130303806210192),(253,2535571096775121856218275600728098),(263,12322906979730530623558),(268,58491143595840570179890746128945889312),(269,11289920813158069854226),(270,282270278373146871828672757766),(271,2596433184796258281169245700333590),(272,37783396456964790707421246),(273,842258351731556380),(274,8412557566959477219471),(275,7626750578432100552246624554573879),(276,55616786497414924738887814),(277,12802522322347705884742),(278,837769598330101906),(279,56826413423925238221193362),(280,14295900304),(286,118211593576471),(289,129359342613637189834522644),(290,309521584070549423609587621913),(292,1135043461781430389),(298,101167352160422),(305,874016801191291753827765051447),(306,18136064262251954405982246),(312,63143441566232495411131400889119375420),(316,9150292205975515480184),(323,69288605738238080202272175032671887442),(324,13909362977973501091862),(326,16980050101),(328,846824135369212455401122619414),(337,76171477310752275358351477),(338,1117025763930816617),(339,16617195862012035563948715911860674566),(341,136904768422005),(342,1414163272303001642),(343,1414163272303001626),(344,1414163272302936090),(345,1117021365884239977),(346,4722789853673566847002),(347,119859250454586),(349,15504023766),(361,111829881547431942942285874),(364,6973711527561803710492),(365,14429921343),(371,316947410474810426097557692478),(372,9335151509361906786461),(374,8412526041763293757582),(381,14794739153262386675778),(392,125356406595726),(396,309521584144417456451582492706),(397,124806650757288),(398,19109680895795185690677187267669344262),(399,6775131975356348764950071230414920),(401,73450656225272414057062495),(404,9298249004114326233183),(406,616567590294190183953049755848),(407,1135033558256771143),(410,101167351849095),(412,8412710711340798935190),(413,1049465171511795922),(419,1049431081818857606),(423,8966153565944704819334),(427,262466865186225991416331452422),(428,1117019716348870822),(429,9150625516330956480680),(433,1630361895557636173),(434,126455918223462),(435,12322848430735546228806),(436,240188176162233725026115518486),(437,124523344331401877609070604),(452,13577366647034503503951),(454,819741454247182390),(460,1089999768187879590),(468,12282208403),(470,104575551798932480008347677),(474,57491443542417847953778846112267059206),(475,12470404365078758055954),(476,12470512451469814947858),(477,12470512453668838203410),(480,995413729444282515),(481,5030617007467878607557647339774152),(484,126458467762271),(495,136904567431383),(497,15100256345),(502,6789212565475876470904),(503,1026919682631073959),(504,517250467903359840428736478162111164645410),(514,981863889979973711),(518,100067638911030),(538,1121521666105204940),(552,16644907225),(563,8929206034601757237383),(595,8265136760399987286172),(596,1135030266232520860),(597,136353804124255),(598,1135028616763613340),(599,9298280542511763652752),(600,12987070831177098764368),(601,436899747296043070),(602,827014676888993628745944915982),(615,138553095848031),(621,194620672491619),(622,194621209395299),(623,16242262243),(625,940905160060954636168608063566),(626,16242229475),(627,15906717905),(643,1117019716349272262),(644,13208332681419566997542),(646,133050571571281),(651,309521584107519482298668646456),(657,1121523865262686420),(658,563008783602286654),(661,14429593735),(662,13282196222757367775272),(665,1013422628717961364),(666,128108541313192),(667,136355079848104),(669,1116991675178483832),(671,517286689427102108695301729244003095109658),(677,8929206002164486258781),(686,130307833036972),(687,138554371571884),(695,8117522241875069788300),(696,3121437),(701,103367400792108542938767439),(702,1117015867252736089),(703,14429692051),(704,8117522268263684440203),(705,121510598271030),(710,549957784193497929607120731413282958934050),(715,13724918087124272185396),(716,13724936101522781667380),(717,13724936103172250435636),(718,1040455773099180166),(720,1121529913448792245),(721,1139547609419653304),(722,1139547609419415733),(723,1121515068766748853),(724,1117027414004367540),(725,123709555024025),(726,1163291),(728,63145469517485573163278127267844948048),(729,940945655755223054158175633465),(734,871584746666110533030445285408),(760,1103505618395398300),(767,237503102304318),(774,14351864145614343323654),(775,14698127502),(776,14942159955973048975366),(777,14315123789751604543522),(778,15089887040847405711394),(779,103367400738063698075508761),(780,3481969),(781,2810167),(782,3547451),(783,702645111263707169),(785,299612622593935916802236678166),(786,15100256337),(787,3547409),(789,16712007861),(790,3318037),(794,3449113),(795,9150548930945954291766),(796,3514649),(797,3547417),(800,13872528070710125191224),(802,262473513392650549699564290058),(803,14794739135668052885538),(804,12322906976431257542726),(805,102266325909520),(806,11745312907),(807,3186983),(809,101716369547318),(810,127008090284167),(811,3186995),(812,9298276025712023183453),(813,3187043),(814,3383607),(816,3449143),(818,3547447),(819,10537255051),(820,3121467),(821,3416379),(822,267427390867306544109615136794),(823,14020088512500852293692),(824,3350845),(825,1035908187906162790),(826,3219795),(827,1228827),(828,8929206035155875692742),(829,3285347),(830,3318087),(831,14942313105852063088706),(832,15052993570294320398402),(833,14429937811),(834,1089951383434608754),(835,1139547610359202005),(836,702641815480746012),(837,11745337483),(838,15100223569),(839,1116972981198831736),(840,1053922586415644778),(841,3023183),(844,38688983890914605919617038),(845,3514703),(847,3187027),(848,4612122917624927993888),(850,921139219441970303187357958226),(852,12215238719),(853,2941271),(854,3514711),(857,3383643),(858,2332704912893443004169322554933273),(859,11745280145),(860,827014675118119710667733123086),(861,3514715),(863,1026919683100868776),(866,14698274955),(868,123709354041488),(869,122408203798455938494070850),(870,103367622207080622914215958),(871,222109000089699),(872,100949254004974105169363023),(875,3383655),(877,3449191),(878,3481959),(879,38689574245281106435366974),(881,309520072249205630018011766801),(882,32644945142697762589327377),(883,3416427),(884,3481963),(885,1812127759),(889,114852675792881974466011165),(890,2842959),(891,136903225057464),(893,3383667),(894,6789090952341408063631),(895,3449203),(896,3039575),(899,2535600816705940855691743997435930),(901,2535600816705940878209742134288410),(904,96218677100583),(905,190773858123838),(909,11585118278274758623261),(912,15385161086952794718268),(913,103915527143518),(916,96217066496016),(918,4612167954170353516561),(921,230906032537662),(922,233105055793214),(924,221199),(927,7896026202252887867535),(928,37783396492988639789695036),(943,684627416971264024),(961,11437499272096421175318),(976,100065759191064),(977,2028466291749516073565333873770506),(979,819735405792378934),(981,12416393279),(983,80273610948686),(984,14497218655),(985,963869287847886934),(987,981864992377716826),(991,125903880405126),(993,1121523865061097589),(995,136904298914000),(997,118761684885575),(1000,1135006073687965820),(1002,12483674206),(1003,121506236194840),(1009,118207634554904),(1041,810742502202212376),(1103,1053941280395296874),(1104,125359158403281),(1106,3449209),(1107,13577380167729191649360),(1108,1026919682631098536),(1109,1094503917638443206),(1110,1657384043480358991),(1111,98967590600782),(1112,614087778328635227614179082296),(1114,227057741840446),(1116,118203070603287),(1117,38690090862203211029659704),(1118,194072393007166),(1119,38689205319405182097276960),(1122,316947410622438425180156444710),(1124,4464634540025644253246),(1125,9150625517433353994438),(1126,1026940026280878283),(1127,1008926170479853643),(1128,4612167960768430080062),(1129,309521584070549424160954171448),(1130,235304079048766),(1131,38689094494807957900247062),(1132,10134642830),(1133,1204366),(1134,10268819591),(1137,1135043461982617785),(1138,68916926151810173283926151),(1139,118211527385238),(1140,4612231012813084753976),(1141,837771247731761298),(1142,16912908412),(1143,1121520012542247048),(1144,123708548259985),(1145,1040450275608019079),(1146,14429659278),(1147,14429667481),(1148,309521583849251543470790049826),(1149,84672663699510),(1150,963850593868234838),(1151,1134987380043858044),(1152,819735406127923254),(1153,3514721),(1154,3481935),(1155,136904298651801),(1157,3121499),(1158,1134987379708313724),(1159,1008886590141939808),(1160,837749804301860922),(1161,837755852756664378),(1162,1135009373028253852),(1163,1139536065151606984),(1164,1094495120404390089),(1165,117660227911766),(1166,1835103),(1167,7822338331537795268742),(1168,1026944424595849361),(1169,3449175),(1170,3383639),(1171,3088727),(1172,100615582810248),(1173,2810191),(1175,9150593984536427307062),(1176,2892119),(1177,3416445),(1178,117660428451898),(1180,14315123807345938333762),(1181,842269349062525062),(1182,10537345171),(1183,12550611091),(1184,9597706318),(1185,824241204979908742),(1186,102814740168794),(1187,102816082477195),(1188,1121521666642018461),(1189,316950432973840415854866948125),(1190,18136064257745605194104854),(1191,1139528366153859158),(1192,3383631),(1193,3416411),(1194,2842967),(1195,837768498281513018),(1196,16644833409),(1197,136905573990457),(1198,954867036932235413),(1199,138548666703896),(1200,123707340300424),(1201,995414277253963912),(1202,1040432130981970062),(1203,8486484121853924925523),(1204,67707889381477186628796509),(1205,842269348726947979),(1206,2028466291749516073564784185065478),(1207,8634085096041432768608),(1208,16711983288),(1209,1135030266030686301),(1210,16913375441),(1211,3383659),(1212,1035927977974374454),(1213,309521583775455566025487679544),(1215,94906986144187786790887450),(1216,1121521663957368967),(1217,100616455241779),(1218,1878064824006098994),(1219,9298010295746184970396),(1220,1008905284121591904),(1221,309521584107519482296520900664),(1223,14698602643),(1224,11437733504907179655223),(1226,2028448957264014187361744988487686),(1227,47153494062834282639663137),(1228,113643749955256794804297784),(1229,13872496542762679066649),(1230,3416435),(1231,564555065922452715531917860897),(1233,10335936647),(1234,1134973634403524686),(1235,1135043453391888462),(1236,702645114417979425),(1237,1507389),(1238,13651153631026661179442),(1240,128655344099466),(1241,8633913992245169733770),(1242,828755250437603476),(1243,14429569159),(1245,16711647415),(1246,13355827335),(1247,202318260568167),(1248,1666466560019808306),(1249,13651108582383788974135),(1251,123709555384477),(1252,8633913992245169840270),(1253,80273879416966),(1254,11585073225236054728730),(1255,8265109701964690702432),(1256,11437733460926311882774),(1257,1711436585058926652),(1259,1035946125889290374),(1260,11437499272096421175334),(1261,202318528995408),(1265,8412710711340798976150),(1266,98416425255046),(1268,1103507267595632840),(1269,1026944424662982860),(1270,1121521666642092236),(1271,123709823754443),(1272,1035926881885814886),(1273,13761568335255637671942),(1274,1026944424931451080),(1275,113643749955257344492765209),(1277,1026944424931295389),(1278,9187577553475574890696),(1279,136903694680233),(1280,1058442130840731787),(1282,15369715807),(1283,14631157855),(1284,3122240455364105195389349438561857214248787978),(1285,1089970077414260850),(1286,2028404386284037923462673126735878),(1287,136354072559711),(1288,981864992377716831),(1289,9150625517431608336455),(1290,8043730760880152952927),(1291,1116996073896181912),(1292,10335953035),(1293,119858982019126),(1294,119856968753176),(1295,15101264077),(1296,1117016417008984216),(1297,14631485535),(1298,15369683039),(1299,14362722399),(1301,233104854466619),(1302,15101296841),(1303,139103322202313),(1304,128657222615135),(1305,297140974714950986839901093940),(1306,1693419988130259000),(1307,856719797112265680849350508615),(1308,4722789854223926706202),(1309,7896156823134823178374),(1310,14564253847),(1311,1657384043413250121),(1314,123709823754385),(1315,37783396492988639521259576),(1316,38689205319407381657403424),(1317,38689094629935189986885658),(1319,16711647385),(1320,693282995252667918627511648273),(1321,2028466290842674116885172300431366),(1322,127007620407462),(1323,1630371791766306890),(1324,136904701575337),(1325,2028466291749516060052333485178886),(1326,1026944424662892697),(1327,71032804635589902595661994),(1329,96218677321870),(1330,111829918476942290041921591),(1331,1000293334991506301463919132706),(1333,16980050077),(1334,228707009282110),(1335,316950432568012044583183843357),(1336,120956816359563),(1337,102816686415900),(1338,209465555796030),(1339,38690238436163497690366014),(1340,136904298659993),(1341,316949223531480426020239458329),(1342,8117522241875204046988),(1343,1139536065151566024),(1344,316950432973840416403817455645),(1346,968367938263400582),(1349,10336018567),(1350,1878069771271684170),(1351,1035946675981140168),(1354,1121520017039089872),(1355,16711983320),(1356,130307229155533),(1357,8633927499195157258346),(1358,1612355193965133894),(1359,1026944424864219289),(1360,4612208495364770857040),(1361,1044962122311319752),(1362,123708816728209),(1363,100949106390483070995275783),(1364,4722789854223926640666),(1365,316941969902780279295553617942),(1366,13614273655877214765116),(1367,102266258841655),(1368,4612208495363160006716),(1369,38689205319407381120532512),(1371,15101239504),(1372,12214452287),(1373,12322888965331752706122),(1374,4612167955269865160721),(1375,1228939),(1376,1094493471136735379),(1377,122408351372412926619615298),(1378,7895913608963064643670),(1379,129204361674891),(1380,118761685434451),(1381,1094493471136465043),(1382,127000640020519),(1383,16617195862012035674647215093927985158),(1384,12349513885),(1385,14362484822),(1386,1228815),(1387,227808473316528056540720521230),(1388,8929264583050610270409),(1389,123315045737123898500644930),(1393,1135030815786868892),(1394,1121517817746890888),(1395,118211594018951),(1396,819754099772031030),(1397,1121523863249158325),(1399,118211594076295),(1400,136354945843366),(1401,38690090808160015501213752),(1402,123617129618052973334986786),(1403,129205099446330),(1405,226507986141264),(1406,16617195862012337906097615151594356742),(1407,2028466291749552967052931537059858),(1408,1666466560019808338),(1410,12617949337),(1412,3039579),(1413,76171514204269013838307544),(1414,900812294048522374),(1415,309517956149306867213540851746),(1416,1855549573910167632),(1417,101166748074128),(1418,221207),(1421,12617965721),(1422,118761685926041),(1423,66498742345067553988214924),(1424,499769),(1425,1139536064882999453),(1426,1657395039737536592),(1427,13355924648406880313355),(1428,11745312913),(1429,788210208669253766),(1430,1026944424327389329),(1431,1139544861244620988),(1432,202318260338729),(1434,14020102025498824892508),(1435,15200693644017212915800),(1436,1914089222441812010),(1437,1040455773099180175),(1438,10537279627),(1439,103375480398456633684475911),(1440,3837359668178394021905),(1441,136905574064281),(1442,12618090910408166268950),(1443,9298280542512569057464),(1444,1121523315976298665),(1445,86321931640974),(1446,15101198425),(1447,16979828793),(1448,916177787583101432530488442964),(1449,1026924630164873355),(1450,14020088512500852416604),(1451,972895727348007047),(1452,1062978720112394410),(1453,1657393389329047629),(1454,1089990971021205705),(1455,1261583),(1456,8929237561452846047433),(1457,66498705311953524133896332),(1458,8560329705972183711912),(1461,1585320401323024416),(1462,38689205319407381053423648),(1463,136905572950073),(1464,134705812611288),(1465,1044962122311344342),(1466,1135044011537080521),(1467,12618090910408166268998),(1468,981902926401323098),(1469,1139547610225058000),(1470,14020088509750865256508),(1471,1135041812513849533),(1472,38689906390261073732845630),(1473,4612167957469895024682),(1474,12765628834750780792858),(1475,8412728726288996737169),(1477,8486322025257252274310),(1478,71032878224384719387189382),(1479,1026944424595398801),(1480,12550643854),(1481,12147990681),(1482,12215001142),(1483,851280396406726710),(1484,1026944420635943057),(1486,118761685434503),(1487,100062068351030),(1488,66498447057536491931697290),(1489,16711590045),(1490,11437733509854981972018),(1491,963874235381686358),(1496,15369437304),(1497,227057741840443),(1498,128107534688406),(1500,12765583798204147130397),(1501,15033049105),(1502,100615448510550),(1503,963870386017198219),(1505,981868841540862042),(1507,13651113095330943262770),(1508,12322888959833724805134),(1509,1657395038596489233),(1511,1504255607157899278),(1512,133052651946000),(1513,70729023424464184121835655),(1514,125356406595719),(1515,1089970077615407218),(1516,6863008549519725232191),(1517,842253403929231450),(1518,6863008530825745580095),(1519,6863008546769201127487),(1520,921139219441970303187357696050),(1521,11745280135),(1522,11745304711),(1523,981886985562701887),(1524,14765654111),(1525,14698094739),(1526,16711647413),(1527,1026944424863801489),(1528,133055739748507),(1529,38689574240771459292577806),(1530,124528510041295340691914806),(1531,12215230518),(1532,101717040635958),(1533,37782879876059936581623822),(1534,1896078671618916402),(1535,1135026963334570077),(1536,99517547561103),(1537,12282183833),(1538,4422095188154644224748008728879250),(1540,1134992874514653275),(1541,1135040155125456974),(1543,8265123232005697019962),(1545,95667579125894),(1546,8634085150470546735193),(1547,783712107270774817),(1548,5111781311526581473576653576200248),(1550,38689869402176441069002778),(1551,7896044216647773003834),(1553,136355079921832),(1556,316941969976580762539573641245),(1557,136355079987368),(1558,9298172442927037055132),(1559,7627107077052457967525339045756980),(1560,136901480038566),(1561,972861642219094079),(1562,9150422813659485626426),(1563,103916131229862),(1565,136904768684215),(1568,1121521666642116812),(1569,1117015863091470423),(1570,1026944424595849416),(1571,84122774093878),(1572,9298212923638247186507),(1573,8043618171440365453455),(1574,8929233021562488823895),(1575,1026944424528707788),(1576,1121521666642116753),(1577,8412728729038447386839),(1579,10268844167),(1580,1139547610225057937),(1581,13651113095329869389874),(1583,9664471121),(1584,6641602578037235966023),(1585,9298140877039728304144),(1586,70730203804383279225266238),(1587,981870485908709403),(1588,1693423836756484184),(1589,995412625906122888),(1590,128651249950798),(1591,68916778546300497022845068),(1592,1121515067156136117),(1593,810742502202245148),(1594,111829881506892948957519927),(1595,539769061058762446553242501160),(1596,9298212975316300472413),(1597,6774894315047802002097637035728950),(1599,125356406562984),(1601,139103456174248),(1602,16980025497),(1603,12148129936),(1605,1855551773134782524),(1606,981883686357368922),(1607,76170370100764090078830625),(1608,9150422813660022513722),(1610,7895891089862395871265),(1612,9298275991627162722397),(1614,1914100217356607505),(1615,9298122867041077305433),(1616,114857251076315608934629436),(1617,981888633891168346),(1618,38689205319405182030168096),(1619,38690090803656415873843256),(1620,126451958227022),(1622,38690238436162947934552126),(1623,127008760996006),(1626,6862873421734660751393),(1627,16980041909),(1628,73148424797396405465604246),(1631,8264848490437457002592),(1633,9150598488137263153296),(1634,9150548933144977547322),(1636,9297861642867312123931),(1637,8043618171438351753274),(1642,1089975026223218802),(1645,1026944424058912921),(1646,8486484108109022879815),(1647,6937153602757642903437406078885910),(1649,12322888959833657188366),(1652,41875712504039052582398425653381152824),(1653,8486466127797655748697)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457315 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15341e3c4b710c1 0x17a431fcc6d0b87 0xca42dc870f1266 0xa0c23784150bf2) (w 0x133c21e87d7141e 0x6ac48e8a05122e 0x2822321cbe90b06 0x17b427782c91012)) (q (w 0x24cc38c863b0a2e 0x145e2fc85bb0e1e 0x17f42fc8c651041 0x145c2788a088db3) (w 0x304c068826902ee 0x18ec2fe80090086 0x17e42dd87190cca 0x12dc3da45178506))) (q (q (w 0x18e44998a0909c6 0x66c13486630cbe 0x17e4276851d0a32 0x274231dc1ef0bfa) (w 0x145c38c82010cca 0xa0c2fe85f90b76 0x147c31d83c88cc7 0x34420486630ddf)) (q (w 0x105402e805702d6 0x28144f5835f0506 0x6bc36c81ef123a 0x1bbc28b46638086) (w 0x59c32680d10812 0xa0c20a80430cc6 0x247450289eb06be 0x145e0d786d903de)))) (q (q (q (w 0x24cc27185c30bd1 0x170e2fc85b90e1e 0x5ec3d482c904c9 0x15c4030417b82f2) (w 0xc640c382cd0bde 0xa0c2fc81a102f6 0x1c820bdc59509e2 0xc640c38633059a)) (q (w 0x193c0bd80030002 0x14a429389390cfe 0x164c27882830bf2 0x229c430417b8b2a) (w 0x186427184b7080a 0x16ec38787151266 0x4740bd42658bf2 0xac50880f502ce))) (q (q (w 0x99428e851f0792 0x27ac1af81af0a2e 0x1b640f7891d140a 0x5ee20a82830b86) (w 0x284407a86b7140d 0x176c0bd80410a56 0x10f43eb846f0c86 0xde448b84cf141e)) (q (w 0x247450289eb093a 0x1065f485830356 0x24cc2f682c9056d 0x177c19485b90e1e) (w 0x10542fc80410bae 0x1f5c507828308de 0x7bc48b84cf087a 0x247450289eb093a))))) (q (q (q (q (w 0x1065f485830356 0x6ae47c89d30f89 0x1ec21bcc3c7107d 0x263c3df40418082) (w 0x101607586b6878f 0x288c28bc9f509a5 0x10648e8041144a 0x211228bca250a2d)) (q (w 0x10943b445718972 0x18ce07a8aca8b87 0x190e0bf818906b1 0x12de42084b710c5) (w 0x288c327c43909a9 0xc8a331c91d0082 0xc8e18082fd01f6 0x193e020864f1239))) (q (q (w 0x1ba2b8c57110ad 0x2102037c09703ea 0x160a04bc8530972 0x89e18082fd044e) (w 0x28c22c1c5d90cc5 0x1c3c4998b550bba 0x160c04b8589044e 0x24743d88a2d08de)) (q (w 0x15c425586630082 0x10448e8a2f0c9e 0x12e43f940418cc6 0x1daa113c0270fea) (w 0x16122c1c7690972 0x167c1df85c911d6 0x135421d8a228c9f 0x145a331c041123a)))) (q (q (q (w 0x10426a84490876 0x2532020c663123a 0xb240cd850f017a 0x1742f182b70402) (w 0x193403e811d027a 0x245c26780271436 0x2a3c1f589fb03de 0x3d450880d10816)) (q (w 0x239418483e113c6 0x281448e84cd1446 0x2f6503804106e2 0x1f42e786670111) (w 0xc8c3198a11140e 0x133451180bd16ba 0x102a044c041123a 0xcfc19b85c50af2))) (q (q (w 0x84431c8242817b 0x31dc0008595017e 0x19b40e981d10c1a 0x28440b38099023a) (w 0x286c1418a2316f2 0x24e43da82c9004e 0x102431d40bf904a 0x10540138a1b01a2)) (q (w 0x2cb40d789eb06be 0x1045028a230866 0x2fc0218abf123a 0xac49c865b0332) (w 0x14742938529104a 0x994240848909da 0xadc31f814502f6 0x25ec1e489eb06be)))))) (q (q (q (q (q (w 0xa0c1c38379082a 0x2cb40d780271436 0x288c04484d10866 0x2fe48e8041140a) (w 0x4ac50884510055 0x2fc0f7858114fa 0x27ac4bd83750792 0x176c26884150866)) (q (w 0xe1c48e81030506 0x286c5028a230082 0xde40448a0f004e 0x10f4268402b8ad6) (w 0xac0bdca1d017f 0x2242678a23123a 0x6be30c89da8057 0x10542dc82438e2a))) (q (q (w 0xe1c2fc82830292 0x9960138a1b0082 0x23d40b384670075 0x287421e80eb163a) (w 0x133c015832904ca 0x2245078a23123a 0x6c4289402b86f2 0x141c204816b08a2)) (q (w 0x22e42bb403b804e 0x1b5c37d8783153a 0x147c26c8b110cba 0xadc10a803b0792) (w 0x12dc26884150baa 0xe1c14185cf09be 0x9c50d8a230082 0xac1bc8089141e)))) (q (q (q (w 0x288c48e817b123a 0x2fc48e402b8112 0x3d407d8a108077 0x10ec268417b9446) (w 0x288c48e802b0363 0xfac2c2402b8112 0x27ec268408987c2 0x236c080816a84cb)) (q (w 0xde62ec802a8647 0x102a1e4c0fb1739 0x13344fa8465066e 0x1a12204c041123a) (w 0xf0c192846d027e 0xa0c474888d0a0e 0x200c44c88930ef2 0x28b401d84df004e))) (q (q (w 0x10cc02088cd082a 0xac4c784090292 0xe1c12143c3923a 0x2ab44ed42438082) (w 0x16e413d82f1057e 0xe1c2fc854d0486 0x4fc34842438082 0xe8c0b5816715ce)) (q (w 0x1bec3c1857501a2 0x16e438c870d0cca 0x20643bb82150506 0x17e42c482431002) (w 0xac2f0898f004e 0x143e07d8aee88cb 0x263c236813f0d1e 0x11ac20381668a2f))))) (q (q (q (q (w 0xf0c232851708d7 0xec20a8433119a 0x10448e84090292 0x243201dc3790056) (w 0x263c236813f0a1e 0x52421988cd08d6 0x10448e803b0812 0x19343f4403b8056)) (q (w 0x2dc29583c686f3 0xec18083050742 0xac2e9802b0082 0x27d448c8b748077) (w 0x10ec54b80410922 0x10ec01584d1123a 0x2a8201dc91d0076 0x14442c484b91952))) (q (q (w 0x178426f80971236 0xcdc19f80270bb2 0x15c4512854d13ea 0x247401d8a310922) (w 0x1041c3846f0056 0x90a1e1c03b0956 0x134404b84150b12 0x28c4015891d0bb2)) (q (w 0xec25583c30076 0x90c2e985708487 0x148a121c03b0056 0x133424689f5067e) (w 0x2474121802b0082 0x159a1e1c03b144a 0xf1e02083870bf2 0x59c236807f1475)))) (q (q (q (w 0x289c08e81cf0402 0xbc415f89cd055a 0x1e0c135827b0336 0xf1c37c86650c3a) (w 0x17f42ec8097042a 0x2334113802b004e 0x90c26884450082 0x31b401d8a25123a)) (q (w 0x15c440580db0786 0x246c25c82270b06 0xaa04bc0270076 0xac2e980970bc2) (w 0xc241a08ae4812f 0x287c01d8041144a 0x90c22684d1091a 0xae015891d012e))) (q (q (w 0x2c544e6403b8bae 0x1cac332861d0f06 0xec16484b70cde 0x286c267846f03de) (w 0xec5ae4097804e 0xadc141809713f6 0x288c5028a1b141e 0x25e020891d004e)) (q (w 0x25c113c5dd0055 0x47415740978fae 0x1dc32f81690cd6 0x3440bd83a104ce) (w 0x7bc1f082c913c6 0x2dc44fd830912b6 0x12dc5858b5d042a 0x281450d82b70076))))))) (q (q (q (q (q (q (w 0x9c2fe84cf1446 0x1041b8891d099a 0x25e01580970bba 0x59c52f811d12fd) (w 0x1e0c2b980d109ae 0x1c34332861d0df6 0x105421985b90e32 0x12dc19482150292)) (q (w 0x17e450782830076 0x25c0158041123a 0x286c5028a23143a 0x288c0d882b7004e) (w 0x177c1138097123a 0x119c50a40278056 0x15c01d843d163a 0x288c075816702d6))) (q (q (w 0xac2ee8027123a 0xf02013c02b0ba2 0xae616814301ea 0xbc201dc02d123d) (w 0x3ec0c4818b053e 0x1060b588f501fa 0x584473803b0821 0x126409581530082)) (q (w 0x2e1201dc3710056 0x203c40588190456 0xe84103809c8083 0x102c1858041006a) (w 0x4b42568c2d07c2 0x175c2e7846f0076 0xdc41c3811d0bb6 0x193a01dc02709aa)))) (q (q (q (w 0x278c205850b01fa 0xf8419685c5001e 0x27ec18485f10056 0xdc401d8a97017a) (w 0xae2ed85cf09aa 0x3f45608b571285 0x27940c280888077 0x59c61680f501f6)) (q (w 0x1a3a020c02b0b9e 0x295405e86730442 0x1a444868bdd123e 0xe1c07a80fb02fe) (w 0x126424e84d502ce 0x175c2e7803b0082 0xee013802b0bb6 0x2e12020ccc910cd))) (q (q (w 0x19343ea40898e26 0x176c015803b012f 0xa4208402b804e 0x180c065402d805a) (w 0x180c271403b804e 0x2f6013860314ea 0x25443598a370c91 0x25a07ec02706a2)) (q (w 0x9c3d78097825a 0x9c04b890e8293 0x5843028b6c82c3 0x176c31983c90292) (w 0x12a42378027006a 0xf240a4417b8b9e 0x2bea0bfc5db0c66 0x25c3db41b18a9a))))) (q (q (q (q (w 0x9c1e481b101fa 0x3ac0ba8776812f 0x4b459e81670ea6 0x18141c780970d22) (w 0x176c31983c902c2 0x11bc0bd817f0bae 0x199a04bc5cf0952 0x18cc1e4890d11fe)) (q (w 0xac25480970b9e 0x3f40d840978b9e 0x206440f8605071e 0x25c408880f1016) (w 0x175c2e7846f0056 0x1ce45c2402b8bb6 0xd444a886b30702 0x3ec3444097804e))) (q (q (w 0x4940b3864d01ea 0x9c38940fd823a 0x21120bfcb8502f7 0xd40bd40bd817a) (w 0x3f45c2417b8c06 0x1e3c2a68a8081fb 0x7be0138603006a 0x5ec0f780fd0fa9)) (q (w 0x181c04440fd804e 0x3f4433889d0082 0x17ba044c027006a 0x1c7c10885930356) (w 0x22d451c8af31176 0xb2409288010506 0x1ddc3cc86030076 0x20b444b8861112a)))) (q (q (q (w 0x9c01a80bd0112 0x22d415f8c8a8113 0x180c01d829f05e2 0x65c0c8887d1112) (w 0x10f421c808913f6 0xd420a846f0876 0xaa44e94089804e 0x1aec38f8545170a)) (q (w 0x28ac46a88b50dd2 0x9c2a68603006a 0x2b410387d4817b 0x9c30186b30362) (w 0x3d407d816081fb 0x3f45c2811d02ce 0x21d442c883710de 0x173c23780890952))) (q (q (w 0x22601585db0bae 0x292205ec3510179 0x317a07ec0270c16 0x4ac292814918ae) (w 0xd422a80eb02ce 0x526013883f0976 0x8245d1820b115d 0x110c3b481750e8e)) (q (w 0x11bc42280fd0292 0x52601a83e5082a 0xe3c26280351179 0x182c0a48027082a) (w 0x12a42ed85d708de 0x22425d84a505fa 0x22601583e50b9e 0x6c20a4c1af0d8d)))))) (q (q (q (q (q (w 0x2a320b0c603012e 0x2abc5b28a6d09ae 0x9c30182070416 0x5841c9874508a2) (w 0x1fbc14188e9102e 0x10f440e803b0eca 0xd4420a846f0876 0xe3c0b0403b903e)) (q (w 0x203c237803b1022 0x176c40c85cf103e 0xac044880b0bae 0xbfc252402b8bb6) (w 0xe7c26a403b85fa 0xa040ce82688113 0x5ee54b89fc82c3 0x6ae4e9890b1709))) (q (q (w 0x27fa0d7c0271765 0x181c44e41ef8536 0x89e0138ab28443 0xc6a115c38f1069) (w 0x90e5c98203040a 0x129a154c35114ad 0x181c42142b785fa 0xcb630388948653)) (q (w 0x245a1e0c60710c9 0x135c15443c38872 0x8863018220878f 0xf8663686030bd1) (w 0x23ca204c0270fa9 0x4bc47b40ef81de 0x20fc636854288ab 0x6b428d4465908a)))) (q (q (q (w 0xe3c1c14325864a 0x9c04e446b804e 0x182c3018874813b 0x9c45888368933) (w 0x129e01388b4894b 0x1b02255c0271495 0x302c42144b7894e 0x144334871a8973)) (q (w 0x27ec0848ad8899f 0xabc334866e89c7 0xff601383fc8a17 0x131a265c0270995) (w 0x9c23044c7804e 0x117e013845e88c3 0x132222ec02708b9 0x9c26244c9804e))) (q (q (w 0x10060138400898b 0xffa201c0270805 0x9c23143ff804e 0xe06013838088c7) (w 0xdfa1c1c0270705 0x9c1c2437f804e 0x143e0138a48870b 0x235a28bc027148d)) (q (w 0x9c53d4523804e 0x15d601388ba8ae3 0x1cca2bcc0270bfd 0x9c5364581804e) (w 0x17a601388d48b07 0xc7a2f8c0270e69 0x9c00c431f804e 0xad601382b48033))))) (q (q (q (q (w 0x252a06cc02701b1 0x9c55345f9804e 0xd9e01383668bfb 0x22fa2ffc0270dc5) (w 0x9c1d64633804e 0x18e601388d0875b 0x2e0231dc0271189 0x9c464463f804e)) (q (w 0x197601386b88c9f 0x1d0232fc02714ed 0x9c5a04663804e 0x19b60138a388cd3) (w 0x28aa35cc0271579 0x9c5c146d7804e 0x14fe013853e8db3 0x16c2292c0270a49))) (q (q (w 0x9c61445b1804e 0x1bbe0138aa88dc7 0x30722dec0270b79 0x9c6744713804e) (w 0x1c760138ca68e33 0x337a390c0271959 0x9c10c472b804e 0x1c8e01387228433)) (q (w 0x29ba397c02715e5 0x9c1434731804e 0x32e01380ca850f 0xa42006c0270019) (w 0x9c6524291804e 0x876091821c804f 0x10022d3c2970b4d 0xb2440b47338d5a)))) (q (q (q (w 0x1c45e447358f2e 0xd4425a88508e6f 0x1ce630187d0896b 0x119a3a0c29b052e) (w 0x1adc04e44678052 0x1e062488b5c8e8f 0x2204271c49309c5 0x3ec07a86848f63)) (q (w 0x218a3ddc66702d6 0x121c23a879b0c1e 0x1f3607a816a8f7f 0x1fa23eac07f0fd1) (w 0x7cc50547d78406 0x14d23f0c20b1376 0x2944ca47e5976a 0x6ec04240a587a6))) (q (q (w 0x59c0958684810b 0x1e403b868487a7 0x1e648184c480ef 0x1826304841f0bd2) (w 0x1f9e333807d0fd1 0x1fae07380e30d09 0x1c742e883991119 0x82413d89811132)) (q (w 0x13043df889b14d6 0x1de40ba87551102 0x12ec3dd8853189a 0x313425988408733) (w 0xd425d87bb10a6 0x13060b4812f1036 0x13023dfc2070fd1 0x4bc40d80350732)))))))) (q (q (q (q (q (q (q (w 0x1a140b4802f0062 0x1de40ba875500ee 0x1fa21ccc7e70fd6 0xe64058816900f6) (w 0x1fac3bc81750eaa 0x1efc3aa43998fce 0xe661cc879b02e6 0x130614c82951415)) (q (w 0x1a123f3c39902cd 0x5ac02b812b0faa 0x1d5435b87e88257 0x1f9c095879b02e6) (w 0x1c7c1f8412b8732 0x1fa21ccc4a70aea 0xbc41708a0b040a 0xd41cc43f195a2))) (q (q (w 0xb5414f881b036e 0x1f2441782bf05ba 0x22643bc88030506 0x1aec4b68460836f) (w 0x5c01a85e90956 0x2e44342811d1036 0x3004076884102d2 0x6dc50b8c870192)) (q (w 0xfc443187c910fe 0x27ec19584930196 0x226424f889b0c0e 0x134c23788811292) (w 0x214c09588710f7e 0x21c444084d30212 0x282a076c4150256 0x6de1018ba3040a)))) (q (q (q (w 0x1a1214fc33d1985 0x1f403f83750ade 0xa7c3dd89eb0866 0x1efc0958871036e) (w 0x1fa444080ed1142 0x1ec44fb885281db 0x2f2c29482a50632 0xcac3e4882f0ace)) (q (w 0x226c301888113f6 0x200c1418899093e 0x2740db88990196 0x1d5425386ed0e1a) (w 0x21c424f889b0c06 0x32a0dbc8410256 0xd440d81211876 0x226c19f8603036e))) (q (q (w 0x135424f89fb070e 0x22043df80ed09a2 0x3b63bc812b10e2 0x6de01a81211035) (w 0x165c1a981d70e05 0x118437782390aae 0x49438d86f30bda 0x177c40d41d78592)) (q (w 0x1c7c4ed889303ae 0x129c35d861d0dda 0x26c0db85e90af2 0xe741c388410b5e) (w 0x218c1f5846f079e 0x1d5459684d1091a 0x1de4076879b02de 0x26e09588711102))))) (q (q (q (q (w 0x41421781610631 0xa9438c85b70ac6 0x17943e4882f111a 0x15e433288990506) (w 0x416253870d0dda 0x25b4138814708c1 0x8e4186831711f2 0x27dc2008b1107fe)) (q (w 0x21fc21280db0ae2 0x17943cd87c9105e 0x1aec356828310c6 0x129c38f870d0bd2) (w 0x66c50087e8828f 0x3d413480770d0a 0x214c32a805f01a2 0x276c4498105028e))) (q (q (w 0x15e425386650dda 0x32c40181b70506 0x11bc246809b1132 0xf3c1c3884109a2) (w 0x1e6c0b78755165a 0x4ac438877901da 0x2c3c2b3405f9102 0x1bb429485270b2a)) (q (w 0x20bc253872f0aea 0x200c14181b70f92 0x111444c87790196 0x2cb41e7805f082a) (w 0x4ac4388881070e 0x3b43cd816f0eaa 0xe2c2b3405f8ef2 0x17bc16681870cfe)))) (q (q (q (w 0x149c2ca8593161e 0x15d4376871f0a52 0x6dc14184a70e5e 0x21fc44c80cb1006) (w 0x75a04dc7c9105e 0x1aec30e871f074a 0x17a42bc84a70956 0x206c01a80bd024a)) (q (w 0x16bc14b82f105a2 0x296c0918460820b 0xffc186831712da 0x17a435686bb0802) (w 0x1f8440181b701b6 0xd7c2478863020a 0x26c21d89ed10a6 0x1354269841508de))) (q (q (w 0x1f2443f888100be 0x5bc3aa812b10e2 0x210407687790f36 0x1184092821c80bf) (w 0x10041ff831712da 0x15d435686bb0472 0xa0c06d85710bd2 0x214c4318803036e)) (q (w 0x124444c80cb0656 0x105423789170786 0x220426a84d316f6 0x21c43e4882f10fe) (w 0x3b43cd87790256 0x11fc2ac836a8137 0xbec1dd806306a6 0x29c34f860d0c8e)))))) (q (q (q (q (q (w 0xffc3818705062e 0x149c11c85990802 0x1cbc2ba86ad0a52 0x36c2b885e9094e) (w 0x214c40181b70506 0x111421988990196 0xf3c24b84d1082a 0x220404d8387165a)) (q (w 0x21c43e4882f10fe 0x1e6c0b787550256 0x17c44d877901da 0x316444d405f9082) (w 0x220430386031132 0x1d5402f812b10e2 0x1de4076879b02de 0x45c07380ba80bf))) (q (q (w 0x43c24e8a7080c7 0x321c2d582eb14ba 0x26e50c864d041a 0x17bc053c4a70e3d) (w 0x9a4140864503d2 0x8443f482010336 0x199430e82b1055e 0x200c06887c910fe)) (q (w 0x181c02180e9036e 0x14e402f87eb1136 0x1e6c43184810af2 0x15c096805d027e) (w 0x177c40d809b023a 0xbc40db82bf1102 0x4ac43887d70982 0x1fac44d860701d2)))) (q (q (q (w 0x49c269409b80be 0x153425383870e3e 0x226c04d88930a4a 0x1f5c26082f1057e) (w 0x3a40db812b10e2 0x1fa204dc60700be 0x226404d82df17ae 0x38c3eb84c105e2)) (q (w 0x254031409b80be 0x13542d5896302aa 0x38c04d844d09a2 0x17c3eb84c105e2) (w 0x258a031c12b10e2 0x134426a85ab0126 0x44c0128b0c812b 0x44a04dca0b04a2))) (q (q (w 0x26c0c781c712ba 0x59c04a844b088e 0x1304178806302d6 0x17c09588710fae) (w 0x18e483800c80bf 0x118c04ac6f50701 0x162449389f68137 0x24ac2bd40ed8d9a)) (q (w 0x16244fb41059792 0x48e1d784aa821f 0x296a093c3af08c5 0x27d4268412b83a6) (w 0x556100809c828f 0xac20b0c6bb1709 0x2dca0ebc1eb03d2 0x7a618489eb0686))))) (q (q (q (q (w 0x11720f5c49b09a5 0x1aac148420d88de 0x9d40cd80d10a0a 0x134a10ec247186e) (w 0x127c2684247965a 0x9d60448a7e84e3 0x1712067c0cf0229 0x11c306429f8676)) (q (w 0xb361d7845e855f 0x100a19dc0711365 0x129c376436b875e 0x180c422438b8ad2) (w 0xe7635684028733 0xe02053c0a70bd5 0x26142c143f1896a 0x1daa25ac3af091b))) (q (q (w 0x2722acc16f160a 0x166601a856f840e 0x5cc3c68b4b1589 0x2b4c4248c950e92) (w 0x246c16a822e8bdf 0x23f402b80591806 0x1e3449e8b930bde 0x212464a874902e6)) (q (w 0x54458d405995a6 0x4bc012891b1252 0x164073816702d6 0x21240b98c950f1a) (w 0x1f6a02ccad30e92 0x268c5c845ef97ca 0x181c0654647825e 0x246c355c9bb10aa)))) (q (q (q (w 0x1dac0b7878d0c8e 0x1b3656987490bde 0x1b345d3828f0669 0x191c48d8bbd02d6) (w 0x17bc3b5816f0f1a 0xcd656987490012 0x172c266823114f9 0x15c02980cb1292)) (q (w 0x215c47e86030cce 0x5bc3c682e50752 0x1d2442689610ed6 0x71c19a805915a6) (w 0x18a0e3c28f0392 0x5bc3b589070442 0x71c5d3894f0f1a 0x1aac02c8ad30e92))) (q (q (w 0x4bc059816680b3 0x1dac63f816f0f1a 0x1d24426829d052e 0x71402c891b15a6) (w 0x4f4117406385e2 0x246c19a893f11fa 0x1644268a1718fe 0x18e03182f1038a)) (q (w 0x4cc0b380c90201 0x18c14a85590f1a 0xcd4569874905e2 0xa8449a80591236) (w 0x31ba02cc0591236 0xcf40674063811e 0x92c57540b385fe 0x4ce14b85a0819f))))))) (q (q (q (q (q (q (w 0x29a0e3c6e90be1 0x32ba053c54d0c06 0x23c448b422f834a 0x34435b424b97de) (w 0xcd6090891a851f 0x20ca1d4c5df1235 0x17543a488570d72 0xea419a8851040e)) (q (w 0x17a219ac7db1236 0x11d411343a98d36 0xebc1a88462899b 0x15663fb87f31002) (w 0x168601a81210fdd 0x17be20b841d0d01 0x31fa323c3a90da1 0x89a355c2f1038a))) (q (q (w 0x17a2366c605090e 0x1c6618a86f58e66 0x197a399c07f136d 0x2b2422f47498b12) (w 0x1e3661880ca8ed7 0x1e62006c2210019 0x151a3d8c8970902 0x1aa404e41c7838e)) (q (w 0x1eee13d89d88a8f 0x26ea15ac2150569 0x186c3c141bf837e 0x186e21280db0802) (w 0x282a3dfc1af1035 0x1f5617881c5049e 0x149208cc05b0231 0xb4c41947d7871e)))) (q (q (q (w 0x20d4420883f107a 0x1f864b7886c8fb7 0x1f9e4fd8aa51881 0x21821b5c31506d5) (w 0x10ec2e447f5978e 0x168e22285a2901b 0x1f7a413cc5f0159 0x162462d47df982e)) (q (w 0x212654b89209057 0x212426c3930705 0x36c20040858666 0x48242ac4210667) (w 0xb5c0df488984ae 0xae43c641bf9376 0x4e459581a90402 0x2ae401a880b0bf6))) (q (q (w 0x1eba0d4c16d0fb2 0x202c0d4807f0296 0x251c55c87d9006a 0x52e01a880b0fb2) (w 0x250401a896b1015 0x52c07c80f30f5e 0x210a0d4c7d91572 0xae620a84250b92)) (q (w 0x147414380cf0971 0xae45a2821d0d4e 0xb641d782530902 0x7cc26c8835115e) (w 0xaf4422883f0bc2 0x9bc13685d50bbe 0x210441e81a90346 0x4f40ec85db12ca))))) (q (q (q (q (w 0x3a43d787691282 0x52c06880f901e6 0x2ae440580391066 0xe62fd80350fb2) (w 0x14ea074c5d710dd 0xa2c12a40f98c0e 0x68e301889a8297 0x132a0d4c41f098d)) (q (w 0x4f4111421d883e 0x95656b80388447 0xe2087c601021d 0x2fec01c426d8dca) (w 0xa1e311803884df 0x1912076c60101d9 0xa0c30d428b82f2 0x2ce1a080b28573))) (q (q (w 0x1c8216bc3991941 0x181439842d98c06 0x29617b80a48973 0x6c218ec2f70639) (w 0xc00041b18c06 0xe3a082208003 0x1d22263c6070e39 0x182c013461b8c02)) (q (w 0x60028000804f 0x1aaa002c13102cd 0x4943c846239726 0x11fc23d867e8c8b) (w 0xe0c66e884688f7 0x25423043f187e2 0x33602980cc812b 0x1e72006c5d50019)))) (q (q (q (w 0x181c40e447f8c0e 0x1b9610284088d4f 0x80c204471d801a 0x32dc38e80f90e43) (w 0x3600680cb0442 0x2ec41f683ef04e5 0x32e00682930b5e 0x1c8a139c6030f3d)) (q (w 0x32c0a582530386 0x344dd829303e6 0x3600681bf0dca 0x204442c80bd01d1) (w 0x338a065c97310ea 0x177408c40e98752 0x11d43b6411996b2 0x132c2648421193e))) (q (q (w 0x244d9414b87e6 0x70e25b85bc837f 0x219a149c2830ae9 0x2f3c05643ed9892) (w 0x11d442240ad8702 0xc541fe44b7906a 0x13c1be83568997 0x26b404f802106c2)) (q (w 0x1bec1ff845d08be 0x11d41d789250d66 0x7ec5be4357883e 0x226a0fdc4270856) (w 0x66c0aa43618a96 0xdf6290831c82ab 0xcd201ec03d0151 0x36c3ba40a9801a)))))) (q (q (q (q (q (w 0x152e26583ff0ffe 0x272372c3a307fd 0x940b546fb9652 0x4fc0c5471d81ce) (w 0x1c8e0b5816901ce 0x1cc64a4839f0fcd 0x2a9462789eb170d 0x133e10a84ce8e83)) (q (w 0xa6452e803d122d 0x125c24f818f0322 0xcfc29a403d8936 0x174454c855c8e93) (w 0x16fc17785f68f1b 0x16fc2d18c448b7f 0x14be29784f5122e 0x1c822d1c67910a5))) (q (q (w 0x12445b045bf8baa 0xac2688195122e 0xe023ecc4d10922 0x136454e47e786a2) (w 0x1e5448b48a3862a 0xb9450b48a7893e 0xd7c17d48b1801a 0x20d425a88409167)) (q (w 0x228c42f44b59066 0x20ce4328861108e 0x1352423c9eb15b1 0x48245acc2b1846) (w 0x1a428148b7801a 0x2d144aa83ac80d3 0x2c1a748b9875e 0x22ee06d8718869f)))) (q (q (q (w 0x14120f0c29703c1 0x103a282c1bb0372 0x205a1dfc3bf086e 0x134a21bc81909b2) (w 0x1fc04e48bd93f6 0x230647889f4917f 0x230e0068a4f0ec5 0x29920e6c1cd068d)) (q (w 0x11d430443478b12 0xe440ba8632918b 0x4c44d1860e918f 0x21fc046884a9193) (w 0x23627884eb10b6 0x1d2c3ab882b0eb1 0x223c10e886c89d7 0x23c40a3421d909e))) (q (q (w 0x20ae0d68af0828f 0x72e28981cb06b1 0xd6601a88b70f0d 0x1b0426285610c35) (w 0xb1c3c3484b894e 0x17ac11d861514e6 0x1dfc3c9808b0ac2 0x16322b0c1bb04f6)) (q (w 0x155c47c8235846a 0x2b0c2b085670a9a 0x16d40dd852715b6 0x1e243bf87930c9e) (w 0x1c3437684830b12 0x160437f84a70e3e 0x2bd43c245618c0e 0x159c2ab884f801a))))) (q (q (q (q (w 0x158421584bd15b6 0x1dfc3c984a70dda 0x213a2b0c6070f12 0x1dfc3c98787058e) (w 0x233628b879c909f 0x1bfc5a8852509b5 0x129c38686410b02 0x2b0c49c86d30d3e)) (q (w 0x233420f842b097a 0x302424184850ac2 0x179430387890f26 0x12163c8879d0b12) (w 0x14a447c82370b19 0x162430385b70c82 0xa8416744bd8aae 0x19c425e823b109e))) (q (q (w 0x155c2aa86810cfe 0x1604331861b0dfe 0x181c3c4877f0f26 0x1c34150c58905b2) (w 0x181c213842b094e 0xb3e24287910f3a 0xb3c253884b166d 0x16243038791090a)) (q (w 0x17743c742cf8f3a 0x136c31f83ab090b 0x155c47c86150daa 0x1e4c331861b0476) (w 0x1e6430387890efe 0x16d40dd858905b2 0x162432786070b72 0x12f4253870c897b)))) (q (q (q (w 0x15a225ec79d0c0e 0x158630385270662 0x184c32d8b2509b5 0x1e4c26a83871662) (w 0x18fc11b86070efe 0x158415083d1091a 0x186c376870d0aae 0x12f420a84a70cc6)) (q (w 0x1e742c4860705b2 0x11e42424237859e 0x1dfc2a688f90f32 0x16d413e85670f12) (w 0x134c20a83870a2e 0x1c34376846f09a2 0x1e142c48607094e 0x1e7411b82cf001a))) (q (q (w 0x3ec07a868e846f 0xe1c54a88268543 0x1f8c0ba8014859f 0x4a1e8c0f501f6) (w 0x18fa242c2dd05c2 0x294c369858f09b6 0xd4e1a983510c22 0xc40ec8a850b39)) (q (w 0x2442018c51b0402 0x7660b4864d00fe 0x1aa225ec9310af5 0x39c0334561801a) (w 0x36c1b4406780fe 0x192a1b4c1710842 0x15842fd821f02e6 0x19dc0b1421f806a))))))))) (q (q (q (q (q (q (q (q (w 0x344103874502e6 0x58e01a8561043e 0x6cc1788c711229 0x1d943d58163082a) (w 0x1fbc40d83af06d2 0x12ec00685e5006a 0x4841f9814508ea 0x30620b1c00d0bae)) (q (w 0x20743f787a10506 0x1054619421f806a 0xafc12887450bfe 0xbc448a80eb080a) (w 0xb6c0a2800d043e 0x206c40e85890bca 0x1054334421f806a 0x1d142e4851d02e6))) (q (q (w 0x24541038253019e 0x158401a821f05e2 0x175c2f282db028a 0x340b18335116e) (w 0x2d1438089ac819f 0x58e1d7825d04b2 0x1c3438b835700f1 0x16240b185b911a6)) (q (w 0x12ec2fd881d0366 0x1fbc3d4833508ea 0x255a03cc035001a 0x2e8c0c981638406) (w 0x158401a881b00f2 0x2d240b140798bca 0x175c03c41639746 0xd445b8787102e)))) (q (q (q (w 0x2f7203cc0cf0a72 0x2f7c096816b01f6 0x22dc3c3857f03b2 0x3401a80cf00f2) (w 0x77448840798ac2 0xd45ef89b71716 0x19dc1da40cf801a 0x1acc2fe8383061e)) (q (w 0x5cc26486c112a2 0x204c3d484750bf6 0x87e01c8391006a 0x206c10f857f0f0d) (w 0x1c403d8745069e 0xd406780f50f9a 0x33e03c84fb0ac2 0x248c52980df0805))) (q (q (w 0x41434b8417083a 0xe418a82551792 0x12c45294105875e 0x25444a986c108ba) (w 0x12c210fc4750d2a 0xd2c52985ef097a 0xe418a821f06fe 0x24c4262421f875e)) (q (w 0x1c10f841d0af6 0xe44082807500e6 0x1e23a80390bf6 0x1ea403c85610c96) (w 0xd43f788091026 0x26400680cf066a 0x307c06d8aaa820b 0x87e2fd80350eca))))) (q (q (q (q (w 0x13744a880190da9 0x13141318aab0d82 0x95601c83150bf6 0x41601a810515ed) (w 0x19c08d81cd0b99 0xc445d1825104a6 0x205420a81b305e2 0x3740038254839b)) (q (w 0x87c3d581cd1556 0x17ec22b80830722 0x1ea423a84bb0a72 0xd43f788091026) (w 0x1e40678335062a 0x340828bdf0072 0x158401a864b0ac2 0x2efa003c00d0242))) (q (q (w 0x341788b0505b6 0x1c2c477881c80f3 0x47400683350202 0x4b4571803f0f0e) (w 0xafc10381dd14c6 0xc440b5807904a2 0x20440b488db1222 0x115c00388b7102a)) (q (w 0x20e2b080350bca 0x1c9c1d588f91939 0x162433787071562 0xd440487a90bf6) (w 0x2072067c0390726 0x94c04180cf101a 0x8cc03c82bf130e 0x332c10383110e8a)))) (q (q (q (w 0x2054488812d0f0e 0x47410188db02d6 0x20442eb881b02d2 0x158400388b7006a) (w 0x3b203cc5e508ae 0x2b443b2881d04f6 0x1945f283351746 0x206c03c89b717aa)) (q (w 0x5a440a800d0bae 0x158445b816b01a2 0x2f2a03cc03508ae 0x9143b240838d26) (w 0x1fbc16d87ab066a 0xd400685d71036 0x38c66140ed916e 0x33c08e816701ea))) (q (q (w 0x8cc3c38ccb15c6 0x80c15f8957090a 0x207407682f1040a 0x175c40d8745102a) (w 0x1e403d800d17be 0x1c45b80351022 0x33e2f284570ac2 0x248c21d86170669)) (q (w 0x147420a8bcb0de2 0x23bc3b285c70b92 0xbc401f825104a6 0x255c5d1829715c6) (w 0x1fbc22b82050406 0x1ec3a2807f001a 0x1e42eb80cf1036 0xd400388b71022)))))) (q (q (q (q (q (w 0x158401c85e50bf6 0xa5c1018bd8800f 0x1e62b0800d0536 0x2f62067c2030ac1) (w 0x41600680ed840a 0x81c15f872d0e89 0x4145d18ccb05e2 0xe422b8079019e)) (q (w 0xd400388190ac2 0x332c2d68460819f 0x1c437686b315a2 0x1d141c9826f13b6) (w 0x814101820712ae 0x20641a8856108ae 0x41601c8035000e 0x236c10081ad0201))) (q (q (w 0x9b403881cf02d6 0x205c103874504de 0x1d9406d854d050e 0xb6c3d58335198a) (w 0x33c40e810504f6 0x3401a87ef1032 0x112003c0070ac2 0x4840034045806e)) (q (w 0x5fc41b40cf801a 0x1814266410590de 0x3ec09e8684839b 0x1f9a0eec16b02d2) (w 0x68c2f4869b0a1a 0x21042f085d510c6 0x1c403b85df1126 0x340db868303ba)))) (q (q (q (w 0x2e14153879a80ef 0x11bc24e835f0dbe 0x134c55b888d03d2 0xc3418a831709aa) (w 0x1aec3f38385070e 0x21041a885e90d36 0x218c440887f0f92 0x17540d1889309be)) (q (w 0x1c400681b70bbe 0x5fa03bc07710a6 0x5fe43181a306c2 0x33c23c83a50dbd) (w 0x76e0d681da83bb 0x1a120dbc00d036d 0xaf20f4c07f00fa 0x1aaa10fc2d50c46))) (q (q (w 0x9340ab424597da 0x95622685aa82af 0x2f9434587eb07a5 0x11dc28742598fd2) (w 0x4bc0a0879b10c6 0x31340b4860b036e 0x1fa403f80fb10a6 0x9763f584bb00be)) (q (w 0x21044638b290ea9 0x4e407a8853189a 0x1fac3bc825d0d0a 0x182c25d87e9036e) (w 0x98e09e837884bb 0x1dc0b4425d84ba 0x97443880b10bc2 0x68a03bc2630d0a))))) (q (q (q (q (w 0x5fc420425d8baa 0x5a42ea811d0282 0xa444981b71722 0x1f9a03bc0770bbe) (w 0xa0c134417f80e2 0x9b6214829284c7 0x218c1b083a50955 0x23d4391825910a6)) (q (w 0x5a408e826d0ef2 0x149c47c831911b6 0x2f2c11985670a52 0x1f245e883110726) (w 0x226c3f48881105e 0x18640068803036e 0x1dc40d889b0dae 0x9be006880284db))) (q (q (w 0xeec153c6750ca1 0xffc2c981a112da 0xc3418b826914a2 0xa0c2128ce313ee) (w 0x214c42683811006 0x143404c80f30ef2 0x7a43f580f50eaa 0x9b4038807b00fa)) (q (w 0x1c3435686651082 0x17a42bc89050c62 0x1f2444d86d7094e 0x17c3f481b710fe) (w 0x226403b881b01a2 0x2652136c5d101e7 0xd541a6810b07ba 0x10944fb830d062e)))) (q (q (q (w 0x1434429884d0702 0x1a6c03d80f50eaa 0x1efc2f486310e1a 0x1f24038826d1126) (w 0x1fa40db887f105e 0xa0c03b80d100be 0x26442088990ef2 0x19942bc426d91b2)) (q (w 0x68215ec607036e 0x1fa20d0c3bb054e 0x174c07941bf837e 0xa92153c8990c0e) (w 0x1b7a16ac51d0a26 0xbec1dc802306ce 0xf64217869f0c1a 0x16ec2db87030e0a))) (q (q (w 0x10c1f982d5185e 0x224c0df86850202 0x21fc41787c909be 0x1de444c8607036e) (w 0x17443f481e90336 0x129c2f4870d0d36 0x84c10882a710c6 0x179415e826904ce)) (q (w 0x6dc42080f304da 0x181c03b881b01a2 0x22643bc828304ae 0x1de1c786cc8047) (w 0x1bba0dfc4250665 0x5aa12bc5e50346 0x1fa4064802303d2 0xa5c011c00d1006))))))) (q (q (q (q (q (q (w 0x80c10284c11416 0xb2417882070f36 0x7a63f48257057e 0x2f4212bc2a50ad1) (w 0x23e2136c7e90736 0x282c2b485670466 0x20bc3e48203040a 0xf5c25386ed0fd2)) (q (w 0x182c0db8633044e 0x1b8c40d42a780be 0x174c2ea879b10c6 0x80c1028a0b1726) (w 0x10b43bc82a71136 0x6dc31987e91132 0x172a153c05f0c16 0x15a414b82bd8a3a))) (q (q (w 0x1fa410182051416 0x18cc20a84a70dda 0xa9c02f860b036e 0x27ec02a405f84da) (w 0xbc41268533108e 0x80c1028a0b05ba 0x21c43f488810e82 0x1562ee885300be)) (q (w 0x182136c3a1189d 0x18d431e85290002 0x14342c084a71622 0x6dc43f882f0f92) (w 0x226400688030506 0x105421e843b0ef2 0x2f44136835f143e 0x17c4388881040e)))) (q (q (q (w 0xb2457188530fd2 0x1543cd8361024a 0x17c43885dd10c6 0x640d81a31136) (w 0x224c29282070a19 0x1fa40db800100ab 0x1ae442040019136 0x6dc2ef805480c3)) (q (w 0x6000889b0fd2 0x2b643c6852f0a6d 0x114202ac5d30fb2 0x5aa02ac0550876) (w 0x7fc48b84d1147a 0x15428885130642 0x42e884df045e 0x1fa402f88711102))) (q (q (w 0xe9447c400190a6 0x12ac37985ed0472 0x47458882c90e36 0x59c286879b06c2) (w 0x19ac49986b704b2 0x226c0798583094e 0x22642e884530c0e 0x1fa40db882f0f92)) (q (w 0x218c18182fd1036 0x105400083f30bba 0xe041c388bc80ab 0x7a4230804906c2) (w 0xec45298a5b0252 0xffc18b830d074a 0x21fc3e480db0dea 0x218c02f88711102))))) (q (q (q (q (w 0x24142c089231136 0x6dc2c189530be2 0x2104000826f0346 0x1542e8844d0ef2) (w 0xd7c17e881b082a 0x12602f88710bba 0x12402f8a1f10e1 0xa5c1018a0a8093)) (q (w 0x27b452c84d1168e 0x17c43888810ba2 0x2b8a02ac0490fd2 0x21c41d080238046) (w 0x1304505820700be 0x1243f481c50406 0x21c426a845700aa 0x8c461640f380be))) (q (q (w 0x80c1028a0b05ba 0x135407982f1040e 0x115c02f88710fd2 0xb745718cc281e7) (w 0x81c10182051416 0x297422b87e905e2 0x7a602f88711102 0x282c10380231985)) (q (w 0x63422b87e9038a 0x15400083f303d2 0x12444080f314ba 0x8e006805f10e2) (w 0x14a41ff81a104d1 0x19942c983170426 0x1bd4291872f0d5a 0xa0c2f485790aea)))) (q (q (q (w 0x29743bc884101b6 0x21c40db8881082a 0x181c00084fb00be 0x165447c8bca81e7) (w 0x24cc2f686f30b26 0xb2436b85830c32 0x21041cf879b0eaa 0x135423789f50926)) (q (w 0x8c43180f309a2 0x20bc3e4800d1006 0x17c43881b71102 0x226430380491036) (w 0x177c2e8889b00aa 0xb7c030889a8047 0x8c44981b705e2 0x8141018a0b17a2))) (q (q (w 0x15613d80498fd2 0xc2c33289d10a29 0x109430386f50af2 0x1de444c88b501b6) (w 0x15402484c1052e 0x81410188031416 0x17c43881b7001a 0x8c26f80010fd2)) (q (w 0x245c3ea85f68003 0x282c292889b05be 0x220427382050406 0x17c43887e9036e) (w 0x2102011c3871126 0x21c2024c8531176 0x276a02ac05f09aa 0x129c37682070a1a)))))) (q (q (q (q (q (w 0x220448b889b0346 0x17c43887e9036e 0x17c43884d31126 0x2d3426340238046) (w 0x17c43881b70506 0x1de444c8001111a 0x21c401182fd19b6 0x152030c88100be)) (q (w 0x8c17e806113da 0x156440805f10e2 0xe1c31c8b750549 0x224c000889b00aa) (w 0x168a02ac1b70046 0x444688630da2 0xbfc4498a2f00c3 0x1540db85e90d36))) (q (q (w 0x210419b833d070e 0x15602f88710046 0x135462784150091 0x1de4000888d036e) (w 0x17c43882fd19b6 0x12601180551102 0x22045bd86071131 0x15602f88710346)) (q (w 0x9745c281251035 0x218c030869512a6 0x11bc24f84910f36 0xcf419b8841145a) (w 0x1240d18055070e 0x21c4449802305fe 0x17440d1402380be 0x25b408e84aa8093)))) (q (q (q (w 0x1c403a837f02d2 0x17a418a80e90d36 0x21fc3e488630b46 0xbfc000888d036e) (w 0xcf41c385dd0656 0xe7c3aa8841066e 0x21c4516846f0092 0x131a011c02300be)) (q (w 0x13543bc84150506 0x8c061889919b6 0x21c40db888105fa 0x8e000888d00be) (w 0x1bb402f80e510e1 0x147c26384a7082a 0x444681b70c0e 0x186428682568093))) (q (q (w 0x206c303889b0dae 0x80c5058cd505be 0x9ec103820505e2 0x1242d780010fd2) (w 0x14d43158a0a8093 0x43f482050406 0x9bc02488990046 0x8e041884c8003)) (q (w 0x1db2024c0cd02d1 0x193c06780558bba 0x42e8877d0b12 0x1dd420a85d70ef6) (w 0x19fc11a405f8876 0x17ac23c855711f2 0x1d9c3ae8b210bda 0x129c38f85890ee2))))) (q (q (q (q (w 0x6ec30385810dfe 0x1c342da80550a4e 0x42c48517094e 0x1dcc4f5835f082a) (w 0x181c02f84fb0a72 0x1562eb843b0ef6 0x15602a85d10ef9 0x15401a85df0ec9)) (q (w 0x1df4067876c80ab 0xd43b285d50bc2 0x28f456a869880bf 0x16d428e85110616) (w 0x18041a884a70e1a 0x137c3be876d0b12 0x176c2ea85e10002 0x1ddc21d877b082a))) (q (q (w 0x18602f876900aa 0x162403ac5d90001 0x17c21d877b014e 0x1cea041c0550eee) (w 0xb243ad87410d72 0x1543bb87690106 0x1dcc030876500be 0x20c2e9877c8107)) (q (w 0xc2c48286488107 0x181c1c988cb0be2 0x334123873a819b 0x1dec21985cf09be) (w 0x20c3b6805f0876 0x245c02a87770ed2 0x198a072c4390ee6 0x137c06640f38592)))) (q (q (q (w 0x33437483c68343 0x1d0439d86010be2 0x18042a685f90eb6 0x1db41a880e50efa) (w 0x1dcc03087650106 0x1ddc21d877b0872 0x18602f876900aa 0x2912041c589014d)) (q (w 0xe4c39d85d90056 0x1ddc3b989eb0c72 0x1dec28f80550ed2 0x29e03087750876) (w 0x17c05385cf0ef9 0x16242ea877c814f 0x1dec20a805f0c9e 0x1dd405380010876))) (q (q (w 0x7442a140cd80c2 0xc3c34086150aa2 0x14142c586e9153a 0x193c2f886db047e) (w 0x1d9401a85810e5e 0x29c00084d9019a 0x1d9c3ae86070a3e 0x27ac1af84150ee2)) (q (w 0x1da402a87770ee6 0x10ec3bd80610eea 0x1862ed800080ab 0x1342053c5d70001) (w 0xea432440cd80aa 0x68e3f186b681cb 0x1d820dbc91913e9 0x136415441e98c9a)))))))) (q (q (q (q (q (w 0x8d62ef87768463 0x1df4000858905b2 0x1344237805f0bb6 0x8e62ea80550ef6) (w 0x208a0dbc1b70055 0x2d1c25782970412 0x135450f81ef036e 0x175411c80550ee6)) (q (w 0x134211cc05509a2 0x1543b9823f836e 0x12bc3c083a0848f 0x494389425786e2) (w 0x1db43be86030592 0x1d044fa89170eb6 0x406682570112 0x1d8c02a8773048e))) (q (q (w 0x135411c8765001a 0xb2433640cd80aa 0x133c3be42478c06 0x13444fa89170eda) (w 0x1dcc17f89c70eb6 0x1d94006876300aa 0x966066877b0472 0xcfc4738ba50a31)) (q (w 0x287c1d0425d866e 0x199412c8b2d04ba 0x1dcc00082150af2 0x8e43b2805f00aa) (w 0x1d8c066877b0c0e 0x1543b9823f001a 0x6bc3768568847f 0xe1c28f82390eca)))) (q (q (q (w 0x1dec303823f0eea 0x15602a84d5019a 0x198c389845b0919 0x68a066c589042a) (w 0x16c20d1c7610d16 0x130c25f842711f2 0x1b042c485170b6e 0x1814253871f0e1a)) (q (w 0x4c40f4875e8473 0x1d7a0f4c8c9131e 0x26a405b852b131e 0x1d820f4c76f03d2) (w 0x342a3423f840e 0x1db4212886484b3 0x9762008403075e 0x5a45df80290101))) (q (q (w 0x1d62014c00d02ce 0x180c403426d8c06 0x180c443426f801a 0x343038804854b) (w 0xb562e78000854f 0x2622187c60307d9 0x65407c43338c16 0x3e21a5c1970322)) (q (w 0x1ce21a7c2e305be 0xd5e0cb8191032a 0xd8646d814302d1 0x219a1b4c603103d) (w 0x181c3bd43798c06 0xa6c14b8332873f 0xca61a883288537 0x36c0b38cb90669))))) (q (q (q (q (w 0x1af4332878301a2 0x11fc092832908c2 0x2cbc237849b093e 0x34178827b049e) (w 0x32141cf834b054e 0x2564101820501f2 0x174419685d50d4e 0x174c1e085cf0002)) (q (w 0xcd207cc5fb013a 0xa9e20a843b168a 0x31ca194c2970b49 0x3e4102832904e2) (w 0x272196c5fb013a 0xbc21a5c5fb0406 0xa6e07c834b0536 0x323423788b9114d))) (q (q (w 0xcd42e98b2f01b6 0x105421d84490b82 0x2a5c48b439f95d2 0x49435a833516ba) (w 0x13542378491191a 0x255c1cf832d09a2 0x441185d515d2 0xbc42e7827b052e)) (q (w 0x3414d8a4f0696 0x3e42fd809d040a 0x10ec2ce874881f3 0x134c2e383ef17aa) (w 0x17d42f9897109a2 0xccc641834f05de 0xb8c2fd809d040a 0x88407cc0f905be)))) (q (q (q (w 0x9445f280ba8443 0x126439c844d149e 0xa741028203040e 0x88407c85fb013a) (w 0x94c2e482208537 0xe4c13642e385e2 0x3e42fd809d040e 0x189c02281bc85df)) (q (w 0x120434e82f70f9e 0x3e404a83810136 0x2734000409582de 0x1abc5ac84e10c3a) (w 0x134c1ff897514be 0xd5c137846f08b2 0x10ec19a8445082a 0x3411080f90932))) (q (q (w 0x22e4053409b8692 0x49404a830f0136 0x36c20a82a508ae 0x88424c843b066a) (w 0x25607c826f001a 0x59c1b680b508d9 0xde44fa813b09a6 0xe6404c82ef012a)) (q (w 0x81c13680711802 0xafc56882730466 0x27b417882d106d2 0xc171844906ae) (w 0x126410282030e72 0x88407c85fb013a 0x12b 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1982578),(1,138550881648769),(2,14698127510),(3,102262970736703),(6,183),(8,8486484144393913065499),(9,1026919682631073939),(10,657604719695413264),(12,8296332496021207130562548075782162),(17,4722834900666298802190),(19,436897547668668448),(20,963865988104913040),(21,133605495619799),(22,118761685377159),(24,69823804853335500283633806),(25,118761685573767),(26,516155),(28,639039),(29,1135030266232520905),(30,1139534415615303833),(32,9298140883638609731611),(34,82209907568648541834452999),(36,56826155056903920744022155),(37,13208386729564038815782),(40,114852565094406981922807837),(42,123709487775768),(44,14362001441),(47,10201063448),(48,1532018),(49,564566249851293671611146838159),(50,981886983818403975),(51,8043618181885793083527),(52,59485062437019639940397353020015870024),(55,62871669594184056575180936),(58,1794162),(59,4612122911026113151005),(60,136901681422399),(65,4612231017211399487548),(66,297137347494756763937762803746),(67,19084608424911073897227272737965378333444705984738815713230877),(68,123709555286161),(69,702640713217220636),(70,1666464917665529957),(72,100065290084406),(73,114910240563337),(74,93468085985305),(75,15237492540627860717647),(78,1425470),(82,2028471242300489109506482273075206),(83,1925234),(84,1753174),(86,12323433926724650876942),(89,63173790476715710720688274),(91,14698029195),(93,557138306461838821665126088838),(94,4612167954171158978619),(95,123709823836313),(97,1121521666642018508),(100,99516339609744),(101,623995230308496479277219053647),(102,2596457950851484363675113655590967),(103,8389353535),(108,7708172398800220013494626989596701),(114,38689574240771459292643390),(116,38689426648803920209649678),(118,6863008549519926591551),(119,1040450275608043655),(120,9335169527060628930717),(121,37783396492987538264776733),(123,104576031414278396255363101),(124,2072705),(126,436899747295903776),(127,11437814574651831443511),(130,579423642954255266904088756250),(132,8412728729038313152669),(135,113643639274792352479641625),(140,8707921675161204768911),(143,12322888965331752706062),(144,12550848575),(145,38689869393186286123597850),(147,12765664862997775466522),(149,145657470238023674397888280710453490106374),(153,136905507012789),(154,810742502202146832),(155,8117553796212875042955),(163,8412728727938733908113),(164,194072191787088),(165,7140032168157253376597763792961568),(167,563008783468068924),(170,93468018327591),(171,6936809037162194616460),(176,15827788350986566361114),(177,75264155684688502050758714),(189,1121530463070650568),(191,12323069114814674108495),(192,94018043199622),(193,98416089710726),(194,124804368777350),(195,14905419600110310195234),(196,92918531571846),(197,99515601338502),(198,1116994424628682904),(201,1135044011537260713),(204,194621209362531),(208,2765621836833581415871403100440816950274670609),(209,968360241749172248),(211,12550791307),(212,106390195037559124419862560),(213,37782879880570134352855066),(215,27717009467),(216,226507784806480),(217,9150593984536695742522),(218,1035927981128999046),(219,8966144564247773503697),(223,12618117929805699014681),(225,74959009202819501327368224),(227,4722848421910810181674),(229,1117019716349010086),(230,4612122917624391122976),(234,32342344752912630836101149),(235,1414190210337841178),(236,837765748294303802),(237,127005338452103),(238,38690238395621754725376079),(239,12483674283),(240,16711639221),(241,1053944578930204810),(243,9150404784419448447030),(244,8265127751547974066200),(245,139103322112205),(246,129204831092790),(247,16711876777),(251,130303806210192),(253,4237311749011205331784642703592996993310720034),(262,1558366973212639306),(263,12322906979730530623558),(268,7140032177226632102037444595818528),(269,11289920813158069854226),(270,7140022268266373270872677690245152),(271,8412557568608946045081),(272,2031745),(273,102814740168732),(274,8412557566959477219471),(275,4722803382616404246560),(276,55616786497414924738887814),(277,119853277724753),(278,837769598330101906),(279,127008761045161),(280,109412398879115155631464527),(282,102814538612760),(283,9150287690829002162204),(284,20771641890456880288255872614944489505),(286,118211593576471),(287,10201735192),(289,124806315090073),(290,136904500019371),(291,562982392370012186),(292,1135043461781430389),(293,1139536065151049873),(298,136904298537113),(299,75264561508573768171790480),(300,174),(302,846825948315481241548315213846),(305,93696215411453014768295958),(306,1026944424595751069),(312,139103322177693),(314,1139536065151565969),(316,9150292205975515480184),(323,36573806468986316895223830),(324,13909362977973501091862),(325,32040223802813787805122570),(326,16980050101),(327,11745239063),(328,103372086837060417840930838),(329,38690090862199910749888537),(333,1253505),(335,9187577553474769576146),(336,1117010915222438008),(337,76171477310752275358351477),(339,846826250805483333048840445974),(340,13356005718149586182223),(341,136904768422005),(342,1414163272303001642),(343,117570471080877648846643206),(344,1414163272302936090),(345,1117021365884239977),(346,4722884429266077171738),(347,1008927827197239452),(348,36574249186331140179812377),(349,15504023766),(350,136903694680169),(358,12765664863547799822362),(359,1121517267923894353),(361,111829881547431942942285874),(362,2072690),(363,14020660531774391697468),(364,563013732277125182),(365,14429921343),(369,118759605313665),(371,316947410474810426097557692478),(372,9335151509361906786461),(374,8412526041763293757582),(381,14794739153262386675778),(392,125356406595726),(396,309521584144417456451582492706),(397,124806650757288),(398,2332724718724998253256490438705158),(399,827042477460455760500823244872),(401,963870386017124486),(402,1040455773166362759),(404,139104932790453),(407,1135033558256771143),(410,14362787926),(412,8412710711340798935190),(413,8633913992245169700879),(419,916113412467674390415538610231),(425,784731263533804765715296900280098699970176498154965450758),(427,16913309825),(428,10469498908),(429,9150625516330956480680),(432,981886983818297482),(433,1630361895557636173),(434,126455918223462),(435,1504253408134668358),(437,103367400792108542871592982),(446,19109782347462423546772752689759600646),(447,1504246261309063238),(448,1504246261309063182),(449,1504246261309030414),(450,1504245711217672206),(452,13577366647034503503951),(453,70375724154942),(454,819741454247182390),(462,1932092074401251350),(463,23112771389362308808458268888156857871879830462489),(470,12765561280206010277917),(475,12470404365078758055954),(479,1094492921246458006),(481,9335079445721964552407),(484,14497276039),(488,7932780074412939157537),(495,136904567431383),(496,14020579407059326042190),(497,15100256345),(502,9298212975317508284491),(503,1026919682631073959),(504,827014676889565655717609332750),(510,1540279456911474758),(511,1540279456911474710),(512,1540279456911376406),(513,1540278906820018198),(514,118209245290641),(516,1523886),(518,100067638911030),(538,1121521666105204940),(539,8634112156672665083962),(554,118210050629785),(558,1558296054712647754),(559,1558296054712647706),(560,1558296054712582170),(561,1558295504352788506),(562,13356577745121250492458),(563,1089990971020664967),(565,1504255607157866510),(573,122407429003680743806222365),(582,4722888963653842223154),(588,16913268865),(594,74961887327270804304543800),(595,27717009470),(596,1135030266232520860),(597,4722780864068645797914),(598,1135028616763613340),(599,9298280542511763652752),(601,436899747296043070),(602,599228873367076038418098536498),(603,1135026959375114318),(604,4612122915973915475997),(610,12987084341976316444752),(611,544992185666748472),(612,12987084341976316379168),(613,12618036865563303231567),(615,37783396492986988307603485),(621,194620672491619),(623,16242262243),(625,73148535509391543813988509),(626,16242229475),(629,7505115550092362133623752429551632),(643,1117019716349272262),(644,13208332681419566997542),(645,309521584070553912365539541018),(651,4612231017210124419128),(657,4722645736836559159318),(658,68726658039870),(661,14429593735),(662,13282196222757367775272),(665,1013422628717961364),(666,128108541313192),(669,1116991675178483832),(671,63145347830456800377835441619514777626),(675,1491118),(677,846820506821127387566534443087),(684,856725237389530740534217719834),(686,130307833036972),(687,138554371571884),(688,1425471),(695,1187902),(696,38690090731581227435180057),(698,4722911482202137542712),(700,28992077886),(702,1117015867252736089),(703,14429692051),(704,28186771518),(705,27918336062),(715,13724918087124272185396),(716,1187899),(717,13724936103172250435636),(718,1040455773099180166),(720,12214329398),(723,136903694917813),(724,1117027414004367540),(725,123709555024025),(726,1163291),(729,940945655755223054158175633465),(734,106394622395765445926551584),(735,2072749),(737,684613669787197518),(756,28723642430),(759,123314123386405015691821122),(760,28455206974),(772,4464548965584940433470),(774,14351864145614343323654),(775,14698127502),(777,14315123789751604543522),(778,15089887040847405711394),(780,3481969),(781,4612231017211466842174),(782,3547451),(783,702645111263707169),(786,15100256337),(787,3547409),(790,3318037),(793,4722803380417380991008),(795,9150548930945954291766),(796,563008784273375294),(797,38689869460746876463071270),(799,4722888963654916128830),(801,9150625516328473149574),(802,8264843959346414444571),(803,316944992623171196288982704190),(804,12322906976431257542726),(806,11745312907),(807,544999333499174974),(809,101716369547318),(810,127008090284167),(811,3186995),(812,9298276025712023183453),(814,100953939833753197487767566),(815,4722929496601989447742),(816,3449143),(817,4612231017210392854588),(818,3547447),(819,10537255051),(821,3416379),(822,576493741612089370),(823,14020088512500852293692),(825,1035908187906162790),(827,1228827),(828,8929206035155875692742),(829,3285347),(830,3318087),(831,14942313105852063088706),(832,15052993570294320398402),(833,14429937811),(835,1139547610359202005),(836,702641815480746012),(837,11745337483),(838,15100223569),(839,1116972981198831736),(840,1053922586415644778),(844,38688983890914605919617038),(845,3514703),(847,3187027),(848,4612122917624927993888),(850,921139219441970303187357958226),(852,12215238719),(854,3514711),(858,2332704912893443004169322554933273),(859,11745280145),(860,563008782595506193),(861,3514715),(863,1026919683100868776),(866,14698274955),(868,123709354041488),(869,122408203798455938494070850),(871,222109000089699),(875,28455182395),(876,563008783870550058),(877,3449191),(878,3481959),(879,38689574245281106435366974),(881,38689205305889983759122461),(882,1540347076943732758),(883,3416427),(884,3481963),(885,1812127759),(887,576493741612023834),(889,114852675792881974466011165),(890,4722762847470307754006),(891,136903225057464),(893,10335952958),(894,6789090952341408063631),(895,3449203),(904,96218677100583),(905,4722884429816101527578),(908,38689426653311919024750614),(909,11585118278274758623261),(910,10268778631),(912,1523885),(916,96217066496016),(917,846820508149126327687409426454),(919,4722911475605067776056),(920,1121521666641600657),(921,14429839495),(922,8486340029207381065789),(923,12323069112615382417487),(924,1135006073687965825),(927,7896026202252887867535),(928,1026944424528289937),(931,10067517502),(943,684627416971264024),(949,104580053358461655569883162),(961,11437499272096421175318),(976,100065759191064),(977,2028466291749516073565333873770506),(979,819735405792378934),(981,12416393279),(983,80273610948686),(984,9298212941231439978587),(985,963869287847886934),(987,981864992377716826),(989,11437814554856864014374),(993,1121523865061097589),(995,136904298914000),(997,118761684885575),(1000,1135006073687965820),(1003,563008783803605054),(1005,916148777717380262761916383282),(1007,1008901984512835617),(1008,8634112177563386011744),(1010,1049465171444301974),(1011,12322906976431257542670),(1018,916146359274931756155043266610),(1041,810742502202212376),(1043,15033565265),(1045,1117019716348928135),(1049,7261716727097430492021553269260367),(1060,1121520016770629777),(1061,2596457950851484426744752039985214),(1062,1504245710948802574),(1066,12618009843414642122777),(1092,12549873719),(1103,1053941280395296874),(1104,125359158403281),(1105,108203325485547936780312655),(1106,3449209),(1107,1139534415615557660),(1108,1026919682631098536),(1109,1094503917638443206),(1110,1657384043480358991),(1111,98967590600782),(1112,1139547057247461528),(1113,14795212040019890470978),(1114,136355080052904),(1115,1531967),(1116,284754017687192385712879280150),(1118,1026944424058880157),(1119,9597673534),(1120,8412728729038446862481),(1121,136901814566936),(1122,37783396411922196894187582),(1123,38689205292378635322466321),(1124,14698127495),(1127,1008926170479853643),(1133,1204366),(1134,10268819591),(1137,1135043461982617785),(1142,16912908412),(1146,14429659278),(1147,14429667481),(1148,309521583849251543470790049826),(1149,84672663699510),(1152,819735406127923254),(1153,3514721),(1154,3481935),(1158,1134987379708313724),(1159,1008886590141939808),(1160,837749804301860922),(1161,837755852756664378),(1162,1135009373028253852),(1163,1139536065151606984),(1169,3449175),(1170,3383639),(1175,9150593984536427307062),(1177,3416445),(1180,14315123807345938333762),(1181,842269349062525062),(1182,10537345171),(1183,12550611091),(1186,102814740168794),(1188,1121521666642018461),(1193,3416411),(1195,837768498281513018),(1199,138548666703896),(1201,995414277253963912),(1203,8486484121853924925523),(1204,67707889381477186628796509),(1206,2028466291749516073564784185065478),(1209,1135030266030686301),(1210,16913375441),(1211,3383659),(1212,1035927977974374454),(1217,100616455241779),(1220,1008905284121591904),(1221,309521584107519482296520900664),(1223,14698602643),(1224,11437733504907179655223),(1226,2028448957264014187361744988487686),(1227,47153494062834282639663137),(1228,113643749955256794804297784),(1229,13872496542762679066649),(1230,3416435),(1231,564555065922452715531917860897),(1234,1134973634403524686),(1235,1135043453391888462),(1236,702645114417979425),(1237,1507389),(1238,13651153631026661179442),(1240,128655344099466),(1241,8633913992245169733770),(1242,828755250437603476),(1243,14429569159),(1246,13355827335),(1247,202318260568167),(1248,1666466560019808306),(1249,13651108582383788974135),(1252,8633913992245169840270),(1253,80273879416966),(1254,11585073225236054728730),(1255,8265109701964690702432),(1257,1711436585058926652),(1259,1035946125889290374),(1260,11437499272096421175334),(1261,202318528995408),(1268,1103507267595632840),(1269,1026944424662982860),(1270,1121521666642092236),(1271,123709823754443),(1272,1035926881885814886),(1273,13761568335255637671942),(1274,1026944424931451080),(1277,1026944424931295389),(1286,2028404386284037923462673126735878),(1289,9150625517431608336455),(1291,1116996073896181912),(1292,10335953035),(1295,15101264077),(1296,1117016417008984216),(1302,15101296841),(1305,297140974714950986839901093940),(1306,1693419988130259000),(1311,1657384043413250121),(1314,123709823754385),(1319,16711647385),(1320,693282995252667918627511648273),(1321,2028466290842674116885172300431366),(1323,1630371791766306890),(1324,136904701575337),(1325,2028466291749516060052333485178886),(1326,1026944424662892697),(1330,111829918476942290041921591),(1331,1000293334991506301463919132706),(1333,16980050077),(1336,120956816359563),(1340,136904298659993),(1342,8117522241875204046988),(1349,10336018567),(1351,1035946675981140168),(1355,16711983320),(1357,8633927499195157258346),(1358,1612355193965133894),(1359,1026944424864219289),(1361,1044962122311319752),(1368,4612208495363160006716),(1373,12322888965331752706122),(1375,1228939),(1377,122408351372412926619615298),(1379,129204361674891),(1382,127000640020519),(1383,16617195862012035674647215093927985158),(1384,12349513885),(1393,1135030815786868892),(1395,118211594018951),(1396,819754099772031030),(1400,136354945843366),(1402,123617129618052973334986786),(1406,16617195862012337906097615151594356742),(1407,2028466291749552967052931537059858),(1408,1666466560019808338),(1412,3039579),(1414,900812294048522374),(1415,309517956149306867213540851746),(1416,1855549573910167632),(1417,101166748074128),(1418,221207),(1422,118761685926041),(1423,66498742345067553988214924),(1424,499769),(1425,1139536064882999453),(1427,13355924648406880313355),(1428,11745312913),(1429,788210208669253766),(1430,1026944424327389329),(1431,1139544861244620988),(1434,14020102025498824892508),(1436,1914089222441812010),(1437,1040455773099180175),(1438,10537279627),(1439,103375480398456633684475911),(1441,136905574064281),(1442,12618090910408166268950),(1443,9298280542512569057464),(1444,1121523315976298665),(1445,86321931640974),(1446,15101198425),(1447,16979828793),(1448,916177787583101432530488442964),(1449,1026924630164873355),(1450,14020088512500852416604),(1452,1062978720112394410),(1453,1657393389329047629),(1454,1089990971021205705),(1455,1261583),(1457,66498705311953524133896332),(1458,8560329705972183711912),(1461,1585320401323024416),(1463,136905572950073),(1466,1135044011537080521),(1467,12618090910408166268998),(1469,1139547610225058000),(1471,1135041812513849533),(1474,12765628834750780792858),(1477,8486322025257252274310),(1478,71032878224384719387189382),(1479,1026944424595398801),(1480,12550643854),(1481,12147990681),(1482,12215001142),(1483,851280396406726710),(1484,1026944420635943057),(1487,100062068351030),(1488,66498447057536491931697290),(1489,16711590045),(1496,15369437304),(1500,12765583798204147130397),(1501,15033049105),(1503,963870386017198219),(1505,981868841540862042),(1507,13651113095330943262770),(1508,12322888959833724805134),(1509,1657395038596489233),(1513,70729023424464184121835655),(1514,125356406595719),(1516,6863008549519725232191),(1517,842253403929231450),(1519,6863008546769201127487),(1520,921139219441970303187357696050),(1521,11745280135),(1522,11745304711),(1523,981886985562701887),(1525,14698094739),(1527,1026944424863801489),(1528,133055739748507),(1529,38689574240771459292577806),(1530,124528510041295340691914806),(1531,12215230518),(1532,101717040635958),(1534,1896078671618916402),(1535,1135026963334570077),(1536,99517547561103),(1538,4422095188154644224748008728879250),(1540,1134992874514653275),(1543,8265123232005697019962),(1545,95667579125894),(1546,8634085150470546735193),(1551,7896044216647773003834),(1558,9298172442927037055132),(1562,9150422813659485626426),(1569,1117015863091470423),(1571,84122774093878),(1573,8043618171440365453455),(1575,1026944424528707788),(1576,1121521666642116753),(1577,8412728729038447386839),(1579,10268844167),(1580,1139547610225057937),(1583,9664471121),(1584,6641602578037235966023),(1585,9298140877039728304144),(1587,981870485908709403),(1588,1693423836756484184),(1589,995412625906122888),(1592,1121515067156136117),(1593,810742502202245148),(1594,111829881506892948957519927),(1596,9298212975316300472413),(1597,6774894315047802002097637035728950),(1599,125356406562984),(1602,16980025497),(1606,981883686357368922),(1607,76170370100764090078830625),(1608,9150422813660022513722),(1612,9298275991627162722397),(1617,981888633891168346),(1626,6862873421734660751393),(1631,8264848490437457002592),(1633,9150598488137263153296),(1634,9150548933144977547322),(1645,1026944424058912921),(1649,12322888959833657188366),(1653,8486466127797655748697)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2457315 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5ac191802f0401 0xc171843b012a 0x80c24c895f0e72 0x17ec04e800d040a) (w 0xbe14d822101f2 0xc10282e318fd 0xbc2fd809d03e2 0x283204ac0f906ae)) (q (w 0x91204cc19d033e 0x88407c8357012a 0x2efc1b04095805e 0x3416e82d102d6) (w 0x88404a8499089a 0x1b144d8409b81f2 0x7f4178809b0bba 0xc01782051152))) (q (q (w 0x126421d83570406 0x17ec04e8221012a 0xb44122400381f2 0x80c1ab88a90006) (w 0x3e4110802f040a 0x2192001c5fb013a 0xbe001889517e6 0x22dc03885e10726)) (q (w 0x1ec3ab85df1086 0x51c0158bee812b 0x5d43af409b887a 0x2f9c003881e816b) (w 0xc2f44007806a 0x51e001838a81f3 0x6f60fa81f3163d 0xc1d785890c7d)))) (q (q (q (w 0x11f42aa865e83e3 0x2bfc1c042218006 0x9b65d1861e848b 0x9be2e884df16c9) (w 0x2139c5850001 0x15ac2d4429b89c2 0xb462b584de854b 0x16e2171c56b0799)) (q (w 0xc2dd42ef8006 0xcb600185b4861f 0xf2a199c0030b6d 0xc2b343498ad6) (w 0xd3e00185628697 0x17aa1abc0030ac9 0xc26443698006 0xe2e00184c486f3))) (q (q (w 0x178a1ccc0030bd9 0x167c00043a98ad6 0xed600185688757 0x26621dcc56b09c9) (w 0xc29143bb8006 0xf1e00185708783 0x21e5c56b0cf1 0xc25343cd9156)) (q (w 0xf76001857487a7 0x1602212c0030af1 0xc2c144278006 0x114e00185f088a3) (w 0x36222cc0030dbd 0x15ac5ba40d98006 0x11fe2b58b5c88b7 0x6ba173c00305cd))))) (q (q (q (q (w 0x15ac5a341af8006 0x12660018632890b 0x2fc2253c56b16fd 0xc5f944b18ad6) (w 0x1306001863a897b 0x2f2a261c0030c7d 0xc11344c58006 0x9262b58248844f)) (q (w 0x64a151c56b0545 0xc32f41938ad6 0x1336001866c8993 0x14fa26ec0030d31) (w 0xc37144df8006 0x13960018c6889c3 0x16f2273c0030ddd 0xc38945058006))) (q (q (w 0x21e00180868a1b 0x1cba10cc0030431 0xc379450f8006 0xa462b582908a2b) (w 0x119a257c56b095d 0x15ac07844678ad6 0xae015800081e3 0x48a255c0030955)) (q (w 0xc15a41238006 0x148e0018718856b 0x71a099c1330001 0xc32341c78006) (w 0x6a600181a88a5f 0x52a29bc0030de9 0x15ac3ed414b8006 0x32e06580008a7f)))) (q (q (q (w 0x3a2246c0030919 0xc0e140e98006 0x15560018b348387 0x12d2149c0030525) (w 0x41225ac0030ad6 0xc10e41058006 0x155e001884a843b 0x2046c56b0119)) (q (w 0xc1a943bf877e 0x158e00188c686a7 0x138a0eec00303b9 0xc01144e38ad6) (w 0x6862b581a08047 0x16ca072c00301c9 0x6dc00045658006 0x95e2b58256836f))) (q (q (w 0x2001c0030199 0x15ac13740018136 0x3364608bee8137 0x20440a280d90195) (w 0x114449989530cd6 0x32e43a8859019e 0x2f6a137c6c905c5 0x3e41c9869b0fce)) (q (w 0x1a0c00a86910f5e 0x2ca4038807d0242 0x177c006873302d2 0x135425781b68acf) (w 0x10ec50f8a9709a2 0xf4c38f44af9652 0x12040b080f88ad3 0x17544864161819e)))))) (q (q (q (q (q (w 0x2514111811d02c2 0x4f43d785df0d22 0x159e2b381390e66 0x120416484df0561) (w 0x1f45c644df824a 0x3643c2456b8012 0x15c609f812d0fee 0x15d622984d91671)) (q (w 0x15e642c841f10c9 0x1fb404e80cf0fb9 0x160620880a88af7 0x80c1028c851919) (w 0xf04141876d013a 0xb5443287f7042a 0x174c2ea880f006a 0x1616068800d0b07))) (q (q (w 0xfe42bb89830b05 0xc2c20880a907ea 0x13642638a9d082a 0x218416881cb10be) (w 0x11444ce84530dba 0xd42e882d510ca 0x16142e985d5101e 0x147c02543f584f6)) (q (w 0x2741ad885f0097 0x66c0e089d90fee 0x2184168827b07ea 0x114c36e84250cca) (w 0xd42e882d510ca 0x7062e985d5101e 0x80c0d2828d07dd 0x66c025885f013a)))) (q (q (q (w 0x114c36e886110ba 0xd42e882d510ca 0x7042e985d5101e 0xa36578885e834b) (w 0x1b7443082d10096 0xd42e8886508a6 0x175440782d5034a 0xc2c2c0404b8ba6)) (q (w 0x2a742bb841507ee 0xa3416a84d9098e 0x160c10a804b04be 0x7040d282770fee) (w 0x114436e899d0b0a 0xb54168886508a6 0x203c01a85d110c2 0x1d2a025c5d30baa))) (q (q (w 0x5b441a807b0046 0xc2c068811d0dd6 0x17544078035013a 0x27cc2cd40238ba6) (w 0x15dc1ea82410142 0x143429e81d30ae6 0x14741ab8023056a 0x66c00f85130a36)) (q (w 0xb442f289d904ce 0x16bc43087b5104a 0x109433282150096 0x11444ce84530c32) (w 0x203c01a85d105aa 0x27ca00fc5d30baa 0x8e2bb8be10142 0x2161a5808506ad))))) (q (q (q (q (w 0x1c0c06f869f076d 0x2f8401183d50142 0x21429e85730aee 0x14340e981d10476) (w 0x114c30c8215056a 0x8e01a8451133a 0x21611982031919 0x20942f286770045)) (q (w 0x203c2d788610f6a 0xb5406884fb0baa 0xab2011c5d30ba2 0x1c245f0853d1356) (w 0x2141ab85510c2a 0x144c28e8531013a 0x8c135819b0372 0xb442f2801f04f6))) (q (q (w 0x16bc430885b0f6a 0x187433282150096 0x26742298619084a 0xd42e882d508a2) (w 0x7e2e985d5101e 0xd0c011c1c90a69 0x161c02585c70b92 0x85400f885f0fea)) (q (w 0xd42e88451133a 0xb542e985d5101e 0x140c1fd80a8810b 0x696068851d0fca) (w 0xc2c1fd84130151 0x1a8a0dcc0d10746 0x2a41db84351166 0x36c14e876c8383)))) (q (q (q (w 0x6e428185210382 0x2840e281a50b8a 0xf54042827b04ce 0x13643fa85770b0e) (w 0x1b744ce801f10be 0x109422984510cca 0x209442e82d5042a 0xd42e8886110b6)) (q (w 0x12c2e985d5101e 0x7c00687f6803f 0x80c09a401f8ba6 0x12e16d809d040e) (w 0x2ba43c2855b05d1 0x2862958cbe810b 0x69640880271015 0x8fc0b885990f0d))) (q (q (w 0x3920dcc5d51352 0x27435b878b0116 0x22e2e9878f06b2 0x267c01f82950225) (w 0xd404e8203040a 0x7062ea874f0e8a 0x5cc0e086b70811 0x174c0a180ab0116)) (q (w 0xc2c0b385d500ae 0x2e420784130882 0x59c23380570286 0xb542ea88f501d6) (w 0x2a2045c1b90ba6 0x1e1423b808b0246 0xd42e987f705aa 0x194a045c5d50fde))))))) (q (q (q (q (q (q (w 0x7062ea81b98e42 0x143c3ff851d0135 0x5d43a18207098e 0xb5449781c10ec6) (w 0x20142ea87ef006a 0xbc40e2827b0976 0x14ac3d341c185ca 0x5d43a1857f167a)) (q (w 0x17540dc87628477 0x103414b81c08373 0x6e40ba823b0e86 0x22e04582e505e2) (w 0x158c1c6852b0e85 0x6e63fc85a1056e 0x1e140e0c17101f9 0x1fe43b181b90262))) (q (q (w 0x11bc2d084390882 0x12cc3fc41b9882a 0x8ee20a846f0fe6 0x201c28b8b210cc5) (w 0x10ec24d8241900a 0x8ec20a846f0b42 0xf943fe85a10612 0x103c0dc84b1081e)) (q (w 0x1fda0dcc4b10fe6 0x6e419a812308d2 0x6e6237811d0b42 0x8ee20a85a10965) (w 0x126c1e18a5d1809 0x2c411d87f90922 0x11bc3fe87f30372 0x1e143f780f3100e)))) (q (q (q (w 0x8ee2d0846f100a 0x1d8a12fc1250245 0x1fe407e817111f6 0x8ec07988070786) (w 0x105423787fd100a 0x1fbc3c285a107e6 0x1d8c0e087f88477 0x11bc11d84430876)) (q (w 0x7063c285a1082a 0x27211dc1710971 0x704133c5a10ace 0x122414288f88383) (w 0x3cc28b8369065a 0x1fc43d282c903ce 0x20142d08785082a 0x1fbc0d7871f0e1a))) (q (q (w 0x2c440d0897884ef 0x201c2e88801003e 0x134c1c387f304ee 0x15421c85a1082a) (w 0x10ec0d78805087a 0x29143a182670fde 0x7063fe89eb0382 0x9de23b85d30fed)) (q (w 0x105411d80fd100e 0x7043fc81710b42 0x121c07942858f0a 0x9dc5cf838a851b) (w 0x6bc360828d100e 0xa143b18443100a 0x99c3f781c10ff2 0x7062d08785082a))))) (q (q (q (q (w 0x315c5f580b70f4d 0x2de0b987630e86 0xc343f9426782e2 0xa1657e87f284ef) (w 0x1fbc09285d10ab1 0x1fdc07c86bb0baa 0x70419a85a10f0a 0x123c4f7428d8ba6)) (q (w 0xc72156c7fd13da 0x1e9c0e9801704ee 0x4742b8813b0562 0xe8c3d287fb08da) (w 0x1e143f782c91002 0x123c2ee85e1055a 0x1c7c3fe89ed06be 0x109430e86bb07a6))) (q (q (w 0x1ab45a287f707fe 0x168420a853701f2 0x70419a828d100e 0x8ec05b84b884ef) (w 0x2d143fb82770ff2 0x3e43568785082a 0x70419a828d100e 0x22fc3d340b78b42)) (q (w 0x5ac0b380570276 0x120433b81228477 0x2dc068823b0fee 0xcd414688070f0a) (w 0x1fda05bc5a10382 0xafc33784810476 0x9ec38f878505e2 0x2dc402851707a6)))) (q (q (q (w 0x10542d0828d100e 0x20c400423b81a2 0x19bc24087f70bba 0xb242f087ee84ef) (w 0xf4c38f8276855b 0x8ec5a287f7055a 0x70419a80f90d5a 0xa3440388050f0a)) (q (w 0x2de05b84150b42 0x2e5c0e0c2050fa5 0x31ea13bc2f10477 0x174c40087f70342) (w 0x201421e83350ba2 0xe1c5cc8743089a 0x168407c869b117a 0x2dc3fe844b0fe6))) (q (q (w 0x117423c82fa8343 0x27c07083530c5e 0x2d145bb89ad0042 0x1fc43d287fb075e) (w 0xd7c21e83350206 0x3e435d86ad14ba 0x193c3f984270dfe 0x201c0f3832d0a4e)) (q (w 0x16841e9870d0342 0x113440287fd082a 0x5640578348813f 0x27c3fb813108da) (w 0x27ec45e836d06ea 0x10f42258a5d088e 0x29f204fc0b70ffa 0x2e82057c30906ea)))))) (q (q (q (q (q (w 0x10cc1f48bbf00c6 0x5a40b380af0606 0x4c42498a2d09a6 0x14c047806c81c3) (w 0x5640ad816503f2 0x474142812680db 0x8406880d500da 0x1ab435d83fd07fe)) (q (w 0xfa419a80f9075e 0x1fec18183cf0866 0x1d8c2d084150f4a 0x1ff404f80e10fee) (w 0x109a010c0b709a6 0xcd4036cb451246 0x5aa047c0d101f6 0x1fdc1c6808f117e))) (q (q (w 0x16843fe809f01c2 0x840578415016e 0x2dc3fe8a2d09a6 0x25241204021813e) (w 0x8423788a1093e 0x2dc2d084150ffa 0x23e2ab832c8043 0x1ff445083370821)) (q (w 0x5c43fc409f81d6 0x1ff459189170f0a 0x40e5ca8742815f 0xa3416a413182ea) (w 0x5bc3a1808902b3 0x4c43fc849f0f0a 0x1032057c763015e 0x82432982f105be)))) (q (q (q (w 0x5965fb8ae882b7 0x5cc3fc803d190a 0xf6057815b0e86 0x29ac5c9829902c9) (w 0xf601e8785015e 0x9d2057cc570719 0x1e140b887f902b2 0x56e0ad87630ffa)) (q (w 0x57c2e8837b0ab9 0x686127824d0bee 0xb941048a6b081a 0x22c20adc15b007a) (w 0x14cc2e0824f0222 0x44617284d1165e 0x2e4c04282a505a9 0xb940a287631186))) (q (q (w 0x21618182fd038a 0x2140ba81110ff1 0x29ac0ad8743007a 0x13444f48b2e810b) (w 0x22a088c2e5145a 0x7d4400815d023a 0x5d43b186530ba2 0x29ac04281110ff2)) (q (w 0x1d0c01e87fd05ca 0x564268408582b6 0x2143c281730ff2 0xf601e815b0e86) (w 0x1bb405389db1001 0x134c010838707a6 0xf440385a1143e 0x1fe40b98102810b))))) (q (q (q (q (w 0x1fe2042c785010a 0x5bc0b98763153e 0x1e143fe8b950e86 0x99c2544085810a) (w 0x1e14042803d0ff2 0xfc04988dc8117 0xa7426a89630682 0x258a081c255089a)) (q (w 0x22842d5803f17f2 0x4fc25680e70ffa 0x5bc3b1816b188e 0x22c0b48b950e86) (w 0xfe3c28085007a 0x584088c0a71001 0xfc26a80210fe6 0x311c08e813f0fee))) (q (q (w 0xf4403816b02d2 0x2e543a1816f0ec6 0x100201fc7850116 0x1fcc06883ff0f46) (w 0x24021807d1826 0x4420acc7a50ff6 0x4743f9846f170a 0x1aec0ac8c4702ce)) (q (w 0x1fdc19a80f90d5a 0x123c20a8021087a 0x1ff466d84d506be 0x1d0c0b787630b42) (w 0x1e14042808b172a 0x39c4804111807e 0x30b463580e302b3 0x16ac049803d08ae)))) (q (q (q (w 0x1ff408888a1007e 0x2e543a1816f0ec6 0x56e3c280850116 0x27d45f581590165) (w 0x258c14a815b0fee 0xfc04585ab0126 0x1ff404281111142 0x2e543a1816f0ec6)) (q (w 0x2bc0b4403f8f0a 0xfa042c091007e 0x7d40af408b84ee 0xfc045865305c2) (w 0x24634587d28117 0xe841a08bf90235 0xdc43fe88a1010a 0x127466d40858116))) (q (q (w 0x2be048803e8127 0xa740dc802b089d 0xec089811518d6 0x59c0b58005004a) (w 0x24f40578c470f4e 0x1ff404580850126 0x1f4a012c03f007a 0x9406387a717ca)) (q (w 0x9601f8091007e 0x285a01dc7fd1179 0x216012803f0476 0x27ec0de81c115d1) (w 0x1ff40428449088a 0x992042c025007e 0x7bc0b2408b88b6 0xac0144091810a)))))))) (q (q (q (q (q (q (q (w 0x2e5c0a98663040a 0x11bc2498a17057e 0x2445c784d1100a 0xf440385a10ffa) (w 0xa60428025007e 0x1fe40ba840d0e85 0xa601287630052 0x124c23f86370a2d)) (q (w 0x1ff426884d513f6 0x9401e88070b42 0xbc414b880504f6 0x84014803f05ba) (w 0x21409887f8810b 0x2f4a012c0250ec6 0x1e9c5c8816b014e 0xfc012868b1802))) (q (q (w 0x2e5406487d30052 0x18a012c029007e 0x2cb41f48b91025e 0x2fd2014c7fd171e) (w 0xaa201fc5a107a6 0x1fda031c0e51426 0x29c400806300ea 0x201c36b86e9007e)) (q (w 0x1fcc01085a10ffa 0xcf401482d50fde 0x1cc45cc8637070e 0x1ff45c780210e82) (w 0x200405e87f28053 0x1fdc24f8807014e 0xa4269846f0926 0xa63fe8b8f0042)))) (q (q (q (w 0x8401480610fdd 0x1332014c7fd171e 0x195c306821b0252 0x165401b80c50c52) (w 0x1e941ee810d0216 0xf4c31880250fe2 0xdc13d8276806f 0x3140854037828a)) (q (w 0xbc40c3827b0c5a 0xdc15f82c3058e 0x29441ff83a50762 0x943d287fb00da) (w 0x1ab41e98631028a 0x84053403781f2 0x1a6c1c9865c80c7 0x1fdc03185a101f2))) (q (q (w 0x3843f980290e86 0x2f4c1c640858ffa 0x5a43338b9100c6 0x21403887d302d6) (w 0xcd431b803680c7 0x5a4068838d01f6 0x1c45c887ef02d6 0x201401487430b42)) (q (w 0x9c440384930fee 0xd4a01bc76309a2 0x25b41e683ff01aa 0x18dc18b80e9007e) (w 0x1fc43d287fb066a 0xe0c1c086ad0ec6 0xfe2d080f90d36 0x197401f847f0055))))) (q (q (q (q (w 0x1d0c2d080f90d36 0xcac19b83870052 0x201c24987f7067e 0x13444fd87f304e2) (w 0xde01b84d50ffa 0x197407483cd0ffd 0x2d2c3d3403f8fe6 0x1c43e98be50d16)) (q (w 0x26b40518352810b 0xfc18b83af0246 0x2141c0838301d2 0x1a6c37f809f066a) (w 0x1fcc07c8427006e 0xcdc195833f0fee 0x11bc4fd8493070e 0x9c426884d5100e))) (q (q (w 0x1ff43f887a50ff6 0x201401487430b42 0xfe053865c806f 0x1d43fb80f90d36) (w 0x112c01d8387010a 0x168401b802100c6 0xffc5678400806f 0x1c4039816b01a2)) (q (w 0x3e434d86ad007e 0x5c2d087a50ff6 0x1fcc53e8335071a 0x1114450835f06ea) (w 0x1054226843b13da 0x25241c380290e86 0x1ff403a87f7006e 0x155404b871e802f)))) (q (q (q (w 0x11bc1c380a71002 0x1d43fb8271100e 0xcfc2e285870fe6 0x1ff44a484d113f6) (w 0x22a00bc037002e 0x252400b802104e2 0xaa00bc7fd006e 0x303c11340218926)) (q (w 0x175420440299022 0xee08e850c806f 0x216201fc3af0919 0x175440b40638c8a) (w 0x2c541e04085806a 0x343d0876d0246 0xf413d8765042a 0x22e2ea800d14d6))) (q (q (w 0xf040368215101d 0x24e65a88108123 0x3401a86a9040e 0x1e0c2108810812f) (w 0x10943328b4f0122 0x175401e80db012e 0x125402c808b001a 0x1b2045c46f093e)) (q (w 0xb6c2b74091820e 0xf44487409794d6 0x28e4db816b013f 0x28c19c8ae7013d) (w 0x15fc17184a3093e 0x22c04b84950942 0x1dcc0ba874e813f 0x55c02440af90d6)))))) (q (q (q (q (q (w 0x27c096866700a6 0x15fc5358097015e 0x22e172808b093e 0x1ba04bc0f5139d) (w 0xdc35b807b177e 0x9d4596834513d6 0x340458037922e 0x22e2037c49b092e)) (q (w 0x49406d86b5020e 0x26c1cf817a813f 0xafc10382f1142e 0x255c0928215099a) (w 0x13d43b987950baa 0x65c180819109f2 0x824006803d0116 0x217401b406f80de))) (q (q (w 0x125c006808b00de 0x1db201bc49b0922 0x1be3a5878f02de 0x1642ea809f0e89) (w 0x26e0b7800d007a 0x26c04fc47f189d 0x11bc0b7874f122e 0x22c248806f0936)) (q (w 0x124424d809e8137 0x26c453808b0f2a 0x36c04883c0813f 0x1e1c01a82150123) (w 0x26c04f80590baa 0xdc037800d007a 0x1d9201ec08b0922 0x1d6c02c85d504be)))) (q (q (q (w 0x1bc01e805f00aa 0x1244045846f006e 0xdc10387de806f 0x5bc3c8403d8116) (w 0xf44d4874d0ede 0x31ca01bc08b006e 0x1d1201ec13502e6 0x262202fc78702e6)) (q (w 0xf6c261408b85be 0xaac1b4409b874e 0x18641c4854d0a3a 0x27e36189330d8e) (w 0x2be41b80cb0f21 0x1e1c405805f00ed 0xae440f40b3903e 0x316403877d113a))) (q (q (w 0x219c43282830a2d 0x1e0a063c0db00da 0x32e3fc881101b6 0x131206ac6ff084d) (w 0x307c0d241078a3a 0x1964439410b9022 0x1a441a887ae821b 0x47409c8945024e)) (q (w 0x4444a984508223 0x4440d680308223 0x48419a81a705a2 0x177c0b4816b001a) (w 0x4462ef82d08063 0x1fc08881ff0b39 0x17842bd40318062 0x762018c5d50062))))) (q (q (q (q (w 0x4fc488411197d6 0x120416641158276 0x4a62b489d28237 0x6440cb88b717b1) (w 0x15342ba4131832a 0x5161e98b108277 0x8b20a9c43d1639 0x13cc0cb827300c2)) (q (w 0x1eec178415789f2 0x1e5428982e50336 0x254c1698bb910f2 0xebc10a86650dfe) (w 0x1094213845110fa 0x1ecc2e8801f05aa 0x20543fe84f509e6 0x340ca85d517b2))) (q (q (w 0x83a0acc191032e 0x21e4288883b0616 0x22120adc4f509e6 0xf2c54b830b153a) (w 0x12c178415d860e 0x17dc237838b0736 0xf4c36084f709f2 0x56c26c815d082a)) (q (w 0x174443e8453120a 0x2f6421386db003e 0x65c00681950baa 0x5642e982d50322) (w 0x143409287948097 0xb5402582bf05ca 0x205400687fd003e 0x15bc09a404b8baa)))) (q (q (q (w 0xf4c360838b0736 0x2f6403a885d08ea 0x64402587d1001a 0x22120acc197032a) (w 0x56420a8a97137e 0x2f642a683d30dda 0x1f44053887d001a 0x65c0ca81910096)) (q (w 0x1d3c1cd81b082b3 0x56443c8b65040e 0x21f41e984f509e6 0x1f440068bd9014e) (w 0x65c0ca81910096 0x120c47c83b482b3 0x1d3c33183690736 0x9f41788207057e))) (q (q (w 0x1ef413d8bb10b12 0x1ff402587d11052 0x20540d7871f0dda 0x340ca8bd902b2) (w 0x299a0adc191032e 0x28fc0e885731586 0x21f42a6813b09b2 0x13a423a885d0bba)) (q (w 0x12c3e888290f7a 0x20540d786ed042a 0x2f6421386ff02b2 0x66c28989f1033a) (w 0x6440ca84f309ea 0x4ee00687fd032e 0x2a5c20a84b31075 0x56c4ec813b02bb))))))) (q (q (q (q (q (q (w 0x56421286650ffa 0x64440a800d17b2 0x28d209dc197032a 0x27c409d88850492) (w 0x56c4ec819b0a26 0x12c3fe84f509e6 0x56440a81af0e1a 0x6545ec84250cca)) (q (w 0x2740c88197001a 0x65c006819517b2 0x574151413b8322 0x21f4067847505b2) (w 0x178403085df10ba 0x64402587d10276 0x272025c197032a 0x4d204ec00d0262))) (q (q (w 0xc2c482884d040e 0x13cc0cb851108a6 0x4c427a81950322 0x33e04e883b001a) (w 0xe4c26a84150289 0xc14180874f0742 0xf7c442800d0262 0x81c41d804b10d6)) (q (w 0xf7c442809d0a3e 0x33c4f8804b10d6 0x33e0cb8191032a 0x33c09dc07111e9) (w 0x101c2868156828b 0x5ac46d8815023a 0xe8426a856702d2 0x51450b8207057e)))) (q (q (q (w 0x1ff41828301032e 0x21ac1ef809d001a 0x33e06780710096 0xa3c20041458576) (w 0x338c09a84d5082a 0xc542138923013a 0x5144f88bc9070e 0x6440cb81950f66)) (q (w 0x4c422989051076 0x33c006804b10d6 0x34420a852282af 0xc041d0816b09aa) (w 0x12c4358131060a 0x33c3d9883b001a 0x6440ca814513e2 0x81c0ab8071032e))) (q (q (w 0x276125804b813a 0x2ff2067c39d01f1 0x244426c8427042a 0x26b2098c6910ce6) (w 0x12c5a94145842a 0x566025874082af 0x29720adc04b13d5 0x12c009415d8096)) (q (w 0x57e02584348027 0x2dea0c8c04b1141 0x12c35f41958096 0x69e0258bd4832f) (w 0x8920dcc04b1659 0x12c18841bd8096 0x71602589488383 0x27d20f3c04b0785))))) (q (q (q (q (w 0x12c08441f58096 0x7e602589fa8213 0x9d2107c04b05d9 0x12c627421b8096) (w 0x8b602583ee844b 0x87a11dc04b0e61 0x12c45e421f8096 0x9260258c508483)) (q (w 0x332125c04b18b1 0x12c00040cd8096 0x93602584e28003 0x6da061c04b0185) (w 0x12c07041b78096 0x12e0258c5281c3 0xcd2127c0db04c5 0x263c3b780750196))) (q (q (w 0x2b448788cf17d6 0x1c403e807f00f6 0x109c33080f90d36 0x20dc408803510de) (w 0x19844c889c88197 0x1fe44088035084e 0x25cc0824255801a 0x1754097814110b2)) (q (w 0x41608e800d0242 0x3408280cb04a9 0x32e00680ca820b 0x1a6c05685e1119d) (w 0x1ec065812101f2 0x20dc006886f00e2 0x22a056c10502d2 0x9ec10182f1040a)))) (q (q (q (w 0xafc2b2408b815a 0x2042056c27b05e2 0x1492065c0350242 0x21d40658207104e) (w 0x22e006886f0116 0x270a065c2450705 0xd406a82f705f2 0xd4444880881ab)) (q (w 0x20c2122c0f9020b 0xbe44168a570baa 0x202408284530dd2 0x20242ef82f501aa) (w 0x16b423140d581aa 0x2092082c2f705ea 0x91435d810500ea 0x20841c2807101aa))) (q (q (w 0x91434d82f505e6 0x416038860e81ab 0x35606a800d0fe1 0xf04036858716dd) (w 0x12cc4d24245891a 0x9212ac42d0526 0x23a12ac255001a 0x9411c828103f6)) (q (w 0x198c30d800d0586 0x1db43be875d0b12 0x1c3438f82550eca 0x9e2047c0d507a6) (w 0x244054857f0a56 0x1d5c0068025042a 0x219440e877b02ea 0x8142a3408f811e)))))) (q (q (q (q (q (w 0x29140ad4091801a 0x8e62b3856083f7 0x3417882df01d9 0xb6c2b082558406) (w 0x2fac5ef42638472 0x1d12132c00d11ea 0xd401c8207098a 0xa0c19987150c32)) (q (w 0x1fbc40e85890a3e 0xd440b8765001a 0xef41f38a8e84cf 0x8a13ac4a705fe) (w 0x9d42e485c7087e 0x5c41bc402385b6 0x20441c7809f090e 0x58c08a8787095e))) (q (q (w 0xb6c01c8023064a 0x9943b28263103e 0x8e440c82bf0ac2 0x8e2ee82d1006a) (w 0x204420a81f509a1 0x14444cd82ef0642 0x262c392851d114a 0x99c2c4828306d2)) (q (w 0xb442a68023103a 0x1fbc15f85dd1032 0x1d94131881f001a 0xd411c856104ca) (w 0x1a011c2db05e2 0x3420482db04aa 0x8e00681210046 0x34204820301d9)))) (q (q (q (w 0xc8a076c5d5013f 0xb440e5882b03fe 0x36c14380850ba2 0x20743f787650506) (w 0x342048cc5066a 0x95401a80230baa 0x952042c5d50812 0x9520b1c4090f56)) (q (w 0x3b40b18085052e 0xc72042c5d50812 0x15b41868a5706aa 0x134420a83ff0802) (w 0x24944bb8811008a 0x11bc24584870c4e 0x53c55886f90dda 0x204c3d4854d13b6))) (q (q (w 0xcd406d8085103e 0xe4c00687ef0046 0x3b60b780350072 0x1e1c07685dd1031) (w 0x81c04f874515a2 0x1c20482f1057e 0x3401a8765010a 0x14741c48810813f)) (q (w 0x11bc283851109a2 0x18640df8b550616 0x1c5440b89251266 0x43c143870d0e1e) (w 0x207c01c881d198a 0xcd43b280db010a 0x9ec00687ef0046 0xb4401a8819013e))))) (q (q (q (q (w 0x1c2ee809f00f2 0x452011c085001a 0x1c011811117ca 0x21400680350812) (w 0x1a011c00d0242 0x22dc011800d00ea 0x1c01182d4800f 0x8e28f830e800f)) (q (w 0x118c02383671329 0x106452984dd08ba 0x1c06a83af0846 0x118c15786b0806b) (w 0x3545298431070a 0x5f428487c08073 0x1c07c404782ee 0x216003842480f3))) (q (q (w 0x1c26082610805 0x2c04e8080813f 0x1c3a3409d801e 0x3e6003812281db) (w 0x112087c0070df5 0x7ac1124111859e 0xeac0dc83a08243 0x2d0c26a8a1f0dee)) (q (w 0x9a2091c44d053a 0x1c135414f800e 0x3f600380fc82c7 0x1a820b8c0070a2d) (w 0x1c1e041b9800e 0x7ae00383c68397 0x12ca0ffc00707a5 0x1c2134239800e)))) (q (q (q (w 0x986003845084ab 0x1162131c00708a5 0x3543654265800e 0x9a606a82fa84cf) (w 0x24e2135c0d50cfd 0x354340427581aa 0x9e606a860c84ef 0x28ca00cc0d50031)) (q (w 0x354587427d81aa 0xa1e00382e6850b 0xc62146c0d511f1 0x1c24c428f81aa) (w 0xa8e00384bc852f 0x1302152c0070c71 0x1c26142ab800e 0x89e0038226855b))) (q (q (w 0x1322157c0d51585 0x1c35c42b1800e 0xae600384dc856f 0x283215dc0070a49) (w 0x1c26342cf81aa 0x21e06a808685b3 0x9a16dc0070a1d 0x1c2554027800e)) (q (w 0xb8e003860885bf 0x148a173c0070c35 0x3542f742e9800e 0x71e00381c685db) (w 0x11ea179c0070a5d 0x1c07442f581aa 0x70e00381c281d3 0x12d2149c0070525))))))))) (q (q (q (q (q (q (q (q (w 0x1c0aa42f7800e 0xbe600388c482ab 0x1da11bc007046d 0x1c3eb4077800e) (w 0xe003800285f7 0x51a110c0070441 0x1c0174147800e 0x26606a8098805f)) (q (w 0x7c206ac00701c9 0x1c04140e5800e 0x42e003810a8107 0x3ca059c0070165) (w 0x1c09840f3800e 0x33e00380ce8263 0x692036c00700d9 0x1c0e641a5800e))) (q (q (w 0x7c6003825e839b 0x31a094c0070251 0x1c01440c7800e 0x26e003809a8053) (w 0x912127c007049d 0x1c0474245800e 0x1e003803e811f 0x96201fc20304b1)) (q (w 0x24ec12c425f8ace 0xbfe006832285fb 0x2272024c00f0091 0x81c12c430193b6) (w 0xc164d982588607 0xbb203fc07f04b1 0x3741fc801906ce 0x14b413586e085db)))) (q (q (q (w 0xed41a581bb0a9e 0x7cc0f787d0860f 0xbc4638829d05e2 0x1c440a74309853a) (w 0x193402e816b01a2 0x198403e800d100e 0x6ec262405d84aa 0x81c14589d90eb2)) (q (w 0x1bb416282c10cc2 0x6bc2668255056a 0x1e7c08e8043110e 0x207c10a819b0a72) (w 0x340538845100e 0x6ee563812d027a 0x61c1d2831304d5 0x10041ff835f059e))) (q (q (w 0x227420a815d0502 0x23d453c80bb10ae 0x5ac06887cf110e 0x44442240bb84f6) (w 0xa0c01582cf113a 0x1df4080816f04fe 0x133427381d10176 0xbc415f82510a1a)) (q (w 0x221c0b5805d04f6 0x1f4021800f0012 0x1e7c433881f023a 0x225c0068807025a) (w 0x81c3ac82050376 0x1ab431088ed0466 0x4f409f81ff00f2 0x5cc1cd84e0801f))))) (q (q (q (q (w 0x4f440f800f10ea 0x4b43cf813f10ce 0x2c9a007c2070eb2 0x1c4100404386aa) (w 0x1d440ba877480bb 0x2d605a80148177 0x40642182830ed1 0x8e2088c2790c25)) (q (w 0x4fe3be876d08ea 0x57612c807b1655 0xad408e81fd02d1 0x11d43db41bb839e) (w 0x318c59e852b121a 0x6340d041cf8afe 0xdc53582e51162 0x1624149418d801a))) (q (q (w 0x143459081ca8343 0x199c1e841fd842a 0x1ca412c423982d6 0x26a42bf823904d7) (w 0xb7a13cc1750606 0x8fc4d4427f8746 0x2d5411a808e847f 0x1df43bd81ff0e3e)) (q (w 0xe2a047c18d191e 0x55c64781ef082a 0x1da4024839105ca 0x2e8c23380b500ae) (w 0x7a40ff86c1011e 0x8e439d857f0976 0x23e13c823f0346 0x15c5388b630815)))) (q (q (q (w 0xe0c05a830b00a6 0x1e420a869b005a 0xac1c882d5027e 0x8e4038808f0ed2) (w 0x8fc2bf81a30e76 0x14e25d827903d2 0x28202ac0550edd 0x1fc051408f8afe)) (q (w 0x23c2bf812d121e 0x1a2c12c408f80a6 0x23c0b380970143 0xc0c3a6408f80a6) (w 0x154047879102de 0x79c0fd408f80a6 0x68440f40978436 0x5bc3c340a3903a))) (q (q (w 0x42453e40b58e8a 0xa0c16c41098866 0x1d640b7879e831b 0x1e740b787568343) (w 0x1f4415b889e8347 0x62400a85491162 0x6140c087af0316 0x9041b9836d0e66)) (q (w 0x15fc21c843b02b6 0x11fa0c0c2030d16 0x135401081f90926 0x8da010c18109a2) (w 0x68412b81a301e6 0x8405a81b7006e 0x14c02a82590ace 0x23c268846f09aa)))))) (q (q (q (q (q (w 0x1bc2678236806f 0x684025802b00df 0x159c05a812109a6 0x94010843b0346) (w 0xdc0298055001a 0x1432025c08f04b2 0x161c16a85f7057e 0x3443c141818526)) (q (w 0x474332816705aa 0xa0c20a8181010a 0x1d4c0b787988303 0x29c2ee806e82df) (w 0x6040d082bb02de 0x12c1c3819106e6 0xdc21d815b0346 0x340128021016a))) (q (q (w 0x159c047805300aa 0xde12c820704b2 0x1e7a025c1fb09a1 0x6dc2684053846e) (w 0x1f42037c43d09aa 0x962047c2dd05c2 0x8f43c1408b8116 0xa644da40b582e2)) (q (w 0x64615781868317 0x686055818b0025 0x2eec15185d10d21 0x29ac646829d01e2) (w 0x81409a8071000a 0x4d63d78c850406 0x68409a85d30285 0x9642b3820317ca)))) (q (q (q (w 0x23d402b80eb05aa 0x3b401b8c8511ee 0x3b209ac03701d6 0x1fc47a41a381d6) (w 0xbc40a88228836f 0x238c13f827283cf 0xf423a81e7053a 0x6244878075191a)) (q (w 0x6840c2890d0306 0x23dc08e88f500ae 0x3ac0d1806f077e 0xf601b8135036e) (w 0xf4037c2030101 0x23d402b81a3036e 0x2c3201ec03711ee 0x45c08984410e3a))) (q (q (w 0x3ac47a82f104a2 0x20601b8295031e 0x2ac0c5403d807a 0x23d402b80eb0312) (w 0x97c17540ab91ee 0x79c0a886fc8227 0x7cc47a80ab0226 0x2ae47b80eb05e2)) (q (w 0x15c009820900dd 0x2ac14c88f711ea 0x1be01b81350102 0x243a089c25f0285) (w 0x142c2378487017e 0x50408a82150592 0x2fe08e86890226 0x140ac826f02a5))))) (q (q (q (q (w 0x2c244d6411381d6 0x10540b8411788be 0x11d408b83a3081e 0x244410a8113121e) (w 0x2fc00284550f6e 0x1a3c486827b023a 0xf404080ab053a 0x1bc0068025026a)) (q (w 0x3ac47b88f500ae 0xdc47a807f006e 0xf65f28258806f 0x59a037c07f02d5) (w 0x38426840818962 0x11fc0fc40ab8926 0x2fe0ad84d10056 0x10f4096806b0211))) (q (q (w 0x206040840e80d7 0x57205fc0bf0449 0x386295857f167a 0xd3a084c28f06ad) (w 0x4241cb82e30bce 0x1bb43868281065a 0x42620f81ff05b6 0x34402d86e5026d)) (q (w 0x183c46480050d22 0xe6c1c5846f18f2 0x1e448186ad00b2 0x1ddc49e8a6b006e) (w 0x16181875302ea 0xafc0e487c30731 0x12fc44a82f11536 0x225c0028415083e)))) (q (q (q (w 0x5d43bb805914d6 0x1d4c01b82611266 0x16540c840058606 0x80c0fb85f680b7) (w 0xe2c237805b112e 0x161c1cd85270a52 0xbbc16d81e505c2 0xa5444a889f083e)) (q (w 0x1413d829d0532 0x7fc3bb89030e1a 0xc0c3a9817500f2 0xdc02c887b0f8a) (w 0x5cc1818752800b 0x20fa002c0050f32 0xed202dc005004e 0x227a089c29d057a))) (q (q (w 0xbc42e481ef04a6 0x15c05c8690822f 0xbc40f9811680af 0xb402b4117853a) (w 0x214447a8b1d11ee 0x105408b8895083e 0x193412c405780b6 0x103a09ac13d022f)) (q (w 0x26ca09bc3c501ea 0x260048033005a 0x2409b86c50d21 0x12ec20a8c150bc2) (w 0x227a004c05b00ae 0x225c19482050406 0x1441f838f039a 0x1ddc216889510c2))))))) (q (q (q (q (q (q (w 0x2402d841500ae 0x55c09680488013 0x2600482588067 0x6e00d801d0555) (w 0x76026804f038d 0x1ffa024c4211045 0x1363f987f7050e 0x20d2027c92304a9)) (q (w 0x248c02bc06d0e56 0x136026825501b6 0x2cea004c00910dd 0xea02dc31b045a) (w 0x6e440f403b857e 0x20f2036c80f0366 0xe5c14b4137804e 0x6429082768287))) (q (q (w 0x140c1d983a7069a 0x132c3958abb071e 0x1ab434d8047062a 0x136412a86db00f2) (w 0x5460d981a48033 0x33a0a9c22d0b39 0x147c0844157863a 0x22541c782f28213)) (q (w 0x5664218865111e 0x210a0adc2651085 0x220a0aecb6b0352 0x1f2c324418389ca) (w 0x13b427788ac8313 0x7442a985428317 0x64615983b4831f 0x22ba0d1c2670d9d)))) (q (q (q (w 0x6a644f8c8d01aa 0x6ce40781cd103d 0x2c020e3c38f1015 0x5ee547817b0746) (w 0x5f43e286d90f9d 0x2240fa417982f2 0x137c3c5408989a2 0x170c421417d907e)) (q (w 0x219c2c488648393 0xa244cd41d18ae6 0x1db443385890506 0x19ac0be41e990ca) (w 0x7d20bec93312a6 0x22604482490892 0x7ce2698a2d0741 0x54a002c00510dd))) (q (q (w 0x80c5c98243034e 0x8144f84153840a 0x7d65c98364834f 0x50a0fbc205115d) (w 0x42402c41438856 0xb0c13e4109806e 0x4040e4802283f3 0xc3a011c83d1086)) (q (w 0xdac40541fb8506 0x13c10dc817101e 0x1d940c6881c809f 0x5f4422418d902e) (w 0xec0b3417d906a 0x58c13d80d105e2 0x209a01dc21513b2 0x58e0e18227080a))))) (q (q (q (q (w 0x70e1508be30d1d 0x1eda112cc910349 0x15fc1c8890d039a 0x73e25b8bff039e) (w 0x73c1138207104d 0x17742e882590e66 0x6ce0e381b28453 0x8a4116c56b04b1)) (q (w 0x1cdc0e04229801a 0x12dc5ff81f51726 0x81c41382270296 0x2a403c89030d36) (w 0x9642ee82290ba2 0x15ac399890e8383 0x1e442bf8259001a 0x1aec2e8887501b2))) (q (q (w 0x1c7c042861d00f2 0x2f22114c85903fe 0xd403880390662 0x37c06d80dd02d6) (w 0xc5414383d901a2 0x2a41d78a6506d6 0x216443688370452 0x70443488110f72)) (q (w 0x1a6c35686bb0dfe 0x7062ee807904aa 0x8a60b38be30229 0x302211ac467136d) (w 0x8640f4850501c2 0x8aa0f4c0d101d6 0x3f411384150ed6 0x59c55f811d039e)))) (q (q (q (w 0x1e435d890303d2 0x17742e882350366 0x43420f8026846f 0x1b02086c15d096e) (w 0x2a4036810d035e 0x1b62ee85d1046e 0x24343d780770d11 0x2dac633876a80ef)) (q (w 0x8ac070807701ea 0x3f41138415104e 0x1e448186bb039e 0x47450c8b1280ef) (w 0x3440e581fd04f6 0x66c03b8abf158e 0x21410a86650076 0xbc203bc2350366))) (q (q (w 0x52c5ff829d1946 0x3d641a822b16d6 0x135c0688b3b02d5 0x3d41d78c75048a) (w 0x199437f803b0336 0x21412a82151206 0x2a40c981b300f2 0x1744036819300ee)) (q (w 0x2d2036c1c10bba 0x2a426d86d515ea 0x1c2b982c70746 0x13ec2c48003135a) (w 0x1bfc0428665042a 0xfc4c4400384aa 0x21cc0c980779746 0x187438d87910006)))))) (q (q (q (q (q (w 0x216443a8215010a 0x1b443488110f72 0x17740e085390ba2 0x85463a81d08007) (w 0x3ac114825880db 0x4ec3f340b5844a 0x203c40581c7044a 0x11c40a1806881eb)) (q (w 0x210c26c851f08e6 0x1b6c41e8839106a 0x140442f406984aa 0x1c43f3846b076a) (w 0x1a6c1c7819b1366 0x4ee0ff86ed00f2 0x1934068811d03f9 0x58c034813b157e))) (q (q (w 0xfcc07a803b04b2 0x21433280790d36 0x6409b40698012 0x56410a841f0a7e) (w 0x1a40548151011a 0x95437f80090ba6 0x26945e340198006 0xe22034c83d1086)) (q (w 0x70c48686730a3e 0x7fc37682590e66 0x95437f821500d2 0x4ee3628258826f) (w 0x244c780b5026e 0x2f240828c98816b 0x9c1c7841f043a 0x5440ae821500d2)))) (q (q (q (w 0x240c34d80b50152 0x2412a86ff00f2 0x73c0058136816b 0x7a40348abf16d6) (w 0x4340d980a9042a 0x240c0048019016a 0xc12a86ff00f2 0xe5c00e80a48017)) (q (w 0xa5c07e835f03fa 0x275c20a815f01a2 0x1ccc2c383a3053e 0x9640cf85730aee) (w 0x1eb410a803b09b2 0x1994405883d1072 0x6612a86ff010a 0xe8c28e82a50d49))) (q (q (w 0x762d7829f0b8a 0x161c156818916a1 0x9a434f8705003a 0xd8c0bd832b04ea) (w 0x71c5b5841507ae 0x1a6c4098437034a 0x95437f80791206 0x761f982610dce)) (q (w 0xe8c26c89c1053d 0x263c36281310ce6 0xc2c0d440698e66 0x1a1c19482030796) (w 0x2ffc34581ce814b 0x10540f78069014a 0x240c013838f16d6 0x1ccc12a86ff00f2))))) (q (q (q (q (w 0x6400e821504b2 0x6600180090016 0x63c2c881d30221 0xecc2e9884508ca) (w 0x67c29f85730aee 0x85401d84d9033a 0x202c41e88390f5a 0x95437f80850cca)) (q (w 0x7605482610dce 0xd9c1aa801b02ad 0x47c5b5841d05da 0x6940e383151576) (w 0x240c34d8813102e 0x95436d804700f2 0x1c45e483068037 0x1e0c0fe811d02d2))) (q (q (w 0x2dac1eb841d05da 0x1a6c013838f0316 0x21433280791206 0x11c00d81ff0dda) (w 0x16bc00c80a9003a 0x95436d80090016 0x2e001808b0006 0x105447b80ef0229)) (q (w 0x694112815101ea 0xec0cd8af08033 0x6e042866505a2 0x1e434d800b0032) (w 0x96200cc0030012 0x1a64c7811503b2 0xa43f3891316bd 0x1a6c32a8069101e)))) (q (q (q (w 0x42a014c80b00f2 0x71c20a80290226 0x7fc3768009034a 0x147441383b48053) (w 0x9640cd8513040e 0x21433282d10076 0xa4034c1ff0dda 0x22c00580030032)) (q (w 0x32140fb40038006 0x40410384a48017 0x6612c82030016 0x29a014cc85034d) (w 0xc16a40a58006 0x3be0018074816b 0x5f40e680e1104d 0x9844058845106a))) (q (q (w 0x4b401681ce81eb 0x38410c88f711ea 0x9c5b5841512e6 0x2a407a80791206) (w 0x9e03c8903021a 0x107420b839503f1 0x73416b83e10152 0x20d425b80f50372)) (q (w 0x7fc38f880b108a 0x3ac0db81e6805b 0x73a07ac29d11ee 0x7bc07a80330792) (w 0x209c14b8227082a 0x2daa019cba301c2 0x38603c890317fe 0xbc410582fb011d)))))))) (q (q (q (q (q (q (w 0xbec184408f853a 0x23c4138297082a 0x23c1c7814a811f 0xb407080330152) (w 0x16bc00480791206 0x29400180ef004e 0xe052808b016a 0x23d2013c17d1015)) (q (w 0x1fda016c8f71896 0x174440385dd039a 0xc00687f9173e 0x49c07d80a88067) (w 0x5a40b5811d071a 0xd4432e878500e2 0x1aec2e987f703aa 0x1fcc3f780790d36))) (q (q (w 0x343fc8b9f0012 0x1fca047c0030066 0x2400687f905f6 0xc04788070066) (w 0x5245b5408f801a 0x201c03a87f708ea 0x1fcc3fc8b9f05aa 0xcc0478009001a)) (q (w 0x121c28a40038006 0x7ec40e40338a9a 0x137c3a5408f8eca 0x682052c7590e7a) (w 0x2d601688f701d6 0x964014c2030051 0x2d4101809c81c3 0xb664288f5005a)))) (q (q (q (w 0x2c44f88a30a75 0x9640148203040a 0x3214078802d0152 0xa62e982550db6) (w 0x27640e851f028d 0xed428f802f1085 0xec0dd815500e2 0x1bb40428665013a)) (q (w 0x4841c385d303fe 0x210c0bf8894805f 0x6ec0c0819b0402 0xdcc0c6801f0076) (w 0x1a6c26881f3082a 0x154042866500f2 0xe1c04b84bb0052 0x2e14445401f8242))) (q (q (w 0x205c42f8011107a 0x8400f846f005e 0xa42e980790d76 0x9943cc4011812e) (w 0x1344138846f03e2 0xebc2a58415198a 0x4405480231066 0x1ab42e9802904b2)) (q (w 0x1b6c0ff870d00f2 0xbca008c00d04aa 0x33140c6401f8726 0x22540df87768053) (w 0x174400882d4805f 0x134412b82d48023 0x25e3e3843b012e 0x276226810309a1))))) (q (q (q (q (w 0x86a05ac11d01f1 0xea077c76501b6 0x2140dd866502aa 0x14fc1f8807104b2) (w 0x27405480ef042a 0x95437f86ad0496 0xe1c04b82d50ba6 0x174403c869b032a)) (q (w 0x13140df873a81e3 0x224207ac3150a3e 0xcdc1d0405180a2 0x10f450f84d50822) (w 0x1a3416d40eb81d6 0x1bb428f8283076a 0x36443240f983fe 0x217a07dc81d113a))) (q (q (w 0x3ec07c881700a2 0x154010c02100a6 0x1aec25d820701d6 0x1c7c042861d00f2) (w 0xa0c40e405183fe 0x96207ec03b029e 0x37c01a405180a2 0x86c143831501ba)) (q (w 0x1ab434d880f1016 0xbda01ac0790d76 0x80403880e9134e 0x81c10a81bb09d6) (w 0x1ea401a881c8203 0x1bfc04680a90202 0x514448403584aa 0x40640b888f12ce)))) (q (q (q (w 0x8145f281b50069 0x1bfc0548101001a 0xd745ac403584aa 0xa451081bb0abe) (w 0x34101856b006a 0x1774053805104b2 0x19cc451868e806b 0x1b145f287af0d22)) (q (w 0x2fac12a86db04b2 0x40e1c982a480a3 0x3ac054805100e9 0x40c3484051819a) (w 0x147c00a890d0f5e 0x1b1410381c30e66 0xdf200ac98f04b2 0x140c066c34d09e2))) (q (q (w 0x295c02185730aee 0xec06284d9033e 0x214332800d042a 0x11c13086e70dfe) (w 0xc5401782550db6 0x1d5a062c0790d5a 0x3d607a889d056e 0xa401180c500e9)) (q (w 0x7fc38680150152 0x2ac39a401580a2 0x222c44880750106 0x340288015111e) (w 0x42588b1c802b 0x3ac21e88f70096 0x225c1a388608003 0x2072025c819112a)))))) (q (q (q (q (w 0x7426c88a300da 0x2a72025c0a90096 0xe4c18a8b110346 0xacc3a9883f16b6) (w 0x1bb443d8895112e 0x202c081874480a3 0xe4c06a4083903e 0x1d64422832f10ce)) (q (w 0xe1c5a682d88157 0x2ac2a682a5015a 0x7fc38f86ed0a3e 0x219400f8756818b) (w 0x81c02880c51086 0x2a412a86db03fe 0x1b6c02582590002 0x400a82550dfe))) (q (q (w 0x1e5c0fa8258803f 0x222c44884df00a3 0x1aec00f881710be 0x1c7c042861d00f2) (w 0x8200fc01503fe 0x1aec25d8055040e 0x1c7c042861d00f2 0x12c080402183fe)) (q (w 0x1b6c12c80210152 0x7c00a82550dfe 0x64407c83008043 0x7c02a81ff0dda) (w 0xac26983870976 0x2242025c0150042 0xe1c025888b0576 0x8400a802b09a6)))) (q (q (w 0x1bb410380f48043 0x1c340118315005e 0x84054801f03fe 0xbe12c80790d5a) (w 0x151459f830d0255 0x15340df854b08fa 0x1dd467580bd06a2 0x223c42f888b1122)) (q (w 0x8c023802f10ee 0x7c01080a90052 0x1e4356869b002a 0x95436d81ff0e1a) (w 0x5600682610dce 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15101255833),(1,15033909280),(2,128657893703713),(3,522480784801194034),(4,15705309290),(5,1139506924536143950),(6,183),(7,1135003323767808124),(8,9335169520463559213111),(9,98967590600851),(10,76171477274750969686999095),(11,123707273224246),(12,9335169520463491219511),(13,9150639029874053308471),(14,579425459516230006137814630455),(18,12214255649),(19,126039814907800413132783694),(21,121510666362994),(22,76472860107361393348673689),(24,127007955837043),(25,14020088504803062669341),(26,76171477279254569314369591),(27,1761313),(28,17377065107396725235215872413134773559489896203139951542550534),(29,1396179110363324454),(30,1253511),(31,173),(32,9298140883638609731611),(33,13355924648407215857675),(34,82209907568648541834452999),(35,1612415116274950179),(36,54408008319307975739777111),(38,69521278227975674916429849),(39,69521278245990073358565398),(40,126454105686044),(41,1135043456009134108),(42,118207701319704),(43,103371644061172647422779414),(44,14362001441),(45,8523359631341660733583),(46,96218677297167),(47,6862891436133170233377),(48,1532018),(49,8265123215508995792923),(50,981886983818403975),(51,8043618181885793083527),(52,8634116681163013054519),(53,8302012232499696214155),(54,7505115550092362003010017387044919),(55,1228935),(58,1794162),(59,1121519463793139808),(60,428),(63,1171591),(64,995414279334314099),(65,9297996761852323627066),(66,432),(67,284382826427598206187929266003379983757773406944378909),(68,136904298946705),(69,15705309280),(70,1666451723256750181),(71,931005869806295473476797415479),(72,169),(73,8264979098125117898785),(74,1116995523670302840),(75,139104932864215),(76,255045873415242229076319330314),(77,517967839459205205),(78,136904298406032),(79,6936868843000473018281953585455155),(80,1286283),(81,623996740063354523317495586841),(82,63145348291008882482235112238170464272),(83,1925234),(84,1753174),(85,76170813119859436326576215),(86,14021182889409729364025),(87,9298167939325395959904),(89,9297996768451876364346),(90,698121170335785047),(91,977381185167450166),(93,8486186900221437157409),(95,1013429777355866269),(97,136904298856652),(99,623996741243946144036853047321),(100,99516339609744),(101,55497297290311987246705503494408912910),(102,1304750141783379437146611188632578308196876294),(103,47834259308566),(106,481935193277063238),(108,940939013525403965817992208413),(112,139103657205862),(114,4612231017210795745367),(116,463918595676708878),(118,1228945),(119,6937153602760262602319494629507127),(120,9335174024063186583607),(121,4612231017210392829981),(123,104576031414278396255363101),(125,63145348291008883589319002928257589277),(126,767597784620458617062509715478),(127,11437814574651831443511),(131,202325776523281),(132,37783396438947091045433377),(134,871585959134137421896736235552),(135,1261713),(138,986390583378493498),(139,1261707),(140,8707921675161204768911),(141,104576695600647841765367834),(143,12322888965331752706062),(145,136904298406002),(147,12765664862997775466522),(148,68726658138172),(153,136904768397426),(154,1532043),(157,1794187),(159,76170370100738250951483416),(163,852048),(167,1396146674501730326),(169,1040449173412094105),(172,74962034928281274018439255),(173,9150125551345268908114),(176,4612167953620597448730),(178,100067639099446),(183,8633778867209890963481),(184,563016481593032760),(188,138554169057315),(193,206724829847640),(194,124804368777350),(195,14905419600110310195234),(199,13356005718149585920045),(201,1135044010798555251),(202,139104932864208),(203,98968060395688),(204,194621209362531),(212,70730204038614446286438470),(213,37782879880570134352855066),(215,3383355),(216,226507784806480),(221,788223950752014391),(222,842269347921682575),(223,12618117929805699014681),(226,136904298856605),(228,1116976276444995662),(235,1414190210337841178),(237,127005338452103),(238,4612167953621134778447),(239,12483674283),(240,16711639221),(241,1053944578930204810),(245,544983387359035417),(246,129204831092790),(254,517946396431826966),(255,413),(262,1558366973212639306),(263,810744151738220686),(271,842270997390508185),(272,68727262109773),(273,102814740168732),(278,129208052793483),(279,127008761045161),(280,109412398879115155631464527),(282,119861196939379),(285,136904298438801),(290,616528899539132577154924429334),(291,562982392370012186),(292,136904298954897),(293,139104932864145),(294,8523409193480435769459),(295,11437526309087280939033),(298,420),(299,75263934301257564599484531),(300,174),(302,846825948315481241548315213846),(303,1761467),(304,416),(305,424),(306,481935743771099215),(307,14942407690241203429452),(309,9799065616),(310,9187293783809304674337),(322,37782953631507184999530530),(323,4243215057748501389391),(326,37783396465973088802471970),(328,103371643597288691664085014),(333,129208120270962),(338,68726658236496),(339,846826250805483333048840445974),(340,13356005718149586182223),(344,68727262249052),(347,68726658031633),(348,409871001766641678),(349,8389484624),(358,12765664863547799822362),(360,15705333875),(361,111829881547431942942285874),(362,2072690),(365,66527433523256),(369,544988887400505424),(371,563016481593196636),(372,463919145969901590),(377,3948067152569081397327),(378,14942313110800872046621),(380,4612231007314721300560),(382,102815814008966),(383,117657945882758),(385,145),(386,1053944578527314058),(399,827042477460455760500823244872),(404,139104932790453),(407,1135033558256771143),(409,1693419988130267192),(410,14362787926),(413,8633913992245169700879),(421,24696946768),(432,981886983818297482),(434,126455918223462),(437,103367400792108542871592982),(447,1504246261309063238),(453,1585320401323098192),(460,1711436585662906428),(468,1135035763589070963),(470,12765561280206010277917),(474,24696914000),(476,15436898419),(477,13872496542212319518776),(497,15100256345),(502,9298212975317508284491),(504,827014676889565655717609332750),(511,1540279456911474710),(560,1558296054712582170),(561,1558295504352788506),(578,9298280530967361159283),(595,1135041810500395123),(610,202317119479825),(621,194620672491619),(623,940939013525403961419945697309),(629,7505115550092362133623752429551632),(650,14020088505352482938909),(666,128108541313192),(682,1711436585663029340),(693,1058472368484507787),(700,9150593986729276547159),(702,1117015867252736089),(703,14429692051),(715,13724918087124272185396),(718,1040455773099180166),(723,136903694917813),(735,2072749),(782,3547451),(786,15100256337),(801,9150625516328473149574),(804,12322906976431257542726),(818,3547447),(825,1035908187906162790),(829,3285347),(830,3318087),(840,1053922586415644778),(845,3514703),(854,3514711),(861,3514715),(866,14698274955),(877,3449191),(878,3481959),(883,3416427),(884,3481963),(895,3449203),(909,11585118278274758623261),(917,846820508149126327687409426454),(927,7896026202252887867535),(961,11437499272096421175318),(983,80273610948686),(984,9298212941231439978587),(987,981864992377716826),(995,136904298914000),(1000,1135006073687965820),(1008,8634112177563386011744),(1011,12322906976431257542670),(1043,15033565265),(1049,7261716727097430492021553269260367),(1060,1121520016770629777),(1066,12618009843414642122777),(1103,1053941280395296874),(1105,108203325485547936780312655),(1111,98967590600782),(1114,136355080052904),(1142,16912908412),(1158,1134987379708313724),(1159,1008886590141939808),(1160,837749804301860922),(1161,837755852756664378),(1162,1135009373028253852),(1169,3449175),(1182,10537345171),(1183,12550611091),(1186,102814740168794),(1193,3416411),(1195,837768498281513018),(1204,67707889381477186628796509),(1209,1135030266030686301),(1210,16913375441),(1227,47153494062834282639663137),(1236,702645114417979425),(1246,13355827335),(1252,8633913992245169840270),(1253,80273879416966),(1254,11585073225236054728730),(1257,1711436585058926652),(1261,202318528995408),(1272,1035926881885814886),(1295,15101264077),(1319,16711647385),(1321,2028466290842674116885172300431366),(1324,136904701575337),(1325,2028466291749516060052333485178886),(1340,136904298659993),(1349,10336018567),(1361,1044962122311319752),(1375,1228939),(1379,129204361674891),(1382,127000640020519),(1393,1135030815786868892),(1400,136354945843366),(1406,16617195862012337906097615151594356742),(1437,1040455773099180175),(1441,136905574064281),(1442,12618090910408166268950),(1444,1121523315976298665),(1467,12618090910408166268998),(1474,12765628834750780792858),(1477,8486322025257252274310),(1481,12147990681),(1489,16711590045),(1505,981868841540862042),(1508,12322888959833724805134),(1525,14698094739),(1562,9150422813659485626426),(1569,1117015863091470423),(1583,9664471121),(1584,6641602578037235966023),(1594,111829881506892948957519927),(1606,981883686357368922),(1607,76170370100764090078830625),(1633,9150598488137263153296),(1649,12322888959833657188366),(1653,8486466127797655748697)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2457315 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x7e11d807b06c1 0x10ec3e3825709a1 0x8e4ba81188043 0x134c1bb836f0a91) (w 0x66c10080230186 0x2a4077803b0376 0x15ac00f809d0042 0x199403c86ad001a)) (q (w 0x9641dc85dd010a 0x10ec01584d0803f 0x7e00f80a68047 0xa63a2839313b5) (w 0xbe40f880b1032 0x2f2200ec01d107d 0x12e269838700ba 0x30c1c3833b1791))) (q (q (w 0x6ec00e804b091e 0x9640cd80a90d8a 0x1e434d803b0042 0x22401780850cca) (w 0xbe00f81ff0dda 0x222c44882b70ea1 0x1d4010802f003a 0xdfa017c01f0112)) (q (w 0xd4415484fd0726 0x202c40c80830e8a 0x6a2025c81f101e 0x2e8c0e28203070e) (w 0x1c6c430405d840a 0x21a03dc8970f32 0x140c3c7854d0a42 0x136416980ab031e)))) (q (q (q (w 0x67418a805d00f6 0x23400e825902ee 0x8410a803b0152 0x1c7c042861d0cca) (w 0x95437f86db03fe 0x1b9c01783030096 0x7c03c869b04c2 0x80c630805c810f)) (q (w 0x53a02ecba3040a 0x1cc06d81e50132 0x1ddc03d889f01d2 0xbfa039c87b0ea6) (w 0x338a032c16900ca 0x1cc052806500e2 0x14d4099891504f6 0x81402e8ae3004e))) (q (q (w 0x21c01180a904b2 0x1a6c181809d0096 0x187433280790d76 0x1b9c0ff871f010a) (w 0x12e017801f04c2 0x1e5c12c8ba306c9 0x217c445889109be 0x1aec017804b102e)) (q (w 0x1c7c042861d00f2 0xa12017c01f03fe 0xac41cc80530596 0x1344294846f049a) (w 0x1054214842f0666 0x207405185890506 0x1c342e887a9103e 0x15405381ff0e3e))))) (q (q (q (q (w 0x190a025c4bb0002 0x1344035805d830a 0x1ae126857f017e 0xae4039c52714a5) (w 0x105418583bb05b6 0x104c4438867108a 0x17405c8247081e 0x59c55f8071023a)) (q (w 0x34406b80d302d6 0x14c07d82830f06 0x85401d817700d6 0x411a80550096) (w 0x1e435d85d10976 0x1c34042861d0cca 0x29c2ee81ff0e3e 0x5c412d8b448097))) (q (q (w 0x1c26d86d304ce 0x203c2c480e50442 0x1e4356881f103a 0x14e0dd81de800f) (w 0x2cec2ce89bd0a35 0x1b401d84d70336 0x12c054808d000e 0x21412a86650dfe)) (q (w 0x29c2ee853909f6 0x6b412c40078ba2 0x15603e82588097 0x962035c9c904b1) (w 0x6f412c407d958e 0x2365a48258810f 0x96204cc20f04b1 0x19c12c40a3845e)))) (q (q (q (w 0x2a65c5825880cf 0x96204ac09504b1 0x3c12c40b983b6 0x2e0058258801f) (w 0x16205ec15304b1 0x39c6214059806e 0x2ea05fc9cb05d2 0x31643680c381c2)) (q (w 0x5ac06880b1017d 0x1645e4807102d2 0xc0c41380c50163 0x6400180790d36) (w 0x211200cc00d045a 0x20dc42187ad0212 0xc0c41380b0817f 0x1a6c00680bf045a))) (q (q (w 0x2c6001801900f2 0x224441e838f05f1 0x2c4436888f10be 0xc02c80190bba) (w 0x1edc17c890c8033 0x2c61718973127a 0x9b205fc1730f39 0x2e04888af0016)) (q (w 0x5ac3b280e70229 0xc54038885502d2 0x316408880b023e 0x2ce0598ba312ad) (w 0x2f0c069c3af0489 0x273408e816701a2 0x187414e82f1057e 0x12206bc215010a)))))) (q (q (q (q (q (w 0x323c4d4838b1746 0x7fc36080b301ae 0x13fc0a340b380b2 0x216401d8c7510da) (w 0x199437f80b31022 0x29c413808504aa 0x8b401f80910606 0x640018059001a)) (q (w 0x205a00cc5dd0ba2 0x3341bf40b3818a 0x10c2b985770a06 0x1b6c26c8315033e) (w 0x98437382550dfe 0x31610a80790d36 0x224405d803300a1 0xec02380c48067))) (q (q (w 0x1b6c0428665003a 0x209c019807504aa 0x1a6c05985d30606 0x95403c871f1246) (w 0x2402c803703fe 0xce00c80030116 0x95436d88a30039 0x56418180c305aa)) (q (w 0x22c0048059006e 0x7600c80030066 0x47406881fd009d 0xfc4038816902d6) (w 0x7416a800b071e 0x1a6c04580370b7e 0xc02c803300f2 0x209c4ed400b8032)))) (q (q (q (w 0x1bb400483030156 0x16400c803303fe 0x2442005c00b0006 0x17c01e893d0142) (w 0x167200cc8110126 0x4fc3b4401d807a 0x135c00e857d0067 0x1774275806d02ea)) (q (w 0x1bfc10a80370ba2 0x199401d819b04aa 0x640538059010a 0x76001800b0606) (w 0x18c3c8811b10e9 0x2fac49e85d110b2 0x7ac3b7803d121e 0x66c03e801d10e6))) (q (q (w 0x98433289530076 0x6410a8059010a 0x7605380030606 0xe2c5d1803f0091) (w 0x1f406b8c8f1352 0x1b04332803b0336 0x29c02c81ff010a 0x174404885dd0606)) (q (w 0x11c03b80ae808f 0x177404885d1104e 0xc1818019003a 0x6e00d82d4803b) (w 0xec0cd8b3b0609 0xdc09d807505a2 0x4a023c0850cca 0x24405c805d0192))))) (q (q (q (q (w 0x4e181803f03c6 0x29403380b1017d 0x1c7c62f80131352 0x254c042861d03fe) (w 0x6c023805904c2 0x2404583030032 0x1260058003003a 0x294007839113b5)) (q (w 0x1240508117004e 0x1c7c37680090036 0x254c042861d03fe 0xc0c00c804704c2) (w 0xc005801d0116 0x7403482d4801f 0xc00583030032 0xfc02d80988037))) (q (q (w 0x1e7a024c0911746 0x12405289db02e6 0x11c007801b18be 0x1bb438f861d12a6) (w 0x640ff808504c2 0x74004808b0606 0x260058003006e 0x5a2005c421018d)) (q (w 0xa6a007c1670e7e 0xa00cc4d718ea 0xe0068009004a 0x23c0df8acd049d) (w 0x2640e8765186a 0xa00dc16f0eed 0xa00ec5d1006a 0x7a003c01d000e)))) (q (q (q (w 0x29e200ec00301e2 0x8244ab401f853a 0x10ec01088490b4e 0x2bf410640358006) (w 0xc5c20d821709a2 0x33c1ff80d3054e 0xd419a83af01b6 0x204c407880b0eca)) (q (w 0x1ab4001800d0f52 0x121201ac0790d76 0x10ec268808101fe 0x20d40838518806f) (w 0x2b8c00c83270e96 0xc0c05c80490b3a 0x3419a85dd0ba2 0x14c01d819b006e))) (q (q (w 0x199437f801f006a 0x7fc04282550dda 0x174405385dd0326 0x1e0018007003a) (w 0x52008c0110005 0x460088003000e 0x244c19a802d0ec9 0x66c025812701fa)) (q (w 0x5ac035811d01a2 0xe4c3f3807102d2 0x1aec34d83030e8a 0x34042866500f2) (w 0x203c1a880030022 0xb5440580071032 0x2bc400840158ba6 0xec0cd800705a2))))))) (q (q (q (q (q (q (w 0x5400cc0850cca 0xf8c0b8401585aa 0x2b403a801d85ce 0x15340ff86ed0e3e) (w 0x5440f881d1032 0x2a8a00fc003000e 0x28c05e88b515c6 0xaa426b80010006)) (q (w 0x984373880b101e 0xb640c881f0006 0x241c98527063d 0x1c3418187450106) (w 0x199403c86ad0d36 0x7fc40584fb010a 0x5440e80071032 0x1b4c33e802d0022))) (q (q (w 0x203c1a882a90332 0x1534056801d003e 0x207c40c881d1016 0x1b9c0ff871f0dda) (w 0x4400a84fb04c2 0x64004c003000e 0xed200ec0750033 0xeb428a83a5051a)) (q (w 0x1ec3d887990422 0x1bb40008335017a 0x1e435d81ff0e3e 0x2400680850c3a) (w 0x7443088950f8a 0x1d4c1c98015112e 0x20fc00180110606 0x284009401f800e)))) (q (q (q (w 0x118406080728027 0xb240a68045098a 0x1e6400d8213024a 0x7c3bb807b0f62) (w 0x218444b87530726 0x20fc43d87c5112a 0x7fc376863d0c42 0x21430e80790d76)) (q (w 0xc0c00e8009002a 0x6e00380110026 0xc3418b854f14b5 0x104324854108c6) (w 0x10c443886707da 0x5e41c984d70576 0x24419a88b51546 0x2b8c373869b0002))) (q (q (w 0x18740ff871f014a 0xc0c03c86bb010a 0xc0068261004e 0x8cc17a81868003) (w 0x149c29481d7170a 0x219c3cf804111da 0x13140c1834b113a 0x10541c38179056e)) (q (w 0x330c01584d109a6 0x6c05280270002 0x984181801315c6 0x7fc38f870d0dda) (w 0x21430e80790d76 0x240018007002a 0x600e80110032 0xb4404e808d0069))))) (q (q (q (q (w 0x92c07882d50ba6 0x2600180070002 0x14c0cd80b90b39 0x199400480118076) (w 0xb541688021010a 0xc003824b01e2 0xaec40c40098002 0x202c3a28393000e)) (q (w 0xc00080890027 0x129a00ac009103e 0x9245a18a4f07d6 0xbc0c98013006a) (w 0x2440f80030002 0xb2c2cb4013802a 0x11bc3c381290aaa 0x16bc00182490476))) (q (q (w 0x66433d87050052 0x1bb438f86e70552 0xcd40ee81ff04c2 0x5440780130046) (w 0x1c40f88191016 0x2401784fb001a 0x42009c0030002 0xb4401080850cca)) (q (w 0x460018001000e 0x24017808900ea 0x5600980030002 0x5400380090751) (w 0x1c41d280ca8033 0x1ec03283ad0426 0x21ec41f87990f62 0x1a6c19a88610f8a)))) (q (q (q (w 0x21430e80790d76 0xe4c024800d000e 0x48c01183030ea6 0xbc003883f0032) (w 0x4c00180010012 0x6c44334019802a 0x29403883930fce 0x2740248065004e)) (q (w 0x1a6c0ff871f04c2 0x21430e80790d76 0xc0c00880230006 0xbc00980150032) (w 0x400180070012 0x11bc07981ec8003 0x5c3c280b709a2 0xc3f780a7001a))) (q (q (w 0x1e0068001100a 0x174c3fb80f70fe5 0x134423780f3100e 0x200400b8785016e) (w 0x1aec16a8009801a 0x343f7880500f2 0x4600380030002 0xb24152862513a5)) (q (w 0x1fbc28f8011100e 0x1ffc00180170f0a 0x7fc38f8801100a 0x46000800d000e) (w 0x187406c85dd0fed 0x1e4042871f0d76 0x5c3c287ef035e 0x42e888070006)))))) (q (q (q (q (q (w 0x1fda009c0a7001a 0x174c1c3833505e6 0xc0ca87f3012e 0x4c40080110ffe) (w 0x4a2008c001001a 0x5c05b84d108de 0x12040d54015801a 0x1fcc03a87f7024a)) (q (w 0x1e143f782c9002a 0x20040088807002e 0xc00680010026 0x2435d80788023) (w 0x4940b087f28013 0xb5403a88070fee 0x1c4008009002b 0x5c3c287ef100a))) (q (q (w 0x1e001800d0002 0x2964006832902c9 0x201c16481288013 0x2dc268846f0012) (w 0x3440080170f0a 0x1c0098801002a 0x1fbc00b87850022 0x600680030002)) (q (w 0xa42001c46f0169 0x1eba003c8350392 0x33aa004c7b706d6 0x1c12e872b062a) (w 0x1db41b58774800f 0x1ab402b40118ed2 0x177c000401380f2 0x5e0a08000802b)))) (q (q (q (w 0x200cc13d0001 0x4e4000401b825e 0x7e2f08000803b 0x2010c0610001) (w 0x25140004023927e 0xa60438000804f 0x2015c2230001 0x1754000402d843e)) (q (w 0xd60f08000805f 0x201bc0950001 0x97c000403b85fa 0x10e09a80008083) (w 0x20d2000c0310001 0xbc08640319066 0x1040ff86c1066a 0xb4c1d7809e808b))) (q (q (w 0x21bc023c837062a 0x1143fc886d10b2 0xcd412a89230dfe 0x116020801f002a) (w 0x2afc0b3801b132d 0x344076803d0046 0x9400580130066 0x56a005c041066a)) (q (w 0x15e420f84bf075e 0x1419a802f0016 0x7c0208015008a 0x21b402388588017) (w 0x95449186ff0016 0x540228005004a 0x840208335003e 0x9c0b087ae800b))))) (q (q (q (q (w 0x7400c811d0056 0x1600680048017 0x19ca009c4210099 0xec05480550012) (w 0x59c068801101c6 0x1e435683350026 0x26010801f0082 0x84008c0130021)) (q (w 0x1fc545816d01a2 0xcd403c80090d5a 0xb32004c01f0082 0x6c08e802712d2) (w 0x42009c01d0032 0x1ab403780d101ce 0x2403c86bb0026 0x840208335003e))) (q (q (w 0xcc404d80388013 0x1aec06f80db01ba 0x33c06a82650d36 0xa1c43780790fc2) (w 0x21a43fc8015075e 0x20dc18a88590f72 0x7c004802110da 0x142d78041066a)) (q (w 0x2e4c0cb4005801a 0x1c048803f005a 0xe84068803715c6 0x104087816702d2) (w 0xc26a8a1f005e 0x74348400389a2 0xcbc0b3806f0016 0x10541ff8b7701a2)))) (q (q (q (w 0x10c01883af0006 0x1e43568335005e 0x10400a82630dba 0x3a001c01f000a) (w 0xc01040058082 0x19cc03880e88007 0x45c0b4826b0f5e 0x12003c023007a)) (q (w 0xcd400381690052 0x8c43e840058082 0x32344f8889f115e 0x98c3748021007e) (w 0x5c01780350122 0x340028003002a 0xc02080008007 0x42))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1755 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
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
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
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
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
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
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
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
  intro h23 h55 h56 h59 h61 h79 h80 h88 h95 h96 h97 h103 h111 h119 h125 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2457315 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4045,(R u1 Z8 1),(R u1 Z8 1)⟩,(R (R Z1181 u95 95) u119 119),(R Z2195 u59 59),(R u63 Z3265 63)⟩,⟨⟨(R Z349 u103 103),Z4148,(R Z349 u103 103),(R Z349 u103 103)⟩,Z1403,Z2339,Z3641⟩,⟨Z562,(R u98 Z1737 98),Z2604,Z3840⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1982 u55 55),(R u125 Z2957 125),Z3942⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4079 u103 103),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1264,Z2230,Z3392⟩,⟨(R u1 Z421 1),Z1447,Z2374,Z3699⟩,⟨Z625,Z1780,(R u56 Z2653 56),Z3874⟩,⟨(R Z940 u23 23),(R (R Z2060 u103 103) u120 120),Z2995,(R Z3981 u23 23)⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4111 u103 103),(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z1306 18),Z2258,Z3458⟩,⟨Z472,Z1506,Z2451,Z3758⟩,⟨(R u79 Z660 79),(R u98 Z1838 98),(R (R Z2721 u55 55) u61 61),(R Z3900 u23 23)⟩,⟨(R u82 Z998 82),Z2094,Z3113,Z4005⟩⟩,⟨⟨⟨Z249,Z4128,Z249,Z249⟩,Z1355,(R Z2300 u61 61),Z3575⟩,⟨(R Z533 u15 15),(R u96 Z1540 96),Z2525,Z3799⟩,⟨(R u79 Z761 79),(R u34 Z1906 34),(R u56 Z2871 56),(R Z3922 u23 23)⟩,⟨Z1072,(R u98 Z2148 98),(R u127 (R u125 Z3166 125) 127),(R Z4026 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4051,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u96 (R u88 Z1222 88) 96),Z2205,(R u63 Z3270 63)⟩,⟨⟨(R Z378 u24 24),Z4152,(R Z378 u24 24),(R Z378 u24 24)⟩,(R Z1416 u32 32),Z2348,Z3658⟩,⟨Z587,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2620 u55 55) u59 59),Z3849⟩,⟨(R u82 Z901 82),Z2013,Z2966,Z3947⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4088,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1274,Z2239,Z3412⟩,⟨(R u65 Z434 65),Z1455,Z2378,Z3719⟩,⟨Z638,(R (R Z1795 u97 97) u103 103),(R u56 Z2665 56),Z3878⟩,⟨Z960,Z2068,Z3015,Z3985⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4115,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1323 82),Z2266,Z3493⟩,⟨Z491,Z1510,Z2459,Z3762⟩,⟨Z692,Z1852,(R Z2749 u119 119),Z3907⟩,⟨(R u88 (R u82 Z1009 82) 88),(R Z2112 u97 97),(R (R Z3120 u123 123) u128 128),Z4011⟩⟩,⟨⟨⟨Z263,Z4133,Z263,Z263⟩,(R Z1366 u59 59),(R u125 Z2312 125),Z3589⟩,⟨(R u79 Z544 79),Z1546,Z2541,Z3806⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R u34 Z1922 34),(R u56 (R (R Z2884 u24 24) u55 55) 56),(R Z3928 u103 103)⟩,⟨(R u18 Z1083 18),(R u98 Z2158 98),(R Z3198 u61 61),(R Z4031 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4056,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1236,(R (R Z2221 u111 111) u123 123),Z3325⟩,⟨⟨(R u88 Z385 88),Z4157,(R u88 Z385 88),(R u88 Z385 88)⟩,(R u96 Z1426 96),Z2358,Z3675⟩,⟨Z607,Z1754,(R (R Z2641 u119 119) u123 123),Z3860⟩,⟨(R u82 Z909 82),Z2020,Z2972,Z3952⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4101,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1286,Z2249,Z3432⟩,⟨(R u65 Z443 65),(R Z1471 u61 61),(R u63 Z2388 63),Z3725⟩,⟨(R u79 Z648 79),(R u34 Z1810 34),Z2682,Z3882⟩,⟨Z964,Z2077,Z3085,Z3995⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4119,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1331 82),Z2271,Z3500⟩,⟨Z512,(R u96 Z1527 96),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3771⟩,⟨Z703,Z1866,(R u56 Z2757 56),Z3912⟩,⟨Z1032,(R u34 Z2119 34),(R u127 (R u125 Z3152 125) 127),Z4016⟩⟩,⟨⟨⟨Z300,Z4138,Z300,Z300⟩,(R Z1388 u95 95),Z2330,Z3604⟩,⟨Z548,(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),(R u34 (R u18 Z2561 18) 34),Z3828⟩,⟨Z790,(R u98 Z1942 98),(R (R Z2933 u59 59) u61 61),Z3932⟩,⟨(R u82 Z1107 82),Z2166,(R u125 Z3209 125),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4060,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1256,Z2226,Z3335⟩,⟨⟨Z406,Z4165,Z406,Z406⟩,(R u96 Z1437 96),Z2368,Z3684⟩,⟨(R Z616 u80 80),Z1765,(R (R Z2645 u119 119) u123 123),Z3864⟩,⟨(R u82 (R Z916 u66 66) 82),(R u56 Z2030 56),Z2990,Z3956⟩⟩,⟨⟨⟨Z158,(R Z4106 u103 103),Z158,Z158⟩,(R u18 Z1297 18),Z2254,Z3437⟩,⟨(R u65 Z450 65),Z1490,(R u63 Z2399 63),Z3738⟩,⟨(R u79 Z656 79),(R u98 Z1827 98),Z2700,Z3886⟩,⟨(R u18 Z972 18),Z2088,(R Z3094 u59 59),Z3999⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4124,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1342,Z2281,Z3560⟩,⟨Z521,Z1532,Z2499,Z3786⟩,⟨(R Z719 u80 80),Z1877,(R u56 Z2769 56),Z3917⟩,⟨Z1063,(R u34 Z2131 34),(R u127 (R u125 Z3162 125) 127),(R (R Z4022 u23 23) u103 103)⟩⟩,⟨⟨⟨(R u79 Z331 79),Z4142,(R u79 Z331 79),(R u79 Z331 79)⟩,(R (R Z1393 u95 95) u123 123),Z2335,Z3633⟩,⟨(R u79 Z555 79),(R u34 (R u1 Z1669 1) 34),(R u98 (R u82 Z2587 82) 98),Z3832⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1949 98),(R u125 Z2944 125),Z3937⟩,⟨(R u82 Z1119 82),Z2179,(R u63 Z3235 63),Z4041⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4047,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u96 (R u88 Z1210 88) 96),(R Z2196 u59 59),(R u63 (R u56 Z3266 56) 63)⟩,⟨⟨Z353,Z4149,Z353,Z353⟩,Z1404,Z2341,Z3644⟩,⟨Z565,(R u98 Z1739 98),(R (R Z2615 u55 55) u59 59),Z3842⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1983 u55 55),Z2958,(R Z3943 u23 23)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4081,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1265,Z2231,Z3395⟩,⟨(R u1 Z423 1),Z1448,Z2375,Z3703⟩,⟨Z627,Z1781,Z2655,Z3875⟩,⟨Z948,Z2064,Z3003,(R Z3982 u23 23)⟩⟩,⟨⟨⟨Z194,(R Z4112 u103 103),Z194,Z194⟩,Z1311,Z2259,Z3488⟩,⟨(R Z483 u2 2),Z1507,Z2453,Z3759⟩,⟨Z669,(R u98 Z1839 98),(R (R Z2722 u55 55) u61 61),Z3901⟩,⟨(R u82 Z1000 82),Z2102,Z3117,Z4006⟩⟩,⟨⟨⟨Z255,Z4130,Z255,Z255⟩,Z1358,(R Z2302 u61 61),Z3578⟩,⟨(R u79 Z539 79),(R u96 Z1541 96),(R Z2537 u97 97),Z3800⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R u34 Z1910 34),(R u56 (R Z2880 u55 55) 56),Z3923⟩,⟨Z1074,(R u98 Z2152 98),(R u125 Z3175 125),(R Z4027 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4053 u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u96 (R u88 Z1225 88) 96),(R (R Z2217 u111 111) u123 123),(R u63 (R u56 Z3272 56) 63)⟩,⟨⟨(R Z379 u24 24),Z4153,(R Z379 u24 24),(R Z379 u24 24)⟩,(R u96 Z1421 96),Z2349,Z3661⟩,⟨Z588,Z1746,Z2623,Z3854⟩,⟨(R u82 Z903 82),(R u56 Z2014 56),Z2968,(R Z3949 u103 103)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4091,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1277,Z2240,Z3417⟩,⟨(R u65 Z437 65),Z1464,Z2379,Z3721⟩,⟨(R u79 Z645 79),Z1799,(R u56 Z2666 56),Z3879⟩,⟨Z961,Z2070,Z3016,Z3986⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4116,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1325 82),Z2267,Z3495⟩,⟨(R Z507 u66 66),Z1519,Z2460,Z3763⟩,⟨Z693,Z1854,Z2753,Z3908⟩,⟨(R u82 Z1011 82),(R Z2114 u97 97),(R (R Z3122 u123 123) u128 128),Z4012⟩⟩,⟨⟨⟨Z282,Z4134,Z282,Z282⟩,(R Z1367 u59 59),(R u125 Z2321 125),Z3591⟩,⟨(R u79 Z545 79),Z1551,(R u34 (R u18 Z2551 18) 34),Z3823⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z1929,Z2912,Z3929⟩,⟨(R u18 Z1094 18),(R u98 Z2160 98),(R Z3199 u61 61),(R Z4032 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4057,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1247,(R (R Z2222 u111 111) u123 123),Z3327⟩,⟨⟨Z386,Z4159,Z386,Z386⟩,(R u96 Z1427 96),Z2359,Z3680⟩,⟨(R Z612 u80 80),Z1755,(R (R Z2642 u119 119) u123 123),Z3861⟩,⟨(R u82 Z910 82),(R u56 Z2021 56),Z2977,Z3953⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4103 u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1288,Z2250,Z3433⟩,⟨(R u65 Z446 65),(R Z1472 u61 61),(R u63 Z2390 63),Z3733⟩,⟨Z650,(R u34 Z1811 34),(R Z2695 u120 120),Z3883⟩,⟨Z966,Z2080,Z3086,Z3996⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4121,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1332 82),Z2273,Z3517⟩,⟨Z515,(R u96 Z1528 96),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3773⟩,⟨Z707,Z1867,Z2762,Z3913⟩,⟨Z1043,(R u34 Z2122 34),(R u127 (R u125 Z3153 125) 127),(R Z4017 u23 23)⟩⟩,⟨⟨⟨Z304,Z4139,Z304,Z304⟩,(R (R Z1389 u95 95) u123 123),Z2331,Z3613⟩,⟨(R u79 Z550 79),(R u34 (R u1 Z1663 1) 34),(R u98 (R u82 Z2577 82) 98),Z3829⟩,⟨Z792,(R u98 Z1943 98),(R (R Z2934 u59 59) u61 61),Z3933⟩,⟨(R u88 (R u82 Z1113 82) 88),Z2170,(R u125 Z3210 125),(R Z4038 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4062,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1259,Z2227,Z3337⟩,⟨⟨(R u1 Z415 1),Z4166,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u96 Z1438 96),Z2369,Z3686⟩,⟨(R Z617 u80 80),Z1766,(R (R Z2646 u119 119) u123 123),Z3866⟩,⟨Z917,(R u56 Z2031 56),Z2991,Z3958⟩⟩,⟨⟨⟨Z159,(R Z4107 u103 103),Z159,Z159⟩,(R u18 Z1299 18),Z2255,Z3439⟩,⟨(R u65 Z452 65),(R u125 Z1493 125),Z2435,Z3739⟩,⟨(R u79 Z657 79),(R u98 Z1828 98),Z2706,Z3895⟩,⟨(R u18 Z985 18),Z2089,(R Z3096 u59 59),Z4000⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4125,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1344,Z2283,Z3569⟩,⟨Z522,Z1536,Z2511,Z3787⟩,⟨(R Z720 u80 80),Z1898,Z2799,Z3918⟩,⟨Z1064,(R u34 Z2134 34),(R u127 (R u125 Z3163 125) 127),(R Z4023 u23 23)⟩⟩,⟨⟨⟨(R u79 Z334 79),Z4143,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1394,Z2336,Z3635⟩,⟨(R u79 Z556 79),(R u34 (R Z1729 u2 2) 34),Z2594,Z3833⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1950 98),(R u125 Z2945 125),Z3938⟩,⟨(R u88 Z1156 88),Z2185,(R u63 Z3236 63),Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4048,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u96 (R u88 Z1213 88) 96),Z2198,(R u63 Z3267 63)⟩,⟨⟨Z354,Z4150,Z354,Z354⟩,Z1410,Z2343,Z3649⟩,⟨Z572,(R u98 Z1740 98),(R (R Z2616 u55 55) u59 59),Z3847⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1984 u55 55),(R Z2962 u123 123),Z3944⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4083,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1267,Z2233,Z3397⟩,⟨(R u1 Z424 1),Z1449,Z2376,Z3716⟩,⟨Z628,Z1792,Z2656,Z3876⟩,⟨Z950,Z2065,Z3004,Z3983⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4113 u103 103),(R u1 Z201 1),(R u1 Z201 1)⟩,(R u82 Z1316 82),Z2261,Z3489⟩,⟨(R Z484 u2 2),Z1508,Z2456,Z3760⟩,⟨Z671,(R u98 Z1840 98),(R (R Z2724 u55 55) u61 61),Z3902⟩,⟨(R u88 (R u82 Z1007 82) 88),Z2103,(R (R Z3118 u123 123) u128 128),Z4007⟩⟩,⟨⟨⟨Z261,Z4131,Z261,Z261⟩,(R Z1363 u59 59),(R u125 Z2308 125),Z3579⟩,⟨Z541,(R u96 Z1542 96),(R Z2538 u97 97),Z3801⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),(R u34 Z1911 34),(R u56 (R (R Z2881 u24 24) u55 55) 56),Z3924⟩,⟨Z1076,(R u98 Z2154 98),Z3177,(R Z4028 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4054,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R u88 Z1231 88) u120 120),(R Z2218 u111 111),Z3317⟩,⟨⟨(R u88 Z382 88),Z4155,(R u88 Z382 88),(R u88 Z382 88)⟩,Z1424,Z2356,Z3670⟩,⟨Z590,Z1751,Z2624,Z3858⟩,⟨(R u82 Z906 82),Z2016,Z2969,Z3950⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4093,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1282,Z2242,Z3418⟩,⟨(R u65 Z440 65),(R Z1469 u61 61),Z2380,Z3722⟩,⟨(R u79 Z646 79),(R u34 Z1801 34),Z2671,Z3880⟩,⟨Z962,Z2074,Z3017,(R Z3993 u103 103)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4117,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1328 82),Z2268,Z3496⟩,⟨(R Z509 u66 66),Z1520,Z2472,Z3764⟩,⟨Z694,Z1855,(R u56 Z2755 56),Z3909⟩,⟨(R u82 Z1012 82),(R Z2115 u97 97),(R Z3123 u128 128),Z4014⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4135,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1375,(R Z2324 u111 111),Z3594⟩,⟨Z546,(R u63 Z1566 63),(R u34 (R u18 Z2557 18) 34),Z3826⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u98 Z1932 98),Z2920,Z3930⟩,⟨(R u18 Z1095 18),(R u98 Z2161 98),(R Z3200 u61 61),(R Z4033 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4058,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1248,Z2223,Z3328⟩,⟨⟨(R u88 Z398 88),Z4160,(R u88 Z398 88),(R u88 Z398 88)⟩,(R u96 Z1432 96),Z2365,Z3682⟩,⟨(R Z613 u80 80),Z1763,(R Z2643 u119 119),Z3862⟩,⟨(R u82 Z912 82),(R u56 Z2025 56),Z2978,Z3954⟩⟩,⟨⟨⟨Z139,(R Z4104 u103 103),Z139,Z139⟩,(R u18 Z1290 18),Z2252,Z3434⟩,⟨(R u65 Z447 65),(R Z1473 u61 61),(R u63 Z2394 63),Z3735⟩,⟨Z652,Z1824,(R Z2696 u120 120),Z3884⟩,⟨Z967,Z2083,(R Z3092 u59 59),Z3997⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4122,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1337,Z2275,Z3521⟩,⟨Z516,(R u96 Z1529 96),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3774⟩,⟨Z716,Z1868,(R u56 Z2767 56),Z3915⟩,⟨(R Z1044 u23 23),(R u34 Z2125 34),(R u127 (R u125 Z3154 125) 127),(R Z4018 u23 23)⟩⟩,⟨⟨⟨Z307,Z4140,Z307,Z307⟩,(R (R Z1390 u95 95) u123 123),Z2332,Z3620⟩,⟨(R u79 Z551 79),(R u34 (R u1 Z1666 1) 34),(R u98 (R u82 Z2583 82) 98),Z3830⟩,⟨Z795,(R u98 Z1944 98),(R (R Z2935 u59 59) u61 61),Z3934⟩,⟨(R u88 (R u82 Z1114 82) 88),Z2172,(R u125 Z3213 125),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4063,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1260,Z2228,Z3339⟩,⟨⟨(R u1 Z417 1),Z4167,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u96 Z1439 96),Z2370,Z3688⟩,⟨Z618,Z1768,Z2647,Z3868⟩,⟨Z926,Z2052,Z2992,Z3959⟩⟩,⟨⟨⟨Z187,(R Z4108 u103 103),Z187,Z187⟩,(R u18 Z1302 18),Z2256,Z3451⟩,⟨Z460,(R Z1494 u95 95),Z2446,Z3741⟩,⟨(R u79 Z658 79),(R u98 Z1836 98),Z2707,Z3896⟩,⟨(R u18 Z986 18),Z2091,Z3111,Z4002⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4126,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1347,(R Z2297 u61 61),Z3572⟩,⟨Z528,(R u96 Z1538 96),Z2512,Z3789⟩,⟨(R Z721 u80 80),(R (R Z1900 u97 97) u103 103),(R Z2802 u120 120),Z3920⟩,⟨Z1065,(R u34 Z2137 34),(R u127 (R u125 Z3164 125) 127),(R Z4024 u23 23)⟩⟩,⟨⟨⟨(R u79 Z340 79),Z4144,(R u79 Z340 79),(R u79 Z340 79)⟩,Z1398,Z2337,Z3637⟩,⟨(R u79 Z557 79),(R u98 Z1735 98),Z2597,Z3835⟩,⟨(R u18 (R u1 Z840 1) 18),Z1959,Z2948,Z3939⟩,⟨(R u88 Z1158 88),(R Z2191 u59 59),(R u63 Z3246 63),Z4043⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4049,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u96 (R u88 Z1216 88) 96),Z2200,(R u63 (R u56 Z3269 56) 63)⟩,⟨⟨(R Z377 u24 24),Z4151,(R Z377 u24 24),(R Z377 u24 24)⟩,Z1414,Z2345,Z3651⟩,⟨Z584,(R u98 Z1742 98),(R (R Z2619 u55 55) u59 59),Z3848⟩,⟨(R u18 (R Z900 u2 2) 18),Z2011,Z2965,Z3945⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4085,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1273,Z2235,Z3399⟩,⟨(R u1 Z426 1),Z1453,Z2377,Z3718⟩,⟨Z637,(R (R Z1794 u97 97) u103 103),(R u56 Z2664 56),Z3877⟩,⟨Z952,Z2067,Z3007,Z3984⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4114,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1319 82),Z2262,Z3491⟩,⟨Z486,Z1509,Z2458,Z3761⟩,⟨Z674,(R u98 Z1841 98),(R (R Z2726 u55 55) u61 61),(R Z3906 u103 103)⟩,⟨(R u88 (R u82 Z1008 82) 88),Z2106,(R (R Z3119 u123 123) u128 128),Z4008⟩⟩,⟨⟨⟨Z262,Z4132,Z262,Z262⟩,(R Z1364 u59 59),Z2309,Z3582⟩,⟨(R u79 Z543 79),Z1545,(R Z2539 u97 97),Z3803⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R u34 Z1916 34),(R u56 (R (R Z2883 u24 24) u55 55) 56),Z3926⟩,⟨(R u18 Z1081 18),(R u98 Z2157 98),Z3194,(R Z4029 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4055,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1235,(R (R Z2219 u111 111) u123 123),Z3318⟩,⟨⟨Z383,Z4156,Z383,Z383⟩,(R u96 Z1425 96),Z2357,Z3671⟩,⟨Z595,Z1752,Z2636,Z3859⟩,⟨(R u82 Z907 82),(R u56 Z2019 56),Z2971,Z3951⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4097,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1285,Z2243,Z3427⟩,⟨(R u65 Z441 65),(R Z1470 u61 61),(R u63 Z2385 63),Z3724⟩,⟨(R u79 Z647 79),(R u34 Z1802 34),Z2681,Z3881⟩,⟨Z963,Z2076,Z3071,(R Z3994 u103 103)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4118,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1329 82),Z2270,Z3498⟩,⟨(R Z510 u66 66),(R Z1521 u32 32),(R (R Z2482 u111 111) u128 128),Z3765⟩,⟨Z695,Z1860,(R u56 Z2756 56),Z3911⟩,⟨Z1023,Z2117,(R u127 (R u125 Z3151 125) 127),Z4015⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4136,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1381,Z2329,Z3596⟩,⟨Z547,(R u96 (R u88 Z1643 88) 96),(R u34 (R u18 Z2560 18) 34),Z3827⟩,⟨Z788,(R u98 Z1936 98),Z2922,Z3931⟩,⟨(R u88 (R u82 Z1103 82) 88),(R u98 Z2163 98),(R Z3201 u61 61),Z4034⟩⟩⟩,⟨⟨⟨⟨Z88,Z4059,Z88,Z88⟩,Z1251,Z2224,Z3333⟩,⟨⟨(R Z401 u80 80),Z4161,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u96 Z1433 96),Z2367,Z3683⟩,⟨(R Z614 u80 80),Z1764,(R Z2644 u123 123),Z3863⟩,⟨(R u82 Z914 82),(R u56 Z2028 56),Z2989,Z3955⟩⟩,⟨⟨⟨Z146,(R Z4105 u103 103),Z146,Z146⟩,(R u18 Z1293 18),Z2253,Z3436⟩,⟨(R u65 Z449 65),(R u125 Z1480 125),(R u63 Z2396 63),Z3737⟩,⟨Z653,(R u98 Z1826 98),(R Z2699 u120 120),Z3885⟩,⟨Z970,Z2086,(R Z3093 u59 59),Z3998⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4123,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1341,Z2276,Z3553⟩,⟨Z520,(R u96 Z1530 96),Z2488,Z3784⟩,⟨(R Z718 u80 80),Z1875,(R u56 Z2768 56),Z3916⟩,⟨(R Z1046 u23 23),(R u34 Z2128 34),(R u127 (R u125 Z3161 125) 127),(R Z4020 u23 23)⟩⟩,⟨⟨⟨(R u79 Z328 79),Z4141,(R u79 Z328 79),(R u79 Z328 79)⟩,(R (R Z1392 u95 95) u123 123),Z2333,Z3632⟩,⟨Z554,(R u34 (R u1 Z1668 1) 34),(R u98 (R u82 Z2586 82) 98),Z3831⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1948 98),(R (R Z2938 u59 59) u61 61),Z3935⟩,⟨(R u88 (R u82 Z1115 82) 88),Z2174,(R Z3229 u128 128),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4064,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1262,Z2229,Z3341⟩,⟨(R u1 Z420 1),Z1444,Z2371,Z3697⟩,⟨Z624,Z1770,(R u56 Z2652 56),Z3873⟩,⟨Z937,Z2055,Z2994,Z3960⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4109 u103 103),(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z1303 18),Z2257,Z3452⟩,⟨Z471,Z1500,Z2448,Z3756⟩,⟨(R u79 Z659 79),(R u98 Z1837 98),Z2710,Z3899⟩,⟨(R u88 (R u82 Z997 82) 88),Z2093,Z3112,Z4004⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4127,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1349,(R Z2299 u61 61),Z3574⟩,⟨Z532,(R u96 Z1539 96),Z2513,Z3791⟩,⟨(R Z723 u80 80),Z1905,(R Z2805 u120 120),Z3921⟩,⟨Z1070,(R u98 Z2145 98),(R u127 (R u125 Z3165 125) 127),(R Z4025 u23 23)⟩⟩,⟨⟨⟨(R u79 Z343 79),Z4147,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1402,Z2338,Z3639⟩,⟨Z558,(R u98 Z1736 98),Z2598,Z3837⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1979 u55 55),(R u125 Z2956 125),Z3941⟩,⟨(R u88 Z1161 88),(R Z2193 u59 59),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4044⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
