import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s1640159 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 14564270217) (lf 3424627) (lf 9518817198302440800262)) (node (lf 47832447000599) (lf 1540279456911376406) (lf 2031808) (lf 47832447000599)) (node (lf 8560118009301034123400) (lf 130307900137643) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 31339772813337) (lf 3187075) (lf 31339772813337) (lf 31339772813337))) (node (node (lf 11208417415) (lf 14832771277) (lf 16644177936) (lf 11208417415)) (node (lf 14698373275) (lf 121510733439131) (lf 2031845) (lf 14698373275)) (node (lf 15906250925) (lf 132507057856689) (lf 15906250925) (lf 15906250925)) (node (lf 103366643826858) (lf 3473719) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 918820095555379338) (lf 5436448785) (lf 1425462) (lf 918820095555379338)) (node (lf 352291) (lf 761937) (lf 352291) (lf 352291)) (node (lf 132503030849705) (lf 1099011914909499570) (lf 132503030849705) (lf 132503030849705)) (node (lf 9298010295745849426076) (lf 3490127) (lf 9298010295745849426076) (lf 9298010295745849426076))) (node (node (lf 10035389090457605750792) (lf 120410819158163) (lf 1966134) (lf 10035389090457605750792)) (node (lf 1026919682631073954) (lf 1612345298024710182) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 133603213598867) (lf 16712114409) (lf 133603213598867) (lf 133603213598867)) (node (lf 1630279) (lf 3424615) (lf 1630279) (lf 1630279)))) (node (node (node (lf 1204363) (lf 58829174300683) (lf 3228021) (lf 1204363)) (node (lf 1269787) (lf 1777753) (lf 2031683) (lf 1269787)) (node (lf 102816082665643) (lf 129207784521898) (lf 102816082665643) (lf 102816082665643)) (node (lf 136901614280857) (lf 3449251) (lf 136901614280857) (lf 136901614280857))) (node (node (lf 756688309946753158) (lf 1504246261309063238) (lf 16644243480) (lf 756688309946753158)) (node (lf 33537051025429) (lf 120960977617050) (lf 16913317990) (lf 33537051025429)) (node (lf 97318524510351) (lf 132506990739632) (lf 97318524510351) (lf 97318524510351)) (node (lf 1548349) (lf 3440955) (lf 1548349) (lf 1548349))) (node (node (lf 43431850270727) (lf 132505178579089) (lf 13825851470) (lf 43431850270727)) (node (lf 1400995) (lf 1053968771944571042) (lf 1400995) (lf 1400995)) (node (lf 132504104607917) (lf 139104664576181) (lf 132504104607917) (lf 132504104607917)) (node (lf 106115490054320) (lf 3473751) (lf 106115490054320) (lf 106115490054320))) (node (node (lf 1204243) (lf 1089990970819895442) (lf 16107651130) (lf 1204243)) (node (lf 127005338427527) (lf 1621353596925313064) (lf 127005338427527) (lf 127005338427527)) (node (lf 7852204085) (lf 136905641238745) (lf 7852204085) (lf 7852204085)) (node (lf 56630687883271) (lf 3260777) (lf 56630687883271) (lf 56630687883271)))) (node (node (node (lf 4764917767) (lf 120410416439435) (lf 3252619) (lf 4764917767)) (node (lf 50031738707987) (lf 136903762026649) (lf 16913121358) (lf 50031738707987)) (node (lf 129204361715851) (lf 139104127639757) (lf 129204361715851) (lf 129204361715851)) (node (lf 1116994424494424216) (lf 3522833) (lf 1116994424494424216) (lf 1116994424494424216))) (node (node (lf 13624254603) (lf 114912858267791) (lf 16107405340) (lf 13624254603)) (node (lf 1269903) (lf 1810525) (lf 16242311282) (lf 1269903)) (node (lf 792729753094504590) (lf 1990771) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 139100906021045) (lf 3350935) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 113811198713999) (lf 1728595) (lf 1876142) (lf 113811198713999)) (node (lf 1384611) (lf 893029) (lf 1384611) (lf 1384611)) (node (lf 132504104607889) (lf 9298262528114529304756) (lf 132504104607889) (lf 132504104607889)) (node (lf 811075) (lf 3440987) (lf 811075) (lf 811075))) (node (node (lf 12013723795) (lf 14832804051) (lf 14362869846) (lf 12013723795)) (node (lf 7046766631) (lf 136905372803273) (lf 7046766631) (lf 7046766631)) (node (lf 12685090997) (lf 139104664527037) (lf 12685090997) (lf 12685090997)) (node (lf 1035945575462789254) (lf 3506539) (lf 1035945575462789254) (lf 1035945575462789254)))) (node (node (node (lf 13355786375) (lf 1679437) (lf 3416479) (lf 13355786375)) (node (lf 12550627475) (lf 50033349713947) (lf 16107913306) (lf 12550627475)) (node (lf 11879686315) (lf 132507057627309) (lf 11879686315) (lf 11879686315)) (node (lf 1414163272302936090) (lf 3326245) (lf 1414163272302936090) (lf 1414163272302936090))) (node (node (lf 11476885643) (lf 114363102445710) (lf 1966243) (lf 11476885643)) (node (lf 1581209) (lf 139103053766813) (lf 16913416306) (lf 1581209)) (node (lf 167129056116776) (lf 1666395090623021106) (lf 167129056116776) (lf 167129056116776)) (node (lf 139101174472877) (lf 3342661) (lf 139101174472877) (lf 139101174472877))) (node (node (lf 11745222791) (lf 63227757748243) (lf 16241770610) (lf 11745222791)) (node (lf 1876137) (lf 1941733) (lf 1876137) (lf 1876137)) (node (lf 32439284424723) (lf 1990887) (lf 32439284424723) (lf 32439284424723)) (node (lf 1876169) (lf 3375457) (lf 1876169) (lf 1876169))) (node (node (lf 14161436819) (lf 16443482325) (lf 15436611686) (lf 14161436819)) (node (lf 12416589993) (lf 1630362445917470794) (lf 12416589993) (lf 12416589993)) (node (lf 1396146674501828646) (lf 139104597278908) (lf 1396146674501828646) (lf 1396146674501828646)) (node (lf 14564270279) (lf 3309933) (lf 14564270279) (lf 14564270279))))) (node (node (node (node (lf 1138823) (lf 8560262142083443769480) (lf 3473779) (lf 1138823)) (node (lf 963853893275631750) (lf 1540278906820018198) (lf 2064576) (lf 963853893275631750)) (node (lf 1400875) (lf 129758144512202) (lf 1400875) (lf 1400875)) (node (lf 31339772715033) (lf 3293443) (lf 31339772715033) (lf 31339772715033))) (node (node (lf 13355901063) (lf 15906513101) (lf 11678187544) (lf 13355901063)) (node (lf 120409073868947) (lf 121510733373595) (lf 2064613) (lf 120409073868947)) (node (lf 15906349229) (lf 132507057660081) (lf 15906349229) (lf 15906349229)) (node (lf 103366643826842) (lf 3506487) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 918828892453707914) (lf 132505178595533) (lf 12483674170) (lf 918828892453707914)) (node (lf 417827) (lf 729169) (lf 417827) (lf 417827)) (node (lf 106114751783057) (lf 2007157) (lf 106114751783057) (lf 106114751783057)) (node (lf 106115557171377) (lf 3359063) (lf 106115557171377) (lf 106115557171377))) (node (node (lf 9731956877) (lf 120410953375891) (lf 2031670) (lf 9731956877)) (node (lf 1368103) (lf 15503777959) (lf 1368103) (lf 1368103)) (node (lf 1089970077883973778) (lf 16712114361) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 56630151028807) (lf 3457383) (lf 56630151028807) (lf 56630151028807)))) (node (node (node (lf 1335435) (lf 120410416455883) (lf 3277173) (lf 1335435)) (node (lf 32437539397651) (lf 5973401625) (lf 13825253454) (lf 32437539397651)) (node (lf 129204361732267) (lf 1941613) (lf 129204361732267) (lf 129204361732267)) (node (lf 106115288604825) (lf 3482023) (lf 106115288604825) (lf 106115288604825))) (node (node (lf 900803498022609030) (lf 1504246261309063182) (lf 16912678936) (lf 900803498022609030)) (node (lf 12684861595) (lf 120960977551514) (lf 16108044394) (lf 12684861595)) (node (lf 96218744414351) (lf 1085497268139327664) (lf 96218744414351) (lf 96218744414351)) (node (lf 106115557187765) (lf 3473723) (lf 106115557187765) (lf 106115557187765))) (node (node (lf 113809185431691) (lf 132505178546321) (lf 14362722390) (lf 113809185431691)) (node (lf 1466531) (lf 1089997568963535010) (lf 1466531) (lf 1466531)) (node (lf 132503030833297) (lf 139104933028053) (lf 132503030833297) (lf 132503030833297)) (node (lf 581699) (lf 3490135) (lf 581699) (lf 581699))) (node (node (lf 5570224147) (lf 7852433491) (lf 16644522042) (lf 5570224147)) (node (lf 1035920284480454790) (lf 136905372803303) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7852171285) (lf 136905641238713) (lf 7852171285) (lf 7852171285)) (node (lf 113812943986823) (lf 3391851) (lf 113812943986823) (lf 113812943986823)))) (node (node (node (lf 4765048839) (lf 981897982156300426) (lf 3449251) (lf 4765048839)) (node (lf 50031738707979) (lf 136903761928345) (lf 16107880534) (lf 50031738707979)) (node (lf 8633913991695816810658) (lf 139104127639725) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 32439015923739) (lf 3490073) (lf 32439015923739) (lf 32439015923739))) (node (node (lf 10403045515) (lf 113813078204559) (lf 16644276252) (lf 10403045515)) (node (lf 1237135) (lf 6241869853) (lf 2031856) (lf 1237135)) (node (lf 96768768688270) (lf 1666395641519816786) (lf 96768768688270) (lf 96768768688270)) (node (lf 139100906021037) (lf 3547567) (lf 139100906021037) (lf 139100906021037))) (node (node (lf 11745222795) (lf 63227757764691) (lf 15436464230) (lf 11745222795)) (node (lf 1482915) (lf 958565) (lf 1482915) (lf 1482915)) (node (lf 7084346957107568115856) (lf 2040051) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 11953940565911115726914) (lf 3473755) (lf 11953940565911115726914) (lf 11953940565911115726914))) (node (node (lf 14161207443) (lf 16443416787) (lf 14631305306) (lf 14161207443)) (node (lf 11879653543) (lf 136905372803241) (lf 11879653543) (lf 11879653543)) (node (lf 16443187381) (lf 139104127525053) (lf 16443187381) (lf 16443187381)) (node (lf 1646665) (lf 3539307) (lf 1646665) (lf 1646665)))) (node (node (node (lf 10134610055) (lf 14027432139) (lf 3383707) (lf 10134610055)) (node (lf 14698111123) (lf 1558296054712647754) (lf 16644784218) (lf 14698111123)) (node (lf 12684992683) (lf 8855504637150434525356) (lf 12684992683) (lf 12684992683)) (node (lf 1414162721943142426) (lf 3211569) (lf 1414162721943142426) (lf 1414162721943142426))) (node (node (lf 13624369291) (lf 113813011087502) (lf 2031651) (lf 13624369291)) (node (lf 1581201) (lf 139103053717661) (lf 2064632) (lf 1581201)) (node (lf 106114751783085) (lf 16443662563) (lf 106114751783085) (lf 106114751783085)) (node (lf 139101174472861) (lf 3408207) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 13892706439) (lf 63228026183699) (lf 2031790) (lf 13892706439)) (node (lf 1482925) (lf 2007269) (lf 1482925) (lf 1482925)) (node (lf 63225878470707) (lf 1990871) (lf 63225878470707) (lf 63225878470707)) (node (lf 1745101) (lf 3490145) (lf 1745101) (lf 1745101))) (node (node (lf 7748434236364146507923) (lf 9003002018649834406036) (lf 15705047146) (lf 7748434236364146507923)) (node (lf 11879653513) (lf 1630362445917470762) (lf 11879653513) (lf 11879653513)) (node (lf 1396146674501828630) (lf 139104060407996) (lf 1396146674501828630) (lf 1396146674501828630)) (node (lf 14564335817) (lf 3285391) (lf 14564335817) (lf 14564335817))))) (node (node (node (node (lf 1204359) (lf 1663051) (lf 3539315) (lf 1204359)) (node (lf 10330573028832560988180) (lf 14430036119) (lf 15704342595) (lf 10330573028832560988180)) (node (lf 58827831877675) (lf 129758144512170) (lf 58827831877675) (lf 58827831877675)) (node (lf 106115288703129) (lf 3326211) (lf 106115288703129) (lf 106115288703129))) (node (node (lf 13356032135) (lf 15906611405) (lf 12886147096) (lf 13356032135)) (node (lf 120409073868939) (lf 120410684874907) (lf 16108011622) (lf 120409073868939)) (node (lf 15906218125) (lf 132506789224625) (lf 15906218125) (lf 15906218125)) (node (lf 103366643761306) (lf 3522871) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 918828892453732493) (lf 132505178595529) (lf 1573038) (lf 918828892453732493)) (node (lf 811043) (lf 193520221225040) (lf 811043) (lf 811043)) (node (lf 132504104607919) (lf 1675403389523623988) (lf 132504104607919) (lf 132504104607919)) (node (lf 12953559217) (lf 3408215) (lf 12953559217) (lf 12953559217))) (node (node (lf 14026940559) (lf 981902380739747986) (lf 2064438) (lf 14026940559)) (node (lf 56628540137479) (lf 1044962122311188646) (lf 56628540137479) (lf 56628540137479)) (node (lf 1482805) (lf 16712016089) (lf 1482805) (lf 1482805)) (node (lf 56630687948871) (lf 3506535) (lf 56630687948871) (lf 56630687948871)))) (node (node (node (lf 1335443) (lf 129206509478091) (lf 3309941) (lf 1335443)) (node (lf 32437539397643) (lf 136903762043093) (lf 16107814990) (lf 32437539397643)) (node (lf 102816082649227) (lf 1639370194458083372) (lf 102816082649227) (lf 102816082649227)) (node (lf 136902151184553) (lf 3514795) (lf 136902151184553) (lf 136902151184553))) (node (node (lf 900812294652502150) (lf 1504246261309030414) (lf 11678220316) (lf 900812294652502150)) (node (lf 14832345243) (lf 990912328639266970) (lf 16644915306) (lf 14832345243)) (node (lf 792729753094504590) (lf 132506990543024) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 106115557187757) (lf 3506491) (lf 106115557187757) (lf 106115557187757))) (node (node (lf 113809185431687) (lf 941365585509941392) (lf 14631157850) (lf 113809185431687)) (node (lf 1859747) (lf 1089999767986790562) (lf 1859747) (lf 1859747)) (node (lf 132504104607913) (lf 139104933028021) (lf 132504104607913) (lf 132504104607913)) (node (lf 614467) (lf 3539287) (lf 614467) (lf 614467))) (node (node (lf 14161191059) (lf 7852499029) (lf 16912957498) (lf 14161191059)) (node (lf 1035923583015338118) (lf 132506789404873) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12416622771) (lf 1121530463204868280) (lf 12416622771) (lf 12416622771)) (node (lf 963883583378350214) (lf 3441003) (lf 963883583378350214) (lf 963883583378350214)))) (node (node (node (lf 9597689991) (lf 1053955576194228362) (lf 3187075) (lf 9597689991)) (node (lf 14698127515) (lf 977398781112287384) (lf 16644751446) (lf 14698127515)) (node (lf 8633859947400709554314) (lf 139104396091597) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1414163272303001642) (lf 3178789) (lf 1414163272303001642) (lf 1414163272303001642))) (node (node (lf 11476787339) (lf 114363102478534) (lf 1425571) (lf 11476787339)) (node (lf 10335993998) (lf 139103053766869) (lf 2064624) (lf 10335993998)) (node (lf 96768768655502) (lf 1666395641519816754) (lf 96768768655502) (lf 96768768655502)) (node (lf 139100906021021) (lf 3178821) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 13892706443) (lf 63228026200147) (lf 15704899690) (lf 13892706443)) (node (lf 1417385) (lf 1876195) (lf 1417385) (lf 1417385)) (node (lf 1466419) (lf 2040039) (lf 1466419) (lf 1466419)) (node (lf 1679561) (lf 3490139) (lf 1679561) (lf 1679561))) (node (node (lf 12013756563) (lf 14832836821) (lf 1572965) (lf 12013756563)) (node (lf 12416524455) (lf 136904835670185) (lf 12416524455) (lf 12416524455)) (node (lf 12685058197) (lf 139104597410012) (lf 12685058197) (lf 12685058197)) (node (lf 5973352521) (lf 3178861) (lf 5973352521) (lf 5973352521)))) (node (node (node (lf 11208351879) (lf 14832738507) (lf 11678122000) (lf 11208351879)) (node (lf 12550627467) (lf 1558296054712582170) (lf 1966309) (lf 12550627467)) (node (lf 15906218155) (lf 9298226494919463764140) (lf 15906218155) (lf 15906218155)) (node (lf 103916399583387) (lf 3408183) (lf 103916399583387) (lf 103916399583387))) (node (node (lf 13624500363) (lf 1712209) (lf 2031779) (lf 13624500363)) (node (lf 105563586494608) (lf 139103053652125) (lf 105563586494608) (lf 105563586494608)) (node (lf 132503030849709) (lf 134706483716307) (lf 132503030849709) (lf 132503030849709)) (node (lf 139100905971869) (lf 3440975) (lf 139100905971869) (lf 139100905971869))) (node (node (lf 113811198697607) (lf 120410953392339) (lf 2064558) (lf 113811198697607)) (node (lf 1876141) (lf 1612345848116297798) (lf 1876141) (lf 1876141)) (node (lf 63225878437907) (lf 1892567) (lf 63225878437907) (lf 63225878437907)) (node (lf 1876181) (lf 3514795) (lf 1876181) (lf 1876181))) (node (node (lf 810733705035423890) (lf 1540279456911474758) (lf 1966272) (lf 810733705035423890)) (node (lf 15637815465) (lf 1630361895557480490) (lf 15637815465) (lf 15637815465)) (node (lf 1396146124410372118) (lf 1139544861982818492) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 15638077641) (lf 3482023) (lf 15638077641) (lf 15638077641))))) (node (node (node (node (lf 1335431) (lf 58829979639883) (lf 3178869) (lf 1335431)) (node (lf 7969822186296669536392) (lf 972895731106496662) (lf 1966147) (lf 7969822186296669536392)) (node (lf 58827831861259) (lf 129758144315562) (lf 58827831861259) (lf 58827831861259)) (node (lf 136902151184565) (lf 3350935) (lf 136902151184565) (lf 136902151184565))) (node (node (lf 13745036271623) (lf 15906480269) (lf 16107372568) (lf 13745036271623)) (node (lf 8043618171440365453450) (lf 120960977617098) (lf 16644882534) (lf 8043618171440365453450)) (node (lf 8707709976289488486540) (lf 132506990739664) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 102816283967642) (lf 3391803) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 1171471) (lf 132505178595473) (lf 1425475) (lf 1171471)) (node (lf 1368227) (lf 63229100089443) (lf 1368227) (lf 1368227)) (node (lf 132503030849681) (lf 139104933028083) (lf 132503030849681) (lf 132503030849681)) (node (lf 12953526449) (lf 3424599) (lf 12953526449) (lf 12953526449))) (node (node (lf 7674638247921714299016) (lf 1089988771796639890) (lf 12886425658) (lf 7674638247921714299016)) (node (lf 127005338443943) (lf 1908841) (lf 127005338443943) (lf 127005338443943)) (node (lf 7852171315) (lf 16712016057) (lf 7852171315) (lf 7852171315)) (node (lf 56630151012359) (lf 3539303) (lf 56630151012359) (lf 56630151012359)))) (node (node (node (lf 89070240874630) (lf 129207314800843) (lf 3342709) (lf 89070240874630)) (node (lf 50031738724379) (lf 136903762043081) (lf 16644685902) (lf 50031738724379)) (node (lf 129205167055019) (lf 139104396091627) (lf 129205167055019) (lf 129205167055019)) (node (lf 136901614182553) (lf 3547567) (lf 136901614182553) (lf 136901614182553))) (node (node (lf 1138699) (lf 114912858300559) (lf 12886179868) (lf 1138699)) (node (lf 14832345229) (lf 120410617757850) (lf 16913350762) (lf 14832345229)) (node (lf 96768768688294) (lf 132506722107568) (lf 96768768688294) (lf 96768768688294)) (node (lf 139101174472891) (lf 3522875) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 11745239183) (lf 1080978823225868432) (lf 1425509) (lf 11745239183)) (node (lf 10773348927599370633250) (lf 860261) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 132503030800529) (lf 9150688575524852891828) (lf 132503030800529) (lf 132503030800529)) (node (lf 680003) (lf 3391835) (lf 680003) (lf 680003))) (node (node (lf 10403111059) (lf 14564368595) (lf 13825998926) (lf 10403111059)) (node (lf 1384489) (lf 132506789404841) (lf 1384489) (lf 1384489)) (node (lf 12685058227) (lf 139104664527069) (lf 12685058227) (lf 12685058227)) (node (lf 1035941177416278150) (lf 3457387) (lf 1035941177416278150) (lf 1035941177416278150)))) (node (node (node (lf 11208302727) (lf 1053962173263995018) (lf 3219847) (lf 11208302727)) (node (lf 120409073885339) (lf 51133398278171) (lf 16913186902) (lf 120409073885339)) (node (lf 8633913990596238000266) (lf 139104396091565) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1414163272303001626) (lf 3195173) (lf 1414163272303001626) (lf 1414163272303001626))) (node (node (lf 13624270987) (lf 114363102478478) (lf 1573027) (lf 13624270987)) (node (lf 1581213) (lf 139103053766861) (lf 16644980850) (lf 1581213)) (node (lf 96218677297294) (lf 1666395641519685682) (lf 96218677297294) (lf 96218677297294)) (node (lf 139101174472885) (lf 3293509) (lf 139101174472885) (lf 139101174472885))) (node (node (lf 113811198697611) (lf 63228026216531) (lf 1966254) (lf 113811198697611)) (node (lf 1482921) (lf 1908965) (lf 1482921) (lf 1482921)) (node (lf 32439284441139) (lf 2040023) (lf 32439284441139) (lf 32439284441139)) (node (lf 1745097) (lf 3318163) (lf 1745097) (lf 1745097))) (node (node (lf 14161240211) (lf 16443449557) (lf 1876160) (lf 14161240211)) (node (lf 15637749927) (lf 8855486620552901755048) (lf 15637749927) (lf 15637749927)) (node (lf 16443220149) (lf 139104597409980) (lf 16443220149) (lf 16443220149)) (node (lf 14027399367) (lf 3244397) (lf 14027399367) (lf 14027399367)))) (node (node (node (lf 13355835527) (lf 15906480331) (lf 16107307024) (lf 13355835527)) (node (lf 14698111115) (lf 1558295504352788506) (lf 2031717) (lf 14698111115)) (node (lf 12685025453) (lf 132507057856721) (lf 12685025453) (lf 12685025453)) (node (lf 102816351084699) (lf 3424567) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 7453250302387237781643) (lf 5436465169) (lf 2064547) (lf 7453250302387237781643)) (node (lf 319523) (lf 995415378645057692) (lf 319523) (lf 319523)) (node (lf 106114751783081) (lf 16309313715) (lf 106114751783081) (lf 106114751783081)) (node (lf 7084401006900703232156) (lf 3457359) (lf 7084401006900703232156) (lf 7084401006900703232156))) (node (node (lf 13892968591) (lf 133605361361107) (lf 1572918) (lf 13892968591)) (node (lf 1876149) (lf 1612345848116297766) (lf 1876149) (lf 1876149)) (node (lf 133603213615283) (lf 136355684073686) (lf 133603213615283) (lf 133603213615283)) (node (lf 125358554317000) (lf 3408231) (lf 125358554317000) (lf 125358554317000))) (node (node (lf 30238247673863) (lf 1540279456911474710) (lf 16241918066) (lf 30238247673863)) (node (lf 15637881001) (lf 130307900334251) (lf 15637881001) (lf 15637881001)) (node (lf 1515577) (lf 3162371) (lf 1515577) (lf 1515577)) (node (lf 15638143177) (lf 3391859) (lf 15638143177) (lf 15638143177))))))
set_option maxRecDepth 65536 in
private def p1640159 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12f60e581d105b9 0x12fe05f80c505bd 0xf8a260c1fb03bd 0x83c153438b8716) (w 0x8e410d84c087c7 0x131608781368987 0xcf6153833d0605 0x8ea263c05f0269)) (q (w 0x58400744c38986 0x90c0ef41618196 0xc1a0f7c1f703de 0xdda264c133006e) (w 0xc9a265c11b023a 0x61407044cd861e 0xf6e1ee83da899f 0xf021dfc3fd077d))) (q (q (w 0xe241cf43c187ba 0xe7e1c683ac8713 0xf52268c419074d 0x10dc007439f873e) (w 0x133e0c584ce886f 0xdd21c6c38d0745 0xf1a269c2d905b6 0x106c1e143c78826)) (q (w 0x106e15b81de8787 0xa0426ac3c307b1 0x136602f80b489af 0x6bc251843f099d) (w 0x17c09944db835a 0xed61da81d289bb 0x137e06480cb0341 0x138616c82db06ed)))) (q (q (q (w 0x382267c4df099e 0x133c21fc4a3087e 0xe620c5c1850316 0x68a1c3c0cf070e) (w 0x14c05a4399835e 0x133e0a281c88947 0x65c26fc4d10739 0x10641e744e382fa)) (q (w 0xa9a1e2c3c5079f 0x10d400744e58422 0x15c0868132886b 0x7be0f7832e89cf) (w 0x13a60fd81ff065d 0x13ae0eb81db049d 0xea4276c4130801 0xabc10e821489df))) (q (q (w 0xb6418e44f18552 0x5b40b881a289e7 0xe5420a837e89eb 0xffa20ac0cf0002) (w 0x10641ef44f78832 0xdfc00043ff87fe 0x7dc0f8437f8702 0xc00480828703)) (q (w 0x65426f817c89f3 0xe0411b44fb82b6 0x46408b43818476 0x4da27ec137026a) (w 0x13f427fc0c70192 0x5340e081c889fb 0xaa2280c0d501ae 0x9140ef45038142))))) (q (q (q (q (w 0xe3e1c783ae8a0b 0xebe06682d50595 0xe601c803b0611 0x932283c20f0475) (w 0x1426194832d03fa 0xdd2285c30f0609 0x9409a450d8686 0x137e26f81788a1f)) (q (w 0xb2a288c30f06e9 0x106a165c35506a6 0x144e153841b856a 0x1432131c263055d) (w 0xfba286c3330616 0x145e1d5851587fa 0x14661bd817706e9 0x3aa28dc0f30265))) (q (q (w 0x4cc09b80f30042 0x14760ad819681e7 0x8e21f5c41907d5 0xc8c18d451f848a) (w 0x100420983ec8a43 0xde2200c33305f2 0x104c1f04523835e 0x104e012828687c3)) (q (w 0x8da292c27503bd 0x10641dd452780be 0x143417c43a7874e 0x143602f823a8833) (w 0x5660ab81590829 0xdd2068c0d1001d 0xb54164452984ee 0x14ae09183748593)))) (q (q (q (w 0xaa4153803b0429 0xc76112831c8a5b 0xca2297c0a10345 0xbac1974531829a) (w 0xfbc1fe83d28a67 0xf4e10382fd0536 0x8da1f7c51b026d 0xf2a1fec03b0066)) (q (w 0x74a1c6c17b071a 0xf741e543b98772 0xe961d983a48797 0x7c411b801f0469) (w 0xd1c1ba451b846a 0x14de106851a8a6b 0xba20e9c3b703a5 0x3c616e82e101e2))) (q (q (w 0xaba174c3dd07a9 0xf410943b7814a 0x8a21eac3050606 0xbac193453983ca) (w 0xb2606682c88a77 0xd3a076c0c701d9 0xb6c1a8434f85b6 0xb3606682cc85b7)) (q (w 0x44a0b1c0cb02c5 0x32408b41138192 0x4560648114822f 0xc6a075c0c701d5) (w 0xb5c17b431b85b2 0xb2e06682ca85ef 0xc321a2c2d30689 0xb64290430d85a2)))))) (q (q (q (q (q (w 0x62e26d818a86a3 0x2079c4ff01e5 0xe1400043838706 0xe161ca80ce8003) (w 0xe4a067c397019d 0xecc1c8439387ba 0x33e20b80ce8723 0xfa21cac4110811)) (q (w 0xf5c1c1439787f6 0x74e1eb81d28707 0x3a000c3b10001 0x34c00740c7818e) (w 0x336066800e81a7 0x3a064c0c9001d 0x10e400740cb8196 0x3e21e800e8763))) (q (q (w 0x382003c00701c1 0x34070400b8016 0x38616a82cc801b 0x31a166c22306a1) (w 0x81c29c4351804a 0xeee1e783ba8767 0xf3e00580070195 0x4521ebc2250659)) (q (w 0xf760d381a30236 0x8e411a8037042d 0xfee01a811487d3 0x2c00680070869) (w 0xccc27683bc8813 0xeee1dd829a8823 0x6940d0809902c5 0x61c0c68408882f)))) (q (q (q (w 0x7c411c443588a2 0x85c21cc0370006 0xde226dc51b087b 0x20413f44ff84e6) (w 0x14e600e80c68a43 0xf221eac30f07a9 0xb1c13e82f90a2a 0x14f612b820703ca)) (q (w 0xdd229fc0a10555 0x5dc1a745418696 0x150e27683d082ef 0xdea2a2c2e7064d) (w 0xc9a0bbc37502ee 0x11442044547847a 0xaec15e81de8813 0xaf613a85288577))) (q (q (w 0x14a619681fd0651 0x14b20a8c151065d 0x8522a4c30f062a 0x47c194454b843e) (w 0x15162a282dc8a9b 0x13322a7c16f02c5 0x99a2a8c1fb03fe 0x9f22a9c2ab00ee)) (q (w 0xc540bb455583ca 0x1dc10a82aa82ef 0x155e29682670012 0x10622acc31506e9) (w 0xaa41558251040a 0x156e17881de8833 0x1576147828d03bd 0xa46149829103bd))))) (q (q (q (q (w 0x130613a82210981 0xde22a9c553054d 0x155a2afc34d0362 0xd34204456186ae) (w 0x155612b85548ac7 0x14d22b2c22103bd 0x106c29ac1df062a 0x7e428d456784be)) (q (w 0x59c1a24569846a 0x77a0b3c3330672 0x9cc1f1456b8696 0xa2c290427384f2) (w 0x106c2a081de87c7 0x1c603881a28a43 0x10222a0c035046d 0xafa2b6c1b9036e))) (q (q (w 0x6bc0d0456f83ae 0x106c13985108ae3 0x15ce2b6837884e7 0x1412292c21d0a49) (w 0x75429b45058486 0x154415e81de8a6f 0x3e41974575861e 0x15e617785308aef)) (q (w 0xaa20e9c1d30819 0x76c0bb440d84c2 0x15ee0ed831a82ef 0x6622bec25704f9) (w 0xd4c22c439f873e 0x16060fc83e88aff 0x7540fc855107d1 0x7542ba85808aa3)))) (q (q (q (w 0xda42b683768b03 0x160e266830f05e6 0x15ce17983690ae5 0x10242b6834d06f1) (w 0xc9c1978317029a 0x8941bb45738ae6 0xbcc1b481df0ada 0x7fe13a845103fe)) (q (w 0x112c1aa853d08a5 0xc9c18583150aba 0x160c22a857303fe 0x116c22284510512) (w 0x15aa2c2c45d08ae 0x15b41bd8379062a 0x15ae22882f105e6 0x10d4204834d06d9))) (q (q (w 0xc9c1978317029a 0xddc0a485628b0f 0x7222b1c56d065a 0x158c18b8321086a) (w 0x158e2c382f30ada 0x11142b185850afd 0x15fe22e845708b6 0x16161bd85310ad9)) (q (w 0x114c1a9853d08b1 0x157422a844b06aa 0x16141858315061e 0x114414484c10ad6) (w 0x117422b845b088a 0x9e40ef45878afe 0x15ac2b6822106ee 0x11440fe831f05e6))))))) (q (q (q (q (q (q (w 0x10241a6837683fb 0xca429881490ada 0xdb41b881c88293 0x5241918317086a) (w 0x11242bf858703fa 0x117422b845b088a 0xeec1d9456b889a 0x10d41b643bb840e)) (q (w 0x894193457f86de 0x11442c081ff03be 0x116c222857304ea 0xf8a2c0c45708ba) (w 0x11041ec82570786 0xacc1a982c508b2 0xd2c1bc81bb085a 0xa440ef844b0846))) (q (q (w 0x90c12284c10aba 0x11441448581047a 0x117422d8445089a 0x6342b642b388ae) (w 0xf0e0fe837906da 0x5241b683170869 0x9140ef834b03fa 0x117415985630486)) (q (w 0x1144222845b08ae 0x20426b42b38ad6 0x114c22082c503ca 0x54420e8355047e) (w 0xa3c22584450512 0x115c22d82930846 0x15cc158841b03fe 0x115c22d844508a2)))) (q (q (q (w 0x9bc29643d988ba 0xc54187842d83be 0x7ec26081fd0292 0x116c22b845d07b2) (w 0x11241598451088a 0x112603c826687b3 0x94c1a2824103a5 0xf6c13f8335058a)) (q (w 0xfb41f883c709da 0xb1c040815b05f2 0x114c22081650886 0x45420481a508b2) (w 0x814151835306aa 0xc2c1b9841d006e 0x108c2258121029a 0xc9c0a88239046a))) (q (q (w 0x7e4149828f09d2 0xac420d81ff03e6 0x115c2c1857308aa 0x111c2278451088a) (w 0xf64159845d0512 0xbe428b819682a3 0x116422082c702b6 0x2241a984530886)) (q (w 0xd540d481af040a 0x9bc1bc82a70552 0x77c185845504ee 0x117412185210aea) (w 0x7ec260844508ae 0xf64159845102a2 0x158c22e415188b6 0x74e222845b08ae))))) (q (q (q (q (w 0xc3c2b041f382a2 0xd1c1a58585062a 0x15fa0ffc1fd0786 0x7f40ff8149062e) (w 0x7cc0a8844508ae 0x52622d82b308ba 0x106c0ef834b0785 0x115c22e8243048a)) (q (w 0x116c22881d3088a 0x52615981510292 0xc541ba8369064d 0x74e08781a682a3) (w 0x4ca0f9c145025d 0x43c0d241fd809e 0xfbc075813683ff 0xaac03b82a6846b))) (q (q (w 0x94e08b812e8483 0x8e2159c1470269 0xd041af43c380be 0xf1413e43d98592) (w 0x57c0d0427d853e 0xf160a384e882bf 0x20a171c2e301d5 0x3aa041c023050a)) (q (w 0x1d40d0428581ee 0x47c1964075834a 0xfbe1c5854487b7 0xaa2195c2e70655) (w 0xffc199441d8836 0x110610d824c8847 0xabc15582710ac9 0x3ac06a81168887)))) (q (q (q (w 0x4da222c4fd046a 0x2f2223c0c9018e 0xf411a444b828a 0x65e26f8196846b) (w 0xafa226c20f0611 0x113e1bc8377044a 0x5e219bc15b066d 0x3ec043445182b6)) (q (w 0x26c03980b4810f 0x25415c82aa88a7 0x99c13882aa88ab 0x7ac28f43b7876e) (w 0x77c12f841c83d7 0xad427f841c84bf 0x9140f842b583ae 0x7c60fc81f088af))) (q (q (w 0xc2222cc2f1064d 0x4ba10fc305043e 0x31c00580070192 0x4ca22ec00b000e) (w 0xcc29c44d780a6 0x1d4019c133025e 0x1176006845c89bf 0x9a20d2c4df0349)) (q (w 0xd3a134c2a104e2 0x137e1bd837704f2 0x1c005800d086d 0x88c279443788ee) (w 0x34a279c329065e 0xaba27fc05300b2 0x5c40d0451780f2 0x3e407a812e8a3f)))))) (q (q (q (q (q (w 0x15160d984168a73 0x147a132c27104c9 0x8fc246451f82da 0x158e18783288ac3) (w 0x4bc02c80f501d5 0x81c11445658266 0xe1403f837e8ad7 0x13d40b181a280ff)) (q (w 0x69e0b181a68adb 0x43c18dc2250635 0xc222b9c37906ee 0xd641ec457f821e) (w 0xddc18d837887b3 0xd6c15082648637 0x8409a42658682 0x106c15f401b8036))) (q (q (w 0x8613c82bb0442 0x45a13cc1db0499 0x35429c8135006a 0x722150c0f901ea) (w 0x841bd4539835e 0x6c41bb402186ee 0xbcc2bb41b1869a 0x16061a683748aef)) (q (w 0x77a2c1c2070539 0x25c154424b8496 0x108e21182dc8b0b 0x10a22c3c20f046d) (w 0xffc19c45898516 0x27c06343ff85ba 0x162424a458b8136 0x4ec0dc81c88b13)))) (q (q (q (w 0xd601a812e8b1b 0x4d2088c1110991 0x3dc09a4035806a 0xbcc27940fd81fa) (w 0xb24073845c8993 0x76c14a44f385aa 0x163e27c821703aa 0xb32165c2d50595)) (q (w 0x1dc13441218242 0xb3616c831c84d3 0xf3a171c02505c5 0x91422c431d801a) (w 0x11660fd8550879f 0x13220eec1dd0569 0xb1c16f42b581aa 0xd408e81168993))) (q (q (w 0x115c2864551825e 0xb6419444578a4e 0xf41c042d785ae 0x12602480608a1b) (w 0x3a030c1c306ed 0x1284003800b001a 0x128610382fc8387 0x19a021c2270085)) (q (w 0x8bc181422780a2 0x340664591865a 0x33616a80070016 0x17602e850f0475) (w 0x63416ac13f0391 0x28c28b81a28a1f 0x137c2bd834e8a2f 0x28c019457b8636))))) (q (q (q (q (w 0x5ee0ad817a8b27 0x322295c52b06f1 0x9322cac00d000e 0x165e194832f062a) (w 0x10222ccc4cf0291 0x6e406380c903e6 0x71416b4409836e 0x6e40db80070b37)) (q (w 0x166c005459d8b32 0x16640dc81b70812 0x166c00644098b3a 0x16640db81b90812) (w 0x3b402f84448813 0x158c2cb802b0202 0xa4405d8009000a 0xdc418a836d09d2))) (q (q (w 0x3640d783550652 0x10240a6859905e6 0x3b61b885308057 0x16c05a80830475) (w 0xe02041c0d1014e 0x156041800300aa 0xec117858f0169 0x52201dc055042e)) (q (w 0xaa408b80338066 0xa54137803b09ca 0xdcc1aa836d06ae 0x90c122832906e2) (w 0x6ec0dc81af065e 0xbcc05c802b0ac6 0xae204814d0b32 0x3b41b684e90b2d)))) (q (q (q (w 0xbcc0a685990056 0x10d2015c0bb0812 0x1c06380c903e6 0xb6418b800b001a) (w 0xee015818d030e 0xd8c01d80610651 0xdda015c02b06ce 0x40c097403b835e)) (q (w 0x45c099405581c6 0x3ac030c003003a 0x29e1c483bc8107 0x31e241834d0901) (w 0x8b2064c257066d 0xe7c14e40ed83ca 0x12c10882368203 0x53604484d88097))) (q (q (w 0x5b60b7816d099d 0xd120b7c01d0509 0x158c15041f384d6 0xac249422d81fe) (w 0x8ee24b8471092a 0x77a142c2f506d9 0x89619684e9044a 0x7ce19a81f30671)) (q (w 0x89214ac30f0659 0x1dc132422584ea 0xc642ad40778682 0x92a132c32d065e) (w 0x996132824b8492 0x8b214ec17106ed 0x5cc14e422d8282 0xd601a8252853b)))))))) (q (q (q (q (q (q (q (w 0x94e15881a906f9 0xad217ac4590879 0x158420f4319821e 0xbcc0a7832e866f) (w 0x2c2ca414f848e 0xf4180854a86c7 0xdf61bf83f48603 0xec21cfc5290881)) (q (w 0x1e0058007001a 0x2e04880930705 0x12bc255802b0959 0xe0e1878578801b) (w 0x1292003c49d000d 0xd8c2b843b183ca 0x68c0ee8448877b 0x25e04b82b90b0a))) (q (q (w 0x1026213828b0925 0x7ba021c1250085 0x30c0ac412585ae 0x7be06e826482b3) (w 0x89204bc1b5012d 0x52c0f741b585ae 0x7be11f822a8297 0xd8a112c1d704f1)) (q (w 0xc741de423f823a 0xd607b803484cb 0xd8a13cc129046d 0x13c05e431d8212) (w 0xef601e8540809f 0x84a20fc171037d 0x91c0254435845e 0x4dc07c831c8097)))) (q (q (q (w 0x2941db431d826a 0x26c20640a58012 0x1036277851c876f 0xdb2052c2110149) (w 0x3ec01442f785ee 0xf5a014c32f0406 0xc3c29440fb8442 0xf5e0ea856e8443)) (q (w 0xc9a027c04f0169 0xac25c443d85e6 0x14ec28d44458962 0x11c09981488893) (w 0x124e269853488b3 0x5221c6c38d04fd 0x149c0a9449580be 0x127609e8148892f))) (q (q (w 0xa0a080c08f0201 0x54101428383ca 0x740754015803e 0x61c22e44ab8266) (w 0x5bc09944af831a 0x61c20b416f825e 0x12ba258c539035e 0x42429c81af09c2)) (q (w 0xc5c1ed44b18962 0xb6100802c87b7 0x12da100c21b0869 0x150c14f4435888a) (w 0x2c426244458672 0x12e60a08148896f 0x146a064c40d0191 0xdf4186440d86aa))))) (q (q (q (q (w 0x114e229826686fb 0x80a109c21d0425 0x80e075801705c6 0x8dc03380310085) (w 0x19e0a382268063 0x10da113c49d086d 0x37421b4237823e 0x10da06ec0df01b2)) (q (w 0x120c0d883770366 0x6c61ab848081bf 0xef410b82790229 0xa741b142798232) (w 0x14141a5836d01f2 0x46608c83250646 0x75418a821d0891 0x11f406e811904f2))) (q (q (w 0xd842ac44498906 0x11f418a832706c3 0x46213cc48304f2 0x9e423e848301ba) (w 0x46624081b10892 0x9e6241834b0995 0x45c00180570a19 0xbcc06f41138226)) (q (w 0xfec001850c8893 0x4ac2634115822a 0x139c10b805d0702 0x90c13c8113022a) (w 0xb5c28283550362 0x456240847d0232 0x146a02ec05d08ad 0xef418a82f1042e)))) (q (q (q (w 0x11f4299832d065e 0x6c42408119022a 0x6241b141158906 0x4042334119831e) (w 0x4641b682f301be 0xf441e383e3084a 0x11fc10282570536 0xb2c1a9845f0606)) (q (w 0xac415d81a9085e 0x40c265851106ee 0x46623b8483061e 0x14140ef853b0a6d) (w 0x11c423981190696 0x120c18783cf08ee 0x45423e81b10902 0xa7411b8020822b))) (q (q (w 0x484192836d01f2 0x5bc0a440f98906 0x45426e81488233 0x90c0ef834b01f2) (w 0x120406e82450906 0x48628f841681f3 0x52211bc4ab025d 0xb2c28542798aca)) (q (w 0x454240848301f2 0xc5417884da81f3 0xa541968533065e 0xf6c0b884368577) (w 0xdac1bb43258906 0x4da1b5c2bb0642 0x54c1f482e300be 0x13341938317062a)))))) (q (q (q (q (q (w 0xaec08a832506d6 0x3e42bb84830362 0x12e421b42e38902 0xc5c190836d069a) (w 0xf6c21b436b8906 0xe06241837b0a32 0x10e42858217043a 0xc9c28d83af05e6)) (q (w 0xd4c1b583cf0a76 0x120c07c82bb05c6 0x3e608a84810362 0x11f208ac2cb0609) (w 0x164c0a440f981f2 0xa840a4419d833a 0x6760ce84428543 0x28c152807d04f5))) (q (q (w 0xf74130854e80fb 0x8bc09a807d083a 0xa8404b80a5033a 0x5c421b818f01ea) (w 0xd4c18f832306da 0x148429583790362 0x144406e81db03ae 0x3e423e84810696)) (q (w 0x15dc1b6407d8906 0x44c08c40a385e6 0x10dc1b6855f0642 0x144403e80a3064a) (w 0xd2c29083790a56 0x6c41aa81d703b6 0x3e423e80dd0902 0x6241b6407d8906)))) (q (q (q (w 0x15dc04340a5818e 0x21e19780a5086e 0x21c014823308a5 0x99c036800500e6) (w 0xc5c17885050552 0x154c10581df079e 0x1f406e81b106a6 0x11f4241848101f2)) (q (w 0x5600a81ea80db 0x5406980d1086d 0xbc418b806d0136 0x82c10881df079e) (w 0xd4c03e85530a0a 0x3e423e80dd0902 0xfa036c1b10906 0x8441fe83bd00ae))) (q (q (w 0x28c24b832e807f 0xbc41e7831706de 0x1b420d82450902 0x11f406e848301f2) (w 0x8cc27a84fc80af 0xa401f80570546 0x10dc10181530312 0x5402280a306da)) (q (w 0xc5c1b7830f065e 0xae41e7824505e2 0x374036841b056e 0x120407c835508fa) (w 0x125426140158906 0x540fc81d903ae 0x12042bb83248053 0x17c0688152807f))))) (q (q (q (q (w 0x8e419783b700b6 0xaf418b841b0422 0x82c01481df0906 0xca022c01501ba) (w 0x83c1db85030226 0xc5c0d880450646 0x9bc1aa841d057a 0x3740ef84830836)) (q (w 0xd9400a80290416 0x13f2019c481002a 0x6fc0698149004a 0x9bc05583b70a06) (w 0x8cc241827706f2 0x9bc18b841d0066 0x37420d81df057a 0x82c2418029002a))) (q (q (w 0x9623e820f0422 0x904137856704cd 0x540d8841b0a26 0x37401284830052) (w 0x1202012c48108fa 0xce0d88029081a 0xaf4191805d0291 0x120401983550a0a)) (q (w 0x120c0d8801501ba 0x15d423e403388fa 0xcc00a8483041a 0x9f4011814c808b) (w 0xa241e181e103e2 0x76c249847f04ae 0x8142418439042e 0x9423981b108e2)))) (q (q (q (w 0xa400a80330a4a 0x11f423b80450292 0x85c0018234802b 0x11f400a8243045e) (w 0x1140a48033004a 0x1202001c48108ee 0xe001801586aa 0x12c02180670291)) (q (w 0x1440a381308047 0x8c0a4802d002e 0x15742b4811305ea 0x157c18a84d30522) (w 0xde41aa830f037a 0xe0418b8437018e 0xc23e814f0906 0x6411c40178902))) (q (q (w 0x984069804d0062 0x146c15d827b0872 0xbc4190835703be 0x5d41aa801706da) (w 0x31c1bc803f037a 0xe0418b8315086e 0xc240847d029e 0x11f200bc48309a6)) (q (w 0x52200cc003048e 0xbc41978023828e 0x6400184830836 0x9623e80dd0902) (w 0x6401280230575 0x120423e80030906 0x12041ab8019002e 0xf2200bc46f0007))))))) (q (q (q (q (q (q (w 0x14f42aa830b07de 0x160a00cc2c703ca 0x5940f981930582 0xfdc09e8395086e) (w 0x1284082830d0292 0xba41f584f70ad6 0xb741f283df0782 0x8e163801708fa)) (q (w 0xdfc005825b053d 0x41418683f507f2 0xfac25080c1020e 0x81c1f283df05d2) (w 0x96c0ae84448017 0x41c082837c804b 0x66412985828053 0xfc41c782e9005b))) (q (q (w 0x9401484a107e6 0x9b41994031840e 0x9541f683d309da 0xdfc01483b50942) (w 0x12fc01880930122 0x72c0f181e70016 0x5c24182d10046 0x9b4200400b858e)) (q (w 0xfb4276829702ce 0x41c016402385f2 0x24401240298126 0xa7c011829a804b) (w 0x420783b904aa 0x4c0f18029004a 0x12f425f82df05ba 0xfc41c783e105d2)))) (q (q (q (w 0x2c17c83f307da 0xc9c173836905e6 0x157410c8315065a 0x120c163801908e2) (w 0x120406e847d0512 0x600b820708ea 0x4005c35308fd 0x10b2000c48108e6)) (q (w 0x2f2009c41b02a2 0xa4c23e8019878a 0x75400185570572 0xa3c0a4848303ae) (w 0x41a980130902 0x1204001848308f6 0x623c80dd08fa 0x120c00083650999))) (q (q (w 0x37a000c47d0902 0xc3c266843d06d2 0x9623e84810906 0x120419383690891) (w 0x14f4005402988fa 0x5c240828908e6 0x640a4402d88e2 0xd4c241809708fa)) (q (w 0xc542ae82910902 0x374240848308fa 0xd1c1b785568033 0xb400c80128063) (w 0xa418583150aba 0x4233802508f6 0x1204001848308f2 0x12041aa80dd08fa))))) (q (q (q (q (w 0x14f41aa84788003 0x11c400b82890616 0x14b4239847b051a 0xc26082490aea) (w 0x92c137835308fe 0x120406e847d0002 0x412582bd0906 0x4e23e848301ba)) (q (w 0x4f40a08581086d 0x6623e84810906 0x6419483690ab1 0x524009824d0446) (w 0x37400084c103f6 0xc241848108fa 0x4e0ad838c8003 0x1042012c4f90945))) (q (q (w 0xa612b83b3058e 0xb612b81b108e1 0xb6016800b0901 0xf6c08f814b073d) (w 0x14641bd834b037e 0x1524001848306ea 0xa9c1548503012a 0xdb2019c4830006)) (q (w 0x424180c7053a 0x89c25c847c807f 0x11601f85290087 0x374019841b05e2) (w 0xb4240848308e6 0x69a025c47d04a2 0x522026c009007a 0xf401b80b501e6)))) (q (q (q (w 0xadc00182a3042a 0x80c09b403d8906 0x9e40a484ff0646 0x27c1508117086e) (w 0xf4157809b0142 0xc3c1b7835506da 0x106c178804b062e 0x120406e84730066)) (q (w 0x42418251005a 0x13fc27e402d88fa 0x52419184370406 0xd541b682790542) (w 0xbc418b836f022e 0x11424184810002 0x374019841b05e2 0x26c241848108fa))) (q (q (w 0xc0a022c0a1013e 0x114187804b8596 0x120c240847d055e 0x88401f8042808b) (w 0xcc20d82f1061e 0x120c240847d01ba 0x10c1aa803c8087 0x120423e8033008a)) (q (w 0x75c1ab82668067 0x854004848106a6 0xc241830f062a 0x10dc02682a08013) (w 0xd2c0ee836d02e2 0xa9410a800903be 0xc5418b80dd0006 0x12040008353061e)))))) (q (q (q (q (q (w 0x107c1b640098906 0x106c1a5853f06f2 0x374240800103be 0x13a01ec48308aa) (w 0xa8421b8149014a 0x9a41b980730a2e 0xdb41ab855704ce 0x41a9830f0006)) (q (w 0xf40eb84550902 0x62418317062a 0x75c00083570061 0x12040018009007a) (w 0x120c1878315062e 0x7940ad83fe8003 0xb1c22f847108ce 0x11e412e847f0abe))) (q (q (w 0x77c20d8567086e 0xb9c17882f305d6 0xc54187847b0002 0x1204016847d062e) (w 0x6019848301ba 0xbc4290841b06c1 0x2624180dd0902 0x120c15b854d06f5)) (q (w 0x148424e85288063 0x120c24080dd0062 0x106c25c85288063 0xfc018843701ba) (w 0x522018c4810906 0x2401883290032 0x3c2000c47d0002 0x7941d9839703ea)))) (q (q (q (w 0x8c238840b0a7a 0xba414f829b06ae 0xfb41f883e10782 0x81c23a82c705f2) (w 0x26240835308fe 0x86c10e843d0701 0xc241830307aa 0xcac21140038902)) (q (w 0xd0c21b81e5023e 0xdec1ba851908e2 0xb1c016848306ae 0xcc41d7800308f6) (w 0x1204005801508f2 0xa200cc47d0002 0xd5c1ba84710686 0x120c00c823d0047))) (q (q (w 0xc23d847908e6 0x2c1988015075e 0x6623e80010902 0x11e423980230905) (w 0x541d7800308f6 0x4240800b0662 0x64179854708fa 0x15f200cc47d0902)) (q (w 0x7941dd83c70586 0xd5c14d847107a2 0x11ec10380190562 0x11e4239802d0006) (w 0x2c1988015075e 0xe23e80010902 0xc2c187800908f5 0x11cc00a84790006))))) (q (q (q (q (w 0xb423e84830002 0xc3c0104001802e 0x26177832e8007 0x4240d6813b0349) (w 0x5600f81ec8017 0x137a00bc07902c5 0xc6a00cc121023a 0xb9200fc0db069a)) (q (w 0x8e09a832f0462 0x4d417281f70029 0x2617780e70012 0x119200ac185099d) (w 0x423184610056 0x48c1b982cc8053 0xec17f8570805b 0xd6419d833f0592))) (q (q (w 0xce0fd824e8063 0x7340e882f90909 0x91413985048077 0xfe0378070807b) (w 0x6d2021c0370401 0x13d41b140458982 0xe6c09c404d81ea 0x204140404f819e)) (q (w 0x36c2a240518516 0x16e16c823e80af 0x5da02ec4350001 0xb5c0224067856e) (w 0x862708020808b 0x62004c1410011 0x1da00cc0db0366 0x6bc0d185230062)))) (q (q (q (w 0x7bc05d84208063 0xe9c0ca406d840e 0x6bc270826480df 0x3540c582d480e3) (w 0x131404c835080e7 0x1e61d8848c80ef 0xb8201bc0370425 0x74a03ec1e901ca)) (q (w 0x6ac0af408782c2 0x24e1c781948123 0x204ac40f0689 0x95c009400d801a) (w 0x25e1aa82368027 0x12204dc3570475 0xf8c11d4027804e 0x814278826304a2))) (q (q (w 0x10a403681ef0936 0xe8c1df83cb0172 0x118c04484ad0742 0x1fa024c053091e) (w 0x2e421481810306 0x10ec024817902fa 0x414083849f0912 0x11642318193095a)) (q (w 0x1a4071846b09ba 0x4cc00e8053001e 0x3e22d8103025e 0x116c00781450965) (w 0x10840a181fc801f 0x422d8103001e 0x30406282fa801f 0x4d4159844a8093))))))))) (q (q (q (q (q (q (q (w 0x39c0a0802280d3 0x884001402385de 0x14a4010832c8007 0xd606a80348043) (w 0xa5202bc10900ad 0x1540ca40038006 0x56c1d2838f08a2 0x10a4015842680ab)) (q (w 0xd74004406d8856 0x640c8857b0046 0x5841cc400981c2 0xc200cc0b100b2) (w 0x3d40cf80710692 0x8e0d784e1009a 0x43401180190269 0x6bc0e4800b034a))) (q (q (w 0x2441a485728017 0x51409f813b00e2 0x8e2005c1af0016 0x2c422784eb00ee) (w 0xe42bf82a30426 0x148c0d781ff015a 0x6bc04e81fe8033 0x32c07484b68047)) (q (w 0x1d400c83af0046 0xc6c0ff810f0342 0x5140a1800b035e 0x5141a684b28033) (w 0x6609f80710032 0x26409a80e9088d 0x43400484f50162 0x12c4090810f0316)))) (q (q (q (w 0x6bc00580190392 0x2c00c84b106be 0x524005c00b00ae 0x7c1ad84168033) (w 0x12d425981af0032 0x6ac21f40238002 0x2018c001035a 0x6dc0e1403980da)) (q (w 0x15e05c8000809b 0x13600081b90099 0x166000835b0031 0x7a036c35300b9) (w 0x2ec0004071836e 0x2a4145808480eb 0xe4c26881950336 0x56c0bd83a3073a))) (q (q (w 0x2dc218806d0102 0x61c003406d8002 0x8203bc001031a 0x40a484b3028a) (w 0x11ac009805c8043 0x642c483d90102 0xe400084630476 0x106c138849b06ba)) (q (w 0x5fc16b800303be 0x5cc0b68315028a 0xc5c0e18015099e 0x8425981490002) (w 0x405b83d68027 0x94401284f08033 0x56c030858b071a 0x17423585510102))))) (q (q (q (q (w 0xd64297823b0b12 0xcbc122801906ba 0xc231801305da 0x133c0bf814505ae) (w 0x70c00a803902da 0x5240008021062e 0x133c0b983790966 0x401083170386)) (q (w 0x1542009c4b30292 0x104a00cc1490106 0x40a280eb0036 0x2c4034401b8292) (w 0x9a405680450036 0x2c02c83990a46 0x540b980130032 0xc26781c302da))) (q (q (w 0x524000814505ae 0x4e2598021062e 0xa1c09282310449 0xe64002803f002e) (w 0x133c02280b10ada 0xcbc03280590016 0x160008149028a 0xde41a7805f0449)) (q (w 0xc740048065000a 0x3fc07a8059065e 0x4c06b822d00e6 0x51426782d70006) (w 0xe00081490966 0x160a481090045 0x25a004c0b70001 0x52409d80030a1e)))) (q (q (q (w 0x1b404d400b8002 0x2e401c858d02fe 0xc01584610292 0x11a400581030002) (w 0x2e00080030056 0x143c005801f000d 0x4001802b0292 0x1c400280068017)) (q (w 0xac0a4850f0016 0x12ba002c0010006 0x5240008003038e 0x143c003400b89c2) (w 0x4001802b0292 0x9d41aa82f68027 0x143c00482bf07ae 0xddc18883790292))) (q (q (w 0x4001802b000a 0x2c0018013069a 0xb1426a80508013 0x8ec23080390812) (w 0x141a009c0010172 0x78403c844d0252 0x11340948586802b 0x54009823d066e)) (q (w 0x411d81490286 0xac41ab82cb06aa 0x2c0e4834d06f2 0x400280030056) (w 0xac28780070012 0xe0a480010006 0x2bc031821d0081 0x49c088830706f6)))))) (q (q (q (q (q (w 0x4ec08583130266 0x40a480050006 0x87402584b28007 0x16001837301f6) (w 0x524259805f0a11 0xdcc00283030596 0x17c01b40098006 0x12ca009c1490017)) (q (w 0xdcc009820f0a12 0x1bc07640138006 0x1234252823b02b6 0xd5c2308469066e) (w 0x6bc0d4820f06aa 0x2c000802b0006 0x24009835300ba 0x40c0028149008e))) (q (q (w 0x11a40808430800b 0x6ec0d482050932 0x40c00182b1035e 0x12a004c0010056) (w 0x8a2005c00306e6 0x56c0f28195074e 0xcdc24684a50476 0xd541ab846108d2)) (q (w 0x241a9820f00ba 0x6a4015800b040a 0x40c0008003035e 0x12cc07e85628013) (w 0xc0db81b90386 0x24005c1490002 0xca42594005800a 0xc1406682cb01ee)))) (q (q (q (w 0xdcc0db81b9025e 0x2600180010292 0x400480bb0009 0xc0c19d805c800b) (w 0x126c021808f0192 0xc0d7846b0352 0x12cc187800108c6 0xcf403340098686)) (q (w 0x2401e824d0882 0x12cc187851109a6 0x1644126400980ca 0xc3c14a8177075e) (w 0x2421940138442 0x194009835b0476 0x12cc14a82210706 0x134c22e81bb0016))) (q (q (w 0x6dc0a481b9000a 0x1232004c0010006 0x129402f833701da 0x40c0ca83ab077e) (w 0x52401581a9025e 0xd5c11d83550006 0x1740ad80470002 0x8aa005c00906a6)) (q (w 0xcdc246817d014e 0xcc01c83c30102 0x8141b6829103e2 0x45410f830906e2) (w 0x38c00e812b01ee 0x1174015815b0016 0x1426984af036e 0xd540a480030372))))) (q (q (q (q (w 0x41ab823b0596 0x11c004835300ba 0xc01581af08d2 0x1601480090002) (w 0x2e00080b90071 0x4e1ab823b0102 0x6a400984fb08d1 0x40c09a80e3035e)) (q (w 0x17403a80050266 0x24015800306a6 0x71401481490002 0xa002c0010006) (w 0x1052004c001038a 0x41c082806b02d2 0xce419a82cf0022 0xb8417d80490076))) (q (q (w 0xe2c28a84ed0992 0x65c27183ab0752 0xc2c07781a90a3a 0x34163815b01c6) (w 0xca42a880e7094e 0x40d784b3006a 0x1340a48009000a 0x3c17d40118006)) (q (w 0x400181af0a2a 0x252007c2c7000a 0x9ac1698169070e 0xce419a80c1020a) (w 0x3c1d58403032a 0x3e16380030352 0xa6412882ad0935 0x101417c8339040a)))) (q (q (q (w 0x224007805507e6 0x6a40ad82c70022 0xb418580ef001a 0xca42a880e7094e) (w 0x40d784b3006a 0x1340a48009000a 0x135c10a400f8006 0x97c15582450602)) (q (w 0xb5c044808f0936 0x1741978223005a 0x13401a8329001e 0x140a480090966) (w 0xc0dd8433035e 0x9c24740118002 0x127c26e804f02b2 0xec0818107020a))) (q (q (w 0xe441c785150332 0x94413f83cd0792 0x30c0aa81570682 0x1624210808109c6) (w 0x6a405c80bb0072 0xcbc11e80ef001a 0x13cc07183710616 0x13401a83290aa2)) (q (w 0x6e400481b7035e 0xd6c11d80050006 0x524259800f00ba 0xd5c007c0110002) (w 0x1374104848c8023 0xbc083811705fa 0x6040f9840706fe 0x204271817b017e))))))) (q (q (q (q (q (w 0x4411d807d04b2 0x13b419c81cf0016 0xea41c585150712 0x6bc0d4851d0756) (w 0x1294163815b0012 0x174006814906aa 0x3c01581b906a6 0x4600080050006)) (q (w 0x7cc08280930809 0x3941bf8407070a 0x56c07781a9017e 0x341aa84a5058e) (w 0x6e4003835300ba 0x22c0468005036e 0x3c01584310022 0x4e00080030376))) (q (q (w 0xf9c1c2807d06fd 0x13ec1d280c1020a 0x3bc0d4801302fa 0xd5425282c702b6) (w 0x141a9805d001a 0x2c040808b011a 0x1c0dd84310022 0x6dc0dc800f0056)) (q (w 0xa12009c0010006 0x1064042841b0512 0xe7428a839309ee 0x5ac0bd83a10746) (w 0x1dc169801302d2 0x341aa84a5058e 0x1406c835300ba 0x121c04784990112)))) (q (q (q (w 0x10c4008800b0102 0x3c01580070376 0x400181b70372 0x122c19b80ec800f) (w 0x4b400984dd008e 0x65407181810206 0xe3c1df817d02f6 0x6a42028403074a)) (q (w 0xd54252805d02b6 0x121c0a4807506a6 0x3c015800b0102 0x2600480010006) (w 0x2419a8343000d 0xd5425282c702b6 0xac1a9805d001a 0x26c0008005001e))) (q (q (w 0xac2304005801e 0x16002800108c6 0x6bc002802b08d1 0x1423580010006) (w 0xe0008003035e 0x51425a40058976 0x1e00180010292 0x12004c0030969)) (q (w 0x13a41b6400b86aa 0x88c04382db049a 0x35c15a8501044a 0x8dc2b2832f0652) (w 0x1374029800b02de 0x7405b80bb0162 0x1c004812f0266 0x1400180010292))))) (q (q (q (w 0x2e1a98004800f 0x1c00183190061 0x140a48001028a 0x12441288282801b) (w 0x2c4059805f00f6 0xeb409a83cb09fe 0x5b40ba819501c6 0x11b40e0815b09f6)) (q (w 0x12a411d8081001a 0x2c1aa805d06ae 0x1c08181a90236 0x2dc2328149028a) (w 0x15c01c80010006 0xca2001c0050012 0x143c0c3805b06ce 0x240a28003099e))) (w 0x1c00281490002 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1640159 : (runProg 5 (evenMask 217) (s1640159,get4 s1640159 0) p1640159).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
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
  intro h23 h48 h55 h59 h61 h64 h79 h80 h91 h95 h97 h111 h112 h119 h123 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u64 (R u63 Z3235 63) 64)
  have u31 := (R u64 (R u63 Z3236 63) 64)
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u62 := (R u64 (R u63 (R u48 Z3267 48) 63) 64)
  have u60 := (R u64 (R u63 (R u48 Z3270 48) 63) 64)
  have u56 := (R u64 (R u63 (R u48 Z3272 48) 63) 64)
  have u32 := (R u64 (R u63 (R u48 Z3274 48) 63) 64)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1640159 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u98 Z1840 98),Z3837,(R (R u1 Z18 1) u2 2)⟩,⟨Z522,(R (R Z2195 u47 47) u59 59),(R (R Z4077 u32 32) u60 60),Z522⟩,⟨Z1021,Z2736,Z1021,Z1021⟩,⟨Z1397,Z3318,Z1397,Z1397⟩⟩,⟨⟨(R u65 Z128 65),(R u98 Z1942 98),(R Z3916 u60 60),(R u65 Z128 65)⟩,⟨(R u79 Z660 79),Z2309,(R Z4150 u60 60),(R u79 Z660 79)⟩,⟨(R u82 Z1115 82),Z2898,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R (R Z1495 u95 95) u125 125),Z3577,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R Z295 u66 66),(R u48 Z2026 48),(R (R Z4017 u23 23) u91 91),(R Z295 u66 66)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u64 (R u48 Z2449 48) 64),(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,⟨Z1215,(R Z2963 u125 125),Z1215,Z1215⟩,⟨Z1551,Z3686,Z1551,Z1551⟩⟩,⟨⟨(R Z378 u16 16),Z2097,(R (R Z4046 u56 56) u91 91),(R Z378 u16 16)⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z2620 u55 55) u59 59),(R u82 (R Z916 u66 66) 82),(R u82 (R Z916 u66 66) 82)⟩,⟨Z1280,(R u123 Z3099 123),Z1280,Z1280⟩,⟨Z1746,Z3787,Z1746,Z1746⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1868,Z3845,(R u65 Z28 65)⟩,⟨Z618,Z2223,(R Z4099 u60 60),Z618⟩,⟨Z1051,(R (R Z2752 u119 119) u125 125),Z1051,Z1051⟩,⟨Z1436,Z3333,Z1436,Z1436⟩⟩,⟨⟨(R Z188 u66 66),(R (R Z1979 u47 47) u55 55),(R Z3938 u60 60),(R Z188 u66 66)⟩,⟨Z677,(R (R Z2325 u111 111) u125 125),(R Z4157 u62 62),Z677⟩,⟨Z1158,(R (R Z2907 u119 119) u128 128),Z1158,Z1158⟩,⟨Z1500,Z3593,Z1500,Z1500⟩⟩,⟨⟨Z307,Z2053,(R Z4022 u23 23),Z307⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z2537 u97 97),(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,⟨Z1223,Z2998,Z1223,Z1223⟩,⟨(R (R Z1654 u95 95) u128 128),Z3721,(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩⟩,⟨⟨Z406,(R Z2115 u97 97),(R Z4061 u56 56),Z406⟩,⟨Z962,(R (R Z2673 u56 56) u60 60),Z962,Z962⟩,⟨(R u18 Z1303 18),Z3111,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z1766,Z3797,Z1766,Z1766⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1893,Z3854,(R u1 Z103 1)⟩,⟨Z637,Z2265,(R Z4113 u62 62),Z637⟩,⟨Z1065,Z2787,Z1065,Z1065⟩,⟨(R Z1444 u91 91),Z3399,(R Z1444 u91 91),(R Z1444 u91 91)⟩⟩,⟨⟨(R u65 Z227 65),Z1991,(R Z3957 u56 56),(R u65 Z227 65)⟩,⟨(R u80 (R u79 Z752 79) 80),Z2329,(R Z4162 u56 56),(R u80 (R u79 Z752 79) 80)⟩,⟨(R Z1178 u119 119),Z2912,(R Z1178 u119 119),(R Z1178 u119 119)⟩,⟨Z1533,Z3613,Z1533,Z1533⟩⟩,⟨⟨Z336,Z2064,(R Z4027 u23 23),Z336⟩,⟨(R u82 Z901 82),(R u34 (R u18 Z2560 18) 34),(R u82 Z901 82),(R u82 Z901 82)⟩,⟨Z1228,Z3016,Z1228,Z1228⟩,⟨(R u34 (R u1 Z1669 1) 34),Z3737,(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z2148 98),(R Z4068 u32 32),(R u65 Z446 65)⟩,⟨(R u18 Z974 18),Z2690,(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R u82 Z1325 82),Z3221,(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨(R Z1796 u97 97),Z3808,(R Z1796 u97 97),(R Z1796 u97 97)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1905,Z3875,(R u65 Z118 65)⟩,⟨(R u79 Z656 79),Z2294,(R Z4129 u56 56),(R u79 Z656 79)⟩,⟨(R u82 Z1103 82),Z2795,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R (R Z1471 u31 31) u61 61),Z3496,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z2009 u111 111) u119 119),(R Z4010 u56 56),(R u65 Z237 65)⟩,⟨(R u80 (R u79 Z809 79) 80),Z2365,(R Z4166 u62 62),(R u80 (R u79 Z809 79) 80)⟩,⟨(R (R (R Z1204 u23 23) u32 32) u56 56),(R (R Z2938 u59 59) u61 61),(R (R (R Z1204 u23 23) u32 32) u56 56),(R (R (R Z1204 u23 23) u32 32) u56 56)⟩,⟨Z1541,Z3641,Z1541,Z1541⟩⟩,⟨⟨(R u79 Z343 79),Z2080,(R Z4031 u23 23),(R u79 Z343 79)⟩,⟨(R u82 Z909 82),(R u98 (R u82 Z2586 82) 98),(R u82 Z909 82),(R u82 Z909 82)⟩,⟨Z1247,(R u127 (R u123 Z3055 123) 127),Z1247,Z1247⟩,⟨(R u98 Z1737 98),Z3758,(R u98 Z1737 98),(R u98 Z1737 98)⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z2160 98),(R Z4073 u32 32),(R u65 Z452 65)⟩,⟨(R u82 Z1007 82),(R (R Z2721 u55 55) u61 61),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R (R Z1363 u31 31) u59 59),(R (R Z3226 u125 125) u128 128),(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩,⟨(R u98 Z1827 98),Z3816,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1850,Z3839,(R u65 Z24 65)⟩,⟨(R Z562 u91 91),(R (R Z2196 u47 47) u59 59),(R (R Z4078 u32 32) u62 62),(R Z562 u91 91)⟩,⟨Z1023,(R (R Z2747 u119 119) u125 125),Z1023,Z1023⟩,⟨Z1402,Z3325,Z1402,Z1402⟩⟩,⟨⟨(R u65 Z129 65),(R u98 Z1943 98),(R Z3922 u23 23),(R u65 Z129 65)⟩,⟨Z663,Z2311,(R Z4152 u62 62),Z663⟩,⟨(R u82 Z1120 82),Z2901,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R (R Z1496 u95 95) u125 125),Z3578,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R Z298 u66 66),Z2040,(R Z4018 u23 23),(R Z298 u66 66)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u64 (R u48 Z2452 48) 64),(R u18 (R u1 Z838 1) 18),(R u18 (R u1 Z838 1) 18)⟩,⟨Z1216,Z2965,Z1216,Z1216⟩,⟨Z1643,Z3716,Z1643,Z1643⟩⟩,⟨⟨(R u80 Z381 80),Z2103,(R (R Z4048 u60 60) u91 91),(R u80 Z381 80)⟩,⟨Z917,(R u123 Z2640 123),Z917,Z917⟩,⟨(R Z1285 u91 91),(R u123 Z3101 123),(R Z1285 u91 91),(R Z1285 u91 91)⟩,⟨Z1752,Z3789,Z1752,Z1752⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1880,Z3847,(R u65 Z29 65)⟩,⟨Z624,(R u48 Z2230 48),Z4106,Z624⟩,⟨Z1053,Z2753,Z1053,Z1053⟩,⟨Z1437,Z3335,Z1437,Z1437⟩⟩,⟨⟨(R Z189 u66 66),(R (R Z1982 u47 47) u55 55),(R Z3939 u62 62),(R Z189 u66 66)⟩,⟨(R u80 Z700 80),(R (R Z2326 u111 111) u125 125),(R Z4158 u56 56),(R u80 Z700 80)⟩,⟨Z1167,(R Z2908 u119 119),Z1167,Z1167⟩,⟨Z1527,Z3594,Z1527,Z1527⟩⟩,⟨⟨Z330,Z2056,(R Z4023 u23 23),Z330⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z2538 u97 97),(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1224,Z3003,Z1224,Z1224⟩,⟨(R u34 (R u1 Z1663 1) 34),Z3722,(R u34 (R u1 Z1663 1) 34),(R u34 (R u1 Z1663 1) 34)⟩⟩,⟨⟨(R u1 Z421 1),(R u34 Z2125 34),(R Z4063 u60 60),(R u1 Z421 1)⟩,⟨(R Z967 u91 91),Z2678,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u18 Z1308 18),Z3112,(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z1779,Z3803,Z1779,Z1779⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z1900 u97 97),Z3861,(R u1 Z104 1)⟩,⟨Z638,Z2269,(R Z4120 u56 56),Z638⟩,⟨Z1071,Z2788,Z1071,Z1071⟩,⟨Z1464,Z3437,Z1464,Z1464⟩⟩,⟨⟨(R u65 Z231 65),Z1997,(R Z3959 u60 60),(R u65 Z231 65)⟩,⟨(R u80 (R u79 Z755 79) 80),(R u48 Z2333 48),(R (R Z4163 u56 56) u60 60),(R u80 (R u79 Z755 79) 80)⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2933 u59 59) u61 61),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨Z1535,Z3620,Z1535,Z1535⟩⟩,⟨⟨(R u79 Z340 79),Z2067,(R Z4028 u23 23),(R u79 Z340 79)⟩,⟨(R u82 Z903 82),(R u34 (R u18 Z2561 18) 34),(R u82 Z903 82),(R u82 Z903 82)⟩,⟨Z1229,(R u127 (R u123 Z3045 123) 127),Z1229,Z1229⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3738,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨(R u65 Z447 65),(R u98 Z2151 98),(R Z4069 u32 32),(R u65 Z447 65)⟩,⟨(R u82 Z997 82),Z2691,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u82 Z1329 82),Z3223,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨Z1799,Z3809,Z1799,Z1799⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u98 Z1932 98),Z3881,(R u65 Z125 65)⟩,⟨(R u79 Z657 79),(R (R Z2297 u47 47) u61 61),(R Z4131 u60 60),(R u79 Z657 79)⟩,⟨(R u82 Z1107 82),Z2802,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R (R Z1473 u31 31) u61 61),Z3546,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z2010 u111 111) u119 119),(R Z4013 u60 60),(R u65 Z238 65)⟩,⟨(R u80 (R u79 Z811 79) 80),Z2374,(R (R Z4167 u60 60) u62 62),(R u80 (R u79 Z811 79) 80)⟩,⟨Z1210,(R u123 Z2940 123),Z1210,Z1210⟩,⟨Z1542,Z3682,Z1542,Z1542⟩⟩,⟨⟨(R u79 Z344 79),Z2083,(R (R Z4032 u23 23) u60 60),(R u79 Z344 79)⟩,⟨(R u82 Z910 82),(R u98 (R u82 Z2587 82) 98),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1248,(R u127 (R u123 Z3056 123) 127),Z1248,Z1248⟩,⟨(R u98 Z1739 98),Z3762,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨Z455,Z2166,(R Z4074 u32 32),Z455⟩,⟨(R u82 Z1008 82),(R (R Z2722 u55 55) u61 61),(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨(R (R Z1364 u31 31) u59 59),(R (R Z3227 u125 125) u128 128),(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩,⟨(R u98 Z1836 98),Z3823,(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1852,Z3841,(R u65 Z25 65)⟩,⟨(R Z588 u16 16),(R u123 Z2216 123),Z4093,(R Z588 u16 16)⟩,⟨Z1032,(R (R Z2748 u119 119) u125 125),Z1032,Z1032⟩,⟨Z1432,Z3327,Z1432,Z1432⟩⟩,⟨⟨(R u65 Z130 65),(R u98 Z1948 98),(R Z3925 u32 32),(R u65 Z130 65)⟩,⟨Z664,Z2320,(R Z4154 u56 56),Z664⟩,⟨(R u82 Z1121 82),Z2904,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R (R Z1497 u95 95) u125 125),Z3579,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R Z299 u66 66),Z2043,(R (R Z4019 u23 23) u32 32),(R Z299 u66 66)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u48 (R (R Z2457 u16 16) u47 47) 48),(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1217,(R (R Z2991 u60 60) u62 62),Z1217,Z1217⟩,⟨(R u80 Z1646 80),Z3718,(R u80 Z1646 80),(R u80 Z1646 80)⟩⟩,⟨⟨(R u80 Z388 80),(R Z2112 u97 97),(R (R Z4049 u62 62) u91 91),(R u80 Z388 80)⟩,⟨Z937,(R Z2643 u119 119),Z937,Z937⟩,⟨Z1288,(R u123 Z3105 123),Z1288,Z1288⟩,⟨Z1763,Z3791,Z1763,Z1763⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1881,Z3848,(R u65 Z31 65)⟩,⟨Z626,Z2252,(R Z4110 u56 56),Z626⟩,⟨Z1063,(R (R Z2779 u56 56) u62 62),Z1063,Z1063⟩,⟨Z1438,Z3337,Z1438,Z1438⟩⟩,⟨⟨(R Z191 u66 66),(R (R Z1983 u47 47) u55 55),(R Z3943 u23 23),(R Z191 u66 66)⟩,⟨(R u80 Z701 80),(R Z2327 u125 125),(R Z4160 u60 60),(R u80 Z701 80)⟩,⟨(R Z1176 u95 95),(R (R Z2909 u119 119) u128 128),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z1528,Z3595,Z1528,Z1528⟩⟩,⟨⟨Z333,(R Z2059 u112 112),(R Z4024 u23 23),Z333⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z2539 u97 97),(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1226,Z3004,Z1226,Z1226⟩,⟨(R u34 (R u1 Z1666 1) 34),Z3724,(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩⟩,⟨⟨(R u65 Z441 65),(R u34 Z2134 34),(R Z4064 u62 62),(R u65 Z441 65)⟩,⟨(R Z969 u91 91),Z2679,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u82 Z1316 82),(R Z3123 u128 128),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R Z1794 u97 97),Z3805,(R Z1794 u97 97),(R Z1794 u97 97)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z1901 u97 97),Z3866,(R u65 Z115 65)⟩,⟨(R u79 Z648 79),(R Z2271 u112 112),(R Z4122 u60 60),(R u79 Z648 79)⟩,⟨Z1072,Z2793,Z1072,Z1072⟩,⟨(R (R Z1469 u31 31) u61 61),Z3488,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z2005 u111 111) u119 119),(R Z3982 u23 23),(R u65 Z232 65)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z2361,(R (R Z4164 u56 56) u62 62),(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2934 u59 59) u61 61),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨Z1536,Z3632,Z1536,Z1536⟩⟩,⟨⟨(R u79 Z341 79),Z2070,(R Z4029 u23 23),(R u79 Z341 79)⟩,⟨(R u82 Z906 82),(R u98 (R u82 Z2577 82) 98),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1235,(R u127 (R u123 Z3049 123) 127),Z1235,Z1235⟩,⟨(R u98 Z1735 98),Z3739,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z2154 98),(R Z4071 u32 32),(R u65 Z449 65)⟩,⟨(R u82 Z998 82),Z2693,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u82 Z1331 82),(R (R Z3224 u125 125) u128 128),(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨(R u34 Z1810 34),Z3810,(R u34 Z1810 34),(R u34 Z1810 34)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u98 Z1936 98),(R Z3900 u23 23),(R u65 Z126 65)⟩,⟨(R u79 Z658 79),(R (R Z2300 u47 47) u61 61),(R Z4146 u56 56),(R u79 Z658 79)⟩,⟨(R u82 Z1109 82),Z2804,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1481,Z3574,Z1481,Z1481⟩⟩,⟨⟨(R u65 Z239 65),Z2011,(R Z4014 u60 60),(R u65 Z239 65)⟩,⟨(R (R u80 Z829 80) u112 112),Z2375,(R (R u80 Z829 80) u112 112),(R (R u80 Z829 80) u112 112)⟩,⟨Z1212,Z2946,Z1212,Z1212⟩,⟨Z1545,Z3683,Z1545,Z1545⟩⟩,⟨⟨Z345,Z2091,(R (R Z4033 u23 23) u62 62),Z345⟩,⟨(R u82 Z912 82),(R (R Z2615 u55 55) u59 59),(R u82 Z912 82),(R u82 Z912 82)⟩,⟨Z1254,(R u127 (R u123 Z3061 123) 127),Z1254,Z1254⟩,⟨(R u98 Z1742 98),Z3763,(R u98 Z1742 98),(R u98 Z1742 98)⟩⟩,⟨⟨(R Z506 u66 66),(R (R Z2191 u47 47) u59 59),(R (R Z4075 u32 32) u56 56),(R Z506 u66 66)⟩,⟨(R u82 Z1009 82),(R (R Z2726 u55 55) u61 61),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R (R Z1367 u31 31) u59 59),(R Z3229 u128 128),(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩,⟨(R u98 Z1837 98),Z3830,(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1866,Z3842,(R u65 Z26 65)⟩,⟨Z615,(R Z2218 u111 111),(R Z4095 u56 56),Z615⟩,⟨Z1043,(R (R Z2750 u119 119) u125 125),Z1043,Z1043⟩,⟨Z1433,Z3328,Z1433,Z1433⟩⟩,⟨⟨Z146,(R u98 Z1950 98),(R Z3936 u56 56),Z146⟩,⟨Z669,(R (R Z2323 u111 111) u125 125),(R Z4156 u60 60),Z669⟩,⟨Z1126,(R (R Z2906 u119 119) u128 128),Z1126,Z1126⟩,⟨(R (R Z1499 u95 95) u125 125),Z3591,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨Z300,Z2047,(R Z4020 u23 23),Z300⟩,⟨(R u82 (R u65 Z859 65) 82),Z2499,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1218,Z2992,Z1218,Z1218⟩,⟨(R u80 Z1649 80),Z3719,(R u80 Z1649 80),(R u80 Z1649 80)⟩⟩,⟨⟨Z402,(R Z2114 u97 97),(R Z4050 u32 32),Z402⟩,⟨Z950,Z2647,Z950,Z950⟩,⟨(R u18 Z1297 18),(R u123 Z3106 123),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z1765,Z3792,Z1765,Z1765⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1892,Z3849,(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z628,Z2257,(R Z4112 u60 60),Z628⟩,⟨Z1064,Z2781,Z1064,Z1064⟩,⟨Z1440,Z3339,Z1440,Z1440⟩⟩,⟨⟨Z194,Z1988,(R Z3946 u32 32),Z194⟩,⟨(R u80 Z712 80),(R (R Z2328 u111 111) u125 125),(R Z4161 u62 62),(R u80 Z712 80)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2910 u119 119) u128 128),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨Z1530,Z3596,Z1530,Z1530⟩⟩,⟨⟨(R u79 Z334 79),(R Z2063 u112 112),(R Z4026 u23 23),(R u79 Z334 79)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 (R u18 Z2557 18) 34),(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1227,Z3015,Z1227,Z1227⟩,⟨(R u34 (R u1 Z1668 1) 34),Z3735,(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩⟩,⟨⟨(R u65 Z443 65),(R u98 Z2145 98),(R Z4067 u32 32),(R u65 Z443 65)⟩,⟨Z970,Z2680,Z970,Z970⟩,⟨(R u82 Z1319 82),Z3220,(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R Z1795 u97 97),Z3806,(R Z1795 u97 97),(R Z1795 u97 97)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z1903 u97 97),Z3868,(R u65 Z117 65)⟩,⟨Z654,Z2283,(R Z4123 u62 62),Z654⟩,⟨Z1074,Z2794,Z1074,Z1074⟩,⟨(R (R Z1470 u31 31) u61 61),Z3489,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z2008 u111 111) u119 119),(R Z3988 u32 32),(R u65 Z233 65)⟩,⟨(R u80 (R u79 Z806 79) 80),Z2363,(R Z4165 u60 60),(R u80 (R u79 Z806 79) 80)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2935 u59 59) u61 61),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨Z1539,Z3639,Z1539,Z1539⟩⟩,⟨⟨Z342,Z2076,(R (R Z4030 u23 23) u56 56),Z342⟩,⟨(R u82 Z907 82),(R u98 (R u82 Z2583 82) 98),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1236,(R u127 (R u123 Z3050 123) 127),Z1236,Z1236⟩,⟨(R u98 Z1736 98),Z3756,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨(R u65 Z450 65),(R u98 Z2157 98),(R Z4072 u32 32),(R u65 Z450 65)⟩,⟨(R u82 Z1000 82),Z2696,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u82 Z1332 82),(R (R Z3225 u125 125) u128 128),(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨(R u98 Z1826 98),Z3813,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u98 Z1937 98),(R Z3914 u56 56),(R u65 Z127 65)⟩,⟨(R u79 Z659 79),(R (R Z2302 u47 47) u61 61),(R Z4149 u60 60),(R u79 Z659 79)⟩,⟨(R u82 Z1113 82),Z2897,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨Z1490,Z3575,Z1490,Z1490⟩⟩,⟨⟨Z244,(R u48 Z2020 48),(R Z4016 u62 62),Z244⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z2377 u112 112),(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,⟨Z1213,(R u123 Z2953 123),Z1213,Z1213⟩,⟨Z1547,Z3684,Z1547,Z1547⟩⟩,⟨⟨(R u79 Z346 79),Z2096,(R (R Z4035 u32 32) u91 91),(R u79 Z346 79)⟩,⟨(R u82 Z914 82),(R (R Z2616 u55 55) u59 59),(R u82 Z914 82),(R u82 Z914 82)⟩,⟨Z1268,(R u123 (R Z3068 u91 91) 123),Z1268,Z1268⟩,⟨(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3786,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u98 (R (R Z1745 u66 66) u97 97) 98)⟩⟩,⟨⟨Z520,(R (R Z2193 u47 47) u59 59),(R Z4076 u32 32),Z520⟩,⟨(R u82 Z1011 82),Z2733,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z1394,Z3317,Z1394,Z1394⟩,⟨(R u98 Z1839 98),Z3835,(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1640159 ok1640159)
