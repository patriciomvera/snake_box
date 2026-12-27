import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2076283 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 12482986042) (lf 286731) (lf 286731)) (lf 102816082665643) (lf 6241755149) (lf 68727597867061)) (node (node (lf 25840603750411) (lf 136355146301546) (lf 25840603750411) (lf 25840603750411)) (lf 97318457409680) (lf 16443449557) (lf 3293463)) (node (lf 100615582834835) (lf 101167352135830) (lf 6510280784) (lf 85771570872336)) (node (lf 8117414157133615939732) (lf 1135011022429913260) (lf 129758144512170) (lf 827422))) (node (node (node (lf 4764917767) (lf 16643981379) (lf 4764917767) (lf 4764917767)) (lf 4094042157) (lf 1712271) (lf 9298262528114529304756)) (node (lf 79724190736521) (lf 100617462112403) (lf 48934106603545) (lf 3162419)) (node (lf 101715631349897) (lf 8120639513) (lf 1941733) (lf 133050571571216)) (node (lf 811043) (lf 1876169) (lf 130307900154029) (lf 1335382))) (node (node (node (lf 109960827576454) (lf 15704342618) (lf 109960827576454) (lf 109960827576454)) (lf 26941189349415) (lf 14027399313) (lf 136905573990584)) (node (lf 5570256915) (lf 4094074931) (lf 119311240331416) (lf 3211591)) (node (lf 50029859659795) (lf 32989308600346) (lf 1908841) (lf 126454038577176)) (node (lf 56628540203047) (lf 7047028807) (lf 62129655382064) (lf 16644333688))) (node (node (node (lf 11476885643) (lf 15705350250) (lf 11476885643) (lf 11476885643)) (lf 1450033) (lf 14228807826) (lf 1139544861982818492)) (node (lf 954862087519248530) (lf 9002857885867424759956) (lf 53332555767837) (lf 3309923)) (node (lf 414364153013288980) (lf 8389107771) (lf 1117024664621465828) (lf 10469810204)) (node (lf 3825606697) (lf 1663051) (lf 63228495937586) (lf 138550143057966)))) (node (node (node (node (lf 1204359) (lf 126456320278586) (lf 1204359) (lf 1204359)) (lf 129205167038635) (lf 13758980237) (lf 139104933028083)) (node (node (lf 96216999387275) (lf 138554572243056) (lf 96216999387275) (lf 96216999387275)) (lf 1466419) (lf 16443416725) (lf 3178789)) (node (lf 100065759912070) (lf 3825655861) (lf 106994141352965631956762658) (lf 95667175669776)) (node (lf 17044242358287) (lf 4094107697) (lf 68727060930667) (lf 16107044894))) (node (node (node (lf 11208302727) (lf 827478) (lf 11208302727) (lf 11208302727)) (lf 11879686315) (lf 1630351) (lf 66528305946681)) (node (lf 114910844690577) (lf 133602810945683) (lf 66526426882121) (lf 3277113)) (node (lf 7969822190145161576596) (lf 136901614297241) (lf 57181517660230) (lf 10200793112)) (node (lf 1859747) (lf 125358554317000) (lf 139104127393965) (lf 1335392))) (node (node (node (lf 1812062219) (lf 16912449626) (lf 1812062219) (lf 1812062219)) (lf 26391433527334) (lf 1080978823225868432) (lf 68727329366109)) (node (lf 10403111059) (lf 7852204085) (lf 50583642456138) (lf 3342667)) (node (lf 50031738707987) (lf 103916399583387) (lf 66527500755017) (lf 136349643374616)) (node (lf 88859811084653856798556166) (lf 7047159881) (lf 132507057660081) (lf 102266258800686))) (node (node (node (lf 1155085) (lf 16242221170) (lf 1155085) (lf 1155085)) (lf 3288719377) (lf 6241820755) (lf 3195139)) (node (lf 47830836387863) (lf 31339772698647) (lf 68725718556701) (lf 3342697)) (node (lf 103914654638235) (lf 4094009373) (lf 1925227) (lf 133051376877596)) (node (lf 7046897705) (lf 12175328511995280900106) (lf 134156727894226) (lf 12214550582)))) (node (node (node (node (lf 1335443) (lf 136351925076026) (lf 1335443) (lf 1335443)) (lf 129204361715851) (lf 15906611405) (lf 139104664576181)) (node (lf 11745239183) (lf 32439284424723) (lf 47834326425623) (lf 3309861)) (node (lf 396347555212083208) (lf 8120639543) (lf 1089997568963535010) (lf 9664380944)) (node (lf 88521223381137) (lf 458800) (lf 110016382146554406048989228) (lf 11677319203))) (node (node (node (lf 13355835527) (lf 16107044950) (lf 13355835527) (lf 13355835527)) (lf 12685025453) (lf 53331750395921) (lf 66528238829624)) (node (lf 7674638256168252850316) (lf 133603213598867) (lf 53332287332377) (lf 3309885)) (node (lf 1269787) (lf 136351858458776) (lf 128108608643271) (lf 100065759117336)) (node (lf 1482925) (lf 12027736542807803314182) (lf 9298240007367613317292) (lf 15436374118))) (node (node (node (lf 5033385995) (lf 15704342624) (lf 5033385995) (lf 5033385995)) (lf 97318524510375) (lf 63228026200147) (lf 68727262249020)) (node (lf 14161240211) (lf 12685058227) (lf 1810525) (lf 3277139)) (node (lf 102814874558611) (lf 103366643826842) (lf 108807456308923179341512744) (lf 10940022812)) (node (lf 127005338427527) (lf 15638012103) (lf 132506990543024) (lf 11677728814))) (node (node (node (lf 112710479126669) (lf 16913309820) (lf 112710479126669) (lf 112710479126669)) (lf 7583703085) (lf 5973385237) (lf 3293443)) (node (lf 47830836371475) (lf 30790016876566) (lf 138553297895628) (lf 3285391)) (node (lf 103914386186381) (lf 103916399665309) (lf 59380809351210) (lf 1335326)) (node (lf 58827831877675) (lf 128656552321162) (lf 133605831098546) (lf 126456051843126)))) (node (node (node (node (lf 1543626759) (lf 786499) (lf 1543626759) (lf 1543626759)) (lf 8633913990596238000266) (lf 14027415751) (lf 136905641074869)) (node (lf 44533509398543) (lf 92484965266054652776169490) (lf 47834259308566) (lf 3309863)) (node (lf 101715631349909) (lf 3825639449) (lf 893029) (lf 15369109520)) (node (lf 1335331) (lf 811075) (lf 132507057873101) (lf 12482723875))) (node (node (node (lf 7305658333200028598407) (lf 786522) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15906349229) (lf 12396716465226405969936) (lf 136905641107641)) (node (lf 1812127763) (lf 8929061900174174208146) (lf 103972048106303450790821912) (lf 3227973)) (node (lf 50029859676187) (lf 33539064422427) (lf 127558852821190) (lf 10201284632)) (node (lf 1368103) (lf 126457260597382) (lf 62129722499121) (lf 16107462768))) (node (node (node (lf 13624254603) (lf 16912449632) (lf 13624254603) (lf 13624254603)) (lf 792729753094504590) (lf 63228026183699) (lf 139104597410012)) (node (lf 99516071190675) (lf 12416622741) (lf 53332555816989) (lf 3244381)) (node (lf 102265051635850) (lf 1548349) (lf 132506789404873) (lf 10469531676)) (node (lf 1035927981061849222) (lf 15638143177) (lf 64329148424243) (lf 128654538260526))) (node (node (node (lf 1171471) (lf 136354877866086) (lf 1171471) (lf 1171471)) (lf 97318524526737) (lf 14832804051) (lf 3293449)) (node (lf 47832447049751) (lf 101717107859607) (lf 53332555800657) (lf 3252619)) (node (lf 103914654638221) (lf 139100906021021) (lf 130307900334251) (lf 548894)) (node (lf 58827831861259) (lf 6241787981) (lf 66528306159669) (lf 136351656640566))))) (node (node (node (node (node (lf 286739) (lf 12483035194) (lf 286739) (lf 286739)) (lf 96218878664843) (lf 14027432139) (lf 112434528969722038816768052)) (node (node (lf 25840603750407) (lf 138554169589866) (lf 25840603750407) (lf 25840603750407)) (lf 131953275027628) (lf 14564368533) (lf 3162395)) (node (lf 100615582834823) (lf 101167352037526) (lf 1859683) (lf 9663922192)) (node (lf 8117414157133615939724) (lf 1135011022429913244) (lf 129758144315562) (lf 1875998))) (node (node (node (lf 4765048839) (lf 16912449603) (lf 4765048839) (lf 4765048839)) (lf 3288702989) (lf 1663175) (lf 9298276040562678857908)) (node (lf 88520417992841) (lf 133602945179827) (lf 53332287348809) (lf 3277107)) (node (lf 119309428072601) (lf 94300641405253634983526424) (lf 2007269) (lf 136349106503696)) (node (lf 1368227) (lf 1745101) (lf 139104396091597) (lf 737315))) (node (node (node (lf 109961364447366) (lf 16107044954) (lf 109961364447366) (lf 109961364447366)) (lf 26941189349391) (lf 16174948497) (lf 136904768684216)) (node (lf 10403094675) (lf 7852171315) (lf 51133398278219) (lf 3342663)) (node (lf 32437673615371) (lf 32438948806682) (lf 66528037642343) (lf 128653061865496)) (node (lf 56628003266567) (lf 5973352521) (lf 62129386946608) (lf 16912449571))) (node (node (node (lf 13624369291) (lf 16107044965) (lf 13624369291) (lf 13624369291)) (lf 3288719405) (lf 16242073746) (lf 1139544861982818492)) (node (lf 1237015) (lf 1499191) (lf 68725987057741) (lf 3342691)) (node (lf 414364153013288972) (lf 68723570860061) (lf 1080992019110461640) (lf 126454307012636)) (node (lf 3288670217) (lf 58829979623499) (lf 134706483716307) (lf 102266795671606)))) (node (node (node (node (lf 1335431) (lf 128655343566906) (lf 1335431) (lf 1335431)) (lf 129204227498123) (lf 14832771277) (lf 136905641320661)) (node (node (lf 9731956875) (lf 136355683172466) (lf 9731956875) (lf 9731956875)) (lf 32439284441139) (lf 48934106587207) (lf 3195173)) (node (lf 100065692762246) (lf 31339772813337) (lf 106994141370980030466244642) (lf 100065222246416)) (node (lf 2080587798) (lf 4026990640) (lf 68726792478797) (lf 16241279006))) (node (node (node (lf 13355786375) (lf 1876054) (lf 13355786375) (lf 13355786375)) (lf 12684992683) (lf 114362766901390) (lf 66527500640313)) (node (lf 6493974569610265067656) (lf 102816619585683) (lf 48934106505241) (lf 3309881)) (node (lf 7969822186296669536392) (lf 136901614280857) (lf 57181517660198) (lf 10200834072)) (node (lf 10773348927599370633250) (lf 1630279) (lf 9298240007368016167116) (lf 1335397))) (node (node (node (lf 2885804043) (lf 827488) (lf 2885804043) (lf 2885804043)) (lf 26391433527310) (lf 1728595) (lf 68727329366077)) (node (lf 12013723795) (lf 4094074901) (lf 50583642456090) (lf 3211601)) (node (lf 50031738707979) (lf 102816351084699) (lf 66527500754985) (lf 138548666662936)) (node (lf 88859811120682653817520134) (lf 5973286921) (lf 132506789224625) (lf 11677491246))) (node (node (node (lf 86321394720907) (lf 16643981413) (lf 86321394720907) (lf 86321394720907)) (lf 7583703087) (lf 7852433491) (lf 3227907)) (node (lf 47830433718279) (lf 30239992635415) (lf 105181121517887267174711324) (lf 3244397)) (node (lf 121506840682651) (lf 8389107757) (lf 59930565173323) (lf 136349911810076)) (node (lf 1400875) (lf 15772262603) (lf 134156727894194) (lf 12214599734)))) (node (node (node (node (lf 89070240874630) (lf 138550948364346) (lf 89070240874630) (lf 89070240874630)) (lf 129205167022219) (lf 14832738445) (lf 134706483601589)) (node (lf 11745222795) (lf 63225878470707) (lf 48384350765126) (lf 3326245)) (node (lf 119307280507029) (lf 31339772715033) (lf 1089999767986790562) (lf 9664413712)) (node (lf 10805805208) (lf 581699) (lf 110016824868412175078228012) (lf 11678277678))) (node (node (node (lf 11208417415) (lf 16241279062) (lf 11208417415) (lf 11208417415)) (lf 11879686285) (lf 62128917192777) (lf 66527433523256)) (node (lf 7674638256168252850312) (lf 6863008549520194945170) (lf 66526963769417) (lf 3350935)) (node (lf 17044376608787) (lf 1531963) (lf 128108608643239) (lf 102264782405656)) (node (lf 1876141) (lf 15503794375) (lf 1974385) (lf 15704342563))) (node (node (node (lf 5033517067) (lf 16107044960) (lf 5033517067) (lf 5033517067)) (lf 96218744414351) (lf 63228026216531) (lf 68727262117948)) (node (lf 14161436819) (lf 12148170901) (lf 53332555817045) (lf 3293523)) (node (lf 102814874558603) (lf 103366643761306) (lf 108807751456828358694338600) (lf 95667980976156)) (node (lf 127005875298439) (lf 14564335817) (lf 132506722107568) (lf 11677769774))) (node (node (node (lf 112711552966797) (lf 128658296356966) (lf 112711552966797) (lf 112711552966797)) (lf 3288670225) (lf 7852499029) (lf 3326211)) (node (lf 47832446984211) (lf 30239925518358) (lf 121510263619740) (lf 3228021)) (node (lf 121506572230797) (lf 139100906021045) (lf 59380809154602) (lf 11677319198)) (node (lf 32438747488267) (lf 1679437) (lf 2007157) (lf 128655075131446)))) (node (node (node (node (lf 2617368583) (lf 15704342595) (lf 2617368583) (lf 2617368583)) (lf 1417261) (lf 1712331) (lf 139104664330421)) (node (lf 216182128902242312) (lf 92487031301390908245950482) (lf 1777753) (lf 3326247)) (node (lf 119307817394325) (lf 8120639541) (lf 958565) (lf 126453501706256)) (node (lf 319523) (lf 11953940565911115726914) (lf 132507057873069) (lf 12483584058))) (node (node (node (lf 9740205152083657170950) (lf 827482) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 15906218125) (lf 16174948557) (lf 136904835801273)) (node (lf 3422740499) (lf 8929061901273685835922) (lf 136903762026649) (lf 3293509)) (node (lf 32437539397651) (lf 32439015923739) (lf 127558852821158) (lf 10201333784)) (node (lf 30239724216359) (lf 1646665) (lf 62129454063665) (lf 16241279011))) (node (node (node (lf 10403045515) (lf 15435874405) (lf 10403045515) (lf 10403045515)) (lf 96768768688270) (lf 102157552558725185994768402) (lf 139104597409980)) (node (lf 99516339658901) (lf 16443187381) (lf 68725718605901) (lf 3293533)) (node (lf 102264984453258) (lf 4094124085) (lf 136904835915977) (lf 10469687324)) (node (lf 3288670247) (lf 14564270217) (lf 63779392733266) (lf 131953073193006))) (node (node (node (lf 17043571204107) (lf 138553901154406) (lf 17043571204107) (lf 17043571204107)) (lf 132503030849709) (lf 16443416787) (lf 3211535)) (node (lf 47832446984199) (lf 100617327796375) (lf 53332488683600) (lf 3187075)) (node (lf 121508719763613) (lf 139100905971869) (lf 130307900137643) (lf 704542)) (node (lf 90067113590792198824411146) (lf 7315529805) (lf 68727329415253) (lf 138550679928886))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 12483076154) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 129204361732267) (lf 14832738507) (lf 112434676543674628493180980)) (node (node (lf 9961376916589078724614) (lf 133057014022256) (lf 9961376916589078724614) (lf 9961376916589078724614)) (lf 131953275027600) (lf 16443482325) (lf 3244315)) (node (lf 83573018345606) (lf 100617260679318) (lf 63229100089443) (lf 9663963152)) (node (lf 8117414155484147122316) (lf 1135011022429847708) (lf 129207784521898) (lf 15435874334))) (node (node (node (lf 9597689991) (lf 737366) (lf 9597689991) (lf 9597689991)) (lf 7315267629) (lf 13624729743) (lf 2039929)) (node (lf 114910844559501) (lf 102816485367955) (lf 66526963769431) (lf 3309875)) (node (lf 6789122479188201341064) (lf 101717107974297) (lf 1892455) (lf 138548129792016)) (node (lf 1400995) (lf 1876173) (lf 139104396091565) (lf 1335386))) (node (node (node (lf 1138699) (lf 16241279066) (lf 1138699) (lf 1138699)) (lf 26941189316623) (lf 132505178579089) (lf 1121530463204868280)) (node (lf 12013707411) (lf 4094107701) (lf 51133398278171) (lf 3162443)) (node (lf 50029859659787) (lf 103916399648939) (lf 62129454243913) (lf 131951596797976)) (node (lf 56628540137479) (lf 7047094345) (lf 132507057856721) (lf 16912769148))) (node (node (node (lf 13624500363) (lf 16108003440) (lf 13624500363) (lf 13624500363)) (lf 3288719401) (lf 1744981) (lf 3162371)) (node (lf 17044108140563) (lf 31339772796967) (lf 53332555702301) (lf 3178857)) (node (lf 88521223397525) (lf 4094074909) (lf 1117020816129425608) (lf 128653330300956)) (node (lf 7046832169) (lf 58829979607051) (lf 134706483716275) (lf 12214362166)))) (node (node (node (node (lf 1204363) (lf 131953878499386) (lf 1204363) (lf 1204363)) (lf 102816082649227) (lf 15906513101) (lf 136905641320629)) (node (node (lf 96216999387271) (lf 138554706460786) (lf 96216999387271) (lf 96216999387271)) (lf 63225610018867) (lf 48934106587159) (lf 3227941)) (node (lf 1253401) (lf 3825655849) (lf 133606435250403) (lf 102264245534736)) (node (lf 2080587790) (lf 491576) (lf 68727060930637) (lf 16643981342))) (node (node (node (lf 10134610055) (lf 15435874390) (lf 10134610055) (lf 10134610055)) (lf 11611234445) (lf 1712209) (lf 66528238960728)) (node (lf 7674566190327676371080) (lf 133603213631667) (lf 66526426882073) (lf 3178813)) (node (lf 7969822190145161576584) (lf 101717040857240) (lf 57181517430822) (lf 10939990040)) (node (lf 1417379) (lf 56630687899719) (lf 8855504637150434525356) (lf 1876131))) (node (node (node (lf 5033287691) (lf 1876064) (lf 5033287691) (lf 5033287691)) (lf 26391433494542) (lf 50033618231379) (lf 68727329235005)) (node (lf 14161207443) (lf 7852236853) (lf 50583642390554) (lf 3244369)) (node (lf 85232590831888008332066826) (lf 846779546229620890) (lf 66528037642313) (lf 10469228572)) (node (lf 100617059360903) (lf 14027399367) (lf 132506990739664) (lf 11677646894))) (node (node (node (lf 95117487743115) (lf 16644874360) (lf 95117487743115) (lf 95117487743115)) (lf 62125695688721) (lf 6241853525) (lf 3260675)) (node (lf 47832447000599) (lf 30790016974886) (lf 139103053717661) (lf 3309933)) (node (lf 86322065875085) (lf 8389107741) (lf 59930565173291) (lf 138548935098396)) (node (lf 32438747504683) (lf 13758980235) (lf 134156727763122) (lf 12214640694)))) (node (node (node (node (lf 1105927) (lf 704579) (lf 1105927) (lf 1105927)) (lf 6862972516324592599178) (lf 15906480269) (lf 139104933028053)) (node (lf 11745222791) (lf 63225610002451) (lf 48384350765078) (lf 3162407)) (node (lf 101715631349911) (lf 66524279136297) (lf 827491) (lf 9664462864)) (node (lf 10805805200) (lf 614467) (lf 110016824881924623227781164) (lf 12214255651))) (node (node (node (lf 13355901063) (lf 16643981398) (lf 13355901063) (lf 13355901063)) (lf 15906250925) (lf 53331750363153) (lf 136905641238745)) (node (lf 7674638256168252833928) (lf 8929061901273753084066) (lf 53332287234073) (lf 3178821)) (node (lf 17044376608779) (lf 33539064487979) (lf 128108608413863) (lf 10201096216)) (node (lf 1876149) (lf 13490512007) (lf 62129722695761) (lf 15704809578))) (node (node (node (lf 10403029131) (lf 16241279072) (lf 10403029131) (lf 10403029131)) (lf 792729753094504590) (lf 50033618214931) (lf 68726725247036)) (node (lf 7748434236364146507923) (lf 16443154611) (lf 53332555817037) (lf 3342675)) (node (lf 85772310036618) (lf 846779546229620890) (lf 108807751488355205353373736) (lf 100066027552796)) (node (lf 819750800901554310) (lf 15638077641) (lf 1990771) (lf 15369355310))) (node (node (node (lf 918828891648401546) (lf 131956831289446) (lf 918828891648401546) (lf 918828891648401546)) (lf 7583703081) (lf 6241820693) (lf 3350935)) (node (lf 30238650327047) (lf 101717107957927) (lf 138553297895580) (lf 3309941)) (node (lf 121508719730843) (lf 103916399599773) (lf 58830449360938) (lf 12214255646)) (node (lf 58827831894059) (lf 5436448843) (lf 68727597867123) (lf 131953610063926)))) (node (node (node (node (lf 4764852231) (lf 16107044931) (lf 4764852231) (lf 4764852231)) (lf 3288703019) (lf 1712327) (lf 9298276040563618513076)) (node (lf 360314359609671692) (lf 92487031319405306755432466) (lf 53332287348821) (lf 3162411)) (node (lf 101715094446217) (lf 3825541145) (lf 1876195) (lf 128652524994576)) (node (lf 352291) (lf 1679561) (lf 139104127639757) (lf 1335363))) (node (node (node (lf 84122371432583) (lf 1876058) (lf 84122371432583) (lf 84122371432583)) (lf 8707709976289488486540) (lf 14027432081) (lf 136905574121688)) (node (lf 5570224147) (lf 1482805) (lf 136903761928345) (lf 3342661)) (node (lf 50031738724379) (lf 32989308665898) (lf 127558852591782) (lf 10201374744)) (node (lf 56628003282983) (lf 5436416071) (lf 62129655578704) (lf 16241680498))) (node (node (node (lf 11476787339) (lf 15436914790) (lf 11476787339) (lf 11476787339)) (lf 96768768655502) (lf 102158438020455122562727954) (lf 139104597278908)) (node (lf 117108525703317) (lf 16443220149) (lf 68725718605853) (lf 3318163)) (node (lf 1286173) (lf 4094124077) (lf 136905372803273) (lf 10469720092)) (node (lf 3825541159) (lf 15638012041) (lf 63779392733234) (lf 133052584837166))) (node (node (node (lf 17043571204103) (lf 131957099724906) (lf 17043571204103) (lf 17043571204103)) (lf 132503030849681) (lf 14295916693) (lf 3244303)) (node (lf 84023517438318590189256710) (lf 828762948696850582) (lf 6510313560) (lf 3219847)) (node (lf 6936696433977169445004) (lf 139100905906333) (lf 129207851638955) (lf 737310)) (node (lf 90068884478223274941366282) (lf 5436448781) (lf 68727329415221) (lf 12482797626))))) (node (node (node (node (node (lf 1138823) (lf 15369453626) (lf 1138823) (lf 1138823)) (lf 102815948431499) (lf 15906480331) (lf 112434676557187076642734132)) (node (node (lf 9961448974183116652550) (lf 136355548954736) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 131953275011216) (lf 14832803989) (lf 3326235)) (node (lf 100065759912082) (lf 1515577) (lf 106993846205060452603936802) (lf 10939924496)) (node (lf 8117414157133615890572) (lf 1135011022027194524) (lf 1941613) (lf 15704342558))) (node (node (node (lf 10134560903) (lf 786518) (lf 10134560903) (lf 10134560903)) (lf 7315365933) (lf 1663119) (lf 66528306077753)) (node (lf 114910844559497) (lf 133603213615283) (lf 53332287348761) (lf 3211577)) (node (lf 7969714099905612644488) (lf 136901614297269) (lf 57731273482279) (lf 85772107743256)) (node (lf 1466531) (lf 1876181) (lf 132507057627309) (lf 786467))) (node (node (node (lf 1812045835) (lf 16643981402) (lf 1812045835) (lf 1812045835)) (lf 216198623455920142) (lf 132505178546321) (lf 2072701)) (node (lf 14161191059) (lf 3825639445) (lf 51133398212635) (lf 3244363)) (node (lf 50031738740763) (lf 103916399648923) (lf 62129454243881) (lf 133051108442136)) (node (lf 88858040197222780681601030) (lf 5436416009) (lf 132507057856689) (lf 100067235512366))) (node (node (node (lf 7453250302387237781643) (lf 16241279077) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 62125695688745) (lf 5973385299) (lf 3187075)) (node (lf 30238650343447) (lf 31339772796951) (lf 68725987057693) (lf 3309929)) (node (lf 88521223397517) (lf 8389107765) (lf 1117024664621449416) (lf 131951865233436)) (node (lf 3825541129) (lf 12175256454401242972170) (lf 134706483585203) (lf 12214517814)))) (node (node (node (node (lf 1335435) (lf 133053390143546) (lf 1335435) (lf 1335435)) (lf 129205167055019) (lf 14027432077) (lf 139104664576213)) (node (node (lf 9731956871) (lf 138555109113976) (lf 9731956871) (lf 9731956871)) (lf 63225878454323) (lf 48934106488855) (lf 3260709)) (node (lf 396347555212083220) (lf 3825655833) (lf 1053968771944571042) (lf 9664225296)) (node (lf 2080555022) (lf 491568) (lf 68727060930605) (lf 16912449566))) (node (node (node (lf 11208351879) (lf 15704342614) (lf 11208351879) (lf 11208351879)) (lf 15906218155) (lf 62128917192781) (lf 66528238960696)) (node (lf 7674638247921714299016) (lf 133602945163411) (lf 66526963769429) (lf 3277117)) (node (lf 7969822190145161560200) (lf 136351858475188) (lf 56631426072614) (lf 95667712540696)) (node (lf 1482915) (lf 56630687883271) (lf 9298226494919463764140) (lf 15435874339))) (node (node (node (lf 2885902347) (lf 15435874400) (lf 2885902347) (lf 2885902347)) (lf 25841342136334) (lf 63227757764691) (lf 68727262249052)) (node (lf 12013756563) (lf 12416622771) (lf 50033282596890) (lf 3162451)) (node (lf 85232590957988797898440714) (lf 103366643826858) (lf 66528037642281) (lf 10469269532)) (node (lf 127005875364007) (lf 14564270279) (lf 132506990739632) (lf 11677679662))) (node (node (node (lf 95118293082253) (lf 16912449637) (lf 95118293082253) (lf 95118293082253)) (lf 3288702993) (lf 7852466261) (lf 3285391)) (node (lf 30238650327059) (lf 30790016974870) (lf 139103053652125) (lf 3342701)) (node (lf 121506572230805) (lf 95509714816837451367415836) (lf 59380809351242) (lf 286750)) (node (lf 58827026571307) (lf 15772246155) (lf 1099011914909499570) (lf 15369420854)))) (node (node (node (node (lf 1006706695) (lf 737347) (lf 1006706695) (lf 1006706695)) (lf 8633859947400709554314) (lf 8707854109071898132620) (lf 139104933028021)) (node (lf 1187857) (lf 63225878437907) (lf 48384350666774) (lf 3211559)) (node (lf 119307817394327) (lf 66524279136281) (lf 860261) (lf 9664503824)) (node (lf 10805772432) (lf 680003) (lf 139104396091627) (lf 12215148598))) (node (node (node (lf 13356032135) (lf 16912449622) (lf 13356032135) (lf 13356032135)) (lf 12684992653) (lf 62128917192721) (lf 136905641238713)) (node (lf 1812111379) (lf 8929043885775664726162) (lf 66526963769369) (lf 3195205)) (node (lf 32437673631771) (lf 33539064487963) (lf 127008828350631) (lf 10201251864)) (node (lf 125356406571170) (lf 15503777927) (lf 62129722695729) (lf 16107044899))) (node (node (node (lf 11476770955) (lf 16643981408) (lf 11476770955) (lf 11476770955)) (lf 96768768688294) (lf 63227757748243) (lf 139104664527069)) (node (lf 86321931657363) (lf 12685090997) (lf 68725987057755) (lf 3211609)) (node (lf 102265051635858) (lf 102816283967642) (lf 136905372803303) (lf 102265050841116)) (node (lf 1035923583015338118) (lf 14027399305) (lf 64329148555315) (lf 126455514972206))) (node (node (node (lf 918828892453707914) (lf 133056342933606) (lf 918828892453707914) (lf 918828892453707914)) (lf 7583703057) (lf 14564368595) (lf 3178761)) (node (lf 47830836371463) (lf 101717107957911) (lf 138553297830044) (lf 3342709)) (node (lf 121506840682645) (lf 139100906021037) (lf 130307900334283) (lf 12482723870)) (node (lf 58827026554891) (lf 7315497035) (lf 66528306159701) (lf 133053121708086)))) (node (node (node (node (lf 2617434119) (lf 16241279043) (lf 2617434119) (lf 2617434119)) (lf 4094009387) (lf 14027382927) (lf 9150688575524852891828)) (node (lf 360314359609655304) (lf 102816619602099) (lf 66526426882133) (lf 3244331)) (node (lf 119307280490633) (lf 8120639529) (lf 1908965) (lf 131951059927056)) (node (lf 417827) (lf 1745097) (lf 139104127639725) (lf 704547))) (node (node (node (lf 110511187435657) (lf 15435874394) (lf 110511187435657) (lf 110511187435657)) (lf 1433647) (lf 16174948553) (lf 136905574121656)) (node (lf 3422773267) (lf 3825639475) (lf 136354006204616) (lf 3162439)) (node (lf 32437673615379) (lf 32989308665882) (lf 127008761233574) (lf 15369175064)) (node (lf 30239724199943) (lf 5973286983) (lf 62129655578672) (lf 16643981347))) (node (node (node (lf 13624270987) (lf 15704342629) (lf 13624270987) (lf 13624270987)) (lf 96218677297294) (lf 133604958691475) (lf 139104060407996)) (node (lf 954862087250813074) (lf 16443154581) (lf 68725987057749) (lf 3162467)) (node (lf 51131384569883) (lf 4094124061) (lf 9150666052579048063176) (lf 10469769244)) (node (lf 7046766631) (lf 8560262142083443769480) (lf 63779392602162) (lf 136351119769646))) (node (node (node (lf 25840603766799) (lf 133056611369066) (lf 25840603766799) (lf 25840603766799)) (lf 132503030833297) (lf 14832836821) (lf 3162391)) (node (lf 84023517546404981246148614) (lf 101167352135846) (lf 6510313552) (lf 83572547584016)) (node (lf 8117288054694580748428) (lf 851282596235411612) (lf 129758144512202) (lf 786462)) (node (lf 90068884532266470469812234) (lf 7315628109) (lf 68727597867093) (lf 12482953274))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c22448c5190b25 0xea2449c27704d6 0x150c42b489587a6 0x51c0c54897909e) (w 0x211c3c688111133 0x227606483509137 0x200a44fc13106a1 0x143429c48a1828e)) (q (w 0x22962a1862c9147 0x6ac35d86dd0d21 0x4a454c39b114f 0xe741f848ab855e) (w 0x10f422083a8915b 0x22c60a3818c915f 0x1a34459c6f90dd5 0x1ae245ac1ab0b26))) (q (q (w 0x164e1cd85931166 0xd4a459c20f04bd 0xc0a45bc13103d6 0xd3a45cc103039a) (w 0x9ac1c848bb855a 0x210c26c8766917b 0x230607c8898917f 0x230e3b9820f0eed)) (q (w 0xc02462c1010601 0x10dc28048c781c6 0x232e0fa824a9193 0x1404315c62b0b85) (w 0xac400948cd8722 0x1bec35048cf834e 0xa6e0d5829b0d12 0x1592350c31105d9)))) (q (q (q (w 0xe2a468c3d10a6a 0xb6c31148d386c2 0x99c2a785be91ab 0x96c02f858284cf) (w 0x227e1ac889e91af 0xaca46cc0e7031d 0x8bc32d48db859e 0x165c2e648dd8456)) (q (w 0x23860e7853a91bf 0x15fa471c6090bd9 0xde41a848e58b2e 0x23a63d0801291cf) (w 0x54c3d2c7a50025 0x4a475c80102a2 0x1ea400948ed8f8a 0x1e6e3cd80128f53))) (q (q (w 0x55a477c1cf04ad 0x4a0abc159001a 0x1eb61d481598f5a 0x1962478c289067d) (w 0x42a479c5210a46 0x1e5c00948f58192 0x1f9c18888348f2f 0x23e60e7830491ef)) (q (w 0x23ee3bf84a50f19 0x1fac3f384a50ff1 0x1fac188885691fb 0x1a9c37e868a91ff) (w 0xca418046a78356 0xa7433786a29203 0x1e840db466f8d1e 0x1ad41cd47a19056))))) (q (q (q (q (w 0x1484291865a9207 0x21c43e281b6920b 0x6ac33a86928f8b 0xe6c16388a68ceb) (w 0x1a4e02d825e858f 0xd3c06782f50026 0x1902453c20106a6 0x148c2f549078c12)) (q (w 0x242e030834e9213 0x8343d4490d86a2 0x83c2c1490f8fa2 0x244e30485ea9223) (w 0x222248ac50d0b01 0x18f248bc87b0aae 0x155c41649198c12 0x73c29e491b9062))) (q (q (w 0x247e0e7825e923b 0x21dc490c453107d 0xd841af876c9247 0x249e1b6838e924b) (w 0x24a63b4835f101d 0xc8a495c20d04bd 0x24b643586a78d4e 0x1a4e106869306a5)) (q (w 0x382497c7930025 0x24c6061848702de 0x1e2c499c5050f0d 0x24de2828850926b) (w 0x20e249cc2d301c1 0x96a49dc75f0272 0x75a49ec093041a 0xf542b241d78346)))) (q (q (q (w 0x18fa49fc5d10b9e 0x12fa4a0c51f0a46 0xc024a1c3a1074e 0x174a4a2c1010556) (w 0x1f7a4a3c3d307b2 0x20e24a4c7cd094a 0x252e3af885909ba 0xf7e21f855907bd)) (q (w 0x253611582390b05 0x253e290840d0b61 0x25461cf83a30891 0x194a4a9c2690721) (w 0x255e273895586da 0xd424acc5210b5d 0x19924adc2cf05ae 0x14344895d8df6))) (q (q (w 0x7bc0fb895f8356 0x25862a0862e83df 0x3824b1c4b70c61 0xf6c02049658906) (w 0x25a614482fc92cf 0x199633386650009 0x862333c5f30ca1 0xc443a4496b8452)) (q (w 0x7d43ef496d861e 0xc443e3496f9022 0x25ce21f83a892e3 0x258a4bac5f50ca5) (w 0x14742884963862e 0xd5c40145118352 0x16124bbc2890526 0x16124bcc06100c6)))))) (q (q (q (q (q (w 0xe4202fc05d00be 0x150c319497b8622 0x25fe2cb858092fb 0xe324c0c5f30bb9) (w 0xd6432e498386be 0x165c32c49858be6 0x262614985e0930f 0x13444c5c5f30cb9)) (q (w 0x197c16e8658931b 0x8ac118825a931f 0x264e149833e9323 0x17324cac5870cbd) (w 0x121432f49978ab2 0x1b3e37d86ce9333 0x1b124cdc5f30c61 0x185432e46c58df6))) (q (q (w 0x1f6c134871e933b 0x268611f826b133f 0x1952449c893133d 0x16242e0499f8b12) (w 0x269623f83a89347 0x17324d3c1b1050d 0x11e41d449a98aca 0x190c16d86209357)) (q (w 0xb441bf49ad8c7a 0x26be2a0864286ff 0x18ba4d8c5630c79 0x149c2df49b38be6) (w 0x1cb639680128a4f 0xe6c002895d0d69 0xa2c148895e8d6b 0x18f429189ac92bb)))) (q (q (q (w 0x26de1568304936b 0x19624dcc2ad06ad 0x4f43ad49bb8902 0x147428749bd904a) (w 0x13d41d184f68a1f 0x13de24285e889eb 0x26fe3e3807f0e15 0x6aa4e0c65d0fc1)) (q (w 0x104c057466f8cde 0x3a40c549c38816 0x271e15685f0938b 0x18c24e4c2a10601) (w 0x135c26449cb8bea 0xb5c11c81b6939b 0xe324e7c6410cb2 0x10442d749d186da))) (q (q (w 0x15d419d85e08b5f 0x15042f9862c8677 0x174a4e9c5390bd2 0x51c26649d58aae) (w 0x115422686b493af 0x27662a085d288ab 0xc841c8863304c2 0x173411a85ae93b7)) (q (w 0x169c1d445af8ba6 0xd3a4eec9470b9e 0x62a4efc2d505ba 0x9402149e1826e) (w 0x13324f1c0b50162 0x1acc36449e589ae 0x1b2600283e90ce6 0x6ac2a382750b7d))))) (q (q (q (q (w 0xe6c35d86dd0d22 0x195423782cd06d6 0xab42f549e78c9e 0x151421985bc93d3) (w 0x6dc2cd856693d7 0x16124f6c6130c16 0xaca4f7c50d07de 0x17a42f882130c26)) (q (w 0x343c9850d13de 0x27ce1a887c893e3 0x1f824fac1390315 0x166c0db49f78b2e) (w 0x19044d882cf13f3 0x27de4fb87da93f7 0x14024fec4970f99 0x22c21589ff885a))) (q (q (w 0x135c4fb4a018fa2 0x280438484fd1192 0x182c2f689fb0936 0x1f443e787d50f26) (w 0x10c422a849493ef 0xebc50087090a02 0x1e443e589fd075a 0x1f3c3eb80450fa6)) (q (w 0x1f343b980f90fa2 0xee43e889f71292 0x14024f8c9f10f8e 0x3e40c549f78936) (w 0x280e26c84fc93fb 0x6da502c2131371 0x27bc2f4820b0c26 0x27be3ea87930a1a)))) (q (q (q (w 0x27ec25d89c50e5d 0x1f543c9860b0bda 0x1402504c773140f 0x13f426a839b086a) (w 0x1433986b30d7a 0x1e443e580f701e2 0x2804384818b0fa6 0x1dcc0a387d1008a)) (q (w 0x51c50489490f9e 0x11943e787730fa2 0x280650287c90f9a 0x2802504c4d109f9) (w 0x27c64f889ef0772 0x28063b98131140d 0x252421685010fa1 0x1f3421587d11402))) (q (q (w 0x27bc1dc89f100b6 0xd640c2875293df 0x1f84327865109ba 0x17cc3078489090a) (w 0x18c2bb87cf0bd2 0x27be2c389ef00b2 0x10ac4f8c079031d 0x17c42bc83569403)) (q (w 0x23043b94a07919e 0x1f24505c7cd0f9e 0x135c3274a07940e 0x283e3e787d1141b) (w 0x139c27e4a118b0e 0x183c50887e09427 0x281c06785ed0be6 0x281e3c989ef0026))))))) (q (q (q (q (q (q (w 0x17cc3078a0f0fc1 0x281c3e382af0bda 0x1e4c4f780130b0e 0x1dcc44c87c893df) (w 0x283e1bc8752940f 0x284626b84d90fc2 0x13f44e0c4d71382 0x1f3c3b980e9140e)) (q (w 0x12ec23f87d10e5e 0x17b43e689fb0936 0x27ee3ea87930c16 0x6da503c3070719) (w 0x28343f04a15929a 0x13f250bc5f30c1e 0x286e3f08a1989ae 0x1f543c981b70b3e))) (q (q (w 0x161c50b85ed0546 0x13444e04a1d8f9e 0x1f2450b84fd1383 0x252450e87c71416) (w 0x282e2c387cf0fa2 0x49235ec6bd0735 0x27ec5054a17807a 0x14e401b853a93f7)) (q (w 0x27ec28685e913da 0x27b63ea879313de 0x19024f7c9f91361 0x171431e49f991b6) (w 0x282e07c849693f7 0x1f6a50ec213119d 0xca43204a1f914a 0x288e1b1833e9443)))) (q (q (q (w 0x279a512c5f30c9d 0x1e443e584fd13d6 0x135c3eb87db0fa6 0x1f842cc83f30b0e) (w 0x1f544f683a90b3a 0x289e24d84fc93cf 0x10aa514c7d51362 0x287410a4a2b8772)) (q (w 0xcc0eb4a2d80ba 0x1f42517c2ff0602 0x6da4f3c7cf13ce 0x14342f485f105aa) (w 0x27b41d485a113ce 0x13ea4f3c7d50f26 0x17cc4d849ed8936 0x13f4327849b1292))) (q (q (w 0x161c3ea87cf09ae 0x1bd2518c59d0fc2 0xe6c30286bb0dba 0x18b4319842f0592) (w 0x28642a189eb0b7a 0x1f3c4d887df1292 0xea4232847708f6 0x1f543e987cb1462)) (q (w 0x1f5c4f385870baa 0x150c2944a318fb6 0x28c651887d09467 0x1cbc51ac4a709f9) (w 0x1e4c32089ef0656 0x135c3e6847b08ee 0xea43e785970fc2 0x279c3ea8a310b32))))) (q (q (q (q (w 0x28de4a484fc93df 0x1f843e784d713de 0x27be3e88a310b2e 0x17aa518c0cd0601) (w 0x197251cc60d0546 0xea423b8479139e 0xe6a4e7c59d0c12 0x161c51246b98d72)) (q (w 0x279c4e787e109ae 0x132251dc7930faa 0x16c4117858507c2 0x17ac06984610746) (w 0x27bc286844b1476 0x279c4e787e109ae 0x1f3c3e887930faa 0x28ee1db853e939f))) (q (q (w 0x124a51ec5670a71 0x279c22587cd1292 0x14344e78a3d0756 0xd424e7c7d513de) (w 0x273c3e84a3f85ba 0x29062ab863c939f 0x1f44521c4d7146d 0x11dc23d87cf1482)) (q (w 0x165c2cc87e10752 0x27bc4f387d5139e 0x279e3048658939f 0x13fa4f7c1470685) (w 0x17cc3294a4589ae 0x183415185ec948f 0x16d451289b09493 0x282e50585290936)))) (q (q (q (w 0x10b450583ab1401 0x1f6c3ea80f9148a 0x1302500c4d70fae 0x17cc4d8863f0652) (w 0x282e2a085b50c9e 0xc14512c0e3031d 0x23c0458013055e 0xeac0dc842b00f2)) (q (w 0x1c2450585290a56 0x1e4c522842d086e 0x1f1c26b87d70fb6 0x1f543e687d11402) (w 0xfac3b9857f0a06 0x1f3c4e787d50752 0x1c02e8a2a9403 0x25342c18345042a))) (q (q (w 0x196c2f684050816 0x28043f0860913ce 0x1f541d489cf0f26 0x1aee35d839a9403) (w 0x14a42f985030bd1 0x188a505c543114a 0x292e2f485f105aa 0x28b22c9c2250b25)) (q (w 0x1c242f688dd011e 0x10b421b85f30856 0x282c1d58501114a 0x1f841f585830f26) (w 0x1f6c3eb89491432 0xea450087d10fbe 0x28063e789cf0faa 0x1552505c4450ba1)))))) (q (q (q (q (q (w 0x77e294852f03be 0x196c20282d11429 0x285630489e70bda 0x13f44fcc49b13f1) (w 0x29242f682a70552 0x174411481b70c1a 0x135c1f5843b0b06 0xea45008a150fc2)) (q (w 0x1f443c987d5139e 0x4e450787c8942b 0x10ec4d44a0f828e 0x1f541d489cf142a) (w 0x28a2500c7cf1402 0x27e250ac4d70c16 0x13f452482a70552 0x10b42e88229036e))) (q (q (w 0x17b43ea8793148a 0x10b44f649f989ae 0x14a42a085cd0c7a 0x135c4e684fd0916) (w 0x28544fc858307c2 0x182c2f48503139e 0x1f443eb87cd1402 0xf8409e84cc93db)) (q (w 0x6dc1bb894d0f92 0x134427682d10ea6 0x27b43f089e70cb6 0x17b44e787d50f26) (w 0xbba4f6ca010c16 0x27b43e749f981f2 0x285650f87d693db 0x134426b86590fc1)))) (q (q (q (w 0x1f845048658943f 0x1f3c3e889491432 0x13ea514c9cf13da 0x28544d48a2d885a) (w 0x1f444a487cf09ae 0x28a42f9860f0fc2 0x28044f687df0faa 0x134427f49ed939e)) (q (w 0x28a609884ca9403 0x852526c5410b9d 0xea2527c3450456 0x22ac4b84a5187d6) (w 0x25244e98631076e 0x17a42f985f10f26 0x2454032860b0fbe 0x273c286857f0bd2))) (q (q (w 0x1f5452887d113da 0x27b44e7850d0afe 0x22ae2ab85cc8f27 0x1f7a4b8c30f0721) (w 0xcc17f49d3942a 0x31449c49ed8602 0x143e0d4850e9273 0x75215cc1a70571)) (q (w 0x148c30f41d58346 0x188629186208c3f 0xada289c1a90a25 0x69410a42b7834e) (w 0x8660d28218842b 0x76210bc1a5042d 0x69c15d41d98346 0x234628f88d08577))))) (q (q (q (q (w 0xad230ec5230c39 0x69c15942b5834e 0x235629188d48567 0x16b2311c5230c45) (w 0x147c2b045ad8a42 0x157e28f855e8ac3 0x159a50ac51f0ac5 0x14842d845678a3e)) (q (w 0x16ae29085aa8b63 0x236a2b2c51f0ac9 0x6944b548db834e 0x293e0d38a4e92d7) (w 0x15420fec19d03f9 0x146c30245518a2e 0xfa61ca83e88c0b 0x7fa1f3c39507cd))) (q (q (w 0x145c2a941ff833a 0x155628b85548aa7 0x180a303c51b0c0d 0x67c14e46038a36) (w 0xa660cf8298853b 0x16520e3c19b038d 0x14642c845958a32 0x11761cb845c8b23)) (q (w 0x7ea22dc39708b5 0x66c0e541fb833a 0x7260cd81c88397 0x14221d8c3930761) (w 0x68428345098342 0x142e0d0850a8a0f 0xa6a1efc3b307bd 0x1efc496429b833e)))) (q (q (q (w 0x1b261ca86c8925b 0x11520f7c19d03dd 0x6b44534455872e 0x2e00581b6914f) (w 0x12338c6710009 0x19a400246738ce6 0x19ae33580048cd3 0x6aa002c66d0009)) (q (w 0x1a2c0d5466d8d12 0x1a2e34681aa8d13 0x6aa346c68f0355 0x1adc1cd41ab8d22) (w 0x1a3e37d86de8737 0x19fa348c6fb0d7d 0x1bec341467f8df6 0x1a5637d86948d07))) (q (q (w 0x19a234ec6fb0d39 0x1bf434446698dfa 0xe6e37e839a8d13 0x19aa35bc6f90de5) (w 0x1be4345466b8df2 0x1ae637c86b88d17 0x1a32002c6f10009 0x1b7433c468d8de2)) (q (w 0x1a0636e86808cf3 0x1b6a35fc6dd0da5 0x1b7433846d38dba 0x1aee36e86ba8ce3) (w 0x1a6a343c6b30d0d 0x1acc339469b8d66 0x68e0d180128ce7 0x4a0d7c1af0025)))))))) (q (q (q (q (q (q (q (w 0x66400941a98352 0x6960d280128333 0x4a0d3c1a70025 0x1e7400941ad835a) (w 0x1b6e3d580128d67 0x4a36ec7710025 0x1ef400946df8f62 0x1bce3dc80128de3)) (q (w 0x4a37cc7510025 0x1ed400946fb8f82 0x4e38380128dfb 0x6da007c00f036d) (w 0xe6428440118022 0x141e1cc8506836f 0x6da284c3990a15 0x145428341b78a2a))) (q (q (w 0x142628a85088a0f 0x2a285c51d0a25 0x127c35d45138a42 0x74c159449f8952) (w 0x1d4609e8a228e0f 0x1dc6007800b034d 0x17aa3cec1471389 0x22a23d5c46101a6)) (q (w 0xe1a3d8c5490a96 0x8ac10b47b58456 0x34068835706a2 0x194c44f84ca8f73) (w 0x1a9633886a48f7b 0x6aa3e0c137067d 0x4e44fe4a23893e 0x13de23c84f694a7)))) (q (q (q (w 0x29562f5847b0be1 0x256252bc18d0ee5 0x29662e685d3046a 0x296e32e82390b59) (w 0x63c07b80f10ce5 0x297e1b5867494bb 0x29861b184dd0ca9 0x22a2531c60b1481)) (q (w 0x243410b4a658a9a 0x29a6130839094cf 0x2c4974a6b8ba2 0x17b2536c00f0022) (w 0x267c3ed4a6f8896 0x155c2d74a718fb2 0x29ce130838e8b5f 0x63a53ac5570ba6))) (q (q (w 0xa242ef4a7781f2 0x114c26547bd8f7a 0x29ee071818a94f3 0x197253ec359071d) (w 0x8bc2d84a7f86f2 0xbc0d14a818b0a 0x2a1614488c69507 0x176a543c3590719)) (q (w 0x4e40c64a898be6 0x2a362c486509517 0x2a3e2c7858d1151 0xec2548c5890b79) (w 0x1962549c6730d86 0x27f252dc61514b6 0x166c2e74a958262 0x2a662f98640952f))))) (q (q (q (q (w 0xe3a54dc653060e 0x13742654a9d86c2 0xb7432f4a9f8272 0x2a8e16e861e9543) (w 0x2a96098828906a1 0x2a8e32c8aa30cbd 0xdf4536c7d514d9 0x287c32f8611154f)) (q (w 0x13643a984d10b46 0x1344508865e943f 0x13b427783a89423 0x1bba555c65f1553) (w 0x11fc4dd4aad8cea 0xcee19d84ce9377 0x1642557c5890c9d 0x2ac63278653044e))) (q (q (w 0xd42559c6eb0b21 0xf342e64ab585aa 0xf542e74ab787a2 0x14342bf4ab98ba2) (w 0x18cc16486049577 0x18442f54abd8c5a 0x2b0618f81aa957f 0x124c24b80bd08b9)) (q (w 0x1ae436c84ea9587 0x170c1ff85928db3 0x2b162a185938b7a 0x2ac2563c6750dd1) (w 0x16c2376c6bb0dda 0x16144e7822f073a 0x14ea558c50d1576 0xada564c53f07a2)))) (q (q (q (w 0x2b2e1ab835305a2 0x2b361e983d911bd 0x194a567c15306a5 0x2b462ef84cb066e) (w 0x1ee2569c6290ca5 0x114c3de47b981a6 0x8241a947bd8bea 0x16362c685bc95ab)) (q (w 0xe3256bc2ad05fd 0x1bda4c2c631130a 0x7942a94ad98cea 0x2b762f9863e95b7) (w 0x29d456fc42d09fd 0x1a2c34f81fc94eb 0x14e401b81d495c3 0xb3c15c4ae38a76))) (q (q (w 0x1902572c3050606 0x2ba61838ae78936 0xe42575c38d09fa 0x16642bf4aed860e) (w 0x2bc62ae83a895df 0xea2579c55b0a71 0x188257ac4bd0976 0xb5431f4af785aa)) (q (w 0x11fc205889495f3 0xe7c2ae89ac912b 0x2bee30b8a6c935b 0x128c2c985410c7a) (w 0x1f4c27f850108da 0xea22c9c6470f96 0xd841c64afd8b3a 0x14d629a830295ff)))))) (q (q (q (q (q (w 0x2c0630b83270c7d 0x197a581c4690d79 0x1972582c59f06ee 0x2c2630b8b0786e6) (w 0x2c2e1a980cf056d 0x16e432a4b0d869e 0x19b434e81fa961f 0x2c46155830483f7)) (q (w 0xd42589c3270c81 0x62a58ac371053e 0xdf432f4b178262 0x8a41404b198b3e) (w 0x2a9e1bd8aa69637 0xcec0fc84590ce5 0x134c50886bd0f92 0x1e443e587d309aa))) (q (q (w 0xcee2b785870aea 0x134426c8b190ea5 0x2c7e21685d2963b 0x2c4a590c42d0ba1) (w 0x8241a74b138c1a 0x2a9c3a94b23855a 0x2c9626884d90cba 0x29b2593c2390cb9)) (q (w 0x39c0c54b298b4e 0x1cbc25385009657 0xab41a84b2d8652 0x183415385ec965f) (w 0x2cce27e87d09663 0x29b259ac28905d9 0x196a59bc5cd0b36 0x1eac2f44b398b4a)))) (q (q (q (w 0x2cee05c86708f57 0x132a59ec2ad145d 0x16641d44b3f8312 0x295e0988a569683) (w 0x22a25a1c36b12bd 0x18643204b4583b6 0xe7c30a89b0968f 0x16ee2dd83909693)) (q (w 0x24be047808b125d 0x2d2e48186c507d1 0x1f6a5a6c55703ad 0x2a462a085571522) (w 0x2a443218b2d15c5 0x15041d785289523 0x17cc05f863d0cca 0x2cb628285db0bc2))) (q (q (w 0x176c2f082c30c0d 0x2d4630a83a8969f 0x19d25a9cb2d1205 0xe341c8836b04e6) (w 0x1b2c3208439060e 0x1af41cd85f30bfa 0x1e443e587d30dda 0x2d5613f85d08ddb)) (q (w 0xca45714b578b36 0x9d433a4b598c86 0x1af411085fd16b7 0x162421785bf0c9e) (w 0x15042ab87db14e2 0x1274253872f16b2 0x1e443e587d30946 0xea2538c7d91522))))) (q (q (q (q (w 0x16e453e4a5b94b6 0x2a462c384ff0cb6 0xec25aec2d5147d 0x2d7e24a84930042) (w 0x1b02577c3eb15dd 0xe7c2794b618736 0x2d6e1388b5a96c7 0xa6a5b2c1310319)) (q (w 0x117c1d44b67857e 0x1aec37a860296d3 0x2db620289a496d7 0x156c3c9844b1399) (w 0x2b6656c860296df 0x2dc6166846f16d5 0x2dce32a864f085e 0x193a5bac60b0bd1))) (q (q (w 0x7225b8c65516e2 0xb0417782ed01f6 0x1aec35e86750d32 0x16fc2178275071a) (w 0x1f2c3e98a9109fe 0x18f42a083070f22 0xca43e3849d0946 0x1cbc1958a6d0436)) (q (w 0x72624d8641094e 0x2cda4b9c43b12e5 0x2ca2548c63d0c1a 0x29042e68a590c1a) (w 0x26ec1d44a598aae 0x12fa594c597159a 0xaca25fc39d0746 0x9cc14d4b3785a2)))) (q (q (q (w 0x2de6158835696ef 0x132c5a5c1451695 0x128c24e842f16f7 0x114c27e8a45139a) (w 0x1dcc3e887cb0fa6 0x1f343ee87e10f9e 0x1f225bec5690fb6 0x1f7c2fa87bd15a2)) (q (w 0x1f5a3dec7cd08a6 0x29c42658903165a 0x128c24e842f07ca 0x13f452289cd0936) (w 0x1f4c5be87d90a16 0x1f3422987910f96 0x1f843ee87db0f7a 0xa623dec7d10f9e))) (q (q (w 0xfd437642998d46 0x128c24e8a45139a 0x1f442b48a190936 0x1f3c3ee84530fc2) (w 0x1a8e3de85b30f9a 0x132a376c55716b1 0x27341f183e516a6 0x129c39786ed0fae)) (q (w 0x286424d84a3093a 0x1f4c35187d90a16 0x1f843e887910f96 0x1f343e787dd08a6) (w 0x1f843e88a430f7a 0x286c3e746a38f9e 0x2d641f08b6e8f7b 0x286e3f0850d1562))))))) (q (q (q (q (q (q (w 0x14a42458b7b0991 0x1aec2da86e10a12 0x1f5c522842f16e2 0x1274253872f1436) (w 0x15a43de849b0946 0x1dcc3e687cb0fa6 0x1f6c2ea87cf0fc2 0x2dcc52245b58c4a)) (q (w 0x1f642c484fd0946 0x1f2c3e986250b6a 0x17543e787e10f9a 0x2d2a2daca370fb6) (w 0x1ef626484cb07ea 0x182c2f18aef0751 0x17441308aed0c82 0x2a442ae8793139e))) (q (q (w 0x13f424d84ff085a 0x71422a45e38faa 0x1f1c32782f30b16 0x17c44e385f30512) (w 0x1240a387c90bd2 0x112c246818f0316 0x77a4e7c7910fa6 0x15ac3738673075e)) (q (w 0x5045b886bb0d7a 0x132426583e307ca 0x29643eb850f139e 0x128c24e8a45085a) (w 0x178c3ec8b330936 0x1e443e587d30c4a 0x1f3c3f087730f9a 0x1a8c2da85b30baa)))) (q (q (q (w 0x77e3e88a370fa2 0x128c24e87bd09fd 0x1f2c3e9856909fa 0x7424c45b588a6) (w 0x1af452e86730312 0x132c21783e50282 0x128c24e84ff0992 0x1f2c3e987d909fa)) (q (w 0x16d43ed84530f22 0x2d4432045b58f9a 0x9842888aed15de 0x237c2e885570aba) (w 0x165c3ea84ff085a 0x178e27e849b1292 0xf8c351c6bb0de9 0x1f5c28284c9169e))) (q (q (w 0x1274253872f0dda 0x126c25289490946 0x178c3ec850b09fa 0x1f4c3ee84530b6a) (w 0x1f3c3b987cd0f96 0x2d2427945b58c8e 0x160c48a8aa707d6 0x167c46e865b13ce)) (q (w 0x1cbc320832b14da 0x126c4a484a70c12 0x16d43e687d509fa 0x17aa2f1c7d103be) (w 0x3e4177850f0512 0xca40e487c70a4a 0x18243978641060e 0x13f424d8949094e))))) (q (q (q (q (w 0x1dcc3e687db0bc6 0x7263e881df0b6a 0x26ec15784610f25 0xca43208301159a) (w 0x62c3e3872f01c6 0x196c50789fd138a 0x165c3e787cd0c12 0x16d43b98b331292)) (q (w 0x178e0e487d103be 0x1f1c376c28913f1 0x143c18383290bd6 0x129c52086410e5e) (w 0x1e4e30484fd0936 0x4c4507814713e5 0x178c3c98a368f7b 0x1f343e885b50392))) (q (q (w 0x14f20e4c1df0ee6 0x1f3a0efc1d3076e 0x7243e887e109ae 0x1f1c15587bc8b6b) (w 0x63445888d90f92 0x35c0c881808bc7 0x178c0c6872f141e 0x8522f1c0790ee6)) (q (w 0x1e4e2bf858107de 0x1ef62cb8b1d1422 0x1f1e29c83d91479 0x1f86481869116bd) (w 0x1e44978a570bc5 0x23662f985de8bc7 0x1f82497c4330a01 0x1f6c4ddc5010866)))) (q (q (q (w 0x13544e7c7cb0fa6 0x114c3e881c909a6 0x14943e787dd0f9a 0x261c2818a8893e7) (w 0x72426889f30f7a 0x1f743e684530fa2 0x19ca4f9c5b50f9e 0x133c3b980b9028a)) (q (w 0x1af42f1842b07c2 0x10cc38480210756 0x232424a8493085a 0x14443de87db0a02) (w 0x1e443e587d313e6 0x134c26a85b509a2 0x1f440e484d90ea6 0x1f3c3ee87cd08a6))) (q (q (w 0x14e41d5849293e7 0x168c5514a118aae 0x16945364a1b8746 0xea432f861b146f) (w 0x1f542ac8aa7164a 0x290e26c875309a2 0xea4592861b14d9 0x174c2e683b3046a)) (q (w 0x27fc50d8a430a72 0x1f5429289cf1422 0x134c26a85b509a2 0x1f3422987d10392) (w 0x27cc28587cf0fba 0xcec1f286729423 0x841d680bb0d7a 0x141424a84930bc2)))))) (q (q (q (q (q (w 0x27cc3ec8a110fae 0x16d43c887cb0fa6 0x1f440e484d309aa 0x1f3c3ee87cd08a6) (w 0x2c7457d8b248677 0x1f6c4ca85bc93e7 0x155c2a081c909a2 0x2a9c4f9850b16b2)) (q (w 0x1f440e484d90ea6 0x1ef42c987da93e7 0x1f442da8569163a 0x14145a745938392) (w 0x1f5c28885930fb2 0x1aec39786f513e6 0x12944a484a3094e 0x114c19d849b09f2))) (q (q (w 0x1f3c26a84d30f9a 0x7243e887cb0fa6 0xcee3ee85b50c8e 0x29b22c9c3b315e5) (w 0x14342f885e905aa 0x165c553865e8e5f 0x1ef626c875309a2 0x1494397844b1375)) (q (w 0x134c26a87cb0fa6 0xcec3de87db163a 0x1cbe3e881c90b6a 0x14a42978547038d) (w 0x27f40c5849101ee 0x51426747dd898a 0x3c4215867307c2 0x124c24a83ab075e)))) (q (q (q (w 0x1a6c34785090fba 0x1c2435e89030bc6 0x1404464842d0866 0x13443c887cb0fa6) (w 0x13542da833b0baa 0x72426c875309a6 0x1dcc39787d70fa2 0x1ef43ed85690f9a)) (q (w 0x1f440e485b50f9e 0x1a3c0db85748bc7 0x10cc22a89030096 0x62c0c6850101ee) (w 0x1f6c4e784c3098a 0x17543c887cb0fa6 0x72426984d50676 0x1dcc3e687d90fa2))) (q (q (w 0x2c943088a6c8987 0x1a6e52185cd0b4a 0x10fc1d4860f1649 0x130c50f87d50d36) (w 0x7242da833b0a4a 0x18244e944c38fa2 0x23c43e4469b8be6 0x27042f58359141e)) (q (w 0x1732384c4d10cba 0x1f7c3168541146e 0x17cc30486110d36 0x143c280842d0e12) (w 0xcec2da87730986 0x1f3c2f187d10392 0x25243048b248987 0x7242da833b0f9e))))) (q (q (q (q (w 0x16b20e4c7d10986 0x16ec319433b8746 0xb3431744c38a02 0x16ee22984948b6b) (w 0xd422f1c4530925 0x3a42dd469b919e 0x1cbe14482fe8e13 0x19723a9c6170c81)) (q (w 0x225431e47918c2e 0x196a3e4c6590f7b 0x120431047cb846a 0x15c23e9c63f0f9f) (w 0x102403a47d583d6 0x1f5e09e84ca8813 0x68a3ecc50d1479 0x1d523edc033019a))) (q (q (w 0x135c26c87fb06f2 0x1f7e10885828fbb 0xb1a4ddc20d06a5 0x78411183fd08e2) (w 0xe3a0b0c16302c2 0xc843fc416386be 0xc7c16281aa8447 0x83c1ab42c7844e)) (q (w 0x11c625b8a1887fb 0x2a3a4e0c1eb04b5 0x13f22a6c54d0a9e 0xc841c6454f896e) (w 0xc6c1b3838c939f 0xe34164865293a7 0x99433649f386ce 0x5143384a0f84c6)))) (q (q (q (w 0xfec2ca4a118282 0xd6c18c838c9437 0x98c13281aa943f 0xd4c1688356946f) (w 0x4400787969487 0xc7c33a4a578fde 0x295e0058a5694b3 0x29c624084770bd1)) (q (w 0x19a548c08d04b9 0x83c1a94aa38422 0x24442e4825a954f 0x14345384911841e) (w 0x2b3613d825a9563 0x97a568c47708c1 0xb4432e4af383b2 0x1b2602686c895f7))) (q (q (w 0x25ae12e896b04bd 0x295a351c6a31579 0xac41a84a578fde 0x60c0618186957b) (w 0x2d41ee89e2963b 0x23c045879693c7 0x2aec2868a80964b 0xa9c30685ea9503)) (q (w 0xd4c067834e965b 0x2d2e11885d09667 0xbc25a9c1b90499 0x2dbe29f8b598372) (w 0xe325b9c27b127d 0x32c0d34b7b861e 0x17a416a82b296fb 0x87c4af4b7f8be2))))))))) (q (q (q (q (q (q (q (q (w 0x2e0e0e783029703 0x2e160d281a304bd 0x14fa5c3c22f0b9d 0x110c38941d583aa) (w 0x2e2613582691086 0x1c525c5c1f50491 0x9ac13488530886 0x70c0de895e971b)) (q (w 0x2e3e20884f28387 0xd1c5c8c65d0cb6 0xa4c2ef4b938bd6 0x2e5e4a0886c972b) (w 0x25c25ccc29305d9 0x14544af4b9b84d6 0x8e42d84b9d8732 0xbc018853e973f))) (q (q (w 0x2e861348a9c8063 0x1cba5d1c2350b59 0x92419e872f8372 0x2e9e2ab853a974b) (w 0x2d025d4c5a90cbd 0xf441dc4b41928e 0x2eb628285dc9757 0x1eaa5d7c55d0b99)) (q (w 0x2ece5388bb18c12 0x2ed62cf83770cb5 0x236c167851f0ee2 0x34c5d986410c7a) (w 0x2ece30485eb0bd2 0x2ede2c084070b09 0x12525dcca710f55 0xdb43af4bbb81f2)))) (q (q (q (w 0x2efe2cd8580977b 0x2f0618388930721 0x96c29f8029015e 0x69c018841b076e) (w 0x8e42c2835300c6 0x26c42c082350476 0xb3c3b88209177e 0x17ac069864111b6)) (q (w 0x17a45dc863d0a3e 0x2ee41cf87aa9773 0x16045cf83529773 0xd8419e4b9f976e) (w 0x3c00586f09787 0x2c3cd4bc590d2 0x95a5e3c807001e 0x3c00581a50346))) (q (q (w 0x95c02d8a829793 0x445e34a8384b6 0x2f2e5998a82978f 0xd4a5e4c0111791) (w 0x2f361008bcb9796 0x1b725e7c7831792 0x443c1800b001e 0x121430f4bd18f06)) (q (w 0x2f5632f8bd38cb6 0x2f5e0e681030609 0x2f662f58a5511a9 0x173c2e9840d12b1) (w 0xd5c115835097b7 0xb3c17a832e97bb 0x2f861db803897bf 0x14fa5f1c239069d))))) (q (q (q (q (w 0xb5c1a74be58a1a 0x2fa606885ec97cf 0xddc2cf8bd31609 0x2fae1d5853e97a7) (w 0x11825f6c3771619 0x266430f4bef88f2 0x2c9e59386589333 0x2fc612f820512d5)) (q (w 0x16025f9c5a516e5 0x2fde1028bf58b3e 0x2fe6100899106a5 0x18725f3c2cf17cd) (w 0x13643b6461d9332 0x68c182499989ae 0x2ff6167830497f7 0x2ffe40184d90ead))) (q (q (w 0x1fea600c5970b9d 0xadc1a84c0389ae 0x139c4244c0592b6 0xd4a603c9990eba) (w 0x182432d4c0980ba 0x303628287f09817 0x259609689650249 0x16122d6c4110b59)) (q (w 0x17cc5374c0f841e 0x252e603894a94df 0x1e1a55ecbe91579 0x16b432e4be98b12) (w 0x74412e45ad8cb6 0xb4019825c9823 0xbfc60acb7d1827 0x102c2794c178606)))) (q (q (q (w 0x2f3a205c4851552 0x306611c82350362 0x144460dc205177d 0x307615782a10022) (w 0x18fc32083d90ac5 0xe7c2b18642983f 0x158e60f86210902 0xb744ef806106a1)) (q (w 0x8d412b4c2185aa 0x17410c4c23845e 0x150c2df4c2584ba 0x2f42614c26b184f) (w 0x17942884c2b84fe 0x30be01f8126985b 0x30c62e685a517a1 0x261a619ca550751))) (q (q (w 0x197a550c5971542 0x173a205c65b0816 0x136427f4c358aae 0x10b43bf877d186f) (w 0x10fc205837d0e9a 0x196a61cc7830b4a 0x2d1261dc61706e6 0x14ac2b7822107ea)) (q (w 0x12d41c8838d09fe 0xc1c195872909fa 0x1dbc5968641126a 0x1e1c15e87810ef2) (w 0x1e14287863d0a82 0x13cc232847f1482 0x1d343bf815d09a2 0x1e0c2e9855d1552)))))) (q (q (q (q (q (w 0x161c58484110c2e 0x1ef25a2cc3b0b2e 0x18f23dec7830b8a 0x1dfc2688617144e) (w 0x30ec3de8b450b8e 0x174a3dec6171612 0x1ef45e84b4592e6 0x30f630b863c8f7b)) (q (w 0x197455489830e99 0x185c3c1830705ae 0x165c32d4c3f8aba 0x30f461f86409883) (w 0x1ef43bb8bd10c2e 0xc741d688a8987b 0x15c41c6852903e2 0x24d428084fd07f2))) (q (q (w 0x119432e8a7106b2 0x2bd41d4877b0e52 0x1e0c32c85870b46 0x126c3c087790ede) (w 0x15743bf82bd0a82 0x18d44c387870a1e 0x1dfc50485570f0a 0x126c3de877717a2)) (q (w 0xb5c31f4465987a 0x126c27e877e8c6b 0x15c23decc3d09a2 0x18544b94c3f83ea) (w 0x126c280877e9887 0x119461e8c31085a 0x185c31a865c9863 0x119623287bd1862)))) (q (q (q (w 0xea231ac9350f09 0xdec32e47bd888e 0x18ec1ec85669863 0x30f626b877c8c77) (w 0x17a4622c60d17a1 0x112c2494c478a1a 0x16843bd849b188e 0x2ac41d483eb1576)) (q (w 0x311e1d983ab0f06 0x312628683a30f55 0x2a045d982a317a1 0x34c36e83ef1892) (w 0x311c62285eb1482 0x2da2622c3b70a1a 0x82c55d86dd07d6 0xedc3c18c45045e))) (q (q (w 0x117c36e4b698766 0x16145db83ef0752 0xedc286878316d2 0x16845e84b698766) (w 0x18341d483eb1576 0x1e0c5b485e90c16 0x193a5b4c3b30a1a 0x1df40c2874d09ba)) (q (w 0x17cc31182dd01a2 0x292c23080c70f56 0x104420a859d0f1e 0xe8c1f58abb0b0e) (w 0x612063c50d0f06 0x4f419e874d06b2 0x18402b87770686 0xfbc2c281eb143a))))) (q (q (q (q (w 0x11f422f877d0dba 0x143452a828909ee 0x16141178bd088bf 0x1d32622c50d1576) (w 0x293c11681850ea2 0x1d463bb8289042a 0x1d463a88c1b17a1 0x1d442c085870c9d)) (q (w 0x1d461f7877f09ae 0x8ec11c81850e99 0x1e3c2c385b114c2 0x8142b38ae2949f) (w 0x1d44527891517a2 0x233c15780cf0eee 0x1e3c62283ef0dba 0x184c244860f0efa))) (q (q (w 0x295422f85e90be6 0x2da406383a909ee 0x14343c183b70766 0x167c46e8914818f) (w 0x2ecc2f582a317a2 0xea21d9c50d0c12 0x2a0222fc5990ab2 0x184422f8567073a)) (q (w 0x17ac52a860d0ea3 0x2aec0ea8bd10546 0x1c03282110416 0x31c451850d0f06) (w 0x34c0e886dc8417 0x2cb42f485eb042a 0x74410a4a818c1a 0x17ac06982a70dba)))) (q (q (q (w 0x184c3a84b698bd2 0x15ec5e88a8116d2 0x143429f8783045e 0x1d4610580c71146) (w 0x228c2a083110c5d 0xc043ba878d0be6 0x1e0c3098a4b0fb6 0x2da416a82db0c22)) (q (w 0x14fc10581b11502 0x1b72309c50d018e 0x2a0606987078e0e 0x2954311855b14a1) (w 0x82c3c18a810bd6 0x191c10487511576 0x143429f861317a2 0x752540c0c71146))) (q (q (w 0x14fc3838009055e 0x2da6268865e8e0f 0x1d4455d83e10992 0x2a043c7844b0456) (w 0x81438385f10efa 0x184c5e882090416 0x1742105c0c70a1a 0xc5c17646139872)) (q (w 0x754019812b0e52 0x1dd429f81b9047e 0x7441f786dc8ea3 0xb3c16987510ee6) (w 0x18442f582890546 0x159c3e38bd107ba 0xecc2cb859f0f1a 0x31c451853f0f06))))))) (q (q (q (q (q (q (w 0x143410585810b0a 0x73c60c82b28767 0xfbc38347518362 0x14341058585018e) (w 0x1c0c13685be8f8f 0xab40ea8031015e 0x17ac3a887730f8e 0xe7c1ea83dd0c46)) (q (w 0x228c29f85410ace 0x6c43c48587018e 0x2edc2d8823b046a 0x143410585810766) (w 0xea43058bb88063 0x2edc06388a30ab6 0x9b63c1850d0416 0x1ddc3838063149d))) (q (q (w 0x11f43be826d055a 0x13dc52a85e90ea2 0xc42ad83a90c16 0x228c3c185b10362) (w 0x2edc2c080c70a7e 0xecc286820b0b0a 0xc5c0768b6e8063 0xcc014812b0e52)) (q (w 0x1dec3ba853f03aa 0x164031818483ab 0x1d340ea81d10dba 0xb4c3bb877d14c2) (w 0xa8c15382d1059e 0x2f4427b8ab114aa 0x155c5df845f0f1a 0x1e0c1d9878f0062)))) (q (q (q (w 0x161406388a30a7e 0x143410585810b0e 0x2f441548a548063 0x228c3c18bbf08be) (w 0x14341058581018e 0x182c3ec41d58062 0x156c1d4426d873e 0x167c1368a4b0767)) (q (w 0x34c15485e917a2 0x160406388a30f06 0xc4286820b176e 0x167c311403183aa) (w 0x18442d8426d97a2 0xea42ad826d0362 0x75401885eb14aa 0x228c1058581176e))) (q (q (w 0xc63c1850d018e 0x1e32063c06302b5 0x75624d84a50c86 0x82e1c181b10709) (w 0x9b6554837d0cc5 0x1f42154c5050a5d 0xf542b343839292 0x21342528b96870b)) (q (w 0x1294256873a88bf 0x1d2425388568e0f 0x12dc39b47518e0e 0x12dc39447c7904e) (w 0x179c06982b88fb3 0x1f1c41a45e785aa 0xb5417f47518ea2 0x292e1ee80ae9293))))) (q (q (q (q (w 0x293e42884a70e85 0x29863a384a710a9 0xae202ec05d04ad 0x32e18182ff0196) (w 0x97246bc21111ad 0x105403a405d80ba 0x61c32f80551503 0x12045a04ab18302)) (q (w 0x12063218bdb0c7e 0xd425a0c2770b81 0x190c3a84b6f854a 0x130431e4b978936) (w 0xe8429183a70a3e 0xd4c1068b7c9833 0x83c4ef4c3986a2 0x13444ca85c0988b))) (q (q (w 0x311e30c83a8932b 0x19ca624c0db025d 0xea2625c6bd0102 0xcac6244c4d8c36) (w 0x1642044c4f95ea 0x1c1e38387c68813 0x2eba3b8c0110ee1 0x6cc5f947c7887e)) (q (w 0x2fce1028acc975f 0x2e724d6c3a11359 0x6c45e941a18342 0x2d261d38b48973b) (w 0x307a5b5c51b16d5 0x6cc1364bd39282 0x307e0da8c4e84db 0x2a3a4eec1b313b9)))) (q (q (q (w 0x145c2a64a8f8a32 0x70e0cd81c28a9b 0x4223d8c5170f61 0x2af2083c1070012) (w 0x6cc5b941098562 0x19ac33e8086957b 0x2dce03183f0810f 0x17aa5e3c807178d)) (q (w 0x2b92311ca550c46 0x89c4544ae5839a 0x3146282852a989f 0x862011c023038d) (w 0x15ec03281c7845e 0x95c02e81c68af7 0x25661ce8958838f 0x314e03c81b904b9))) (q (q (w 0x1ad262ac2d10601 0x240eb4c5788ae 0x14842e74c598572 0x73c49f4c5b8a3e) (w 0x25664ac856498bb 0x17c262fc1cf17a5 0x317c1814c6181a2 0x14ec564856698c7)) (q (w 0x319e27b87aa98cb 0x31a62bf80650429 0x2aec03282290429 0x2b1c2a94abb922a) (w 0x31ae0e68b84958f 0x1b72636c2dd0c7d 0xc02637c0950126 0xbfa638c63f05aa)))))) (q (q (q (q (q (w 0x31ce151860d18be 0x16c62c08bb70b61 0x31d643b85431115 0x1bea5c2c0111709) (w 0x31de005800f0022 0x16ec4134c7990da 0x20da63dc8551072 0x2f2a63ec8330bea)) (q (w 0x16943094c7f841e 0x320606481548c27 0x1da641c3dd0085 0x81c0aa4c85882a) (w 0x1ee61a8834f0f72 0x17b25ecc2ad17b1 0x197a3dcc2ad0f72 0x114c2ed4c878b4a))) (q (q (w 0x169430e8b389913 0x322e117834e8c3b 0x21b443485f510e1 0x3c00881a8991b) (w 0x1dc2647c51d0016 0x440d14c91853e 0x22242fa88849927 0x7ee10f81fa992b)) (q (w 0x1aba029c19d00a6 0x18c0aa46af8d1a 0x10aa64bcb3306a6 0x4cc3394c998a6e) (w 0xdb44cf4135826a 0x32441ba83529937 0x23412f4c9d86ae 0x328601a8302993f)))) (q (q (q (w 0xab456b80330601 0x329664883009947 0x2d6c35e4ca78066 0x2f5419d861e9953) (w 0x11fc320433b8b5a 0x18d42ee4cab8c2a 0x32b6081812a8c6b 0x32be017802d0605)) (q (w 0xf4e1ea83d30c85 0x18821dac3b50855 0x97a310c2ad053e 0x8c402e4cb1839a) (w 0x32d606483569967 0xc0265bc2ab0602 0x326155834d0192 0xcee19d823517a9))) (q (q (w 0x32e62d882350b01 0xbfa4acc95917b5 0x139c3bf4cbb839e 0x132c5378652997b) (w 0x1e2c018878694df 0x1534254862c997f 0xa4c177454d951e 0x330e5f38c8e9983)) (q (w 0xd42662c327191d 0x443964cc786e6 0x1cfc005873f001e 0x3c00586fc8e5b) (w 0x2cca430c8610022 0x2c0d24cc98402 0x102c2e84ccb8022 0x333630a83a90b46))))) (q (q (q (q (w 0x1d72150c2a105fd 0x155c5714ccf826e 0x2b762a08adc99a3 0x333a669c6090c7d) (w 0x39c39b4ccf828e 0x153c3a34cd581f2 0x13643d24cd790aa 0x4400586f90f52)) (q (w 0x2c3d44cd9801e 0x96a66dc00f0022 0x3376003802f0432 0x337e09e81470e99) (w 0x1ffa670c1390ead 0x338e399877701d2 0x335439880e90fcd 0x336e4268cda99ab))) (q (q (w 0x3c008800b0dbd 0x445e246df90ba 0x2f1603f824a90bb 0xe3a672c4430ba5) (w 0x33a638a8ce784d2 0x2e02675c0f905e1 0x33b612682490096 0x2fd2677c2a7157d)) (q (w 0x7ac1244bf58412 0x33ce135838e99e3 0xbca67acca70605 0x7f267bc0b90522) (w 0x7f619e833f009e 0x146c0ee82c90355 0x2164308885499f3 0x308444e81a299f7)))) (q (q (q (w 0xbfc180803305ba 0x215244ec2d505b6 0x226441c4cfd8c1a 0x38c680c77f19ff) (w 0x200c16a82db0602 0x23fc1774d03913a 0x1c42784d058fd6 0x33f2683c18102fa)) (q (w 0xf242a84d098526 0x215c47f86310c5e 0x30d42ab84808793 0x213c37483c90c2e) (w 0x9ac0e0867510a6 0x93c13081db04c6 0x1e9c425884d0496 0xb6c2f982bd0362))) (q (q (w 0xf2668187eb0fa2 0xbc41798d0911fd 0x177467e45518fd6 0x1b8c14885071a0a) (w 0x7b40d586750ce2 0x212c40c81f303ea 0x6ec2f982bd0f4e 0x1fac2a881c1037e)) (q (w 0x34161498bc299fb 0x185c306885910aa 0x33044698cfa9a13 0xf241228d0911fe) (w 0x1fac3e8855119fa 0x9141c845519a06 0x1f4447f83c905e2 0x277c0f58d030fd6)))))))) (q (q (q (q (q (q (q (w 0x1dfa67dc5511006 0xdac0d586710102 0x6ec0df82450716 0x206417782f1052a) (w 0x16fa14ac7a71096 0x214c2a086750b1e 0x141c668853b0dc6 0xb9442785dd0a06)) (q (w 0x212c12481b90382 0x1fac3e882bd0f4e 0x1bbc1ff85908b1f 0xe2433a86530ca2) (w 0xc342c7826304d6 0x216442a83c9052a 0x15a467d86170c1a 0x30844ef81eb042e))) (q (q (w 0x1e9c42585511006 0x1f442f982bd0362 0x63a14acd030fd6 0x3e441343c980fe) (w 0x340c3f582950efe 0x15462298b94852b 0x194c27e85f315cd 0x18f22c7c82709ce)) (q (w 0x21ca2c8c5230a3e 0x93446587f30382 0xa0e14180b0972b 0x17b267dc2f504ad) (w 0x6c41984cfd855a 0x13444cd865c9a07 0x308a684c4fd060e 0x8d40584d0b839e)))) (q (q (q (w 0x1fc0c64d0d8476 0x7d45e24d0f828e 0x1c4403f877a978b 0x344e26f86ba9a23) (w 0x313a52fc36714bd 0x313e2e185bf085e 0x1af42178ac509fd 0x1632562c4af0966)) (q (w 0x8e45e5458d885e 0x345e5ad86f69a2b 0x18bc25782cd0c0a 0x13fa68cc38d0c66) (w 0x9e43d04b0f961e 0x137c1648b6a9a37 0x267c328838d09c6 0x137c35e4d1d8b12))) (q (q (w 0x11bc5b54d1f89c6 0x13fc32784fd085e 0x34741b38b5b1a3e 0x180a68ec58913d6) (w 0x344a690c2c91a2e 0x40c1814d1389c6 0x32a692c1d31a47 0x74451d4d278baa)) (q (w 0x34ae47b838c9a53 0x72a696c1cf18c9 0x72e124824b0036 0x18b25b7c15116dd) (w 0x34be62784af0bee 0x22f41ae835b14b1 0x2b1a52cc26b071e 0x5444744d3186d6))))) (q (q (q (q (w 0x16fc31386509a67 0x34de5b788e89a6b 0x72a69cc06b02f9 0x229269dc66d0d2a) (w 0x1a5427e81cb08e6 0xd7435e866d095e 0xc6c1c781f514b2 0x4a269ec8bd063e)) (q (w 0x8c2954d3f8206 0x96a011c5431466 0x24c12d4a338422 0x350e04a896a9a83) (w 0x2b4e1c68ad309f9 0x18fa6a2c1430cc9 0xd846954d478aae 0x135c0a38a6e9a93))) (q (q (w 0x2aca6a5c82506c2 0x34144194ab38d16 0x209c0f587e71a96 0x1742682c7ff0ef6) (w 0x1944418858712e6 0x20b454e82611a3a 0x1e7c4158829102a 0x9ec3d04d1d86c2)) (q (w 0x16641f585829a97 0x209c50c88249a9b 0x100c2e84d4f8936 0xea42cd827b0b06) (w 0x1834305855d0f42 0xc1c6a786410c86 0x14a26a8c82b15fe 0x347c2808509077e)))) (q (q (q (w 0x194c5ad85b90dc6 0x20544138a9d0ca2 0x15041b0879f1052 0x353c32086430be6) (w 0x20c457f83070612 0x1754417882d1aa2 0x29542c983a89aa3 0x35246a8850d176e)) (q (w 0x352641787e71056 0x874345869f03f9 0x1e7c4148bc3153a 0x2bfc186830906c2) (w 0x35243f388330526 0x347441341fd847e 0xc442f58a550be6 0x15a43f3850f15fe))) (q (q (w 0x135c412469f8baa 0x180a6a4ca751a3b 0x2d6c32884df0dee 0x35244188589161e) (w 0xd843cf8829153a 0xc2418888270baa 0x1f9c34f8aff11ee 0x1b4422d460383fa)) (q (w 0x17742f0868d0bf6 0xcfc0f8813f028e 0x63a2fdc3611786 0x68407a82f30036) (w 0x17ec0fc81f1027e 0x1e7c4148bc3067e 0xc34184829306c2 0x7f4301883315fe)))))) (q (q (q (q (q (w 0x1dec3ff87e71a0a 0xcfc173818a8343 0x20940a3833e83fb 0x295423045fb8ef6) (w 0x1e44e046038be2 0x97234fc18d0682 0x1d4428046d180f2 0x10dc5224b0f904e)) (q (w 0x352626e88249a0b 0x35463f38b7b0e6d 0xea26a9c0f50cc9 0x11142238af514c6) (w 0xa242fd4a6393aa 0x6863ff83610342 0x1e821b1c3630f81 0x2aa26aac37b06fa))) (q (q (w 0x355e2d2865f1572 0x356612e84290a7d 0x2da26adcd55106d 0x104457a4b698b0e) (w 0x18243208c0b0cba 0x35761c8830711ee 0x20dc41582611ab6 0x17cc4b04d5f8342)) (q (w 0x356e0d08d5a92c3 0x19746b0c6110f41 0x35960d088371ac7 0xb840ec812107bd) (w 0x165c0e38cdd0f42 0x5dc4a38ab90cae 0x20ac6ab8d651552 0x357c6ad81a1106e)))) (q (q (q (w 0x20c413b8d5c82ef 0x6443888d5b02ee 0x5de0d088371056 0x1a7a1efc8f70721) (w 0xd646adc825028e 0x35763bd8d5f0ffe 0x68441b8d571ac5 0x15645a24d659056)) (q (w 0x71c66e81d91056 0x13b45548ab90b2e 0x20dc4158d571aca 0x2c745414b458342) (w 0x1e84117823b0306 0x20dc32e86110cbe 0x10bc6544cdd8342 0x13fc257835b1acb))) (q (q (w 0x17cc318897b071a 0x302c32d883511ee 0x1f9c3cf8829102a 0x10bc25786bc9acf) (w 0x25ec27f84fd16b6 0x36c170832b106a 0x1e7c4148815057a 0x1e44584d698fce)) (q (w 0x1e8446e8d6b84b6 0x209c6b386571ad2 0x134455488250776 0x35745a2883119ba) (w 0x1ffc41581771abe 0x5de3bd81a1106e 0x5dc1ddc1630eb5 0x1e8232bc2610ffe))))) (q (q (q (q (w 0x4dc34f4b458b3e 0x33763bd875b06be 0x33726aec02f03b1 0x5de32b87ff02ee) (w 0x18c232bc26112e1 0x17cc30488350ea2 0x357e44c882499bb 0xbba6b3ccd50ffe)) (q (w 0x1dea19bc18b066e 0x2ca0bbc1771ace 0x35546b14d67807e 0x35a626c87d69ac7) (w 0x19b2235c46b0c0d 0x126c46446958d2a 0x12c3324d6d8e22 0x22c41a180ef01ea))) (q (q (w 0x2d026b7c1471132 0x35bc4124d71886e 0x20541c8830d0cda 0x20cc149879f1052) (w 0xd6c1ae82610fce 0x1e826b9ca730ef6 0x36c1704d758c2e 0x20cc14985fa9aef)) (q (w 0x35aa6bcc7ff0fce 0x35ae0a3834303d6 0x20926bdcaf50c85 0x1f9c41982931ad6) (w 0x1dec3ff8d730ffe 0x16943d04d6b82ee 0xa4c3e0877a9ae7 0x1f061af87e71066)))) (q (q (q (w 0x34ac3048d550cb9 0x35e60d088371af2 0xdfa6bec8f71305 0x18244f3865d0472) (w 0x35e43ad87c11afa 0x1ffc0d08d6b106e 0x198c0c88a8086ff 0x6c416a8181030a)) (q (w 0xad400680cf018a 0x8ec54042b58576 0x3140c081850322 0x179c5bf800d019e) (w 0xad432e865f0bca 0xd641af875b018b 0x20dc3ff8d6b06fe 0x5dc41942b58342))) (q (q (w 0x1f9c3ff82890526 0x20dc66e865c82ef 0xd643f38737061e 0xaee0d082b51aa2) (w 0xc3c15d8cc11065 0x1ffc15a873719aa 0x19b215ac77b0fce 0x20a440a830d1ade)) (q (w 0x359a15dc7e70f3e 0x1c444188191088e 0x1e4336827304ea 0x20a440a818d1ade) (w 0xe4413081470f3e 0x1d6c55488250576 0x17ec1ae835f06b6 0xaee3bd87e71056))))))) (q (q (q (q (q (q (w 0xad415d8cd51abd 0x68441b87ff02ee 0x9e46b141778ef6 0xad62f989868343) (w 0x170215dc14b0685 0x182432e437f886e 0x20c07a818e8bcf 0x283c09f81430cca)) (q (w 0x50e1c6838f03fa 0x50e0a183090719 0x50a0fec26b1539 0x1f9c3cf8829102a) (w 0x1dec41b83610f9a 0x2ee42c386668bf7 0x17ec3ff4667922a 0x7d428445fb82ee))) (q (q (w 0x64010824f0a5e 0x283c347867f01fa 0xbc45cc828b0522 0x1552145c1c105da) (w 0xf06295852f0782 0x14261488cf7067d 0x922297c54119c9 0x15565e188d305ca)) (q (w 0x17444a384110751 0x199e28686668f83 0xbb24a3c2e9031d 0xbca18ac3150376) (w 0x3512540c24f0312 0x16242df413f827e 0x337609f866c96ff 0xcf267bc0ef1aa5)))) (q (q (q (w 0xa2c1c54d4583ea 0x20d447b8143139e 0x1f9c3cf8829102a 0x20bc1448d448287) (w 0x140c6a8cbb31226 0x182431f85410a56 0x20c26a9c7e70382 0x98413585411802)) (q (w 0x64010824d0a5a 0x7cc0f681ab0ce2 0x351419e82f3105e 0xc246a988330526) (w 0x14241c68307061a 0x7043cf8829102a 0x1f343ff81430fce 0xe2a0a1c5fb02ee))) (q (q (w 0x30d44184d538482 0x9242c3826104d6 0x143441781f50ae2 0x35464168d510a06) (w 0x2bd4417859d1229 0x241c39b8d4503d6 0xc1c18782e5067a 0x35443f3882b071a)) (q (w 0x5dc3e685fb105a 0x11ac2f04d518ffe 0x1bdc283846b8bba 0xc2433686750d1e) (w 0x354c1764d5f861a 0x351419e81ed1abe 0x20a46a888330526 0x1f343f387ff0f3e))))) (q (q (q (q (w 0x18942fd864702ee 0x354e2868bb29aa3 0x50e0a18d511a55 0x258c27e84730c09) (w 0x20437b828b096e 0x64132895d0cea 0x2e6419a824f0492 0xd740e086a105e2)) (q (w 0x110c4ed428b86b6 0x19fc04080fd096e 0x283c4ae88310e22 0x64135826904ca) (w 0xa4419a824f0492 0x20a440a86a105e2 0xa461ad835d0f3e 0x14342f589610a75))) (q (q (w 0x165413588ca8cff 0x15d42b883f7009a 0xcd44ae867f105e 0x19d437788150512) (w 0xd6c3cf835d1052 0x18cc06287508d43 0x14ec56485411552 0xd64415850d0cfe)) (q (w 0x1ffc0a1835f0eb6 0x3162fd88f7106a 0x15d41a180511675 0xbbc062882f03ea) (w 0x19b434781b70d42 0x6e40df81bb0356 0xd6c1ae85d50522 0x20d447b828b105a)))) (q (q (q (w 0x17ec32388270286 0x1ffc3f381770f9a 0x31640a88290f3e 0x116c33881f30575) (w 0x17742f085f7017a 0x286c2b941b78d7e 0x4340288b0f1736 0x4fc05c80fd0ce2)) (q (w 0x6dc28381f50686 0x19d4340868f0dde 0xc540df81ab0cda 0x20cc14982ef1732) (w 0x20a440a828b018a 0x5dc3e687e70f3e 0xd7441385fb0c8e 0x20d43ff814306b6))) (q (q (w 0x25c439b40c591ee 0x9ac0dbcaf501fb 0x165c2a088310c7a 0x1eac281850f0a56) (w 0x302c2f384ed09de 0x704292882b0c12 0x209423984ca8517 0x19c405e85df0c0e)) (q (w 0x1bdc0f983390032 0x6ac33a8249049a 0x2e64179830d0712 0x70414588330526) (w 0x191c3cf8829102a 0x1d6c1ad835d06b2 0x20ba145c62506be 0x1eac281850d187e)))))) (q (q (q (q (q (w 0x302c2f3858709da 0x357a148c82d0c12 0xd7417683891716 0x52c41242bb8526) (w 0x19c40a48824862b 0x141c0fa8343062a 0x19d434786f708d6 0x6fc0dd81ab0cda)) (q (w 0xa4441982930576 0x1e7c41488150516 0xd6c1ae83590c8e 0x314312835f0eb6) (w 0x1f343f387ff0286 0x296a062c5fb02ee 0x50e1cf83a309ee 0x5de04180810ce1))) (q (q (w 0x1972145c0d30565 0xf142a942bb8c1e 0x89c2e085bf062b 0x165c2e8445b8442) (w 0x17ee66a877a8aa7 0x2602303c47f0f81 0x165c4bf865b0a06 0xd0c0f581f5105e)) (q (w 0x2a74130869e8cff 0x20dc1b08825028e 0xc9c3d0469f8ffe 0x1afe10285828d43) (w 0x12e61cd86d70971 0x160a34fc69f0ef5 0x195236bc229046a 0x20c422185d10b0e)))) (q (q (q (w 0x2e84130826b0e22 0xd8441284d7153a 0x1f3441387ff106e 0x169c578469f8d3e) (w 0x1ef23e0c5d10ba6 0x25863e087bd888a 0x2d9a4b1c27f0f41 0x26061a0833d017e)) (q (w 0x226250dca4715d5 0x2c2523c82501c6 0x17460a4ac980de 0x2bc60e78b8305fe) (w 0x158a587c3611435 0x305a59dcbd305aa 0x196a5b3cc5d11ae 0x317412b4b8b85ae))) (q (q (w 0x2e2a5cdc27b040a 0x27fc4ed4b8b85b6 0x209c41a87370ea2 0x15044d9826c982b) (w 0x1e846b985cf1572 0x1d6c1308c15064a 0xc1c1c6835f0722 0x26ce41a80c50ffe)) (q (w 0x1aec6a8cac10721 0x10c421a84af06ba 0x134427f84fd071e 0x1e8438882bd1542) (w 0x2d9c5cd826104fa 0x20ac41488150b2e 0x31441387ff0f3e 0x32ec2874b67906a))))) (q (q (w 0x305a5cdc2a3157e 0x2ebc3d04d5f80ba 0x2e6e5cd8d4b15e2 0x196c16a8a470601) (w 0x3fa523c0c50ffe 0x62c0c680bd00fa 0x15c419a83390bc2 0x171c470882d0a0a)) (w 0x1ffc06282e30b0e 0x7fc27d0e22 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,125356406571143),(7,125356406571147),(8,125356406571155),(9,657604719695413264),(17,727945317275275029472891748392),(24,133606435250206),(41,247610677466957843638193053736),(46,96768768655499),(47,129207784038539),(67,163421989087055435124835434502),(98,12483739734),(99,111612913737874),(100,6936818046012461760659),(101,8929061902373466046630),(126,83568655523888),(127,25396278511046099448774636207051496669778324742168),(131,12215058583),(132,1099011912359174291),(154,123615100178952994481725446),(159,117570471193471488694116358),(161,626472924476872042156656443605),(171,12483526811),(172,125903880405126),(176,1115162498626862568999740453831568170053509146),(177,3959816221),(187,122406174417886809864421391),(204,80273610948643),(208,626471110239308633605372256342),(209,91819019944070),(210,94018043199622),(211,98416089710726),(212,124804368777350),(213,14905419600110310195234),(214,95117554827398),(215,99515601338502),(219,75264044963701552778240048),(225,2089335797133173826439968242941962),(227,8744810635517526139046),(228,1425454),(229,88859811120687052400967720),(234,8560117965864955469854),(235,126455515504774),(236,126456052375686),(239,127558852468871),(247,2170465435547780508135207559380998),(253,2028392006581302911773276692037642),(254,68727060521007),(255,10994736881380184383498),(261,138551150198940),(266,837765199746654346),(267,1053937981860438154),(268,1053944578930204810),(273,1116992766971658265),(307,544997684566941737),(310,9335151509361906786461),(321,594274089419844137426158207116),(325,950361788171845811),(328,5132066197312616961117213856063535),(330,134702322532448),(332,14757656497436332810258),(333,282280554095039643588122443794),(334,11289920815357093109778),(336,828762948898177171),(340,517972787932479526),(345,837769598330101906),(346,1139543212648267893),(347,1089971177462849682),(348,1089973376486105234),(349,1139544311153205436),(355,122105972384090723415695394),(394,13282196222757367849000),(411,2250768520160596975638),(413,626472622208523650349258932401),(433,562982392370028573),(447,508966138030718993),(449,136351119515694),(450,136355549880529),(461,14499591248083033849922),(472,1468229558448218118),(473,9187528014429429596364),(474,936859786657513607),(477,85767678812208),(480,108807751488354105707266086),(484,25840603807761),(489,136903225057464),(495,136351656362032),(499,1486237360156401674),(500,1486246156249423882),(510,1058448728716075162),(516,111611974123661),(517,9335115476167445512380),(554,2028466291749516060052333485178886),(557,108807751492857153095835688),(558,12470512453668838203410),(559,125906430140503),(562,1139547611097038878),(565,112434676557185976996626482),(568,563016480385097753),(576,5111783787106310499644423416447148),(591,122408203798455938494070850),(604,2434136767347830231678982132613144),(607,16644776141),(609,544997683829080120),(634,16913244316),(635,133605831188693),(643,194620672491619),(644,270248416926547987),(645,16242262243),(647,15705358563),(648,16242229475),(649,130304208896135),(659,4169450606049607680039),(663,132502963495017),(666,8597223179276330131606),(678,170161290386944800003175935223805742743586),(679,66526963793945),(680,4280162589091381600311),(681,1139543212648169648),(682,4611951761045194137642),(687,1117024664621465800),(688,136355549880550),(689,623997044361407791260415492276),(690,136355080093896),(691,136355549880520),(701,130305752514731),(710,563012082808397901),(711,9187307279764041465885),(712,16711983320),(713,136904701657289),(714,13429788193594314162220),(725,1135039063399416012),(726,9335151511563211866284),(727,623997044324487282064988283088),(728,9298240006267967209642),(730,544992733610573877),(733,517963990832963606),(753,517963990832963654),(755,1139547611231649980),(765,100065759379479),(769,133605830836370),(770,13724936101522781667380),(771,8892357585753643548848),(777,1139543208688459806),(782,76473708765689468830515373),(783,1117027414004367540),(784,9298262511619103187123),(785,9298276039463032750258),(789,4464621021529240969264),(794,73148646198803254827434014),(797,131957033476281),(811,11878719513),(818,14351864145614343323654),(819,616567590478671111846506766396),(820,14499438098204019736582),(821,14647012050793696149510),(822,14315123789751604543522),(823,2312442300355490579888528234397714),(824,14942159955973048975366),(825,15089733908562725388294),(826,15089887040847405711394),(828,3318025),(831,5132046373646564830917687264010266),(832,3318039),(833,3186971),(835,3350811),(836,14499591230488700059682),(837,14647165183078376472610),(838,14794739135668052885538),(839,3187043),(840,3187015),(841,846779546028261515),(842,10884029392041627942946),(845,8965964399367460831366),(846,3186987),(847,16912957526),(848,1121498024323154006),(849,20605488388510002600252167781001789506),(850,11326598117525976858630),(851,2434136757675242939008448914014232),(855,11695686131284848214050),(857,80273610948675),(858,2028448957264014187361744988487686),(859,3252597),(860,14647165200672710262850),(861,14942313105852063088706),(862,15052993570294320398402),(863,1062978718233125037),(866,3187019),(868,32039338462675541940101126),(871,3187027),(872,96768768655375),(873,3318109),(875,129206173704365),(876,2515266406971510306941989988876316),(877,80273610948709),(878,80273610948638),(879,126455918198886),(886,806192165813674015),(888,1089951383434608754),(889,1080944184179867760),(892,702641815480746012),(893,1116972981198831736),(894,1053922586415644778),(899,10201538649),(900,4243161012903637934105),(918,98967590469656),(919,101167351095335),(936,16644243545),(937,1139547609419415733),(952,125356406628524),(968,1139547609687883957),(969,8707921672960638042284),(971,819735405792378934),(973,837749804301860922),(974,409875398806200345),(976,12081004630),(978,80273610948698),(980,80273610948704),(981,134156727894228),(982,7822338331537795268742),(984,2454431560583041301546289728946210),(986,1135011022027186332),(988,4949509652879197543757999110463644),(990,1085492868750647441),(992,75264524628591471362441389),(994,138550546104444),(995,136905372827849),(996,76473745668182069678473425),(997,1139544858761240749),(999,1135041812513890484),(1001,76171514204269013099806900),(1002,94015492808802),(1003,414381199000559645),(1004,684613670324084766),(1005,116009685147786),(1006,57128644878783260614418486),(1007,1062978718233125003),(1008,2069053394179905602635720538259522),(1070,1089996466230231154),(1072,128654941454442),(1096,13429788191944845393964),(1097,131953073455153),(1098,125359158403281),(1099,1117019159009239136),(1100,50031738740758),(1101,136351925075990),(1102,134702725259445),(1103,102816283074587),(1104,837722313356206107),(1105,1094503917638443206),(1106,544999334170386520),(1107,56826413437437686706446470),(1108,2028448957264014187371642338213922),(1109,1121528814205984976),(1110,128656485195914),(1111,125358554357905),(1112,50031738740750),(1113,1058448728514674830),(1114,2515288693821595256373964144181282),(1115,103366642720795),(1116,828762948495417479),(1117,1094478076094898346),(1118,7583760431),(1119,1080949679992873053),(1120,409875398806396959),(1121,1058439924568932382),(1122,828762948696744083),(1123,101167352135703),(1124,62128917250065),(1125,481917598943272974),(1126,544997683829014576),(1127,1094477525801844870),(1128,136355079839911),(1129,68723436617776),(1130,1135043461982617785),(1131,1062978716488294539),(1132,134697892593714),(1133,837771247731761298),(1134,139104596893867),(1135,1139543212648366288),(1136,1044962122311065775),(1137,1139547611231568050),(1138,1139543212648317130),(1139,1139513522008596634),(1140,80273610948694),(1141,707150362641645626),(1142,1134987379708313724),(1143,1040432131049119914),(1144,98410317701146),(1145,16980418780),(1146,100065961238662),(1147,136351656362041),(1148,1040432131183337622),(1149,136345415245854),(1150,136351656386614),(1151,136351656443961),(1152,1121496924475826326),(1153,14315123807345938333762),(1154,16980418748),(1155,1139547611231617208),(1156,133606032556210),(1157,846779546229497995),(1158,103366643826827),(1159,6899852479376994861102),(1160,72846451542859436610936974),(1161,1139547611231699122),(1162,1094504467595583658),(1163,9298280537558256320614),(1164,1139547611231748312),(1165,1121524407836917846),(1166,1044962120432017583),(1167,1040432130981970062),(1168,1035891143059628115),(1169,1089997560506671187),(1170,138548934582331),(1171,8389001245),(1172,1089973374874959933),(1173,842269348726947979),(1174,614054529363309102598229131288),(1175,62128917250121),(1176,121508115734677),(1177,1053905541636317214),(1178,1089999759597133854),(1179,1053905541636317280),(1180,116560246309013),(1181,85768349671451),(1182,102816149790859),(1183,9150670557827942875312),(1184,16711983288),(1185,16644874457),(1186,842274297670213779),(1187,256735417947381774),(1188,1103483076057931942),(1189,16912711773),(1190,129206173802669),(1191,1135039063399211180),(1192,131955691233424),(1193,3758481425),(1194,68727262117917),(1195,68727262158877),(1196,623996742093045890855978008748),(1197,102816753819802),(1198,16616688732438838669006218255830958086),(1199,2028404384168011861222355525255174),(1200,75264524628591469214933137),(1201,1085466478122246230),(1202,455616342022563348727372857480),(1203,119306676412550),(1204,828762947891413043),(1205,8633913992245169733770),(1206,136349642858551),(1207,9150422825756194070571),(1208,3691380761),(1209,132506453704913),(1210,563016481593065532),(1211,6272586602632224104499),(1212,129207784136843),(1213,8120623152),(1214,544997684231733304),(1215,1139543212648317098),(1216,2312442300960211771139970346336296),(1217,3959881757),(1218,1139531660124684344),(1219,1139544862318485724),(1220,517967838720778295),(1221,139102986403957),(1222,139100838338653),(1223,139104060407989),(1224,103915594293390),(1225,517946946456313882),(1226,9334899240155627520048),(1227,1085497268072218825),(1228,1134992874514653275),(1229,134698295296056),(1230,1139547609688088764),(1231,563012083009683516),(1232,131951059410991),(1233,563012083009585200),(1234,1026942225639637192),(1235,131953543487632),(1236,74962293209726508034818248),(1237,1026942225236984008),(1238,9298280542513911234761),(1239,136903694680169),(1240,75264635363109006095352008),(1241,9335169526508255912022),(1242,9298280542513307254996),(1243,1094477526070509718),(1244,1094477526070542490),(1245,846779546028163211),(1246,85767678812187),(1247,6715398548333900587023),(1248,96768768458795),(1249,8154384215269987958920),(1250,47830836396057),(1251,1094498968359362743),(1252,828762948898046099),(1253,563016481593032760),(1254,563003285842837578),(1255,8120664089),(1256,8389066781),(1257,8389599285),(1258,1121528813870252208),(1259,414381198463688735),(1260,132505111232617),(1261,1085481867526471705),(1262,8892375597952793968813),(1263,134702725243050),(1264,32437673631766),(1265,70427603630808318149271692),(1266,563003285842771994),(1267,1139547611231781084),(1268,1099011914909311159),(1269,508966138433773641),(1270,101167352135815),(1271,409860005039521823),(1272,9596821526),(1273,8389361717),(1274,50029859676182),(1275,14563418192),(1276,391843957598208031),(1277,9187577559523492823249),(1278,47832447049754),(1279,14026547288),(1280,14831853648),(1281,53332421574685),(1282,8966176068551893532811),(1283,1515580),(1284,14831853656),(1285,1085497266327126161),(1286,563013732344275035),(1287,14315123789751940145186),(1288,122407096840658888262115334),(1289,68725987016733),(1290,131957033582792),(1291,55616491349509745386070151),(1292,68725987041368),(1293,1121465033202303036),(1294,8966176068551625236614),(1295,3959857177),(1296,1121530462130856089),(1297,20106601897586841678289148997976522786),(1298,10133692430),(1299,14563418204),(1300,85218325913682),(1301,8486439133692984148102),(1302,114905475416152),(1303,1035929081647349934),(1304,950360688727310483),(1305,1058442681200525451),(1306,53332488675353),(1307,14905419600110645796898),(1308,1121529913046130869),(1309,127008760971399),(1310,74962256293719262832951494),(1311,1103484725191131290),(1312,1121530463808970968),(1313,102816485294234),(1314,68725987041360),(1315,626468993438573224632964005919),(1316,1121529911972389045),(1317,70427603743407104456769676),(1318,132506990280809),(1319,1053925882802675799),(1320,1058471270986375368),(1321,409875398537764893),(1322,133605831123122),(1323,100067639132214),(1324,123617129676623408259260450),(1325,626472924366164552817562976456),(1326,123615875086320927760302090),(1327,15089999657227509891106),(1328,1089954680358510679),(1329,616567590700032066020191707281),(1330,164715443065075300034506961113725666656290),(1331,70729097265498520043225259),(1332,1450040),(1333,132506990542904),(1334,98967724851246),(1335,73448811145479500027363354),(1336,133605831155925),(1337,1450044),(1338,9187564043217656315964),(1339,47832447049742),(1340,517964540790104090),(1341,10133692442),(1342,1548336),(1343,1139544860908806301),(1344,16624574905800796888358939),(1345,792729753094414482),(1346,101167351095319),(1347,1548344),(1348,134697892724818),(1349,50029859676174),(1350,563013732679901244),(1351,2535581007851665260734022372622370),(1352,792729752825897095),(1353,252561531298705554139634548742),(1354,85217990074399),(1355,1085496718383251629),(1356,136903694680181),(1357,9187451394952519974969),(1358,8389091376),(1359,562999986703556637),(1360,1139543212648267957),(1361,71031845175179849388621963),(1362,103366642786331),(1363,1058449279075868826),(1364,1139536064882999453),(1365,9335115476166841434269),(1366,13466573562360965169186),(1367,563013732679901276),(1368,626464157735231702525732356240),(1369,2271899778577775211286597128749090),(1370,1103485275349622938),(1371,132506990485703),(1372,132506990485680),(1373,73450951463264431780536494),(1374,9150670557827942441133),(1375,1139544311555596466),(1376,122105972343534686665277474),(1377,102158438020457321854566470),(1378,67793143103437207897866538703366332482),(1379,2434149150677748454006948261855266),(1380,62870636653085369849487502),(1381,8929066404872709161106),(1382,1085463729074946190),(1383,846779545692643467),(1384,14564352146),(1385,563016480385105980),(1386,1058449279075852442),(1387,1094477526137757862),(1388,2434178864865468816020628893401122),(1389,13282196222757367775281),(1390,136901546647657),(1391,14026547292),(1392,2150183021712667094620374800023562),(1393,1044962122311057582),(1394,73146875099735434166681735),(1395,136905573728345),(1396,136905572950073),(1397,1121530454144155708),(1398,1515568),(1399,132506923581645),(1400,1040432681274704047),(1401,8486322025257252274310),(1402,1121521666105114777),(1403,1135041812513849523),(1404,1121523862913589427),(1405,1139544860908757171),(1406,9335119983616638746824),(1407,8389091384),(1408,1139547610493149365),(1409,123314123368387317909225538),(1410,1139539913106481325),(1411,1139544860908806325),(1412,1139547609687875765),(1413,73146948904729977818603690),(1414,8929070911221921120426),(1415,1121465033202303035),(1416,842273746773524627),(1417,1121529912375042229),(1418,842273747780214938),(1419,10402127894),(1420,1139539913106366621),(1421,97318457401488),(1422,8117414157133615882380),(1423,132506721845329),(1424,132506990280785),(1425,8966176069101918019757),(1426,819735406262214710),(1427,139104597278893),(1428,9335137998015148269772),(1429,30238650351641),(1430,1121529913046163637),(1431,1094478076094898330),(1432,1121529911972421813),(1433,103366643761299),(1434,98410049232934),(1435,851282596369686674),(1436,1139544862318100653),(1437,623997044361407791260415492275),(1438,8966153550553824026798),(1439,3394610782210705514511),(1440,62129655382033),(1441,20771215838526198904225245767401553926),(1442,1139541013624684630),(1443,1121515068766748853),(1444,9335174029561080512725),(1445,1085497266528559277),(1446,9187564044322335940742),(1447,112434676557185976996888658),(1448,9335174032309725266120),(1449,91812442529806),(1450,1085497266528428177),(1451,1085496716772614289),(1452,91812979466262),(1453,15089945614031377539106),(1454,134702725243034),(1455,12027736551604970209352),(1456,12064621030353373036610),(1457,121509726724252),(1458,10402127886),(1459,626472622171607617815155433558),(1460,139100838273117),(1461,297140974714950986839901093940),(1462,1026942225639629000),(1463,846779546430840979),(1464,20771621605574722358532351492748804162),(1465,128656552321179),(1466,1121529913046376658),(1467,2312442299146564760276648107065361),(1468,1094477525197996179),(1469,4026982425),(1470,98416425255046),(1471,563012083009781808),(1472,16616688737389691836617105506075492358),(1473,1040432681274695830),(1474,68915413334124900717248646),(1475,1085495065357689003),(1476,114905005301807),(1477,139104060121269),(1478,114905407954991),(1479,130306960687260),(1480,1139544860371943580),(1481,626471413319534461378024931483),(1482,70730646769417284110114830),(1483,127555698098265),(1484,517946396499173414),(1485,5132063721434494092050735065063510),(1486,9335169527061300076717),(1487,76171182131347188388020378),(1488,68723436544017),(1489,1080994218401956017),(1490,55617339480852336189235242),(1491,1121528813870399654),(1492,1139531665762648237),(1493,128108541304966),(1494,522480785875066930),(1495,9335169526511208620205),(1496,1139547611231699156),(1497,9335174031210683580598),(1498,1139544861915439277),(1499,129207784546474),(1500,9187577560622870315190),(1501,396364601467789343),(1502,85770296361021),(1503,1085496717980573866),(1504,131953811898512),(1505,68723436568618),(1506,3947868970543292342289),(1507,102266662387770),(1508,1026919682899566764),(1509,846779546095444138),(1510,846779546095444141),(1511,6936818043812968783902),(1512,12081004574),(1513,1121530463741853880),(1514,9335169527061367193780),(1515,824256600088977543),(1516,76171477315281164759933111),(1517,9298244509318241452204),(1518,102816283992218),(1519,136351858450599),(1520,8523143442064859005063),(1521,1067455927970799786),(1522,1094503917571063974),(1523,102816753819818),(1524,1053911039865626654),(1525,127008760971335),(1526,76473487157030168680571050),(1527,14832787602),(1528,6862977020473640075402),(1529,1085496714558021774),(1530,1139539913509134509),(1531,1139539913509036205),(1532,842269349196808334),(1533,6752310054184538947718),(1534,833266548525547670),(1535,837755298839748666),(1536,1139543212648366256),(1537,9297978721614351261750),(1538,73146948904731627220058258),(1539,138548934877277),(1540,846779544618786955),(1541,1139547611231781052),(1542,8486321992267675230262),(1543,1058470170803527855),(1544,1040428282691043463),(1545,96768768532615),(1546,136355616325718),(1547,6789226074625692450954),(1548,16711983256),(1549,1085496717980590253),(1550,596758131813984847204153942163),(1551,75263159357832243644145800),(1552,134702725243019),(1553,130303873360038),(1554,70729023428980979902275750),(1555,544997684567400496),(1556,544997684567400495),(1557,1085466478122246174),(1558,134705611301043),(1559,65289410570967669760229521),(1560,1139544860908757149),(1561,8966144564796388343986),(1562,1121528814205984944),(1563,53332421509149),(1564,6936818041062713122950),(1565,1139547610761617589),(1566,68725987057694),(1567,486447590205251631),(1568,1139544862318485692),(1569,9335174032310597877969),(1570,1103511113872875695),(1571,9187582055974079889589),(1572,65288783476248604570755208),(1573,136126905203972540194209550650157849239558),(1574,9335156008563756302517),(1575,1260133677798936866936261169511950583194779682),(1576,517972787999858726),(1577,96768767614991),(1578,851281496925184150),(1579,156546505898356639173873874174679359504390),(1580,73148498426727470214791335),(1581,16175112368),(1582,614091105974070521880817033383),(1583,75264635363083714307678375),(1584,1094498966211616915),(1585,75264635363083714307678358),(1586,1117024664487215270),(1587,134156727894237),(1588,71335294344893546842390699),(1589,6752296552731505705098),(1590,1121523863249158325),(1591,96217066496030),(1592,9187523484988258820246),(1593,75264598469595566888624303),(1594,9150675058121249792105),(1595,1117018063994454136),(1596,136351522848888),(1597,133047350132758),(1598,1135040155125456982),(1599,1058449279075877039),(1600,85772310077578),(1601,128103306305670),(1602,1067447680156934282),(1603,1139543211641372845),(1604,522480785270988887),(1605,1067456478330634413),(1606,1135043461781430389),(1607,15235186860),(1608,1026923531660058796),(1609,8412526040113690525830),(1610,9298249016208954138736),(1611,914334090999971996),(1612,8523418193531992596622),(1613,563012083009683485),(1614,8412557571358597554330),(1615,788223404419457159),(1616,896317493198766215),(1617,1094477526137757831),(1618,8412557571909225906326),(1619,68915671629080378624761991),(1620,2292159898610742275262896285294626),(1621,1139547609755197624),(1622,65288783485251954930679943),(1623,101167351849095),(1624,824254950485901447),(1625,851276548451647627),(1626,842270998262898835),(1627,842274297670353043),(1628,9298240006267967250602),(1629,1040432681274720431),(1630,68725718106141),(1631,127001244287006),(1632,517946396499173398),(1633,1022419932166848682),(1634,1121521114201645228),(1635,1139513522210095258),(1636,846779546028318867),(1637,1026919682631098506),(1638,626472924550663518750707777712),(1639,85765866643483),(1640,9187564043226314096814),(1641,1139547611231748280),(1642,100065758928919),(1643,1089954680828477532),(1644,1026919682630975581),(1645,12081004640),(1646,16616688732437931716369072554770653190),(1647,85768014356507),(1648,6862891406993494630427),(1649,102264782405655),(1650,132506721845393),(1651,4026916881),(1652,79171280142383),(1653,391843957598109727),(1654,136123914136696357036982884273683326713862),(1655,1139544311555645621),(1656,94011465785382),(1657,7583793199),(1658,68915671629080378624622727),(1659,117570471175457090184601610),(1660,14905496164052754554914),(1661,6826119564422446178474),(1662,1099011913835569335),(1663,52780517810198),(1664,6442934294),(1665,136351858401432),(1666,563012082338586641),(1667,623985859804967667872587481233),(1668,9334899279739925307480),(1669,1067480117562171565),(1670,8744693534779314937998),(1671,409860004838105105),(1672,79170608947215),(1673,122408351372412926619615298),(1674,8744598960837414461610),(1675,13761780040724289822754),(1676,20605488388512722830974303627332952098),(1677,810745251450986582),(1678,68725987057750),(1679,123315045737123898500644930),(1680,2434178864865948503441732438204450),(1681,828762947891437703),(1682,1040432681274515591),(1683,6863017558368784269427),(1684,127008761045127),(1685,136351656362044),(1686,9150666051479267631279),(1687,11053888578988780670436536738899043865155617488930),(1688,20771621583289988262575997213481435170),(1689,6899789433930282745942),(1690,37783396483989134968823856),(1691,56826413419408992062455894),(1692,56825417187140972093513867),(1693,16949685320931284596141119062757670946),(1694,11053866270076140658813757329518322485414274129954),(1695,65288783485255803557019783),(1696,96768768688267),(1697,8633913992245169700999),(1698,481918149437308975),(1699,1121530463808970936),(1700,68725718564893),(1701,1085466478122491990),(1702,132506923409578),(1703,14563647574),(1704,122105972343531937617772578),(1705,9335174031210683621558),(1706,139100905775190),(1707,76473450448192904250106013),(1708,1040455770549117094),(1709,6494042091163579015199),(1710,126456052375695),(1711,828762948562706598),(1712,1139545412208001110),(1714,18777373921608059924081185396179214370),(1716,436899197137412125),(1718,977360291560693846),(1720,62129655521297),(1721,1139543212782157910),(1722,1139547611365474390),(1723,73751411801025943633633433),(1725,9187523509178923942041)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2076283,get4 s2076283 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2076283 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x291a6b1c5050bc1 0xc7c0d5868101fe 0xe4415e835906ba 0x20a41308d4b071e) (w 0x4fa07fc7ff0f3e 0x19b40c7818d0042 0x14ac12d854b00f2 0x6e40f581f10552)) (q (w 0x24fc2c381c70ae2 0x2ebc3d08505057a 0x43407f8af1105a 0x2e6c419850b182a) (w 0x20544d98b67105e 0x1ffc3cf882b1052 0x20c43bd8835018a 0x3fe55c840a8043))) (q (q (w 0x8434f41f18ba2 0x9b44c1875a8043 0x35cc2e78ab90c6e 0xc1c19386a11a96) (w 0x289a2a5c0c50ffe 0x2a84320868189a2 0x20924d9cd4b0c2e 0x29ec1804a4789b2)) (q (w 0x30745cdc13716cf 0x7346aa88e90eb6 0x235c55c8c170816 0x165c4d98af10aa6) (w 0x152c06287ff1056 0x13441ac866291af 0x190424d84fd071e 0x352c58086170b8e)))) (q (q (q (w 0x26ce062883104c2 0x196429581b9038d 0x126c28284fd09a2 0x28e42a086411066) (w 0x20b42878b010c2e 0x307641780c515e2 0x17a453882af08c1 0x359e30485eb120e)) (q (w 0x1e8429585a51499 0x20cc06585050372 0x20b42878c1d1ace 0x26cc41780c515e2) (w 0x1dec418854b11ae 0x8634f88270042 0x28222a5c30714d1 0xb5c192865d0ea2))) (q (q (w 0x235e41380c505b6 0x2b124d9cd190721 0x9d4138835b0cea 0xe44562c38d0c66) (w 0x20a440a882d0a86 0x191c41387ff0f3e 0x307641a8569060e 0x95c10288d70f41)) (q (w 0x3142a58c1d039e 0x307608088e891af 0x196c2f2830517ae 0x8642858d030456) (w 0x17412b81c718ca 0x8a68cc0c5039e 0x9d4138835b0d2a 0x26cc1c8838d0a0a))))) (q (q (q (q (w 0x1e7c414882d0a86 0x1ffc41a80c505c6 0x1a542a58d188d2b 0x209c18388d7105e) (w 0x842d9869f0c8e 0xc7c45a48d78f9a 0xd6c1c88c27085e 0x22d61c788cd06ba)) (q (w 0x15a43ff879f1052 0x2b162a18ac49367 0x205456283891ab5 0x9842b4879f1052) (w 0x26cc41688350ef6 0x20d43e687ff105a 0x209444c877a9367 0x1ffc4d98b8301c6))) (q (q (w 0x191c06287cd104e 0x12bc50481a09367 0x34bc62787111066 0x23343ad8433086e) (w 0x20541308163071e 0x22920d0c79f1052 0x313c32d84af0be6 0x309c1ac84330b0e)) (q (w 0x2b162a1838f119a 0x141404889c11301 0x1a2438886970046 0x20a413882770712) (w 0x3143e682e30f3e 0x2b143ff831b063e 0x150c18f831b0342 0x20a440a882d0d2a)))) (q (q (q (w 0x1f3432388270f3e 0x2e8a011c7ff106a 0xd6432e865b09de 0x9840b1838f0eb6) (w 0xbfc696850b0bca 0x73c2d987ff15e2 0x26cc4178023018a 0x1f34010869f11ae)) (q (w 0x68621389908047 0x167c10285831816 0x1444213891e8d13 0x8142c085830d12) (w 0x1a5606286a10b3e 0x185c44c80e318c5 0x20943888d1b0ef6 0x16cc06287ff086e))) (q (q (w 0x1a5c4ca84fe8d2f 0x1a5e130838f06b2 0x334c46bc3d91429 0xf6455449b3920e) (w 0x27064838cd30bce 0x96c5e982051ae9 0x185c5a28580958b 0x17c60b8bd304a6)) (q (w 0x26cc288405f958a 0x3142d9869700be 0x1a243d0405f8d2a 0x2aa4279468998e6) (w 0x196c32e859d1956 0x2c0430b82d10ab6 0x73c65d86890196 0x209c415869500be)))))) (q (q (q (q (q (w 0x33ea02fc0c50b66 0x1a26304891311ba 0x161c2dc8a010cbd 0x1bdc23583350ae2) (w 0xe3450f8b5b06b2 0x1a2441985050722 0x1894323879f1052 0x1a8453483290e6e)) (q (w 0x143c3ff8307018a 0x2802344c82f105a 0x198c0488711086e 0x302c28588e10c6e) (w 0x97412b81c70456 0x1a8434481cf14d2 0x1902344c0c5060e 0x2c0430b8a1507b2))) (q (q (w 0x13f42178b028d2b 0xa3c24d86750a02 0x86c2ee85db0c86 0x17cc2a085450a8e) (w 0x6e45e9852b0f42 0x1e7c41488150196 0x20b441980c50b66 0x20cc28286950ffe)) (q (w 0x209c062882d1366 0x346c6b645458b66 0x1a5e2d98c73120e 0x6c430b82d10b59) (w 0x2bc417f86970196 0x20bc3448545039e 0x842d9802300be 0x1a7c41380c50f9a)))) (q (q (q (w 0x20ac2a5893e8043 0x8c430e40238b2e 0x2e2c55d805f8f42 0x2a1c20545458b2e) (w 0x15142a98ab90d13 0x8fc41585970046 0x22d44164023860e 0x20c22a2c79f1052)) (q (w 0xc1c0118697917a 0x184453e865a8047 0x1444634897e91c3 0x6c449f826111c2) (w 0x1a7c2cb823f1056 0x179451748e18042 0x8a4118897f1672 0x8434f823f0f42))) (q (q (w 0x9a453e49b3818a 0x26cc49f4ac58e22 0x1a7c2cb80231056 0x18724d9c8e10042) (w 0x15fc03282150456 0x23844d9851112fe 0x1a7c2cb8021047e 0x26ce1518abe91c3)) (q (w 0x2aa41dd4abf8a1a 0x111c4cb43bb9056 0x165c13082810776 0x265c56f8552932f) (w 0x1ffc0d88aa109a2 0x1a7c010823f104e 0x1e84115840a932f 0x2aec48a85531572))))) (q (q (q (q (w 0x17c55dc5971056 0x14cc065405f847e 0x1e84205822b12fe 0x17c2a98c011572) (w 0x165c47089971576 0x8c11f80c51056 0x14b2011c69f0042 0x15143ff405f8372)) (q (w 0x15a441a8647104e 0x8c418826b0d3e 0x2afc3d045458042 0x6e467848e1818a) (w 0x23842cf8c65122a 0x2386418826b0a1a 0x12bc2ed846909f9 0x1b8c35e85070bee))) (q (q (w 0x233452c842f0866 0x151429288e11066 0x15a4011883104d6 0x1ffc3cf8829102a) (w 0x20d4010869f104e 0x18cc23786048047 0x344446545458c5e 0x169449f826104fe)) (q (w 0x1e822fbc7ff1056 0x1652371c0c51366 0xd6c18f88e1955a 0x265e1c7839106ba) (w 0x9a42e884430e21 0x161c1fb899704c2 0x20cc2828c3f0aea 0x20a42d985f70dc6)))) (q (q (q (w 0x7d441a86470f3e 0x34f22fbc7ff105a 0x9ac466842f0866 0x17dc466c8310dc7) (w 0x1e7c41488150a1e 0x20d441380c505c6 0x16522fbc82f0ffe 0x26ce61f857507ee)) (q (w 0xd6c1c8831f1a75 0x1e7c414838f06ba 0x7d441a80c505c6 0xa6a556c5250ffe) (w 0x1d6c19e83410276 0xb8c41482bd06f6 0x17543ff81f5018a 0x156422385d28277))) (q (q (w 0x19742d189aa9577 0x184409d85ed0cb6 0x31441587a10546 0x183c1d4413b9576) (w 0x2aa432f865d0b46 0x20ac1ac835f0eb6 0x2afe22185d09357 0x1ffc4d5813b0b4a)) (q (w 0x26f43ff413b9576 0x64406d81809357 0x4c44d58d551552 0x7d441583410f42) (w 0xb824decabb0ffe 0x19fc1d482890c36 0x6040c3813100e2 0x3143ff832501b6))))))) (q (q (q (q (q (q (w 0x19fe0c8882b1552 0xd646aa89ab0681 0x6440c14b038ffe 0x4c44d5806f1552) (w 0x7d44158341137a 0x187a4d5cabb0ffe 0x1bc13681870912 0x64433f87a10b4a)) (q (w 0x26ac1af875b1552 0x4ec4198c151606 0x99413187111576 0x20ac556826104d2) (w 0x17dc3ff882f03ea 0x20d4011882f119a 0x1ffc3cf8829102a 0x1a7c41380c505c6))) (q (q (w 0x29f460540238042 0x8a46ab413b8b2e 0xd641af82150eb6 0x25fc2bf838f00ca) (w 0x1ffc415813b0a22 0x30dc3ad413b8b2e 0x10b42058d55104a 0x4ec13085531572)) (q (w 0x4ee11f882b0b2e 0x18244e08b390d41 0x6f447042159056 0x30fc2ba824907ee) (w 0x1d6c10a88330a0a 0xd641ae835f06b6 0x3143cf8829071e 0x1ffc0fa85b30c8e)))) (q (q (q (w 0x3145038d66837b 0xfdc37785948bef 0xa3c61f85750cea 0x17dc41985051a8a) (w 0x16cc323879f1052 0x98c13287ff03ea 0x14144d9428f837a 0x19d410a86ef1066)) (q (w 0xd641af835b0eb6 0x6f41328263051e 0x4ec417850f03ea 0x1ffc3cf8829105a) (w 0x4ee2d98647018a 0x1f2430a882b12e5 0x155c415859711be 0x35cc61a41bd8276))) (q (q (w 0x155c580838f04c2 0x310c1364215818a 0x1e842d288ab156e 0x1d6c148850b0a72) (w 0x6f410a835906be 0x4ec29285571602 0x31441387ff1056 0x6f61358a7c8277)) (q (w 0x84011813b1062 0x134c41242158d3e 0x19d424d86bd09fa 0x15042a3842f0c86) (w 0x161c2df89eb0b82 0x1d6c4e085110f26 0xe3c1ae835f06b6 0x20ac41488150d42))))) (q (q (q (q (w 0x31441387ff0f3e 0x292c321426d905a 0x92c388830700f2 0x10b421b849b0722) (w 0x13f40f58229045a 0x13441dd858109fe 0x167c605865f0a22 0x8fc41387ff04da)) (q (w 0x9b609d883104d6 0x1e82147cd750cb5 0x2aa44ce43f79602 0x16741fb855b0752) (w 0xe3c1af875b051e 0xa3e06287ff1056 0x190a1fbc26b15d9 0xeec2ad83f7144e))) (q (q (w 0xa3c2cf865f09a2 0x209c3ff821504da 0x8c09d883104d6 0x11aa10ac0210d3e) (w 0x70c33a82970dee 0x232c12481dd009a 0x20cc28283910aea 0x7d43cf8829102a)) (q (w 0x18240a187aa8387 0xe3c1ae835b0386 0x191c415882d0a1e 0x20bc418826b0c4a) (w 0x70e30b85ac8287 0x14ec136c1b90491 0xa3e09d883104d6 0x20ac147855b1555)))) (q (q (q (w 0x14ec2a085be851f 0xa3c2c382490372 0xd7c3ad82910a16 0x6f40a1852519e6) (w 0x9ac10a882f03ea 0x84011813b1062 0x190a010c69f0ffe 0x8e194855b097a)) (q (w 0x170a09dc5050ae9 0xb5c17f4143935e 0x5dc51b41bd85a2 0xa3e0718302842b) (w 0x36c1c042918372 0x8c408f8186852f 0x173a08fc283015a 0x28643f443bb8902))) (q (q (w 0xa76352829c8903 0x1df42a3c31119d5 0x13145dd45958fd2 0x1fec2a3878e8bef) (w 0x211a2a3c59509ae 0x151c2cac88f09ae 0x151e12e81b909fa 0x211a30fc0290255)) (q (w 0x31da33fc88f1432 0x1a7e12d820106e2 0x6e4352c28905e5 0x1bbc58b83508ddf) (w 0x23f43c680f90d3e 0x9742a384a508be 0x29dc3be469f832a 0x1e427e84d70fd2)))))) (q (q (q (q (q (w 0xdc41ba8a568ddf 0x23361008bda8f93 0x1bbc3fd8a770f1d 0x29dc3c646ef80f2) (w 0x6aa4cec7f911c3 0xe3c184830d04de 0x238447e426f871a 0x1a7c03c86ef094a)) (q (w 0x26ae134897a91c3 0x1fc53b49b38902 0x26cc3fd878f137b 0x1e3403f899c9367) (w 0x26f43c649b39366 0x7244d984a511fa 0x114c2ef48e191c2 0x9844bd848093d7))) (q (q (w 0x292c4bd87fa9497 0x28440d54a4b84c2 0x2ade4fe830d155b 0x27f233fca4b0cfd) (w 0x10c435e86730282 0x1f442384d709fe 0x223c3c68a7700f6 0x23f4410886b0f7e)) (q (w 0x19fc25284a3093a 0x80464848e191c2 0x7340ac8c9d1497 0x4c407183010606) (w 0x24f44a2818d031e 0x7ac0dc824682b3 0x4c407183530606 0xe3c0c6818f06b2)))) (q (q (q (w 0x72455dc269048f 0x28643be415982b2 0x73450c87a49607 0x1fc0e4893d04ba) (w 0x2514581815900f2 0x2d160e68d5e82b3 0x8345adc1531939 0x21c45a288ed1747)) (q (w 0x305e03f8aba982b 0x1e3c60a8c278392 0x32720acc94502b2 0x2f5c17f88eb04a2) (w 0x210c41e827b1922 0xccc27e88c909ae 0x2b3e1068ace982b 0x30544768c6994fa))) (q (q (w 0x305613089451172 0x1fc0e48261048d 0x30545818c738392 0x1fc1234c7782b2) (w 0x7241308c770f1e 0x1bea0acc159182a 0x117c6138b451746 0x1bea22fc4a50f1a)) (q (w 0x9844a288b918d2 0x1e3422fc45f18e6 0x23844a28159094a 0x314c67548e1832a) (w 0x2a1c1a84ba394ee 0xbbc0988289182b 0xc4438180f913fa 0x28643894c278e16))))) (q (q (q (q (w 0x1c9439184a518a7 0x151a470c8e118d3 0x19fc4d981c90dde 0x9740dc8cea8a8f) (w 0x152c03f8383060e 0x23f43c68a7700f2 0xe0e4708547094a 0xe0c2a3cc270e45)) (q (w 0x97404a81a48707 0x1bbe49e8b1104ae 0xc1c37782f51829 0x1e463586ee9367) (w 0x4c40a98151031a 0x5a45e746ef9366 0x1bbe2a589b30dde 0xc1c37789530391))) (q (q (w 0x3c5fd46ef832a 0x26ce64880110016 0x7345e7c09504bd 0x229e1ba8201114e) (w 0xdd464e822d0309 0x309e2528a1897f7 0xe0c19281150ddd 0x1d521c1cc6911c2)) (q (w 0x129418886ef9426 0xa2453e835091c3 0x2e8c07c826105de 0x1d5454a84a50dde) (w 0x12944708a130e9a 0xd443da835691c3 0x62c09c88488f6b 0x1fec3b6878f01f2)))) (q (q (q (w 0x211a470c8e11747 0x1dac634c78d14a6 0x64447087f90322 0x129437748e18706) (w 0x19ac342814e8ddf 0x20405f8a190d0b 0x62c3ac874f037e 0x284c67582ef031e)) (q (w 0x1294377831101f2 0x1bbc509874c8ddf 0x1bbe1998ba3094a 0x1bbc3b58c690ff1) (w 0xe0c0c888e10392 0xc041a5825a91c3 0x62c0c680e300f2 0x252c27e4c698262))) (q (q (w 0x96a639c4a518d7 0x8340448c7794e6 0x223c3b586fb06da 0x33ee4a288b918e6) (w 0x8e468cc22f06a5 0x98c4f9892c9a5b 0x434493838d04ca 0x139c67d81c905c6)) (q (w 0x31cc447876b06da 0x114c54f49f38322 0x23864f988e0953f 0x34b42e849f38706) (w 0x223c4e8876a99f7 0x27cc697c30718e6 0xbba1c1c3830322 0x3e460a89f38512)))))))) (q (q (q (q (q (q (q (w 0x25412e4d3b8efe 0x23fc54a8d3a9a7b 0x336a69dc77f0fd6 0xd441b88d5586ea) (w 0x2741e3803a9ab7 0x3c433880470136 0x19e40c6818f01ee 0x26e45c890e808f)) (q (w 0x6ac023807f0392 0xd641b5838906a6 0x212c08689751acf 0x215415588190f4e) (w 0xc7c18d8d5b055a 0x214c62e8d5e92eb 0x161c2db81c904c2 0x21343288ce9071e))) (q (q (w 0x1e9c425810d1ace 0x21542fa82ab1032 0x1c543bf8d5b055a 0x18b442b831f0636) (w 0xab442a85f50c62 0x336a2dbc8571ab6 0x3176426811917f6 0xe3c1ff82251445)) (q (w 0x27a511c9d30ca2 0xfe4200807d0076 0x6ac33c849f008e 0x25d4511836b0712) (w 0x1e9c425810d063e 0x17d44e984a91032 0x11e6ad82ad10aa 0xd640e4809b06a5)))) (q (q (q (w 0xaac023838d12a6 0x3174023c5b71ab6 0x1c5442b8d5b053e 0x17d44f5409b8efe) (w 0xc04651828910aa 0x254c3e844018206 0xc9424fccdb114e 0x1ea441c8401060e)) (q (w 0x34ec04d815302a2 0xe0c38a885910ae 0x23fc4e8409b832a 0x62a200c8590ebe) (w 0xc0407184a99276 0x214c526862c8b6f 0x13a42c3854d1446 0x194c328831f04c2))) (q (q (w 0x17d44e889d3071e 0x212c2db82ad10aa 0x1d7c1b688190f4e 0xc1c4e8454d90b2) (w 0x21643af854d0b6f 0x6443bf84010a9b 0x26e1c188570136 0x11740a786870da9)) (q (w 0x1245dd83838182 0x10063f48a7713fa 0x1a1c001c003029d 0xe4c68986bd0356) (w 0x27f402483830932 0x295c07c830914ee 0x17cc3288519044a 0x100424d84a30c82))))) (q (q (q (q (w 0x286c27184df09ae 0xa0a7c38f03c2 0x1af40d586870002 0x135c26f84e31a26) (w 0xe4c1cb84988003 0x29dc04c87128007 0xe0e1c785010fd2 0x41cc83970bb5)) (q (w 0x1464112830913fa 0xe3c32881e114ae 0x126c25186410be6 0x53c50d84d70706) (w 0x9740e44001871a 0x98403c81b9048a 0x67c05f829c829f 0xa7603f8712844b))) (q (q (w 0xd641b883750001 0xe0e0ae833306a2 0x62c0c7814f1501 0x9a4385840181f2) (w 0x7ac10081c9071e 0xccc000837506a6 0x6441c1828902ba 0x117604a8c108003)) (q (w 0x9842e88893142a 0x105420781af071e 0x18fc02b8075097a 0xa941a981850c82) (w 0x6c41b880db05aa 0x26c0c883830002 0x10dc2c48b408003 0x19e61d5842a854b)))) (q (q (q (w 0x26c343c9410ee1 0x10ac1d584968dab 0x126c2078a7700f2 0x1904204805700ea) (w 0x1b5406d82d5030a 0xd641a981910136 0x1c5c556440981f2 0x1fc04180030336)) (q (w 0x63c1868a81053a 0x8040e482ef0316 0xe0c14480f90812 0xd9c1b5809b0322) (w 0x41ac835303d6 0x120624d84808813 0x26fc36ac2690495 0x1dc44bac2010392))) (q (q (w 0x1c2c240864105aa 0xd641a981eb0812 0x25040c883830002 0x9cc1c840018136) (w 0x6321c1c30d04e7 0xa412f8409937e 0x96098834b004a 0x941a782010811)) (q (w 0x1fda012c13114ae 0x4ac012860d14f2 0x1204320818b01c6 0x2a543cb87e909ae) (w 0x54c0a8816502d2 0x26c0c880010262 0x1aec52f826e8003 0x127421883830d7a)))))) (q (q (q (q (q (w 0x135c50c84ff0946 0x1de43b7877d004b 0x10c638184098f02 0x43ba84818322) (w 0x1fa404c8a448003 0x3e41c8818d0e16 0x1d204cc1310316 0x8b402b8771074a)) (q (w 0x1e5e5438353030a 0x1dd204cc099182a 0x46404c87030812 0x26c00083070656) (w 0x1abc1b740018322 0x1abe5b083b08133 0x1e3c511ca950ff5 0x19b410d8770949b))) (q (q (w 0xc34184807d0cca 0xbbc0c781450282 0x21c443788230316 0x3e40c887250f86) (w 0x2eea5b0c2890f1e 0x19042298c118936 0x2d8415382d5111a 0x28441374b618f1e)) (q (w 0x29dc4fe826f80fa 0x21245b0835106b2 0x1c943e1886f1046 0x29343fd878f0322) (w 0xd425b0c09b0002 0x4643cb87c506ea 0x29345b083070656 0x60c8809b0002)))) (q (q (q (w 0x2e0c59d827b1921 0x1fc07181c918d2 0x4c44a0818d0316 0x1e5e1948119855a) (w 0x40c24d861f0605 0x25143cb801318a6 0x54c0b28b670652 0x4e19481910262)) (q (w 0x190408d8bfb1921 0x2a08dc3291282 0x15c0c2416597f6 0x135c329461f86a6) (w 0x187c1ba8c908f2f 0x3740b281a7149b 0x250414f811b0c42 0x6925b0c329128a))) (q (q (w 0xdc41ba8103001e 0x2d841ab83510602 0xca44a289410026 0x1e2a009c0010136) (w 0x328c26b8b6194f2 0x4c40a986dd0efa 0xdd45e84bfb928a 0x59436e861f182b)) (q (w 0xa7c08d862101ba 0x187e19489451282 0xd4460ac3711829 0xca40098bfb0c3e) (w 0xc02009c09b0002 0x54c47681030232 0x23b208cc329128a 0x188406e8165149a))))) (q (q (q (q (w 0x25144a0829f0236 0xdd43e2411b8652 0x46408d835106e2 0x400987250f1e) (w 0x2eda000c09b0322 0x3e43aa40138a1a 0x160a08cc18b09ce 0xc2451b411b8b42)) (q (w 0x16861b68a1a82cb 0x1d5230fc9fd0eaa 0x46430f4a4d93fa 0x34456841198262) (w 0x408c809a8c3f 0x317613588888233 0x286a08cc1191445 0x1e3c3a6836d197a))) (q (q (w 0x466000809b0232 0x5dc1c68165071d 0x29dc03c89910392 0x1d641a98359070e) (w 0x1be2511c74f0ec2 0x5dc00a81c9041a 0x1d6433681ab0cca 0xc34184874f0ec2)) (q (w 0x1a1c10d82ef031e 0xa2415382b11446 0x289c3204a2381f2 0x288a65ec60d18d3) (w 0x1ed43ae81450282 0x27f44a585a1197a 0xa2451f87b49447 0x126c32085f30bbe)))) (q (q (q (w 0x1da43ae84530b76 0x252c51180f90b42 0x28fe1078c9e9447 0x26c00081191445) (w 0xdb42738a1a993f 0x26c64f8ce98eaa 0x27443aa4c9f8002 0xc1c19587b50dda)) (q (w 0x464000809b193e 0x327e2d0874c8233 0x356e08c80010136 0x356c6afc4e70e99) (w 0x30d208cc0010232 0x2e8a6adc2390462 0x190208cc0010232 0x29e43b44ba391b2))) (q (q (w 0xd641b688bb0eba 0x252c0aa80611436 0x359e19489450262 0x28646b5c49b1745) (w 0xa24156876908a6 0xd641b683510eba 0x45c5894d6d8652 0xca415687b50602)) (q (w 0x35b66b68a1a9adf 0x12240d3803d1959 0xca44a286410c42 0xb7408b8640995b) (w 0xca43da83510602 0x359c4a58d6c9ae7 0x63c148824e9aeb 0x6e4027824e8523))))))) (q (q (q (q (q (q (w 0x4c453c88489af3 0x35f64a582ad111a 0x1e3c098832916cd 0x35f66ba8d7d1aea) (w 0x21246bfc13914f1 0x1e3c4a58d818eda 0x35d46be8d6f111a 0x604d80010232)) (q (w 0x1dfa08cc3c90391 0xf243e84d6f952a 0x2b3a6bec0f90fa3 0x336a3e8c7d11aaa) (w 0x1ea46be809517f2 0x3e415382b10fa2 0xc1c6b584948fa3 0x35f62298d5585de))) (q (q (w 0x1c5441c87d110aa 0x1fac3bf80f90fa3 0x35be3f58d6f0512 0xd640c7826f0315) (w 0x212c41c8b1706a2 0x35bc3bf88190f4e 0x26c3bf819501f2 0x9be00087150fd6)) (q (w 0x1dfc6b7c0f90951 0x1fac13781911b07 0x243c5ad426f8002 0x305c0e488b90f52) (w 0x2514000884d0efe 0x654137809b0652 0x21525adc0010e2a 0x216441c82ad153e)))) (q (q (q (w 0x35cc0718b16953f 0x1dfc1948a9f0602 0x2d6c6c2c1910ebe 0x6137809b0002) (w 0x245c6a385e50a75 0x13f204dc88910f6 0x35fc442426f91fa 0x30840074b5b8ece)) (q (w 0x1b5603f86d49843 0x7ac1008d7f8392 0x1b560f586d49b0f 0x25046c4c2a70ee1) (w 0x2bda6c3cd871b17 0x289c57bc641090a 0x2ab26c3c4d11b0e 0xd9c186829d0106))) (q (q (w 0x286c0c582ef031e 0xa2410d82010392 0x1c2c38b87050e1e 0x36360418a10955b) (w 0x1c2c07c8aad1b15 0x1f4e3e98642955b 0x1c4c2dd84531ad5 0x3e41448aad0e42)) (q (w 0x2ab66c384d10e16 0x3e46c582010231 0x126c57b41198ff6 0x212408c888d0b76) (w 0x2ab43fd872501f2 0x6540bd816b06a6 0x53c53b41198002 0x1efc0128846955b))))) (q (q (q (q (w 0x19fc252882110d6 0x267233fc0790d3e 0x19fe33f89f90622 0x9bc33f89bd0391) (w 0x464000828909a2 0x3e418882ee8cff 0x19fc3fd888f0d3f 0x4642a382890232)) (q (w 0x151e0c884f48233 0x1e3a08cc0010232 0x64464f44318862 0x1e3c00084d10862) (w 0x13f2218c1190eea 0x26763c6867f894a 0x426881190862 0x5ec0b583508233))) (q (q (w 0x46427ac4f50863 0x25d452b41198002 0xd4c0f586ed0e16 0x40ca817b02d6) (w 0x151c08c832b060e 0x151e00084f50002 0x426889f904dd 0x4642a38289060e)) (q (w 0x9be240878e8233 0x284c2528c9f0f19 0x1e3c3ba826f0e9a 0x426884f50232) (w 0x9be24286208233 0x9bc268832918d1 0x562240c0010232 0x117c3914547894a)))) (q (q (q (w 0x564629445f894a 0x64422f81910232 0x151c44741598232 0x64408c81590e4a) (w 0x31e44538d7e82b3 0x19fc0f5829f0e46 0x5ec1a9819109a2 0x12040ac800102d6)) (q (w 0x4620acc1190556 0x3604446445f9aea 0x46415684d108be 0x65208cc00102b2) (w 0x34bc08c815911c2 0x427a811902b2 0x1344240899c8233 0x427a80010232))) (q (q (w 0x6440b587d08233 0x4643bf80f90512 0x4646c141598002 0x734487415982b2) (w 0x305c18183530392 0x1c5408b817b02d6 0xca46c28641032a 0x5643f582ab04de)) (q (w 0x56600081190efe 0x1dfa0bdc1191a75 0x11e38a8857008e 0x1c540238307093d) (w 0xa7c2a6819102d6 0x21640ac885702f6 0x11e00081190efe 0x13d208ccd6f0fd5)))))) (q (q (q (q (q (w 0x1302000c001008e 0x18fc23f804787b2 0x9e412d41598c82 0x1cc2137c20102f7) (w 0x1ca2111c96d0446 0x1ce222fccd501da 0x8245df44819432 0x13d624685de893f)) (q (w 0x210a2a3c0c10d09 0x1f460e486ed99e6 0xada453c00f1995 0x5440b58b090bce) (w 0xa7453b48e186f2 0x7243be890f8fd2 0x25d64f5872092db 0x17cc304818f00fe))) (q (q (w 0xa243b881c911ba 0x2bde1958640933b 0x2b7c0574bbf8c2e 0x13440908771046a) (w 0x241c605808b00aa 0xadc0ca81550bce 0xd1c06788e1120a 0x92a629c001177e)) (q (w 0x1b543854c6983d6 0x2efc0e4899d01f2 0x6142ce80748dab 0x8bc00680d7042e) (w 0x26762f3865f056e 0x23743048d7d0f15 0x332e21b84fe993f 0x1dc411486130f12)))) (q (q (q (w 0x267426886d50e06 0x644482835312da 0x25b624d8bbf06f2 0x63c35e80830269) (w 0x197c27983f30316 0x72446e822f0c2a 0x1d7440b87a31076 0x177a09ac7e901f2)) (q (w 0x1d3c3b48d2f88aa 0x4e40a280830ec2 0x1fda69dc18b031e 0x34ec07c848d0bbe) (w 0x18242f981c9026a 0x8bc32f84f307e6 0x1e2a1f9c8dd0c2a 0x1dd43be8c9f09ea))) (q (q (w 0x23742f9860907e6 0xa2448283530ee2 0x13d6470896c87e7 0x1dc41bb8c5307e5) (w 0x2efc24e84a309ea 0xfce24d85910002 0x1fa427aca030ea9 0x334c2988b9292db)) (q (w 0x1df42f1878b0c12 0x10ac1d5896d13fa 0x22c57a843d1456 0x12f425d8123000e) (w 0x5544828195192e 0xd1c06788e118a6 0xd2e00081310696 0xde41a989050da9))))) (q (q (q (q (w 0x25b6554899c8dab 0x12f44b68aa91611 0xd4c48786d512db 0x7241bc8191120a) (w 0x314e504865e9727 0x2efc3b84c9f845e 0x179c5c78c0a9adf 0x85c2ce8c529aeb)) (q (w 0xadc0068af51afb 0x2c245c78c3a9aff 0x241464f8d6e971f 0x327c5c78d7e9b07) (w 0xd4c6c184bb1aea 0x35ba5c7c001120a 0x48c3434d758b22 0x2e3c1bb83731aea))) (q (q (w 0xfcc1a580011726 0x2efc504899c8d0f 0xd4c4b6837906a6 0x25b63c183790322) (w 0x1df44ceca030e99 0xd2c343896d171f 0x1c521a5c3f30002 0xfce3f58191137a)) (q (w 0xfcc343ca530ebd 0x1dfc41c83f38fd6 0x229a1a5c1c90696 0x2c2432f896d845e) (w 0xde4218834f120a 0x35d624684ca9727 0x8bc32f818b09a2 0xd3c09888a7026a)))) (q (q (q (w 0x126c2c88bbf06a2 0x55209ac49d0946 0x2efc6bfc011001e 0x15fa6c1c3770b22) (w 0x229c1ab4a5194a2 0xddc6c1cd831b0b 0x126c2c88bbf026a 0x23743048b60826b)) (q (w 0xd441a78131114e 0x2d863be8591177e 0xddc2328cf30f11 0x1d3426c8b6106b2) (w 0x126c0e481350efa 0x1a1e34387ea826b 0x4d408cc1190efd 0x2d864fe87ea826b))) (q (q (w 0xd3c5df88a7193e 0x361e1a88131120a 0x2bd45b08c9f1af9 0x4c4482834f1b0e) (w 0x1dfa6bec351121a 0x360a6becd7d171e 0x35f41b983770b22 0x41a58b93026a)) (q (w 0x1fa454a8d849b07 0x27f43ee84fc952b 0x2a5445383570262 0x2e3c4a0837306ee) (w 0x35f46c181190246 0x41a58b93026a 0x1c4c14e8aba8233 0x16fa09ac1c90247))))))))) (q (q (q (q (q (q (q (q (w 0xd4c0b3823d0b0e 0x1c5c04c416786f2 0x1fc162819b03ba 0xe3c12388bd0492) (w 0x191c199816703d6 0x22120b3c21b02ba 0xa144d0816713d6 0x17cc15682890392)) (q (w 0xd2e32185410c82 0x2a562d287c71555 0x25041a58abb86f2 0x6444a08c91026a) (w 0x27ac3c541358652 0x17cc09a834b8efa 0xab4194849b0c82 0x305c38a41358512))) (q (q (w 0x46409a8000971f 0x140421b8974826b 0x59e0b38add12eb 0x59c123807f0e3d) (w 0x2aec0e482851342 0x7240918c911282 0xa240c883291282 0xca40e48b8f055a)) (q (w 0x46400081350322 0x19042f9834a8247 0x17cc4ba878882cf 0x2aa432f865d0b46) (w 0x1df40b384bd15ea 0xab409a81230efe 0x46419489410512 0x48e0c8800106f2)))) (q (q (q (w 0x27b41a7890d0349 0x41bc8123026b 0x48e08c8329128a 0x170c2ef842f18ad) (w 0x9ac12380830102 0x167c64b8582850b 0x16942e849758412 0x210c55dc44304fe)) (q (w 0x19042f981c9050a 0x1e8c41d86430a82 0x25044228c91102e 0xa1619482ad0512) (w 0x13e469d848d167d 0x91c2df85c307f6 0x128c156828904d6 0x1d9c26c8b5a967f))) (q (q (w 0x19042f981c9167e 0xab424d86430a82 0x2bf45284abb9576 0xa1455d8c9094a3) (w 0x128c194849b1282 0x27ac42a4285893a 0x19042f982851072 0xab414483290936)) (q (w 0x38c29a8baa9577 0x62c003808b0856 0x14040988155085a 0x324464f8353192e) (w 0xca432189451282 0x2bf61bb8c908a6b 0x14d619489410a6a 0x134432f85a90751))))) (q (q (q (q (w 0x2bf44a08c9109fa 0x20e429a84bd0976 0x14d60ca83291282 0x13f426c89eb0ed1) (w 0x17cc1568289167f 0x13ca5adc3290c82 0x17cc32d865d0b52 0x167457a4b3f967e)) (q (w 0xca44a08c909757 0x305c1bb8b3e982f 0xa240008b5b0976 0xa245d14b3f855a) (w 0x196a5adc2ad10aa 0x32941bb85a911b2 0x62c0718b5b15ea 0x2cfc42a893b08a6))) (q (q (w 0x25040008abb0a6a 0xa2409181950652 0x59a29ac119055a 0x1df43a684d9144e) (w 0xa2415685350efe 0x48e09181190652 0x14d64868377001d 0x27b408b8bbf0346)) (q (w 0x2514091830105fe 0x408c83291282 0x48e0e0824c8233 0xb543e785e515c5) (w 0x20b448d8d470c86 0xc1c4a94abb9062 0x34140918abb167f 0x72403f82690fce)))) (q (q (q (w 0xca41234abb906e 0x1fc1348abb16b7 0x31a41a94abb8392 0x1fc13488e11747) (w 0x1fc55d8b5b06f2 0x7240c8871104d2 0x1d6c1b6858e91c3 0x163e3ad836d140e)) (q (w 0xfd40408cf71205 0x132c2668a8b08ce 0x62c27f84fd0786 0x205455dc13909b2) (w 0x209c5adc79f1052 0x1f9c3ad877b104a 0xfd40418c4a982f 0x1334545845908ce))) (q (q (w 0x13fc27e83c30996 0x20cc625c13909b2 0x23843ad8c17055a 0x1e7c41488150392) (w 0x464413877b104a 0xd645b2835091c3 0x48c418882d14ea 0x1c44134807f1a0a)) (q (w 0x209426b877b0322 0x35ca2c7c8270b1e 0x1e841ba818b0262 0x23a4320890d113a) (w 0xc044f680e3022e 0x163c3f38329128a 0x4643bd81c9106e 0x2d6c3bd458f91c2)))))) (q (q (q (q (q (w 0x1d6c41287e70392 0x2e4e4138b9314eb 0x45c4748bbf0a69 0xca44a2830113da) (w 0x20ac470858f1726 0x1a7c3f441198232 0x1c8a2c7c77d108e 0xbbc0c7831100fe)) (q (w 0x87c0d5469f81f2 0x92c35d831f0636 0x1354269843512a6 0x9a427e8501071e) (w 0x1c2c4df88fd0ff2 0x1a7c3f687950fca 0x1c0a34fc2890392 0x1dd4470c78d1356))) (q (q (w 0xa242c781910d3e 0x1daa34fc1c90232 0x62c17781390622 0x305e1448b9381f2) (w 0xc7c18d83690355 0x315e13588bd071e 0x13d2634c27f0ee1 0x280a60bcc1711fa)) (q (w 0x1e3464fc74d094a 0x4642c7869f182e 0x2cfc123458f8512 0x1c4c14e869f84d2) (w 0x165c4404c178392 0x1fc34f4d3b910e 0x1c826bec7231ae7 0x20c04087051a5e)))) (q (q (q (w 0x284451b4d2f80fe 0x634387870501ee 0x34bc34f818f048e 0xc1c18d8517078a) (w 0x19742f986310c5a 0x13f428084d109aa 0x305c6be8517894a 0x177a34fc3790392)) (q (w 0x114c27e84d11316 0x1e343be878b094a 0x1a7e0c883790d3e 0xe6c62b86cb0871) (w 0x17cc31683c50d76 0x134427084e50cba 0x20ec1cdc4fd0a02 0x211c25288170f46))) (q (q (w 0x72441e809715fa 0x323c2c046cb8eba 0x1dac625888a9317 0x2bf6410886b0f7e) (w 0x217c40d87b31895 0x324240dc87f0eca 0x217e29082ad173a 0x17841de85050fc1)) (q (w 0x1d843b484530bc6 0x136426a84d30eb2 0x1f8640d84fd0a02 0x217c5ea83451315) (w 0x2bf425287e1173a 0xa2400081c90d96 0x1a7c0ca82ad053e 0x4144858f055a))))) (q (q (q (q (w 0x327c3be46cb8232 0x1a7c36587e18f1a 0x464144858f055a 0x35c469d458f8002) (w 0x221234fc5870e46 0x1fd2365c7211192 0x25ec280870b086e 0x165c4d0869f094a)) (q (w 0x243411782170ad2 0x10c41bc865f069e 0x63a34fc1c90322 0xe4240dc97b029e) (w 0xc44675885f955a 0x1df442387e91317 0x2bf655d876a955b 0x21ac3df87f90f1a))) (q (q (w 0x26262bc1c91042 0x2e4c13282630586 0x191c4bd8631071a 0x294c3a787610622) (w 0x13d625284f5094a 0xccc62b84a5133a 0x1a7c5c9caad0392 0x1a7e2c780010232)) (q (w 0x305e3be8191182d 0x322a62bc3251365 0xdcc66c4c8b86ee 0x20ec0e484fd0736) (w 0x1d7441e88170f46 0x7241cd8377012e 0x1d7440b87a31076 0xddc4ba439b812e)))) (q (q (q (w 0x305c1cd819492eb 0x408c8847094a 0x35f43c6439b8d3e 0xc1c46385ba982f) (w 0x305c25286cb0c62 0x85c2cb85790c06 0x197c2f98151045e 0x19741a8834f121a)) (q (w 0x7240c8843106f2 0x13f46ba818a8863 0x4e460bc4d90d97 0x34be3c6876b193f) (w 0x35c61b9889d0cb5 0xc026bac1390d95 0x131424a4c5798ae 0x360e27e818b1afb))) (q (q (w 0x12944ce8d87894a 0x14846458c5701c6 0x2a1c4cd865a9b17 0x361c0718301060e) (w 0x12946c5899d094a 0x1a7c1cd84311a5e 0xe6e00081190b1e 0x7240c88d730e29)) (q (w 0x197451b8a7c8863 0x5dc26885f30bf2 0x3c454584cb0bbe 0xab442a84530316) (w 0x1e9c42581c90512 0x24ec3af88391032 0xd9451b458f8efe 0x5dc1838391071a))))))) (q (q (q (q (q (q (w 0x38c0788a8b0602 0x163e2c7869f8316 0xfcc218875f1276 0x20643bf883910ae) (w 0x41cd884b0f4e 0x1d6a000c1190392 0x26ac38881911576 0x1e7c41488150fce)) (q (w 0xdb4569439b906a 0x1c440c8875b07e7 0x20dc26b839b1ae6 0x26ac3884431906a) (w 0x267621786b49337 0x209c412839b0ef5 0xe6e0e481190002 0x43bd8d730e21))) (q (q (w 0x29ea697c39b0392 0x20940c8875b0272 0x1e41274d878ef6 0x7ac11484f31386) (w 0x6e432f88bb0c1e 0x322c4ba87b90242 0x315c18089b706ee 0x312c41982ad1b0e)) (q (w 0xe6c69781910eb6 0x209c412877b0862 0x2054414882b0f3e 0x60e481190002) (w 0x4660d8822f1615 0xadc00682171665 0x48608c85ad0c2e 0x21721cdca67069d)))) (q (q (q (w 0x229c2c0443190d2 0xddc56a485d991e 0x299e2a081d49387 0x362256ac3771a31) (w 0x2efc15b4b0b8a42 0x85c2d1800d15ea 0x2b5429083530242 0x185407f87c08243)) (q (w 0x2b541a98b390452 0xdcc09040ff86ee 0x3fc58585970ee2 0x4861bb8c8681ff) (w 0x31e268cc3110719 0x263427e4d2f854e 0x150458f4d878c62 0x36260d182fe963f))) (q (q (w 0x33d26c5c00b001e 0x33d619489410206 0x1dc41568ad517a9 0x23ca56ac90506a2) (w 0xe961d283a709e6 0x26cc6c7c37715a9 0x12946c34d91864a 0x3826cac8871b27)) (q (w 0x1c4a061c0c30912 0x24e26cbc72509ae 0x30f43c744898912 0x1d9c1b68888987b) (w 0x366e02d81549b33 0x13fc6cc82611641 0x2c861c688bd0722 0x36663b381391085))))) (q (q (q (q (w 0x361255ac3711569 0x251c1264d858ee2 0x7fa6cec26912a6 0x1efc57e41ff809e) (w 0x26257ec82110d6 0x20ec36c4d9f843e 0xc7c18d8d9e8db3 0x367e4a9838f0496)) (q (w 0x13ca6d0c5a519b5 0x1854222c5d1088a 0x48459c85a504fe 0x229c6bf83569b47) (w 0x368e1bb8da29b4b 0x138627284e10d79 0x169409084850889 0x1e32090c27f1672))) (q (q (w 0xc0a222c7751a32 0x6e412744e596a6 0x22ec4db8b5383d6 0x367e1348d9e9b4f) (w 0x21226d4cc8b18ad 0x315a1f9c75d07e6 0x51c3654dab9922 0x1c3401288129b5b)) (q (w 0x1f8c3cc87fd100a 0x36c603f8d9c9b5f 0x1fc07c88990e19 0x1f8a4dfc1c9137e) (w 0x243c4df88b114ee 0x46d9c0210392 0x1026204878e9b6b 0x3ec174c2e919d9)))) (q (q (q (w 0x114c1498d5501e6 0xe0c18389c10f16 0xe3c1ac835b12a6 0x1c0c3bb82690812) (w 0x1de43c087830efa 0x36d43bf87750ede 0x401081c9032a 0x200455d87568707)) (q (w 0x1f8c3cc87fd100a 0x1d7407c89e08813 0x13645264db58fd2 0x10246da8dad028e) (w 0x230440144098392 0x10243f58a4d9072 0x18243c544098042 0x1e3c19f8aeb0526))) (q (q (w 0x337c1af84d91436 0x1dd43be874d0eee 0xe0c0c884090efe 0x184c23243838002) (w 0x337e130826b0f12 0x12945814db5871e 0x1c326dbc78d0f1e 0x36e63f18777137a)) (q (w 0x23046ddc3c90e25 0x1c2a470c8e101f2 0x23843f487751a1e 0x841c181c91b72) (w 0x294c3ab48e18002 0x36e607c8aad1132 0x1fa460bc147182d 0x36e43f587e30eaa)))))) (q (q (q (q (q (w 0xd7c68c4db98042 0x1d343c687750eee 0xe0c47081911b72 0x38c27243838002) (w 0x238619484e5831e 0x1c34134877700fe 0x36e600081c90706 0x2ffc6decd750ead)) (q (w 0x846e0c8011b7f 0x46dc81910eee 0x370e6cb8dac9b73 0x1c4a6e2c07f053a) (w 0x9a42724dc39b86 0xca40e48dc51b86 0x92419a85de9b8f 0x185c22980cb0372))) (q (q (w 0x197439083358be6 0x37261c783590bce 0x28bc666837d0ee1 0x19045df855d0aae) (w 0x333619489410c86 0x45c18082890685 0x9844498243199a 0x51c6d684d11b92)) (q (w 0xca40e4807f053a 0x33364a089c0822f 0x238413488b10e25 0x7240ca8dc7022e) (w 0x36e41c180010042 0xd8c1448b9a822f 0x252c6d6875d1092 0x27544788a2e86c7)))) (q (q (q (w 0x9841358b891086 0xd7c09b81630392 0xcd43b448e18eba 0xe3c1ac85e70cba) (w 0xa240fa8342866b 0x154c4ea8a2f0eca 0x98413587670886 0x36b426884d9066a)) (q (w 0xd8c19ac8e1028e 0x840e481170322 0x36e41c183290002 0x1e3c61e8b0e822f) (w 0x13fc1ac8b6891c3 0x2c3e21b838f1682 0x1e24232837d1529 0x25040ca8703161e))) (q (q (w 0x2c3e0b1874c952b 0x238466f8a950322 0x2d061be8c86952b 0x7246dc81171529) (w 0x195208bc3830652 0x17440c885871296 0x9ac13488530e2a 0xd841c78261171a)) (q (w 0x1fc2724a9590b2 0x2da6194871504d2 0x36842d18af5177d 0x2e3413588530ba2) (w 0x1d7c1af838f04c2 0x72454a8b690322 0x200c1c183291282 0x45c3bf8001022e))))) (q (q (q (q (w 0x1fc0ae8d9e822f 0x1e640e4870d032a 0x2a564008a19100a 0x129454a81911b7d) (w 0x401088111002 0x22c44244a95822e 0x3714134838f06c2 0xfcc4234b699b86)) (q (w 0x6446038dad07e7 0xc1c2724b9b96d2 0x134432e85f30c62 0x211c252835909fa) (w 0x1c8a14ec29d071e 0x1c5c4544c879a1e 0x10cc18f870f0e0a 0x129428086311192))) (q (q (w 0xd7432e85f3190e 0x1354268835906b6 0x34ea643cdad09a6 0x33b25e2c723178a) (w 0x6e438787050e2e 0x3dc07883031a1e 0x62c183831f01c6 0x17cc5e284a50c62)) (q (w 0xd6c643865d0cbe 0x36b4268838f06b2 0x28da14ec29d028e 0x90c0bb834106b6) (w 0x51c0c580f11162 0x1c3c38287170e26 0x2b0a14ec29d04d2 0x58c3ae4ac3877a)))) (q (q (q (w 0xe440bb8ac0978b 0x3c41ad835d1162 0x1dac560c18b071e 0x13643ac87610e9e) (w 0x2f165e281471b5a 0x165c42081f50681 0x210c1af81370ba2 0x9ac130875d1712)) (q (w 0x36e61c48340990f 0x1d942a081f50c66 0x1294221855319ca 0x36b426c876b0ece) (w 0x9841358c87028e 0x2e6c14e8191178a 0x401081c9152a 0x22c254ac1170706))) (q (q (w 0xd8454e83410486 0x23c434f4b9b828e 0x6443af835f0d3f 0x20e40a38d0f0e2a) (w 0x212c3d388191006 0x401081c9152a 0xe246c343838706 0x2cfc27248f186b2)) (q (w 0xc7c1ae81aa952b 0x254c1c786bb0636 0x6443818269086a 0xfe426c84d30e9a) (w 0x1e04252850109fa 0x1e343bb876f0ef2 0x401081c90efa 0xe0c3bf8383022e)))))))) (q (q (q (q (q (q (w 0x36845aa8cda8003 0x168c168865a822f 0x2efc6a38af5145e 0xca422181170c2e) (w 0xe0e54e8848822f 0xe440dc83070605 0x155c3214b3f849a 0x180c48681a896ab)) (q (w 0x1a9a6d0c2ad1946 0x3e43f446a78fda 0x7741244dbf904a 0xe440f582c50646) (w 0x1aac1c7835906a6 0x3dc3ca87e51422 0x2e8a6e1c13101f2 0x1fc0c6813104d2))) (q (q (w 0x1fc0c780f90f92 0x2e8c6ce87e69747 0x102c2e64ba380fe 0x1b542ab80ff097a) (w 0xdac22d87250e3e 0x7041c7866d0e36 0xbcc200830d0612 0x1b9c14481eb05de)) (q (w 0x28441a883530cca 0x18940c581310282 0x1c1438787190e26 0x1c4438580f90e2e) (w 0x72404080831746 0x1c946cb8a1a81ff 0x63a200c35906f2 0x1c2c07c840101fe)))) (q (q (q (w 0x3fe0e48ba30e22 0x1b5603f82691529 0xfd424e81410d69 0x1c664e686cb0786) (w 0x1c946cb8a451432 0x1c5c382870f0e26 0x197414488d88e3f 0x1b2c07184d10602)) (q (w 0x35aa46cc4530316 0x6241a885bb0512 0x20438f88d90262 0x1c7e38984530106) (w 0x4c41818b5306a5 0x1c7c0c7818d01c6 0xca44a28da10e42 0x3fc36a84010e22))) (q (q (w 0x36fc6dd40ff8392 0x28646ce88fc8803 0x367c3fc471f80fe 0xccc6d887ed0f2a) (w 0x1c7e38f807f02ba 0x286439283791b0d 0x1c2c39184a50622 0x1006200871f0e22)) (q (w 0x1c8a38fc1c90daa 0x286439283791a12 0x2364552851696a7 0x2d4c4a28da10e42) (w 0x129450c872506f2 0x1c7c38887130e46 0x3fe0e480ff0802 0x33a436581311445))))) (q (q (q (q (w 0x29dc3f44401980e 0x2a2c3aa451780fe 0x1fc28b89bd0e3f 0x1c0228bc0ff0392) (w 0x1c1438b870b1576 0x72428b87130e1e 0x145e07f8a7501fe 0x722382c9ab1069)) (q (w 0x2b4467e470f8daa 0x1c0238bc609120e 0x1c3c3888713193e 0x229a07fc0ff0a2e) (w 0x190a28bc34f1916 0x15e43e28af517ce 0x33442e6859b0b32 0x245c43d88830886))) (q (q (w 0x1dc2387c8711112 0x46648285170232 0x62c1248359116d 0x7041358723871e) (w 0x1c8c1c48cea916f 0x151c5dd49ab9436 0x26f60e089aa8a8f 0x217c0ee8ac7189d)) (q (w 0x1f44391836706d6 0x128c40b87a31076 0x72413585b3093a 0x1f4642487e90c4a) (w 0x190c13f832b191d 0x110c668855713aa 0x26f441f87d11086 0x21243f481c909fa)))) (q (q (q (w 0x2fc1218a80937b 0xccc0c587230d0a 0x704511c0810106 0x205c3f481c91b7e) (w 0x126253ac15d0f46 0x1a14060842f0d5e 0x20ec0ae818b09fe 0x323a357c8170f46)) (q (w 0x110c66888ab1a1a 0x29d441f86af1086 0x127424d89bd177e 0x20c04084fd0946) (w 0x36fc19981c900f2 0x50a357c7e914ee 0x288a0a1c49b09f2 0x70440b87a302ba))) (q (q (w 0x197a4dec18f0fd2 0xde408cc5e70232 0x1f4624d87d1177e 0x2bd22a3c5470315) (w 0x1f442a34a2380e2 0x57419980830102 0x7243f488170f46 0x7244de84d1031e)) (q (w 0x190c51181868fa3 0x323c1b8832b01b6 0x33442ab89d504fe 0x20fc3e888430886) (w 0x36fc35784d1137a 0x1c8a357c1c9107a 0x5044ce47d18382 0x127425186cb09fe)))))) (q (w 0x13f43f287950fda 0x26760408083116e 0x114c39185270bb5 0x19743fb85870be6) (w 0x1f743fd85e70cbe 0x267426884d7116e 0x293c18f04d6 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,11678261401),(1,5839020054),(2,14794586003383372562438),(5,125356406571143),(7,125356406571147),(8,125356406571155),(9,1094503917571121322),(16,1523798),(17,1121523314298642585),(18,2535548817784124703974014016831505),(24,133606435250206),(35,128107668996248),(41,247610677466957843638193053736),(46,96768768655499),(47,91816201084998),(67,163421989087055435124835434502),(76,2515266397298923014271456770277404),(77,5111783787708817815855055653175398),(97,1103480875222524053),(98,12483739734),(99,111612913737874),(100,6936818046012461760659),(101,8929061902373466046630),(126,83568655523888),(127,6899865994024838766623),(131,12215058583),(132,1099011912359174291),(139,5132066196709629907968973260071008),(140,76473745560069287322239156),(141,1058458625931321514),(143,2676388908366093767978904646179397409430421644),(144,76473450268048369198006417),(145,463901001410535438),(154,6936818046012461826194),(157,517972787932512298),(159,117570471193471488694116358),(161,75262421181789881689120816),(167,3288653839),(171,12483526811),(172,1121530462466408600),(176,1115162498626862568999740453831568170053509146),(177,3959816221),(178,122105197386627707174248482),(179,75264561468021021969104926),(187,122406174417886809864421391),(189,788225053955334286),(204,80273610948643),(208,111613115228333),(209,91819019944070),(210,94018043199622),(211,98416089710726),(212,124804368777350),(213,14905419600110310195234),(214,95117554827398),(215,99515601338502),(219,75264044963701552778240048),(222,103916131229862),(225,76473745650166568704188588),(227,8744810635517526139046),(228,1425454),(229,88859811120687052400967720),(234,8560117965864955469854),(235,126455515504774),(236,126456052375686),(239,127558852468871),(247,2170465435547780508135207559380998),(248,9335137998564903846064),(253,2028392006581302911773276692037642),(254,68727060521007),(255,10994736881380184383515),(261,138551150198940),(266,2028404384168196360188290884845583),(267,1053937981860438154),(268,1053944578930204810),(273,136351656902713),(274,282270278373146871828672757766),(291,56524071292988162274746382),(307,544997684566941737),(310,91812442529834),(311,842269349196734606),(313,3758432273),(321,594274089419844137426158207116),(322,23112771337633739634924607576520690869377530781727),(325,950361788171845811),(327,101167352037399),(328,6789226003698265874446),(330,134702322532448),(331,76169300342745599445246101),(332,14757656497436332810258),(333,282280554095039643588122443794),(334,5132063703297027512434514205204511),(336,828762948898177171),(338,563012083009724433),(340,517972787932479526),(345,837769598330101906),(346,1139543212648267893),(347,1089971177462849682),(348,1089973376486105234),(349,1139544311153205436),(355,122105972384090723415695394),(372,9135121240948064143176941967609172454280676917254),(394,13282196222757367849000),(410,23112771336272776401869965251462623027860959780895),(411,2250768520160596975638),(413,626472622208523650349258932401),(421,1089934887336951838),(433,623977397139744877342913683487),(447,508966138030718993),(449,138544505380912),(450,136355549880529),(461,8633923006042299809964),(466,16980418716),(472,1468229558448218118),(473,9187528014429429596364),(474,936859786657513607),(477,623997044324478273213512941740),(480,108807751488354105707266086),(484,25840603807761),(489,136903225057464),(495,136351656362032),(499,1486237360156401674),(500,1486246156249423882),(505,9298275991625619177562),(507,12416065583),(510,1058448728716075162),(512,343046001870940989506825864125183123185695),(516,837769597927260191),(517,9335115476167445512380),(536,133052987965554),(546,136351656149022),(554,2028466291749516060052333485178886),(557,108807751492857153095835688),(558,127005405601927),(559,819738700904062999),(562,1139547611097038878),(565,112434676557185976996626482),(568,563016480385097753),(576,684615869347332120),(580,134702188167317),(591,1085496717980688557),(596,85768349671446),(604,2434136767347830231678982132613144),(607,16644776141),(609,544997683829080120),(624,123314123386407213708361757),(626,6789226004248357232654),(634,344406965083643879147441298112217308586015),(635,133605831188693),(643,194620672491619),(644,270248416926547987),(645,16242262243),(647,15705358563),(648,16242229475),(649,130304208896135),(651,76473302874240315311947954),(659,338952311849334535464951681895001030385686),(663,132502963495017),(666,9335079424828491841675),(674,112434676561689027270869044),(675,1003653327783727448520716099849911584101056518),(677,1515697),(678,623978303834109601509538455583),(679,66526963793945),(680,4280162589091381600311),(681,1139543212648169648),(682,4611951761045194137642),(687,1117024664621465800),(688,136355549880550),(689,623997044361407791260415492276),(690,136355080093896),(691,136355549880520),(701,130305752514731),(710,563012082808397901),(711,12706000356039962532154781997672167637086149556569798026174490),(712,16711983320),(713,136904701657289),(714,1135043453593067613),(720,1121465033202303005),(725,1135039063399416012),(726,9335151511563211866284),(727,623997044324487282064988283088),(728,9298240006267967209642),(730,544992733610573877),(731,12416163869),(733,517963990832963606),(753,517963990832963654),(755,1139547611231649980),(763,28110883009826143105966107),(765,100065759379479),(769,133605830836370),(770,13724936101522781667380),(771,8892357585753643548848),(777,1139543208688459806),(782,76473708765689468830515373),(783,14564352155),(784,9298262511619103187123),(785,9298276039463032750258),(789,4464621021529240969264),(794,73148646198803254827434014),(797,131957033476281),(811,11878719513),(818,14351864145614343323654),(819,616567590478671111846506766396),(820,14499438098204019736582),(821,14647012050793696149510),(822,14315123789751604543522),(823,2312442300355490579888528234397714),(824,14942159955973048975366),(825,15089733908562725388294),(826,15089887040847405711394),(828,114362766442567),(831,66526963794007),(832,14832836705),(833,3186971),(834,1825580289944514897476308764278790),(835,6715317457154812338207),(836,9335115476167445512248),(837,14647165183078376472610),(838,14794739135668052885538),(839,3187043),(840,3187015),(841,846779546028261515),(842,76473745650164369412513973),(843,131947167154223),(845,8965964399367460831366),(846,3186987),(847,2040654313734053577951060571289890804929372186),(848,1121498024323154006),(849,20605488388510002600252167781001789506),(850,98409981984790),(851,3691695670703217920504174458716184),(855,2776697338670985882658007583464781409491279903),(857,80273610948675),(858,2028448957264014187361744988487686),(859,3252597),(860,14647165200672710262850),(861,14942313105852063088706),(862,15052993570294320398402),(863,1062978718233125037),(866,3187019),(868,32039338462675541940101126),(869,3579082731498988888090),(871,3187027),(872,96768768655375),(873,3318109),(874,100608468312081),(875,129206173704365),(876,307037240588872625725987373084),(877,80273610948709),(878,80273610948638),(879,126455918198886),(881,20106865613481460347955352698192519202),(886,131947435622447),(887,623978303797216113362186461231),(888,1089951383434608754),(889,1080944184179867760),(892,702641815480746012),(893,1116972981198831736),(894,1053922586415644778),(898,1116939990279249937),(899,10201538649),(900,4243161012903637934105),(903,343046001870936035328706492997220283793510),(907,76473745663651528794628242),(908,93545240256122486069810531977579304682433512785133574),(911,6715317454403549782030),(913,6899298482190559731734),(918,98967590469656),(919,101167351095335),(936,16644243545),(937,1139547609419415733),(952,125356406628524),(968,1139547609687883957),(969,8707921672960638042284),(971,563013731606028348),(973,837749804301860922),(974,409875398806200345),(976,12081004630),(978,80273610948698),(980,80273610948704),(981,134156727894228),(982,7822338331537795268742),(984,2454431560583041301546289728946210),(986,9298001285247925452954),(988,4949509652879197543757999110463644),(990,1085492868750647441),(992,75264524628591471362441389),(994,138550546104444),(995,136905372827849),(996,851283146125320246),(997,1139544858761240749),(999,1135041812513890484),(1000,56521082343987469023961110),(1001,9298280542513306992820),(1002,94015492808802),(1003,414381199000559645),(1004,684613670324084766),(1005,116009685147786),(1007,1062978718233125003),(1008,1116978476005122078),(1037,544965794099093526),(1070,1062978719977996460),(1071,391843957598117919),(1072,128654941454442),(1096,13429788191944845393964),(1097,131953073455153),(1098,125359158403281),(1099,1117019159009239136),(1100,50031738740758),(1101,136351925075990),(1102,134702725259445),(1103,102816283074587),(1104,837722313356206107),(1105,1094503917638443206),(1106,544999334170386520),(1107,125356406571179),(1108,2028448957264014187371642338213922),(1109,1121528814205984976),(1110,128656485195914),(1111,125358554357905),(1112,50031738740750),(1113,1058448728514674830),(1114,20605488386034727095325729329261183010),(1116,828762948495417479),(1117,1094478076094898346),(1118,7583760431),(1119,1080949679992873053),(1120,409875398806396959),(1121,1058439924568932382),(1122,828762948696744083),(1123,101167352135703),(1124,62128917250065),(1125,481917598943272974),(1126,623994626214584604382704558251),(1127,1094477525801844870),(1128,136355079839911),(1129,68723436617776),(1130,1135043461982617785),(1131,131957033582809),(1132,42040648915320698051077946962897788954),(1133,837771247731761298),(1134,139104596893867),(1135,1139543212648366288),(1136,1135044001805066270),(1137,1139547611231568050),(1138,1139543212648317130),(1139,1139513522008596634),(1140,80273610948694),(1141,707150362641645626),(1142,1134987379708313724),(1143,1040432131049119914),(1144,9334597490184164974641),(1145,16980418780),(1146,100065961238662),(1147,136351656362041),(1148,1040432131183337622),(1149,136345415245854),(1150,136351656386614),(1151,136351656443961),(1152,1121496924475826326),(1153,14315123807345938333762),(1154,16980418748),(1155,1139547611231617208),(1156,133606032556210),(1157,846779546229497995),(1158,103366643826827),(1159,6715263410660480245791),(1160,72846451542859436610936974),(1161,1139547611231699122),(1162,1094504467595583658),(1163,9298280537558256320614),(1164,1139547611231748312),(1165,1121524407836917846),(1166,1044962120432017583),(1167,1040432130981970062),(1168,1035891143059628115),(1169,1089997560506671187),(1170,138548934582331),(1171,8389001245),(1172,1089973374874959933),(1173,842269348726947979),(1174,614054529363309102598229131288),(1175,62128917250121),(1176,121508115734677),(1177,1053905541636317214),(1178,1089999759597133854),(1179,1053905541636317280),(1180,116560246309013),(1181,85768349671451),(1182,102816149790859),(1183,9150670557827942875312),(1184,16711983288),(1185,16644874457),(1186,842274297670213779),(1187,256735417947381774),(1188,1103483076057931942),(1189,16912711773),(1190,129206173802669),(1191,1135039063399211180),(1192,131955691233424),(1193,3758481425),(1194,68727262117917),(1195,68727262158877),(1196,623996742093045890855978008748),(1197,102816753819802),(1198,16616688732438838669006218255830958086),(1199,2028404384168011861222355525255174),(1200,75264524628591469214933137),(1201,1085466478122246230),(1202,455616342022563348727372857480),(1203,119306676412550),(1204,828762947891413043),(1205,8633913992245169733770),(1206,130307430187179),(1207,9150422825756194070571),(1208,3691380761),(1209,132506453704913),(1210,1139539910891774108),(1211,6272586602632224104499),(1212,129207784136843),(1213,8120623152),(1214,544997684231733304),(1215,1139543212648317098),(1216,2312442300960211771139970346336296),(1217,3959881757),(1218,1139531660124684344),(1219,1139544862318485724),(1220,517967838720778295),(1221,66526292402207),(1222,139100838338653),(1223,139104060407989),(1224,103915594293390),(1225,517946946456313882),(1226,9334899240155627520048),(1227,2515318406196258984415418460274722),(1228,1134992874514653275),(1229,648584872566644783),(1231,563012083009683516),(1232,131951059410991),(1233,563012083009585200),(1234,1026942225639637192),(1235,131953543487632),(1236,74962293209726508034818248),(1237,338952310693197570650634234587929091760150),(1238,9298280542513911234761),(1239,136903694680169),(1240,75264635363109006095352008),(1241,8412557571359268765846),(1242,9298280542513307254996),(1243,1094477526070509718),(1244,1094477526070542490),(1245,846779546028163211),(1247,460568707159069433920806445071),(1248,76473745663674069051441309),(1249,1139539910891774106),(1250,47830836396057),(1251,1094498968359362743),(1252,828762948898046099),(1253,563016481593032760),(1254,563003285842837578),(1255,8120664089),(1256,8389066781),(1257,8389599285),(1258,1121528813870252208),(1259,414381198463688735),(1260,132505111232617),(1261,1085481867526471705),(1262,8892375597952793968813),(1263,134702725243050),(1264,32437673631766),(1265,70427603630808318149271692),(1266,563003285842771994),(1267,1139547611231781084),(1268,1099011914909311159),(1269,522480784801194034),(1270,101167352135815),(1271,409860005039521823),(1272,9596821526),(1273,98410049232918),(1274,50029859676182),(1275,14563418192),(1276,391843957598208031),(1277,9187577559523492823249),(1278,47832447049754),(1279,14026547288),(1280,14831853648),(1281,53332421574685),(1282,8966176068551893532811),(1283,1515580),(1284,14831853656),(1285,1085497266327126161),(1286,563013732344275035),(1287,14315123789751940145186),(1288,122407096840658888262115334),(1289,68725987016733),(1290,131957033582792),(1291,55616491349509745386070151),(1292,68725987041368),(1293,1121465033202303036),(1294,8966176068551625236614),(1295,3959857177),(1296,1121530462130856089),(1298,10133692430),(1299,14563418204),(1300,85218325913682),(1301,8486439133692984148102),(1302,114905475416152),(1303,1035929081647349934),(1304,950360688727310483),(1305,1058442681200525451),(1306,53332488675353),(1307,14905419600110645796898),(1308,1121529913046130869),(1309,127008760971399),(1310,74962256293719262832951494),(1311,8670811983992216232071),(1312,1121530463808970968),(1313,102816485294234),(1314,68725987041360),(1315,53332555776029),(1316,1121529911972389045),(1317,8412557571359201681579),(1318,837722313087967263),(1319,1053925882802675799),(1320,9335110972568959090888),(1321,409875398537764893),(1322,133605831123122),(1323,100067639132214),(1324,123617129676623408259260450),(1325,626472924366164552817562976456),(1326,123615875086320927760302090),(1327,15089999657227509891106),(1328,1089954680358510679),(1329,616567590700032066020191707281),(1330,164715443065075300034506961113725666656290),(1331,6788874750418276245534),(1332,1450040),(1333,132506990542904),(1334,98967724851246),(1335,73448811145479500027363354),(1336,133605831155925),(1337,1450044),(1339,47832447049742),(1340,517964540790104090),(1341,10133692442),(1342,1548336),(1343,1139544860908806301),(1344,16624574905800796888358939),(1345,792729753094414482),(1346,101167351095319),(1347,1548344),(1348,134697892724818),(1349,50029859676174),(1350,563013732679901244),(1351,2535581007851665260734022372622370),(1352,792729752825897095),(1353,252561531298705554139634548742),(1354,6751724529600413442062),(1355,1085496718383251629),(1356,136903694680181),(1357,9187451394952519974969),(1358,8389091376),(1359,623978303834213170556468191261),(1360,1139543212648267957),(1361,71031845175179849388621963),(1363,1058449279075868826),(1364,1139536064882999453),(1365,9335115476166841434269),(1366,136351656394839),(1367,563013732679901276),(1368,626464157735231702525732356240),(1369,2271899778577775211286597128749090),(1370,1103484725190959258),(1371,136128068501560499635507426425661471055878),(1372,132506990485680),(1374,9150670557827942441133),(1375,132506990280849),(1376,164713282785596223213275227972963662028826),(1377,836881924263586380632608612425),(1378,103913513205807),(1380,62870636653085369849487502),(1381,8929066404872709161106),(1382,1085463729074946190),(1383,846779546028187787),(1384,14564352146),(1385,563016480385105980),(1386,76473708522465401803014298),(1387,1094477526137757862),(1388,2434178864865468816020628893401122),(1389,13282196222757367775281),(1390,136901546647657),(1391,14026547292),(1392,2150183021712667094620374800023562),(1393,1044962122311057582),(1394,73146875099735434166681735),(1395,136905573728345),(1396,136905572950073),(1397,1121530454144155708),(1398,1515568),(1399,132506923581645),(1400,1040432681274704047),(1401,8486322025257252274310),(1402,1121521666105114777),(1403,1121530462130839705),(1404,1121523862913589427),(1405,1139544860908757171),(1406,614065412020169063773396918303),(1407,8389091384),(1408,1139547610493149365),(1409,68725987016734),(1410,1139539913106481325),(1411,1139544860908806325),(1412,1139547609687875765),(1413,1094505014129746092),(1414,8929070911221921120426),(1415,85765866782750),(1416,842273746773524627),(1417,1121529912375042229),(1418,842273747780214938),(1419,10402127894),(1420,1139539913106366621),(1421,97318457401488),(1422,8117414157133615882380),(1423,132502963167313),(1424,76171034201539303273070639),(1425,8966176069101918019757),(1426,819735406262214710),(1427,139104597278893),(1428,9335137998015148269772),(1429,30238650351641),(1430,1121529913046163637),(1431,1094478076094898330),(1432,1121529911972421813),(1433,103366643761299),(1434,98410049232934),(1435,851282596369686674),(1436,1139544862318100653),(1437,623997044361407791260415492275),(1438,8966153550553824026798),(1439,824241198402494478),(1440,1139543211641249949),(1441,20771215838526198904225245767401553926),(1442,828762948562706567),(1443,1121515068766748853),(1444,9335174029561080512725),(1445,1085497266528559277),(1446,9187564044322335940742),(1447,112434676557185976996888658),(1448,9335174032309725266120),(1450,1121528813870317752),(1451,1085496716772614289),(1452,91812979466262),(1453,29319808820415980303015965),(1454,134702725243034),(1455,12027736551604970209352),(1456,819707914578288666),(1457,121509726724252),(1458,10402127886),(1459,828762948695744538),(1460,76167639734911862927908895),(1461,297140974714950986839901093940),(1462,1026942225639629000),(1463,846779546430840979),(1464,20771621605574722358532351492748804162),(1465,128656552321179),(1466,1121529913046376658),(1467,2312442299146564760276648107065361),(1468,1094477525197996179),(1469,4026982425),(1470,98416425255046),(1471,563012083009781808),(1472,16616688737389691836617105506075492358),(1473,1040432681274695830),(1474,68915413334124900717248646),(1475,1085495065357689003),(1476,114905005301807),(1477,139104060121269),(1478,114905407954991),(1479,56524071293040942121345055),(1480,1139544860371943580),(1481,626472620179120560475323768919),(1482,70730646769417284110114830),(1483,127555698098265),(1484,517946396499173414),(1485,562999985160183839),(1486,9335169527061300076717),(1487,76171182131347188388020378),(1488,68723436544017),(1490,55617339480852336189235242),(1491,1121528813870399654),(1492,1139531665762648237),(1493,76473745636656322262540441),(1494,522480785875066930),(1495,9335169526511208620205),(1496,1139547611231699156),(1497,9335174031210683580598),(1498,1139544861915439277),(1499,129207784546474),(1500,9187577560622870315190),(1501,396364601467789343),(1502,85770296361021),(1503,1139547609419391129),(1504,131953811898512),(1505,68723436568618),(1506,614065411171573782793828032543),(1507,102266662387770),(1508,1026919682899566764),(1509,846779546095444138),(1510,846779546095444141),(1511,96218677297287),(1512,12081004574),(1513,1121530463741853880),(1514,9335169527061367193780),(1515,824256600088977543),(1516,76171477315281164759933111),(1517,9298244509318241452204),(1518,102816283992218),(1519,136351858450599),(1520,8523143442064859005063),(1521,1067455927970799786),(1522,1094503917571063974),(1523,102816753819818),(1524,1053911039865626654),(1525,127008760971335),(1526,76473487157030168680571050),(1527,14832787602),(1528,6862977020473640075402),(1529,1085496714558021774),(1530,1139539913509134509),(1531,1139539913509036205),(1532,842269349196808334),(1533,31074436817972990872533333455412060190),(1534,833266548525547670),(1535,837755298839748666),(1536,1139543212648366256),(1537,9297978721614351261750),(1538,73146948904731627220058258),(1539,138548934877277),(1540,846779544618786955),(1541,1139547611231781052),(1542,8486321992267675230262),(1543,1058470170803527855),(1544,977328953398583327),(1545,96768768532615),(1546,103916399468574),(1547,3579078225698459213853),(1548,16711983256),(1549,1085496717980590253),(1550,6752197464743073595478),(1551,75263159357832243644145800),(1552,1103507265582104715),(1553,130303873360038),(1554,70729023428980979902275750),(1555,563016480385097815),(1556,544997684567400495),(1557,1085466478122246174),(1558,134705611301043),(1559,65289410570967669760229521),(1560,1139544860908757149),(1561,8966144564796388343986),(1562,1121528814205984944),(1563,53332421509149),(1564,6936818041062713122950),(1565,1139547610761617589),(1566,138544975421470),(1567,486447590205251631),(1568,1139544862318485692),(1569,9335174032310597877969),(1570,1103511113872875695),(1571,9187582055974079889589),(1572,65288783476248604570755208),(1573,2332724721747607905148502559416349),(1574,9335156008563756302517),(1576,517972787999858726),(1577,1139540460714074200),(1578,851281496925184150),(1579,68915671624574030218207382),(1580,73148498426727470214791335),(1581,16175112368),(1582,1135039055814598703),(1583,75264635363083714307678375),(1584,1094498966211616915),(1585,75264635363083714307678358),(1586,1117024664487215270),(1587,134156727894237),(1588,8892357563211104788625),(1589,138548934877272),(1590,1121523863249158325),(1591,96217066496030),(1592,9187523484988258820246),(1593,1134992876125298775),(1594,9150675058121249792105),(1595,96218677100604),(1596,136351522848888),(1597,133047350132758),(1598,1135040155125456982),(1599,1058449279075877039),(1600,85772310077578),(1601,128103306305670),(1602,1067447680156934282),(1603,76470313880132698025353247),(1604,522480785270988887),(1605,1139541010403442861),(1606,1135043461781430389),(1607,15235186860),(1608,1026923531660058796),(1609,8412526040113690525830),(1610,9298249016208954138736),(1611,914334090999971996),(1612,8523418193531992596622),(1613,563012083009683485),(1614,8412557571358597554330),(1615,436899197472727069),(1616,896317493198766215),(1617,1094477526137757831),(1618,8412557571909225906326),(1619,68915671629080378624761991),(1620,2292159898610742275262896285294626),(1621,1139547609755197624),(1622,5111783779548679231942298262708362),(1623,101167351849095),(1624,824254950485901447),(1625,851276548451647627),(1626,842270998262898835),(1627,842274297670353043),(1628,9298240006267967250602),(1629,1040432681274720431),(1630,9187573024584024989788),(1631,127001244287006),(1632,517946396499173398),(1633,1022419932166848682),(1634,1121521114201645228),(1635,1139513522210095258),(1636,846779546028318867),(1637,62128917282833),(1638,9335174031207529119901),(1639,85765866643483),(1640,9187564043226314096814),(1641,1139547611231748280),(1642,100065758928919),(1643,1089954680828477532),(1644,1026919682630975581),(1645,12081004640),(1646,16616688732437931716369072554770653190),(1647,1139547598211112990),(1648,6862891406993494630427),(1649,102264782405655),(1650,132506721845393),(1651,4026916881),(1653,391843957598109727),(1654,136123914136696357036982884273683326713862),(1655,1139544311555645621),(1656,94011465785382),(1657,7583793199),(1658,9187320822454532907143),(1659,117570471175457090184601610),(1660,14905496164052754554914),(1661,8892267495066646716570),(1662,1099011913835569335),(1663,52780517810198),(1664,6442934294),(1665,136351858401432),(1666,563012082338586641),(1667,623985859804967667872587481233),(1669,1067480117562171565),(1670,8744693534779314937998),(1671,409860004838105105),(1672,79170608947215),(1673,122408351372412926619615298),(1674,8744598960837414461610),(1675,13761780040724289822754),(1676,8120664119),(1677,810745251450986582),(1678,68725987057750),(1679,123315045737123898500644930),(1680,2434178864865948503441732438204450),(1681,828762947891437703),(1682,1040432681274515591),(1683,6863017558368784269427),(1684,127008761045127),(1685,136351656362044),(1686,130304678666394),(1687,9150679538085739724920),(1688,20771621583289988262575997213481435170),(1689,6899789433930282745942),(1690,37783396483989134968823856),(1691,56826413419408992062455894),(1692,56825417187140972093513867),(1693,9335169524304802873450),(1694,96768768655495),(1695,65288783485255803557019783),(1696,96768768688267),(1697,8633913992245169700999),(1698,481918149437308975),(1699,1121530463808970936),(1700,68725718564893),(1701,1085466478122491990),(1702,132506923409578),(1703,14563647574),(1704,122105972343531937617772578),(1705,9335174031210683621558),(1706,75259875414005870571700246),(1707,76473450448192904250106013),(1708,1040455770549117094),(1709,1121528813870096557),(1710,126456052375695),(1711,702630267856855070),(1712,1139545412208001110),(1713,517972787932577842),(1714,18777373921608059924081185396179214370),(1715,41875732650261048067467370422067798103),(1716,436899197137412125),(1718,41376014632534597574200718209625849943),(1719,76473745596113476967039129),(1720,1139540460647669941),(1721,842273738786594833),(1722,3579082731498988888093),(1723,73751411801025943633633433),(1724,752126978106179595),(1725,9187523509178923942041),(1726,3431504273660417630230),(1727,1026919682630975643),(1728,76168082578382217273860127),(1729,3579078226250094075926),(1730,1026923531458674842),(1731,9334899244553942532152),(1732,6789226075723257692294),(1733,68915560944110687875334290),(1734,1002758937318736161087940681743),(1735,76473708517959602951004314),(1736,5132063716899029799458981585035414),(1737,9334899244553942523960),(1738,626472622134502419797480497208),(1739,1134986277444886544),(1740,1080949679992332315),(1741,85772310036623),(1744,8965964399369474465938),(1745,76473745654644328801468561),(1746,8412557569709867106460),(1747,73449180359634182853746702),(1748,626469297145772157236692590742),(1749,8412557571358731739286),(1750,3579082731498989117471),(1751,623978001565707153314822152250),(1753,837769597927161887),(1754,1139547598949310494),(1755,1135043452049481758),(1756,265743717384929306),(1758,460560846300209164299276861471),(1759,100061598179351),(1760,6862891410293975891999),(1761,254561452827880561327970833788773190533143),(1763,41875732640354807559360160480197304351)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2076283 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1af43eec4a3125d 0x19cc36584d509a6 0x3dc07880810312 0x3e43f287950fda) (w 0x22dc6e1818c916f 0x1894086826b0a4e 0x24be1b888a68a4f 0xa24037835106ae)) (q (w 0x98417985910162 0x1c8c098849b085a 0x267636584fd09fe 0x21ba4dec27f1591) (w 0x28441a88a3706f2 0xc0cf8289057e 0x1c8c09882f319d6 0x267426b8a238316))) (q (q (w 0x267604180790382 0x4c453acab50c81 0x1fdc2dd86cb0936 0x2c243fd4aa5997a) (w 0xcac55284d109ae 0x110c4de8a57154b 0x149c03c899d0fea 0x2db4584499d831e)) (q (w 0x28641dc87fb0856 0x49424d84bd007a 0x295c19580db0252 0x1fbe22187ef137a) (w 0x174415e8d2d14ad 0x370c5088261146e 0x1e543f680f70c4a 0x3e43fa84430fca)))) (q (q (q (w 0x1e45928151031a 0x38c07c87f50fde 0x4342928527133a 0x33e428c8a0c8a4f) (w 0x1b9422d8ab706de 0x199433883090d5a 0x66c42f81bb0006 0x62c391838f0282)) (q (w 0x9ac04080830666 0x149c0ae86250d5b 0x77419146e58392 0x284445e86ab058a) (w 0x9ac0c58723071e 0x1b943ca87e50fdf 0x7240418625021a 0x33e428c864e8dcb))) (q (q (w 0x66c42f8a11156e 0x286c1b3836b1356 0x1466001818b09ae 0x26c2b4850b0a75) (w 0x26e387891710f6 0x250427e849b1add 0x60406b82b68e1f 0x333438784d11612)) (q (w 0xdbc1a8821b0136 0xc1c18486b106b2 0x53c42f8a11071e 0x146451181b90336) (w 0xccc0c581310006 0x724041852702ba 0x26f45528c8e8137 0x1fd43f8844319a2))))) (q (q (q (q (w 0x149c03c86e50136 0x26e0c781c90d5e 0x18344ef85790a15 0x26f4647832b1a8e) (w 0x1fd42218cd11156 0x3e43f88079116e 0x1a9a15bc1c90a4e 0x92c16281dd043e)) (q (w 0x1e541c78391049a 0x1fd422189d486df 0xadc1b7826104d6 0x149c04d80f90fe2) (w 0x1abc31281c9021a 0xade153839a8137 0x1b9c22d83090355 0x28440e081bb117a))) (q (q (w 0x9ac1c7818b0e46 0xc2418682e886df 0xdbc1c780ef117a 0x104c57a42e984d6) (w 0x2ad40c0817d0c82 0xdbe06d832b06e2 0x62c0d780e3142d 0xdbc098815302a2)) (q (w 0x26f43d0832b01b6 0x189417488310886 0x1e7c4158829102a 0x7240418079104a) (w 0x33ec3d044138fce 0x20c41b7844312c6 0x3d40c682e90262 0x20a440a8625031e)))) (q (q (q (w 0x104c412879f1056 0x26e0e4809b0fce 0x3e4391816519d5 0xc241b4866c85d3) (w 0x53c42f81bb071e 0x4cc0bb866505d2 0x3e404080830316 0x20ec3d188170eba)) (q (w 0x1c8c0e441338392 0x4e4356436981f2 0x9ac1b481c113fa 0xda607c86250392) (w 0x1d843a7817705d1 0x27f409c81410eb2 0x10043b644138392 0x323c1958d470c2e))) (q (q (w 0x110c66888ab1a1a 0x27f409c8d990ec6 0x4cc1b484130382 0x4ce03c81c90002) (w 0x4cc3f48c9f0ea9 0x404d8a770267 0x1c7c3f4436981fe 0x3fc04d813306d2)) (q (w 0x2d6c3ad41338002 0x4cc1b4c7e7104a 0x3fc0e480010136 0x211c25285468137) (w 0x57419987a3102e 0x1f44356413381f2 0x100613580f912f6 0x114c1a88d2f1115)))))) (q (q (q (q (q (w 0xec41c7849906b2 0xba4361814f0382 0x4c40a08a110ce6 0x20404180f90316) (w 0x26f43df886b1042 0x129425188870886 0xba60ae840100f2 0x3e40c585f709f9)) (q (w 0x20c040813305d2 0x4ce07c818f0392 0x115433980f10929 0x17cc31683c50d7a) (w 0x134426a84d30cba 0xde4174c4fd0a02 0x20c0408a190ff6 0x1f943ca87ed0392))) (q (q (w 0x51417444018fd2 0x104e0c780f7031a 0x100450c87fb06f2 0x1f943f488fd0ff2) (w 0x409987ed0f2a 0xbc2099c09b01fe 0xd9c1228a0f19ee 0x20426b8ad312f6)) (q (w 0x115640d82f08803 0x135427f83f50999 0x62467b89030a33 0x20425984af08aa) (w 0x2054414879f104a 0x100441b83791b0e 0x20943cf8829102a 0x28dc508818c8803)))) (q (q (q (w 0x135c569897b06ce 0xe342da80988a4f 0x9944188ce50a82 0xe44130826b04c6) (w 0x10040c780f50a4e 0x20943f3883511ee 0x4cc40a88290f3e 0x3fc19981c902ba)) (q (w 0x1bbc57e40f58136 0x4ce0e48aad1726 0x4cc3fc84f50ddd 0xda419981c9155a) (w 0x26e0e4809b01ea 0x13f447584d711d9 0x32b42b1849b03a6 0xc041818da1053e))) (q (q (w 0x62c1c780e306b2 0xca44a089450666 0x180a07ac1530262 0x4ce1568ca30352) (w 0x22241b4c4d70d95 0x4c407a826b1086 0x21241b5868c81eb 0x62c0018a111076)) (q (w 0xc8c07186a90d56 0x6e40cd81dd0606 0xd4c16281eb0492 0xb8c1c78359117a) (w 0xdd4647432384d6 0x368430183710803 0x1c6227ac945055a 0x135c5228a1908a6))))) (q (q (q (q (w 0x218c40e8889110a 0xc8e19188430f6e 0x110c07189bd1b55 0x250409880f50316) (w 0x24bc1a840f58652 0x110c4de8c91193a 0x189408680f50646 0x13d404080831282)) (q (w 0x2b207ac32900f2 0x4b40378af5087a 0x250401e810319ea 0x81c64e43238652) (w 0x54c1b781530f42 0x1e407a832311d2 0xca44a089450392 0xc8e047832281eb))) (q (q (w 0x6e412781eb1939 0x25040c780e30606 0x72407a8b650652 0x23ac46c86f081eb) (w 0x54c09883790666 0x25140a988e909eb 0x62446c45278652 0x1bc43d286f30fde)) (q (w 0x20c17186b30332 0xa0c2208aa88a8f 0x1ac10381830b6b 0xde41a981c90a8e) (w 0x26f43b8454780f2 0x1e42a385f78886 0xd4414f89410c4a 0x724086829106f2)))) (q (q (q (w 0xde4191835303d6 0x16d2148c329128a 0x22c10381830bee 0xa7c14888e900d6) (w 0xc8c293835106a6 0x251407a8379199a 0x2d9a07ac3291282 0x1b2c4244291855a)) (q (w 0x149e0988c071ace 0x143c44e85330c7d 0x180c0998a050f6a 0x1da22a3c2ad15ae) (w 0x36022dac8451aea 0x149c2a385b51ada 0x3d46038329128a 0x149e00080ff0136))) (q (q (w 0x149c3ad85a1106d 0x3fc04d80f5180e 0xa1446345278002 0x151e19484fd0316) (w 0x14042168d0d0505 0xe3c1ac81430cbe 0x13440e4826b0b66 0x22c09885470287)) (q (w 0xca44a2815500aa 0x22fc6d1800e8b43 0x151c2d084d11612 0x2514000813102aa) (w 0xd422d0c3291282 0xe3c27e8359050a 0x34b402b8c848b6b 0x1e41a9865f0286))))))) (q (q (q (q (q (q (w 0x9ac1c784e506b2 0x9ac2da84d10392 0x28ba0a1c3290392 0x13f422189d5050a) (w 0x151c2da8d9904c2 0x368c66c42858652 0xa1426888bf1612 0xca44a080010286)) (q (w 0x81c1a941438b42 0x1d6a2a3c377050b 0x20a43cf88251896 0x50c2d0c833102a) (w 0x251407a85270e2e 0x3fc0e480010652 0x74c5f040f58136 0x50e01e8103011e))) (q (q (w 0x2c8a293c1531a65 0x2c28785b586ea 0x14740d483250286 0x54c15686030266) (w 0x10b4056468d82a2 0x49424d816d0a02 0xda4476416d825a 0x22221b4c13111d6)) (q (w 0x10b42218b89148a 0xe4445e82610166 0xda401e816d060e 0x62c071818d00f2) (w 0x1bc05643698262 0x23c27f8dab085a 0x149c26b803d0206 0xda44158825106e)))) (q (q (q (w 0xda60a881530666 0xf4081808f02d9 0x365227ac15109ea 0x145c648861d117a) (w 0x13d4183832517aa 0x1a5a27ac379120a 0x5b40d8861d060e 0xf4081808f1b56)) (q (w 0xde448284f50a4e 0xd420b6c68d06d2 0x2c5415686230802 0xdd4037818286d3) (w 0x12fc06e8ca709e2 0x4b409283031286 0x69a200c03d0206 0xdd464e8351040e))) (q (q (w 0x3c3d244bf8366 0x31e42528a19107a 0x100425fc4bf0f8a 0x2ca200cb15128a) (w 0xf40478039083a 0xaac17a82f7097e 0xe441ac826106a2 0x2c542008307071a)) (q (w 0x1aec51b8d508803 0xdac25984af07f6 0x13f427f864f06ce 0x20dc63e84d70f2e) (w 0x20a43cf8825106a 0x5b41b48401102a 0xda41bc8ad486d3 0x5b60e4816d162a))))) (q (q (q (q (w 0xda6003800902a9 0x35fc64883731219 0x1b2c63988468803 0x22ea25fc5a1180e) (w 0xfca27ac307150e 0x4c414843f3980e 0x13d603084f48a2f 0x10ac2d0c0790319)) (q (w 0x23541d183f115be 0x75c67e850d0a6e 0x5540808b1101a2 0x12fc28b8bd909ea) (w 0xda409881c9180e 0x75c147818a89eb 0x343420e8441147a 0xddc285812117aa))) (q (q (w 0x4c420081b112ea 0xa4404583a506d2 0x13d4098894502aa 0x101403c8c98851f) (w 0x369c0eb89c7087a 0x40458880d109e6 0x322c30781550cbe 0x72415687b90a6a)) (q (w 0x35fc1bb897506d2 0x22fa148c3a5064a 0x2c421684ff117a 0x8ec15581550116) (w 0xa445ea833b1916 0x35fc4ba83770242 0xe941478307064a 0x3d40b681c909ea)))) (q (q (q (w 0x48600080ff0136 0x251437d8c7311d1 0x1e846398c78851f 0x49424189388523) (w 0xf408189ed025a 0x14dc56f842a8677 0x28141ab850f00ca 0x301c1568ad70c06)) (q (w 0xcec147808b128a 0x1d6c639876a851f 0xa3c25f83f30272 0xa446968b20851f) (w 0x301c1478307064a 0x26c07a816d0392 0xa3e090800101fe 0x1acc0cc86db1895))) (q (q (w 0x4cc37c87a50de2 0x3c6488cc68267 0xcec09981998a8e 0x5b41d281c9128a) (w 0xa463b88da48267 0xe9409983251b1e 0x3d40b68121051e 0x26e04d80ff0002)) (q (w 0xdd41a9822d02f9 0x3fe1ba828481eb 0x462090ca5f1a3d 0xddc6c241199612) (w 0x81c007413386e6 0x56a0b6c3291282 0x26f2142c0070012 0x3c0ad428f8886)))))) (q (q (q (q (q (w 0x26fc0c6433b8022 0x47a1d2c1c9121e 0x2bd421e80b11412 0x105a08fc06f0936) (w 0xea4063843d1a1a 0xfc06e80d71262 0x1bc08f812d0252 0xa3c4a0828511ea)) (q (w 0x250419d81310b42 0x3e450c87fa823f 0x4c4010818b1b7e 0x47c06d81290936) (w 0x4c41d2828511ea 0xd6411e43f38042 0x61a200c5ab071a 0x10044a684839402))) (q (q (w 0x1bc53480b1085a 0x2ac21e811d0803 0x31c0308a690162 0xa3c037830702b6) (w 0x10041158482823b 0x29a4058842d0836 0x2c2200c28f00de 0x100421e848394d2)) (q (w 0xcec037811d01ae 0xfcc1958307074a 0x20f208ec0210262 0xfce40388711736) (w 0x41f985a10239 0x476098809b0392 0x2bd401f8c470c81 0x51c6d74401983e)))) (q (q (q (w 0xe960e4890f074a 0x13c420280670359 0x8c40be818301ba 0x2b4058803d0452) (w 0x2e6c47644bf80de 0x22c04787a50f36 0x286c62e44bf897e 0x5f42688359071e)) (q (w 0x1bc25f80d702fe 0x13d6500817e89e7 0x13d428bc0dd0751 0x13cc2168441087a) (w 0x1f8a279c06f0366 0x8e40be44f5828e 0x9fc25f85d101ae 0x12fe03784f30886))) (q (q (w 0xc1c3e28aff178d 0x60425d84850c82 0x2e6c3d244f39a0e 0x1f145e3800b001e) (w 0x36b43cd453787e6 0x22c04784d10f4a 0x13ca2a3c2830306 0x12fc1c0853701ae)) (q (w 0x26c0108001074a 0x1c420044f38392 0x36c195817d0a6f 0x134429b817e8b43) (w 0xb7419580db15d6 0xfcc27985a106b2 0x840e48001074a 0x120a08ec11d0136))))) (q (q (q (q (w 0x30ba1d2c15b0116 0x2c742778aa915ea 0x1bc1be81b301ae 0x2aa42cf8a5a87e7) (w 0x29a4220843d047a 0x1bc1be81b3074a 0xc1c1f9815b00c2 0x23d46d981b1023e)) (q (w 0x5d432d411f850a 0x5d6291852111e6 0xdec20084ef0cb9 0x355a1d2c32b0c2e) (w 0xcec1be811f04fe 0x47e6d98175074a 0x4b4056802d0215 0x13bc5548af5007e))) (q (q (w 0x5d42a580b482eb 0x35c5548441007e 0xdf4037817d0306 0x185432040b58366) (w 0x110421e83a915ea 0x3e444c87a482eb 0x295c008800f0016 0xfce01083a5178e)) (q (w 0xfca19bc3370719 0x2d66d9811f016a 0x201c41e84d11b59 0x47401080b511e6) (w 0x61a05ac09b0002 0x1574321411d85ba 0x5fa08fcaf50752 0x200214bc183052e)))) (q (q (q (w 0x204c406870d1a0a 0x10409743f39b8e 0x2bd408f839f01ba 0x2c7406344839282) (w 0x16c51544f3882e 0x13cc5be84050a6f 0x2d341188a2f0606 0x169c2e687c11156)) (q (w 0xe741d1843b00e6 0xa1419489410906 0x13ce194848280e7 0x23122d3c28113a9) (w 0x169c51545ab819e 0x1cc279839d0876 0x16c063828507e6 0x1ce19485ab02b6))) (q (q (w 0x8c41e88517030d 0x4a21e8c0b10856 0x11041d480dd14f6 0x1214278444195ea) (w 0x190c320844107a2 0xf46194894115ea 0x134436583831001 0x2c46868261082e)) (q (w 0x11021c1c3d1087a 0xf464a08283087a 0x35342d7811d1a8d 0xfc06d84011456) (w 0xf4422180ad0676 0x15402d80730706 0x16ac0ad80c700c2 0x840008131050a)))))))) (q (q (q (q (q (q (q (w 0x2d419489410136 0x120c06e8d3e80ab 0xca44a08af5023e 0x31e03f8a9480e7) (w 0x1f041308dc70e1a 0x72403983a30876 0x4761f983291282 0xa5a08fc2810ba1)) (q (w 0x10ec08f8411082a 0x1ce1f9811d00e6 0x28ba08ec4bf0391 0xca44a080230ee2) (w 0x3742428180823f 0xe04320811f0752 0xca44a0840115ea 0x151c0d783808677))) (q (q (w 0xe021c1c2830116 0x404683830105a2 0x32bc1c1438181ae 0xb442d043838506) (w 0xe0c4558a2f0ee2 0x1c414b84110702 0x47419d83a3087a 0x84000805500e6)) (q (w 0x2d419489410136 0x28bc17d812c80ab 0x18541d4802307ba 0x250457a86430c82) (w 0x13bc5d440238652 0x8c065407186fa 0x6c41be8071199a 0x47c5a840238652)))) (q (q (q (w 0x250457a8bbf0c82 0xdec55840738652 0x1dc46c5411d81b6 0x441948941023f) (w 0x1cc277811d052f 0x47619489410046 0xca44a083a5052d 0x402a811d0046)) (q (w 0x362202ac0b50136 0x15420440b5834e 0x36f4400411d8136 0xa5e1948363180e) (w 0x1d5c19dc07f1515 0x1c021b1c70d1002 0x1c021c0c35f0daa 0xe046738713182e))) (q (q (w 0x37021c0c1c906c6 0xca40e48381066a 0x8402a811d052e 0x309c40840558136) (w 0x1fa208ec8131002 0x223a14bc7fb1736 0x257219aca9d12f6 0x2a04001883b0f46)) (q (w 0x2041228243028e 0x3e40c7818b0106 0xcd4122c26504c6 0x840e4811d052e) (w 0x1f8c4c58810852f 0x25ec0a38846866b 0x91607c82450316 0xd641c782430681))))) (q (q (q (q (w 0x3dc0c6808105d2 0x1fe43f481470316 0x1fb43ca87e511fa 0x840e48335048a) (w 0x1b3421c4245852e 0x135c6d642978d72 0xe06423888f05d3 0x208c42481471581)) (q (w 0xe0e54e87c310de 0x17d43678ac31a25 0xc6c316866d0356 0xe34280854109be) (w 0x210c1b08ce515a6 0x20ec3d188171092 0x90c6dc43a5894a 0x33942a088b10c66))) (q (q (w 0xe9450c81471112 0x984135826304ca 0x2da41c084a50706 0x6e4676411d823a) (w 0xc1c18d831f0606 0x20143fe87990722 0x3dc07181c9071e 0x20042528d8301e2)) (q (w 0xdec0bb84128703 0x13f415e8bff146e 0x110c2e885a5178e 0x9ac134880d0e1a) (w 0x360c078838104c2 0x20144008811094a 0x72408e87990ffa 0x9244b78d3a8703)))) (q (q (q (w 0x161c0f481dd0b7e 0xd6c1c8865f125a 0x7241c7835906ba 0x72408e82e3021a) (w 0xe0e4238dad09a2 0x3c41ad82151161 0x25bc0a3818b0682 0x221c22185d11a76)) (q (w 0x211c1c1826104d6 0xa74410886b0f7e 0x2d7a10ac1c9023a 0x296436c86c308d2) (w 0x140445a83f90866 0x1e8c41d84a509fa 0x191c17186e3102e 0xe0e40b87a31076))) (q (q (w 0x1b1c0fa83e70ae5 0x139434588410102 0x197c183831f0b2e 0xd741ad8391132e) (w 0xe3c26883f906b2 0x20ec32384fd0a02 0x5741c188430f46 0xe0e25281c9178a)) (q (w 0x11cc51b86d309d5 0xfe431686330592 0x33942a084fd0a02 0x9ac643884302ba) (w 0x20ec3d1838304c2 0x12940e4829d0c8e 0x343416a87708707 0xc1c32e865f0602)))))) (q (q (q (q (q (w 0x23cc1c7839106b2 0x90c4788340874b 0x10b44588079074a 0x360c28084d101c6) (w 0x12941c181471b5a 0x4741c0829d042a 0x91401081c90002 0x19c202ac09b00aa)) (q (w 0x3dc07883031af2 0x26e0c6818f01c6 0x5da08ec0f10315 0x5941c640bf817e) (w 0x167c1be8c0a82cb 0x70422d81aa842b 0x2a04429830d058a 0x7ac14485f705de))) (q (q (w 0xdbc1a983510dce 0x4c449d8a110e2a 0x62c03c807f0106 0x1e9c42581c9031e) (w 0xd6442b884d1032 0x1fac07c87eb1072 0x91602a88270002 0x54c14f816d06a5)) (q (w 0x251419187a9121a 0xd6442c8bbd0652 0x3fc035828282db 0x251419187a902a6) (w 0x13441d2429d8652 0x24ec0c584cb01c6 0x9ac1238079053a 0x5b408b817510a6)))) (q (q (q (w 0x21340008d730e2a 0x72402a83291072 0x25146d0885508a6 0x20e41ac82450652) (w 0x5b602a882710ae 0xe3c0418a1102c9 0x212c0e4818f0316 0x59607c88190f4e)) (q (w 0x209c3f5816d1072 0xdbc66d417580aa 0xc8c3d4815301fe 0x9161948945109a) (w 0x1d7c1948a9f16cd 0x33cc42942479276 0x2e3c1228247022e 0x209c42681c90002))) (q (q (w 0x15442b832902da 0x9ac4bd411782ea 0x23fc07c845482db 0x5d631280550fd6) (w 0x5d40e486d50e29 0x91602a8827022e 0x20c0bb8a110239 0x87c61481ca823b)) (q (w 0x47434c81ab044e 0xc1c18d831f09ca 0x72e171826b117a 0x17d442c861d19b5) (w 0x114c09a82890bbe 0x18944a28da110aa 0x34b210fc839104e 0xa3c2e8807916ca))))) (q (q (q (q (w 0xc1c1c88cdb04c2 0x35da10fc443043e 0x87c14f8325052a 0x212c1ac81cb10a6) (w 0x72441c88190f4e 0x47404d421f904e 0x994183831b0356 0x87c1c7838d04c6)) (q (w 0x20643d3884b0392 0x153204dc839104e 0x26c3af893b0b1e 0x441c8175048a) (w 0x20643d3884b0392 0x26e02a8827022e 0x45e0a981510f51 0x209c3f5809b1499))) (q (q (w 0x2e6c41c411d80aa 0x197414a8cda82eb 0x87e011807309de 0x72e13581cb071d) (w 0x4a409283db1551 0xc9414a80db0cba 0x72c429828f19b6 0x343c458871500f2)) (q (w 0x87c42b818b01c6 0x724000817510b2 0x213440c87a71096 0x200c41c8147104e) (w 0x72e08e80550136 0x180a10fc2c90ca1 0xd0a122c3010202 0x132a123c2490e5e)))) (q (q (q (w 0xa3e22985df131a 0xd7c41c8165104d 0x72c3af809b1006 0x1a7c3f5416580aa) (w 0x72c3af835f02ca 0x20643d3884b0392 0x200c41c8147104e 0xcfa0b2c0550136)) (q (w 0x336a0e5c18b150a 0x5d442c837d06f6 0x15404d88030392 0x1a7c0e4417582ca) (w 0x209c40c87a71096 0x1d7c1ac8839028e 0x200c0b2811d02ea 0x190202ac0550136))) (q (q (w 0x3cc0f7409b8c42 0xada08ec30d0612 0x5965318c2b04fe 0x18040798b430715) (w 0x5d6188863105de 0x1c0a0f7c0550ef9 0x1e043bc876f004a 0xbb407d811c804b)) (q (w 0x7ac1a7828905e6 0xd9c698411d8492 0x16244cf84330b7e 0x5943c442959346) (w 0x7040dd8785052a 0x1de43b78787023a 0x59631287830f02 0x3cc04286690cf5))))))) (q (q (q (q (q (q (w 0xd3c14482f301f6 0xa5612481eb0096 0x35520b2c03102c9 0x19f4144866b01e6) (w 0x134098808506a2 0x1e2c22989cd0996 0x6c0e0878502ca 0x1dcc0128097052a)) (q (w 0x30f43c787790ede 0x1ddc6db80550eea 0x2160f780550ef6 0x7ac2298a2906a5) (w 0x940b2824b0f16 0x1dd4091878509ae 0x5d2079c0550ee6 0x1e1c1a781f70512))) (q (q (w 0xc40f581bf0376 0x272c3c5824b049a 0x1e143c087790ede 0x1e3425283110246) (w 0x1dcc3bd877501e6 0x1e3c04281ef00aa 0x21602a877700aa 0x167c2bc8b0b069d)) (q (w 0x2efa079cc0b1766 0x13220b2cc3b1756 0x13442df85e10ad6 0x126408c878905d6) (w 0x14ec1d585410aae 0x1e2c28584530a7e 0x1e2208cc1b90f0e 0x18f452085410b7e)))) (q (q (q (w 0x179c2c3841115ea 0x1e1408c86091816 0x24143c3811d0382 0x229a08cc7810ef2) (w 0x3cc0b28b0d0412 0x3ce3bd89050232 0x3ce079897b0f19 0x196c32e857918cd)) (q (w 0x2f5416a865a8233 0x1540798772823b 0x1ddc02a877503de 0x59a042c055010a) (w 0x1b7402b817d0226 0x9240dc83030206 0x1d345fd835303d6 0x4d414482ad124e))) (q (q (w 0xca44a2877b0f1e 0x44e6db877a81e7 0x104432e40f381e6 0x2bd42ef85f30cb6) (w 0x24143be816708a6 0x4d4156878b0512 0x5963bd8329128a 0xab41cd8c8b18a5)) (q (w 0x13446d4865e82cf 0x241414784cb0512 0x9b4181417588a6 0x4c41a98d9103d6) (w 0x24142dd80e302ea 0x59c0bac78b0efa 0x1dec0b2878d094a 0x40c08086dc82cf))))) (q (q (q (q (w 0xab41098c570377 0x2f520dfc8bb1646 0x6fc0ba41ef9ae2 0x59c0b2878d094a) (w 0x1dcc07989050ef6 0x2143bb800100aa 0x2cd42f5408580aa 0x14ac2f98389126a)) (q (w 0x161c0e0864f0caa 0x17442a087850a1e 0x110c67284d713aa 0x9ac3c482610efa) (w 0x1e3c079c2690e06 0x14bc31941658eea 0x5943c68311094a 0x1c0c135878904c2))) (q (q (w 0x5963ba877b04d2 0x1e340b3c3111b25 0x1dd43bd816519be 0xcac57a8b4682eb) (w 0x15745e885990752 0x110c6728b570ba2 0x183432041f78f06 0x1664505426d8656)) (q (w 0xa5602a81f6851f 0x15242e98d1f1459 0x18cc33a87850a82 0x18c43c586010062) (w 0x99413182611396 0x1e243c087790ede 0x1e34252878f04d6 0xa763c683110063)))) (q (q (q (w 0x5d43ba877b052a 0x9ac3c482690e06 0xa5613080550ee6 0x154c2cb84470815) (w 0x1e243818175052a 0x9a413582610f06 0x5d602a8773010a 0xa5618884a50c65)) (q (w 0x102a15bc61915ed 0x30042a9859707aa 0x2c0c1948ae68647 0x161c32785f31b6e) (w 0x98461e84430ba2 0x1c0c13587890ef6 0x2141b7c78f04d2 0xe060ba80550ee6))) (q (q (w 0xe0e3c18c910735 0xe0c0df859703dd 0x1e0c3c48cdf0c26 0xe0413582610eee) (w 0x21402a877302ea 0x1df40fb8024810b 0x357c50d40258ef6 0xd6460a878f02eb)) (q (w 0x29f40b2829d00aa 0x1dcc3bd87770eea 0x1e820b2c08500aa 0x2c7c14a41bf86e2) (w 0x11120f7c4a509f6 0x1543b98a7d19be 0x5960b2808506b2 0x1e3c1ac837502e9)))))) (q (q (q (q (q (w 0x15460a808482eb 0x284c44e8ae683ef 0x1e3c0fb874d070e 0x2140b2832902ea) (w 0x44e02a811300aa 0xd643bd8db50fc1 0x1543b9811306f2 0x21602a8777010a)) (q (w 0x742968a67092d 0xc24336866501f6 0x92446981f3061a 0x1e043bc876f0246) (w 0x44e1b081c10a12 0x178406084530299 0x1e2c28382931326 0x19b4333868f0d06))) (q (q (w 0xc3418487850f0e 0x44c0f581f303ea 0x1e043b7855511a6 0x3ca089c3610eea) (w 0x3740c34025804a 0x286c4b0806f09a2 0x9ac13487890e06 0x2bfc183811304c2)) (q (w 0x1e0c19980210436 0x3760ae878f06c2 0x1dd42aa81ed0225 0x100414780f28227) (w 0x9a43c4870317a2 0x1e0c089826104d6 0x3ce3c7815d0eea 0x3cc0a6c32b17a1)))) (q (q (q (w 0xccc01080dd01e7 0x4c411d818281bb 0xd042e78bdb09a2 0x1e1c2a081ef03ea) (w 0x9ac01882950f12 0x1e3418888d304c2 0x1dd4199802101ba 0x111206ec78f06c2)) (q (w 0xd8406e8d5f1436 0xa4c1a540dd8f1e 0x2704320878b0be6 0xe420b2c78315ea) (w 0x1c40b2830719be 0x15443be41758eea 0x1e2c277865d0be6 0x5343c189c102ca))) (q (q (w 0x337c587877502ea 0xccc0b3802082cb 0x3740b2878d0eea 0x8400080550ee6) (w 0x1bca06ec0850666 0x596007800b0022 0x59e14984530bc1 0x20ec3d188171151)) (q (w 0x154470808482eb 0x1aec2198ab283df 0x13ec32a85ff07f6 0x1de43be8c3d0f2e) (w 0x1dbc3c081ab0f1e 0xc7c5d281f503da 0x129446983070636 0x1e341b7878f06c2))))) (q (q (q (q (w 0x1543b981ef03db 0x37404283330042 0x197430b8bd083df 0x2c3c011807309de) (w 0x2992011c33319be 0x17cc2c3862d04ce 0x1354269865d0cbe 0x1ce252867f09a2)) (q (w 0x7d42b984c7048d 0x165c3188787060e 0x197432f85f30b0e 0x1cc3c484fd09a2) (w 0x1e043bc876f0efa 0x1e341ad835d094a 0x18b2039c38f0046 0x14042f9842d13b2))) (q (q (w 0x1e2427e84d10cba 0x1294039826104d6 0x1543b980230f1a 0x21419980210002) (w 0x44a011c1ef01ba 0x1e22039c38b060e 0x8c4039826b004a 0xd64105815d01e6)) (q (w 0x1dd43c783330042 0x173c11c8bda804b 0x1504130826b0f12 0xc4414a88d30062) (w 0x843ba80250f1a 0x7b2012c78f0666 0x1543b9802511c2 0x21419980210002)))) (q (q (q (w 0x135c42040018046 0xc9462a40259106 0x8c66f8a7c8063 0x1ce02a87730002) (w 0x351461f85d71301 0x161c316863303ea 0x154c2e885410f0e 0x1c0c3c0844319ca)) (q (w 0x98c13482650f12 0x129453e826104d6 0xd6422282e30f1a 0x8402a877300e6) (w 0x401180850666 0x17ac06988da8003 0xa2c2f540238bd2 0x52c33840738bd2))) (q (q (w 0x37611c8580810b 0x602a80010efd 0x2faa02ac1490109 0x113c35a40858372) (w 0x5141f284ce81e7 0x52611488a68227 0x1c720a5c1c118a1 0x7b640587871a1e)) (q (w 0x17aa0f7c7710c05 0x1e3a0f9c2d105ba 0x47a0fbc8131162 0x4040d1411f8022) (w 0x82e18082ff13da 0x16b20f6c1ed1081 0x360a123c1b10c22 0x7ba133c4a701d2))))))))) (q (q (q (q (q (q (q (q (w 0x1e920f7c011191e 0xa2e008800f0016 0xa2a0b2c86502c9 0xc9c3a9428b907a) (w 0xa561f883b4851f 0xa763a584a7106d 0x37a168c1bd0195 0xd2e0be8183090e)) (q (w 0x1a8a1b7c7711225 0x7dc424438188e6 0x204c0a3884883ef 0x1c4c0a3870c8707) (w 0xe1e0c7818b00fe 0xe9640981f51105 0x10bc21984b10d79 0x3c0058c9287a3))) (q (q (w 0xfce3e585ac87cf 0x2002200c2d50571 0x10cc1c0440997fe 0x140427e88a5085e) (w 0x4e440043818a86 0x4044e444138eae 0x28bc62c80ca882b 0x21f464a8bac8873)) (q (w 0x10dc4d1443b910a 0x278444c875c887b 0x111e22b86848883 0x11563a284a71061) (w 0x116e38084370ecd 0x1ffa241ca4f105d 0x1d6a243c733094e 0x1ce225fc727094e)))) (q (q (q (w 0xf5c02144c7894e 0x2dca021c0ab0162 0x8ec64240b1880a 0x30e16f80c287af) (w 0x2dba0cdc19b19f1 0xb8c22f44df86e2 0x3fe0a980fe88bf 0x31c2272c5231841)) (q (w 0x316c49f44eb864e 0x7ee0ce81fa89df 0x1f02278c8170db1 0x6cc4b044f38366) (w 0x145e4a085628a13 0x355a297c9411675 0x316c1dd45478366 0x152662d86068777))) (q (q (w 0x151a284c27f0a11 0x10ec43a454786fa 0x8a410b443b910e 0x15562c488508a9b) (w 0x27822b1c3c90e19 0xcec3b6456b81d2 0xcee3c787251092 0x69a2c7c0031029)) (q (w 0x1294401459f8556 0x1414c45a18ffe 0xa664ac84ee800b 0x1d043b1856b0f09) (w 0x20da277c82d1012 0x365a2d3c859094a 0x309412b45ab886e 0x31e42528cda8b5f))))) (q (q (q (q (w 0x123c29445d78f42 0x1dfc46487028bef 0x20c425288528bff 0x16844084601910e) (w 0x17e62fc87b08c0f 0x1dda2b1c5630eed 0x9441a7436386c6 0x184e10088a684a3)) (q (w 0x22f230ec0891465 0x1ac0c946678642 0x19e2035c0b3015e 0xaac0d2466b885a) (w 0x180a338c35306a2 0x6440924679855a 0x2aa4330467b81ae 0x151668b85448cfb))) (q (q (w 0x19c2341c19102f9 0x259c092468586f2 0xfc056468d8252 0x119c15f8ca8807f) (w 0x13f428c833f0866 0x4f461b8d69071a 0x4f61af84d902c6 0x61210fc21f0719)) (q (w 0x114c6b1469785a6 0x9ce18f82728d33 0xc0234fc1970301 0x26ec33846a3864a) (w 0x34e0698a308ce3 0xae4353c2d515f5 0x1aae0678c608d53 0x25aa079c45701e5)))) (q (q (q (w 0x74c51d4457805a 0x1abe0e68d428d5b 0x2f9a309c61304bd 0x14842e646b1842e) (w 0x9ac2df46b38a3e 0x117e22f85fa8d73 0x20bc4188c9b106d 0x27ec33145fb8eb6)) (q (w 0x11e424285ee8d87 0x1b1e1068af28bdf 0x49c09682d901c1 0x1b2e0e385d081c3) (w 0x2902366c1470995 0x70412746cf8c1a 0x1b4e54d838c849f 0x1e2236ac5911361))) (q (q (w 0x155442946d997d2 0x1b6e13e825c8aab 0x2d8a371c5971571 0x88c1c846e5873a) (w 0xa9c10087708ddf 0x1a6e567869a8df3 0x1be61a986f906a1 0x692387c1d11521)) (q (w 0x22ec597806102a2 0x5440d2834e8e2f 0x1a6e567869b119e 0x3a2aac55510b1) (w 0xd645e5471981fe 0x33c238fc38d04c2 0x1c7c1c8472384c2 0xdbe647836e8e3f)))))) (q (q (q (q (q (w 0x98403c81b904b1 0x9661c8818f05e2 0x26cc6488be70601 0x1cbe0168cb08e4b) (w 0x133a3a7ccb30d25 0xc043fb47538262 0x335422f87748eb3 0x1dce01b8ca088bf)) (q (w 0x1ec612b8d5d04b5 0x1ed60c5889919c1 0x1ee61078c970b09 0xc1c1308af10391) (w 0x1f061c78cf3071a 0x1f2e19389490c81 0x1f46057806f0325 0x10bc27f83ff0b81))) (q (q (w 0x1fbe4d785be87ff 0x1ffe003800d0209 0x5f419382df02b1 0x1ad20c1c34b0306) (w 0x1ad216fc4690182 0x2e021a5c475016e 0x2e4027801f03ba 0x63c0c6824d0496)) (q (w 0x297c10f401f858a 0x2d2a05ccd1f0cea 0x1f44059421f8b4a 0x92e30a8a408167) (w 0x11d6455823513a9 0xe3a345c31d0d15 0x62a00fc391003e 0x2de072810f016e)))) (q (q (q (w 0x5bc09388950159 0x5cc05640e582e6 0x1f46206858282e7 0x10c2403c3610681) (w 0x2864422481b864a 0x21c6133874690bf 0x220e42a80011066 0x29842528bbf1115)) (q (w 0x297a454c8550936 0x76e1c8838d03b6 0x9ba45ac1cd1165 0x24c0d348b78112) (w 0xaac65a48bf979e 0x73415581a2918b 0x14fa0d1c3030602 0x21424c48c7839e))) (q (q (w 0x114c267408585e6 0x190416b865c91a7 0x2e2c32048d58c2e 0x11943c648d98c2e) (w 0x8458487a091b7 0x3c0058b8491c3 0x2b32478cbf311d7 0x229a47ac27b170e)) (q (w 0x2f9c586490d8656 0x24b631b865a921f 0x32a497c2931019 0x164c3d640cb8c6e) (w 0x44007800b0b46 0x25cc23a88ab191e 0x290412585230c2e 0x174c2a586428497))))) (q (q (q (q (w 0x15c412083908f5b 0xc1c5e48a6d0a56 0x185421886410a0a 0x218436f83a91226) (w 0x165c2e38c8f0ee2 0x1acc2c385a50b46 0x9063d6855d0a82 0x14ac2ee82e50721)) (q (w 0x19042f980b514ae 0x244c21885050a82 0x25fc00586fd0ee2 0x3c00888a7191e) (w 0x1eb436f8aed0d66 0x1bf612085d104c2 0xd541b188cb03d9 0xae41f6806700f2))) (q (q (w 0x105c554853706a6 0x302c30a83a907da 0x7b6576864080cf 0x8cc13f826100ce) (w 0x14444bf827b0392 0x6b42e882291816 0x157412086fd043e 0x196a033c6b30f5a)) (q (w 0x75c5998c0b0196 0x202409187e28197 0x10145154355972a 0x196c32f86150752) (w 0x1574359835500f2 0x19c06581c904c2 0x14444bf827b0f5a 0x1bf4114821f1816)))) (q (q (q (w 0x32c5f682410ba2 0x9ec11487ad00ce 0x1bf410f8c0b0ba2 0x24d429440678482) (w 0xeac22f84ef070e 0xea4202842b0002 0x196c32f86151552 0x1e40e48c0b0d66)) (q (w 0x15040e48b0d06aa 0x9fc13087ad0aba 0x8a4288897f04f6 0x1bf410f8c0b0ba2) (w 0x24b44f640cb8482 0x2aa41b44355843e 0xd5415c83530cbe 0x302c03380090196))) (q (q (w 0x174437e821f0452 0x1eb42ae86b30482 0x241b48c0480cf 0x119422f89f08197) (w 0x32c0ec839b04ba 0x171c5c8850f0bde 0x2c2461d8aa90b2e 0x6c43d6855d0d66)) (q (w 0xc9c16b82cf177e 0x32e03386170c82 0x333c0d7806b0e19 0x62c06a807900fe) (w 0x11e40e48157031e 0x119422f81071552 0x76464188d50d96 0xb641678bbf0362))))))) (q (q (q (q (q (q (w 0x19c30b8641064e 0x15742d183a90b8e 0x32c2cb86b30f5a 0x278c667856280d7) (w 0x7240c980770316 0x1ec4232845f1552 0x1eb42ae86b311aa 0x185c3208327177e)) (q (w 0x19c0d880cb0432 0x165c2e3806b000e 0x1eb403388d90b46 0xc1c34440678496) (w 0x25cc30a864113f6 0x1d7a035c43f0b22 0x1b0a03bc8031306 0x10fc4b98aa90c2a))) (q (q (w 0x35627f84a88197 0x55e22087b51001 0x310a035c06b00cd 0x9ec5e6421f8a46) (w 0x92e5f386408483 0xe4216cc3ad0a51 0x137453743558c56 0x5ee102817a86c7)) (q (w 0xe6e1c6889f1389 0x372202c1410cc9 0x34440c640dd840a 0x2a5c3d044178ef6) (w 0x83c6a582570a66 0x18e416d832e8883 0x6fe1ba81be8953 0x256c0c086811891)))) (q (q (q (w 0x2c5c06d80c5037e 0x6443bd8827007a 0x38c062826f0f42 0x13bc2938c3889df) (w 0x18c2277c0c5037e 0x20d456885ed18fa 0xb3c19580e50cba 0x126c183895b0952)) (q (w 0x2401e8127024a 0x1e8406d84ef1a6e 0x6444158acf04de 0x25ea072c0c5037e) (w 0x39400044a984c2 0x1e4512877a81cb 0x289c09344ef81ca 0x6040be84d10142))) (q (q (w 0x3140df88270322 0x149a0c0c4ef01ca 0x13be07280c5011e 0x35c0478c0911d1) (w 0x6fc07284ef0302 0xb5c63640e5818a 0x20dc1bb8c0a8303 0x1cda277c5870b12)) (q (w 0x126c4ff452981ca 0x158e61d87a08a6f 0x161c2c484ef106e 0x17be00084c089df) (w 0xcb2315cd5b0481 0x1f541a7468195ea 0x20bc2778503054e 0x1a260628b2d0a1a))))) (q (q (q (q (w 0x72413087d504ad 0x6042998cf3071e 0x20bc277868906b2 0x31459685030a1a) (w 0xc242748ad88d13 0x9d44e885fb0ca2 0xddc3ad8837071e 0x1e840df84ef0436)) (q (w 0x16cc2ea879f1052 0x13a641783590c4a 0x354c10780dd0b61 0x3143f384e90a1a) (w 0x1f3206ec6890b66 0x3761ac80dd19e6 0x2b8c009860b0765 0x4e28682091772))) (q (q (w 0x19d42df86e90629 0x33cc1c88367061a 0x56218ac26b1346 0x20ac1b3c90715ea) (w 0x1a040f643b38c12 0x179c60584110766 0x13bc18a88370c12 0x1f341358013105e)) (q (w 0x1f9c3cf8829018a 0x37431285251056 0x4e34487a10436 0x20dc4d18437104d) (w 0x24540f6cc0b105e 0x98413c82350e22 0x1be466482011506 0x1a2406e87a10026)))) (q (q (q (w 0x34aa009c0c51056 0xc5600980dd86b2 0x1c443ad870f0d35 0x9ac13b89d10392) (w 0x98400980c511ee 0x4c41a897b062a 0xa4218ac8370fce 0x1c44123820101ca)) (q (w 0xe3413b83590e3e 0x20ac3f3800112f6 0x16cc18a8835018a 0x130a18ac01311ee) (w 0x23dc41a88270ea2 0x118218ac3150026 0x17c452a83b381a2 0x7ce15381f306a2))) (q (q (w 0x4c41a816d0fcd 0x8d463f40138f9a 0x24543d0816d8472 0x14340f98013041e) (w 0x1c7a009c0c5062a 0x7cc3d0820111ee 0x16040f64315818a 0x8c468d82350e22)) (q (w 0x80418a87b104c2 0x4c06281f30f42 0x20dc682882683db 0x1c446168825176a) (w 0x83c1188279069e 0xd3a18ac0c50a1e 0x31410782a714fa 0x13a418a87a089d3)))))) (q (q (q (q (q (w 0x4c0f6850f04c2 0x7b4287820f0f62 0x13fa0f6c013018a 0xc3c294431587a2) (w 0x1f9c49383910eb6 0x1f9c00080fc87a3 0x1c7a07ec7cd04d6 0x7b441944e9841e)) (q (w 0x277c3d041ed81fa 0x14cc32144ef8c82 0x95c3d885298b02 0x6c458682310472) (w 0x31407e820f09de 0x1fba277c8f7060e 0x19042f986510712 0xc1c277882f0b12))) (q (q (w 0x7b42ea883711ee 0x1d6a277c8371a9e 0x232438880e5148e 0x17c624d882709fa) (w 0x209426581390ef5 0x10cc21784b908ce 0x209c52384ff09fa 0xc4418788151052)) (q (w 0x209a25cc75b0fce 0xe3c04c822706fe 0x574072871104ee 0x1cdc27786470972) (w 0x20a4187830d0612 0x31419987e70f3e 0x26416082ec844f 0xe341c8822104ea)))) (q (q (q (w 0xccc3cf882902ba 0x114435d415d8c8e 0x146427f84cb0866 0x4c4412882709b2) (w 0x6ac176828906a2 0xd64110836504ea 0x1e7c414838d0722 0x89c0ae875b102a)) (q (w 0x57606287e703da 0x117a0f6c1d1179d 0x1d6c38882f101ca 0x20dc1c889d104ee) (w 0x5763f3822702ba 0x1d6c41b84e70bf5 0xdfe1b987a0844f 0x394413822706ee))) (q (q (w 0xc3c13b87370e22 0x3141ac838d071e 0x11462b485b30fce 0x2c3425cc2010f41) (w 0x70a277c0c501fa 0x15a427781c38362 0x42423044ef8b66 0x182428785e91692)) (q (w 0x16cc2f884ef0026 0x13fa009c0c50ad2 0x19d435d84e1085e 0x12bc25983650356) (w 0x130c1c6827504e2 0x20a441a88f712f6 0x12be3f388150f3e 0x140218ac31509f9))))) (q (q (q (q (w 0x1384259c433096a 0x9c41b28675062a 0xc3c4b8838d04ea 0x20a425780130e6e) (w 0x11443f388150f3e 0xb0422f82ee8027 0xe3413a82710132 0x39439b830f12e2)) (q (w 0x1e7c41480130eb6 0x191c06283330fce 0x10dc4ca8cca8027 0x4c388809984ee) (w 0x12cc05c401388a2 0x76c13a8271062a 0x39439b830f12e2 0x89c2c482a50e22))) (q (q (w 0x1e7c4148013106e 0x5742d987e7102a 0xe42009c8270ad2 0x95c130877b128e) (w 0x6e44598079041e 0x3f40ae8013105e 0x196a009c7e7018a 0x1f9a05cc37313be)) (q (w 0x83c4bf40fd92f6 0x234420e85d282bb 0x96c1a4813283b7 0x89e2e284210816) (w 0x10ac1b982531795 0x168c2d283f10f42 0x14e42ac82270ba2 0x5744158d5903b6)))) (q (q (q (w 0x3140098831127a 0x76e07e82610c4a 0x7ac2b8858703e1 0x14141c6871f06b2) (w 0x98447b81db105a 0x20cc415862501fa 0x4c418815d105e 0x161c2b140fd818a)) (q (w 0x76e0f582010ae2 0x7c639b8af50c89 0x76e06281db0f61 0xc3c2d185c703e1) (w 0xe4430b8c3b060e 0x14140ed82611a96 0x20ac3f380c5105a 0x76e0098831105e))) (q (q (w 0xcac1e7847f0981 0x1e8430b863f1482 0x155c315853911c2 0x57407e883503b6) (w 0x4c41880c51066 0x6c432b8bda81fb 0x80420f825a83b7 0x14e46a587a113aa)) (q (w 0x1cda0f8c8350aae 0x18fc0f8832b03b6 0x7c20edc8350aae 0x9441dd41f185b6) (w 0x1f3c0d882dd05aa 0x3140ed81f116aa 0x155c29d80fd0fce 0x76e0098831106a)))))))) (q (q (q (q (q (w 0x1e845f389df1a8d 0x20d40ed8c1b041e 0x76e06280131062 0x15040f8c8f70c5d) (w 0x108c29c42278c4a 0x89c062820f0b0a 0x173c68a8bda84a3 0x9c625487e684a7)) (q (w 0x14e20f8c62503e1 0x7c42a085d3083e 0x12a4009883104b6 0x23dc4e842758fce) (w 0x89c5ed42a58c4a 0x9d41008271044f 0x3140ed8c7d04a2 0x76e07e80131062))) (q (q (w 0x3141078201044d 0x12a43d880131062 0x89e0ed80fd0fce 0x277c2e381b70c89) (w 0x20ac5db858117ce 0xf020dbcd4b04c2 0x297c2ee86e905ca 0x14141c8838f061a)) (q (w 0x20b43cf8829105e 0x94410781b684a3 0x9d641a883104c2 0x53c175818f0ef5) (w 0x14142a0852b0bba 0x8044178bdb04a2 0x1f9c13a87b1041e 0x4c41880c51066)))) (q (q (q (w 0x76c41680fd106e 0x13fc4134227844e 0x161c32485d1085a 0x83c41785050ae2) (w 0x20c406287b103d6 0x94641b882d0026 0x14141c7864b0ae1 0x20b40f5820f105e)) (q (w 0x15bc029857084eb 0xe441c7830d0c96 0x9d40db882f0a0a 0x17f441a825104c2) (w 0x76c41682270bea 0x1f9c41480fd106e 0x4c41880c50666 0x20d2029c23f1066))) (q (q (w 0x352432940fd84e2 0x2f2c1ac81bf0eb6 0x20d441b8c7d01fa 0x11045f389df1a8e) (w 0x83c00988310a22 0x3f606280530a16 0x83c07e85970171 0x14c28585110882)) (q (w 0x14e0098831018a 0x31405c8bed0f41 0x4c418850b0b2e 0x1ef414086e28173) (w 0x185c47b8a6b0816 0x197c242882b0f42 0x4c41885970cb6 0x14c06287a106e6))))) (q (q (q (q (w 0x142c06280b90412 0x3f609884168173 0x161c32a8d1d104d 0x2d520dbc359106e) (w 0xa020edcd470f9e 0x20d461a8d5b12c6 0x14441ac81b71a32 0x396072899a836f)) (q (w 0x14c3e686310e0e 0x2e463e87e70622 0x20dc41389570eb6 0x312113c0b918fa) (w 0xa0461a4251961a 0x142c12882090af2 0x3143f38053036e 0x144405c8227106a))) (q (q (w 0x2c32128c0131062 0x9444b18c350af2 0x2e40db850b0a22 0x1f9c009883100a6) (w 0x6de1138835018a 0xeec0c08579121d 0x4c4188557186a 0x2e4062850b0a22)) (q (w 0x14c0db81b10502 0x1f343f387110e0a 0x89c41a418180a6 0x2e41e88836844f) (w 0x27dc52041818302 0xeec21682db104e 0x155c0c082610ba6 0x2e40db81b1044e)))) (q (q (q (w 0x2e600988310a22 0x1d6c1bc80cb0e09 0x20ac26b84d9106e 0x126c41384430e22) (w 0x31427f8501104a 0x10b402987cd0fce 0x32e0098831104e 0xa020c0cc7d03e1)) (q (w 0x173411a805307a2 0x4c41885d304c2 0x1cda0dbc8370196 0x20d4187806715ea) (w 0x6dc2d1897b0722 0x9842e6882b0fce 0x32c00988310ba6 0x1d6c625877a836f))) (q (q (w 0x209432e8aa9104e 0x16943d083730c36 0x20ac40a879f1052 0x29ac0c087cd1066) (w 0x32c02980c511ee 0x155c41a85590a82 0x7c60098831036e 0x23dc53585a30301)) (w 0x155c41a81f10752 0x4c418882b0ab2 0x6060db85410196 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1425561),(1,5839020054),(2,1338782651207984607975840436797446),(5,125356406571143),(7,125356406571147),(8,125356406571155),(9,12214739030),(15,30225580676782081947459598),(16,1523798),(17,9003105606937009922230),(18,1135035756072149085),(24,851280947034923158),(31,62871558931738411075223692),(33,53198639705774138227523718),(35,128107668996248),(41,133053122207830),(42,122407096840672632358789126),(46,96768768655499),(47,91816201084998),(51,1139547611097399504),(53,139104932995288),(56,139101979648157),(57,9003105606937009897652),(59,102265051152440),(66,69823804402924402805981206),(67,163421989087055435124835434502),(76,1139514067401842705),(77,623997043402050974995499638963),(88,128657693171867),(89,62870636653080970997645448),(90,828762946549137542),(91,396347555614760979),(92,133056142164054),(95,1002751380978961247444312219663),(97,134700644655253),(98,12483739734),(99,824185123242237969),(100,6936818046012461760659),(101,133054934204502),(105,116010826260627),(106,702612124773638166),(110,136352126910550),(112,534854175943384603354314457224),(114,55011917759222041461317679),(121,19109680895795185690677187267669344262),(122,6899861494274374975636),(126,85221815533615),(127,102815948316811),(131,12215058583),(132,1099011912359174291),(137,481935193410887691),(139,842259452384034912),(140,9335151513212546416811),(141,1058458625931321514),(142,9335169527061367193779),(143,1026921882392625324),(144,2535548817784198423396314847182882),(145,463901001410535438),(153,1139536062735409306),(154,6936818046012461826194),(157,517972787932512298),(158,279804675603064522010156875805),(159,117570471193471488694116358),(161,1040432129505370247),(164,125356406612139),(165,4243233079294842822703),(166,1121498023584800798),(167,3288653839),(171,102265050619926),(172,1121530462466408600),(174,9335137998015013806255),(176,1115162498626862568999740453831568170053509146),(177,3959816221),(178,131953476337776),(179,4243192539750297198647),(182,1067482316853862573),(185,547232367410423296172934414472),(186,27203930336646697224339496),(187,122406174417886809864421391),(189,1058442131310518414),(192,133056410599510),(193,5050785512078297151168913534501004),(204,9335079424828692971659),(205,1819518574713471015),(208,111613115228333),(209,6899911046515867697290),(210,94018043199622),(211,98416089710726),(212,124804368777350),(213,14905419600110310195234),(214,95117554827398),(215,99515601338502),(219,133056477708374),(221,824242854582894622),(222,103916131229862),(223,103916399468630),(225,9335174029561348718773),(227,8744810635517526139046),(228,1425454),(229,6789226010846232305690),(234,8560117965864955469854),(235,126455515504774),(236,126456052375686),(237,76171514204273961841655988),(239,127558852468871),(246,127005338452103),(247,133605965070508),(249,133605830910133),(251,138550948364302),(253,247606446115881703097323814922),(254,68727060521007),(255,10994736881380184383515),(261,828762948696744074),(266,9335174031210683146397),(267,1053937981860438154),(268,1053944578930204810),(271,1139547611366039761),(273,136351656902713),(274,282270278373146871828672757766),(288,1085470876840091821),(290,8966135534505979953305),(291,9335147007963584495797),(293,9187577545776241746090),(295,463901001343385614),(297,623994626214584604382704558250),(300,6457126068525012869142),(307,436899197472727065),(310,1121529912375025817),(311,842269349196734606),(313,8120508433),(321,594274089419844137426158207116),(322,12483518599),(325,12081004634),(327,1139547609419407541),(328,1026923531458674844),(330,70729835211835304326545543),(331,277328795044833385046067396624),(332,76171477306278366437310636),(333,282280554095039643588122443794),(334,1134990677303369817),(336,828762948898177171),(338,819723859779043357),(340,517972787932479526),(345,837769598330101906),(346,1139543212648267893),(347,1121515068766724249),(348,1089973376486105234),(349,1139544311153205436),(355,122105972384090723415695394),(360,8929075414271926919334),(364,468430992672743497),(367,16617236416925606785221221818539524102),(372,4612122917624860860447),(401,9335137998015148032176),(410,9150422830152025587743),(411,265743168031678486),(413,1134992877669023791),(421,16617236399593237087901235419493253126),(426,544997683292143664),(433,73448811145478948190920730),(435,626472924513779037803952832696),(436,10470252679),(439,9335174031210213441708),(447,1139514622124326998),(448,2515318406800869481699318296150082),(449,1135009369000501275),(450,136355549880529),(451,837748698682482710),(461,6899883972133558411289),(466,9298212957725321977899),(472,1468229558448218118),(473,14228807835),(474,936859786657513607),(484,25840603807761),(488,819734855163756592),(489,136903225057464),(491,130302598029450),(495,136351656362032),(499,125356406571175),(500,1486246156249423882),(505,9335151511563211866289),(507,12416065583),(510,1058448728716075162),(511,62128917159984),(512,1103514962096447634),(514,963144856061545443846476873734),(516,102265051127866),(517,9335115476167445512380),(521,837755296490446875),(522,828762948898070675),(536,133052987965554),(540,73148498426729669506531502),(541,623996742129952889802278699058),(542,4612194984015662809105),(546,136351656149022),(547,156544844363359427010355186348799643697158),(554,1080947480969617497),(555,70729023424472431063023751),(557,8855139796093801996316),(558,127005405601927),(559,12215058455),(562,1139547611097038878),(565,112434676557185976996626482),(568,563016480385097753),(570,1121528813870252205),(576,684615869347332120),(577,128653061865561),(579,837753100084912186),(580,134702188167317),(591,1085496717980688557),(604,842272098110234710),(607,702645111263797276),(609,544997683829080120),(611,684600475714789463),(623,102816485187731),(626,134702725169291),(628,129205167054904),(629,1121523862846480534),(632,37480131907821365445066780),(633,9187564032779745624237),(634,6863008500583537827867),(635,133605831188693),(643,194620672491619),(644,1121528812594897041),(645,16242262243),(647,15705358563),(648,16242229475),(649,130304208896135),(651,76171514204273412018733236),(652,53332421484570),(659,842259452384034902),(660,616565474858486804938088595623),(663,76171514204273412018733235),(666,9335079424828491841675),(667,14564335713),(674,20605488388512722830974281087076147234),(675,1139543208688459933),(676,1085489020795486384),(677,1515697),(678,1053939631262097546),(679,66526963793945),(680,4280162589091381600311),(681,1139543212648169648),(682,1135039063197065312),(687,1117024664621465800),(688,136355549880550),(690,136355080093896),(691,136355549880520),(693,391845605254864921),(701,130305752514731),(710,563012082808397901),(711,548886),(712,16711983320),(713,136904701657289),(714,1135043453593067613),(719,842273747645841542),(720,102262702284858),(723,138546787590233),(725,9297807593624872656977),(726,9335151511563211866284),(727,8633913992795529773222),(728,9298240006267967209642),(730,8966176068551893688477),(731,12416163869),(733,517963990832963606),(747,136351522848857),(753,517963990832963654),(755,1139547611231649980),(759,119311240331438),(763,3837386691975249059863),(764,20106946762928426961919654196513439778),(767,79172421222430),(768,136355548889177),(769,133605830836370),(770,13724936101522781667380),(771,136351924822074),(777,8412557569709665730702),(782,1058442681200550027),(783,14564352155),(784,9298262511619103187123),(785,9298276039463032750258),(789,9187564043223696793773),(794,73148646198803254827434014),(797,131957033476281),(818,14351864145614343323654),(819,66528037167129),(820,14499438098204019736582),(821,111060204527687),(822,14315123789751604543522),(823,2312442300355490579888528234397714),(824,6936818045462168944774),(825,15089733908562725388294),(826,15089887040847405711394),(828,1094498966815826066),(829,55616380669045303061651592),(830,76473561164708135369670813),(831,66526963794007),(833,56825306493165181198278796),(834,76471457997153916479946886),(835,6715317457154812338207),(837,119989577202300456515420185),(838,55616491349509745386061958),(839,3187043),(840,3187015),(841,846779546028261515),(842,76473745650164369412513973),(843,66497856869826268782346380),(844,4243233078744281964594),(845,8965964399368870273158),(846,3186987),(847,66497856761726133494513808),(848,1121498024323154006),(849,824258249557745814),(850,98409981984790),(851,139102986346675),(852,9335142493365619548306),(853,133605830647955),(854,127008761110663),(855,8633913996643820191879),(856,70729060363004822636822666),(857,16175112400),(858,2028448957264014187361744988487686),(859,3252597),(860,62129655578671),(861,14942313105852063088706),(862,15052993570294320398402),(863,1062978718233125037),(866,3187019),(867,69520134529876093897367686),(868,32039338462675541940101126),(870,414381199000559647),(871,9187573055923462799541),(872,96768768655375),(873,1121515062860415036),(874,9187577558973267247304),(875,129206173704365),(876,1080992561818869790),(877,1085463728604979342),(878,80273610948638),(879,126455918198886),(882,14832705692),(886,131947435622447),(887,136351656902704),(888,1089951383434608754),(889,1080944184179867760),(892,8966144543904526360730),(893,1116972981198831736),(899,10201538649),(900,4243161012903637934105),(907,8965964399369407144070),(908,1026923531458551947),(911,102816082640952),(913,97318255058982),(914,8412557571358731878550),(918,98967590469656),(919,824254950485975175),(935,842269349196906635),(936,16644243545),(937,85218258731082),(940,8929052891873461289014),(952,125356406628524),(953,109413756493959),(968,1139547609687883957),(969,8707921672960638042284),(971,563013731606028348),(973,837749804301860922),(974,409875398806200345),(976,12081004630),(978,80273610948698),(980,80273610948704),(981,134156727894228),(984,1035927981665935530),(988,8670987631525918793884),(990,1085492868750647441),(992,127005874855996),(994,138550546104444),(995,136905372827849),(996,851283146125320246),(997,1121515066753458342),(1000,1058460825156141226),(1001,9298280542513306992820),(1003,414381199000559645),(1004,684613670324084766),(1005,116009685147786),(1006,62128917241929),(1007,1062978718233125003),(1008,1116978476005122078),(1023,10201784459),(1027,68723436503066),(1037,8929057398223344443506),(1070,1062978719977996460),(1071,1089939836951601240),(1080,73145620410347162715217951),(1089,1089966774986432543),(1096,13429788191944845393964),(1097,131953073455153),(1098,125359158403281),(1099,1117019159009239136),(1100,50031738740758),(1101,136351925075990),(1102,134702725259445),(1104,837722313356206107),(1105,1094503917638443206),(1106,544999334170386520),(1107,125356406571179),(1108,9335142471920310231127),(1110,128656485195914),(1111,125358554357905),(1112,50031738740750),(1113,1058448728514674830),(1114,8670811988390866698375),(1115,842269349196734603),(1116,828762948495417479),(1117,1094478076094898346),(1118,7583760431),(1119,6604722601792438943887),(1120,409875398806396959),(1121,1058439924568932382),(1122,842273747041968275),(1123,1040455772025577647),(1124,62128917250065),(1126,623994626214584604382704558251),(1127,1094477525801844870),(1129,517963990765748250),(1130,1139547609688113333),(1131,131957033582809),(1133,1139543208419590174),(1134,139104596893867),(1135,1139543212648366288),(1137,1139547611231568050),(1138,1139543212648317130),(1139,1139513522008596634),(1140,80273610948694),(1141,1026919682832433294),(1142,1134987379708313724),(1143,1040432131049119914),(1144,8892389114796842541198),(1145,16980418780),(1146,1085495065290580110),(1147,136351656362041),(1148,1040432131183337622),(1149,136345415245854),(1150,136351656386614),(1151,136351656443961),(1152,1121496924475826326),(1153,14315123807345938333762),(1154,16980418748),(1155,1139547611231617208),(1156,133606032556210),(1157,846779546229497995),(1158,9187505471138766872729),(1160,72846451542859436610936974),(1162,1094504467595583658),(1163,9298280537558256320614),(1164,1139547611231748312),(1165,1121524407836917846),(1166,1044962120432017583),(1167,1040432130981970062),(1168,1035891143059628115),(1169,1089997560506671187),(1170,138548934582331),(1171,8389001245),(1172,1089973374874959933),(1173,842269348726947979),(1175,8855274888140710928435),(1177,1053905541636317214),(1179,1053905541636317280),(1181,85768349671451),(1182,102816149790859),(1184,16711983288),(1186,842274297670213779),(1189,16912711773),(1190,129206173802669),(1191,1135039063399211180),(1192,131955691233424),(1193,3758481425),(1194,68727262117917),(1197,102816753819802),(1199,2028404384168011861222355525255174),(1201,1085466478122246230),(1202,455616342022563348727372857480),(1204,828762947891413043),(1205,8633913992245169733770),(1206,130307430187179),(1208,3691380761),(1209,132506453704913),(1210,1139539910891774108),(1211,6272586602632224104499),(1212,129207784136843),(1213,8120623152),(1214,544997684231733304),(1215,1139543212648317098),(1218,1139531660124684344),(1219,1139544862318485724),(1220,517967838720778295),(1223,139104060407989),(1224,103915594293390),(1228,1134992874514653275),(1229,648584872566644783),(1231,563012083009683516),(1232,131951059410991),(1234,1026942225639637192),(1235,131953543487632),(1236,74962293209726508034818248),(1238,9298280542513911234761),(1242,9298280542513307254996),(1243,1094477526070509718),(1244,1094477526070542490),(1249,1139539910891774106),(1250,47830836396057),(1251,1094498968359362743),(1254,563003285842837578),(1255,8120664089),(1256,8389066781),(1257,8389599285),(1259,414381198463688735),(1261,1085481867526471705),(1262,8892375597952793968813),(1263,134702725243050),(1264,32437673631766),(1266,563003285842771994),(1267,1139547611231781084),(1268,1099011914909311159),(1269,522480784801194034),(1270,101167352135815),(1271,409860005039521823),(1272,9596821526),(1273,98410049232918),(1274,50029859676182),(1276,391843957598208031),(1278,47832447049754),(1279,14026547288),(1281,53332421574685),(1283,1515580),(1284,14831853656),(1286,563013732344275035),(1287,14315123789751940145186),(1288,122407096840658888262115334),(1289,68725987016733),(1290,131957033582792),(1292,68725987041368),(1294,8966176068551625236614),(1295,3959857177),(1296,1121530462130856089),(1299,14563418204),(1301,8486439133692984148102),(1303,1035929081647349934),(1306,53332488675353),(1307,14905419600110645796898),(1308,1121529913046130869),(1311,8670811983992216232071),(1312,1121530463808970968),(1313,102816485294234),(1314,68725987041360),(1316,1121529911972389045),(1317,8412557571359201681579),(1319,1053925882802675799),(1320,9335110972568959090888),(1321,409875398537764893),(1322,133605831123122),(1323,100067639132214),(1326,123615875086320927760302090),(1328,1089954680358510679),(1332,1450040),(1333,132506990542904),(1335,73448811145479500027363354),(1336,133605831155925),(1337,1450044),(1338,75263602106724806187786394),(1339,47832447049742),(1340,517964540790104090),(1341,10133692442),(1343,1139544860908806301),(1345,792729753094414482),(1347,1548344),(1348,134697892724818),(1349,50029859676174),(1350,563013732679901244),(1351,2535581007851665260734022372622370),(1353,252561531298705554139634548742),(1356,136903694680181),(1357,9187451394952519974969),(1358,8389091376),(1360,1139543212648267957),(1361,71031845175179849388621963),(1363,1058449279075868826),(1364,1139536064882999453),(1365,9335115476166841434269),(1367,563013732679901276),(1370,1103484725190959258),(1372,132506990485680),(1374,9150670557827942441133),(1375,132506990280849),(1378,103913513205807),(1381,8929066404872709161106),(1382,1085463729074946190),(1383,846779546028187787),(1384,14564352146),(1387,1094477526137757862),(1389,13282196222757367775281),(1390,136901546647657),(1392,2150183021712667094620374800023562),(1393,1044962122311057582),(1394,73146875099735434166681735),(1395,136905573728345),(1396,136905572950073),(1398,1515568),(1399,132506923581645),(1400,1040432681274704047),(1401,8486322025257252274310),(1402,1121521666105114777),(1404,1121523862913589427),(1407,8389091384),(1408,1139547610493149365),(1409,68725987016734),(1410,1139539913106481325),(1411,1139544860908806325),(1412,1139547609687875765),(1414,8929070911221921120426),(1416,842273746773524627),(1417,1121529912375042229),(1418,842273747780214938),(1419,10402127894),(1420,1139539913106366621),(1421,97318457401488),(1425,8966176069101918019757),(1427,139104597278893),(1428,9335137998015148269772),(1429,30238650351641),(1430,1121529913046163637),(1431,1094478076094898330),(1432,1121529911972421813),(1433,103366643761299),(1435,851282596369686674),(1436,1139544862318100653),(1438,8966153550553824026798),(1439,824241198402494478),(1440,1139543211641249949),(1442,828762948562706567),(1444,9335174029561080512725),(1445,1085497266528559277),(1447,112434676557185976996888658),(1450,1121528813870317752),(1451,1085496716772614289),(1452,91812979466262),(1454,134702725243034),(1455,12027736551604970209352),(1456,819707914578288666),(1461,297140974714950986839901093940),(1462,1026942225639629000),(1464,20771621605574722358532351492748804162),(1466,1121529913046376658),(1467,2312442299146564760276648107065361),(1468,1094477525197996179),(1469,4026982425),(1470,98416425255046),(1471,563012083009781808),(1473,1040432681274695830),(1477,139104060121269),(1478,114905407954991),(1483,127555698098265),(1484,517946396499173414),(1486,9335169527061300076717),(1487,76171182131347188388020378),(1488,68723436544017),(1491,1121528813870399654),(1494,522480785875066930),(1495,9335169526511208620205),(1496,1139547611231699156),(1500,9187577560622870315190),(1501,396364601467789343),(1503,1139547609419391129),(1504,131953811898512),(1505,68723436568618),(1507,102266662387770),(1508,1026919682899566764),(1509,846779546095444138),(1510,846779546095444141),(1511,96218677297287),(1512,12081004574),(1513,1121530463741853880),(1514,9335169527061367193780),(1515,824256600088977543),(1517,9298244509318241452204),(1518,102816283992218),(1519,136351858450599),(1521,1067455927970799786),(1522,1094503917571063974),(1523,102816753819818),(1526,76473487157030168680571050),(1527,14832787602),(1528,6862977020473640075402),(1530,1139539913509134509),(1531,1139539913509036205),(1532,842269349196808334),(1534,833266548525547670),(1537,9297978721614351261750),(1541,1139547611231781052),(1542,8486321992267675230262),(1543,1058470170803527855),(1544,977328953398583327),(1545,96768768532615),(1546,103916399468574),(1548,16711983256),(1549,1085496717980590253),(1550,6752197464743073595478),(1553,130303873360038),(1555,563016480385097815),(1556,544997684567400495),(1558,134705611301043),(1560,1139544860908757149),(1561,8966144564796388343986),(1562,1121528814205984944),(1563,53332421509149),(1566,138544975421470),(1567,486447590205251631),(1568,1139544862318485692),(1570,1103511113872875695),(1574,9335156008563756302517),(1576,517972787999858726),(1581,16175112368),(1583,75264635363083714307678375),(1585,75264635363083714307678358),(1586,1117024664487215270),(1587,134156727894237),(1588,8892357563211104788625),(1589,138548934877272),(1591,96217066496030),(1594,9150675058121249792105),(1595,96218677100604),(1596,136351522848888),(1597,133047350132758),(1599,1058449279075877039),(1600,85772310077578),(1601,128103306305670),(1604,522480785270988887),(1606,1135043461781430389),(1607,15235186860),(1608,1026923531660058796),(1610,9298249016208954138736),(1611,914334090999971996),(1613,563012083009683485),(1614,8412557571358597554330),(1617,1094477526137757831),(1618,8412557571909225906326),(1619,68915671629080378624761991),(1621,1139547609755197624),(1623,101167351849095),(1627,842274297670353043),(1628,9298240006267967250602),(1629,1040432681274720431),(1631,127001244287006),(1632,517946396499173398),(1633,1022419932166848682),(1634,1121521114201645228),(1636,846779546028318867),(1637,62128917282833),(1639,85765866643483),(1641,1139547611231748280),(1642,100065758928919),(1643,1089954680828477532),(1645,12081004640),(1646,16616688732437931716369072554770653190),(1649,102264782405655),(1650,132506721845393),(1653,391843957598109727),(1654,136123914136696357036982884273683326713862),(1655,1139544311555645621),(1657,7583793199),(1662,1099011913835569335),(1663,52780517810198),(1664,6442934294),(1665,136351858401432),(1666,563012082338586641),(1669,1067480117562171565),(1672,79170608947215),(1673,122408351372412926619615298),(1678,68725987057750),(1679,123315045737123898500644930),(1680,2434178864865948503441732438204450),(1681,828762947891437703),(1682,1040432681274515591),(1683,6863017558368784269427),(1684,127008761045127),(1686,130304678666394),(1690,37783396483989134968823856),(1692,56825417187140972093513867),(1694,96768768655495),(1696,96768768688267),(1697,8633913992245169700999),(1699,1121530463808970936),(1701,1085466478122491990),(1705,9335174031210683621558),(1709,1121528813870096557),(1712,1139545412208001110),(1714,18777373921608059924081185396179214370),(1716,436899197137412125),(1725,9187523509178923942041),(1726,3431504273660417630230),(1734,1002758937318736161087940681743),(1739,1134986277444886544),(1741,85772310036623),(1749,8412557571358731739286),(1750,3579082731498989117471),(1759,100061598179351)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2076283 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x52e419814b105d 0x7c62a9872312fd 0xf44091cd110245 0x9463e687e7044f) (w 0x7fe12781ff0319 0x5dc50880ef0315 0x1a743bd81ff0106 0x1e8415e8a37141e)) (q (w 0x98413185d10b36 0x20543cf882904a2 0x20942b480c50666 0x15040a581f1106e) (w 0x20b43f381c1036e 0x1f3405c80cb0302 0x14e009883100a6 0x4241538bef0bd9))) (q (q (w 0x358432e87a10107 0x3141bf80c500a6 0x29ac3de899a8173 0x1f3441a88f71056) (w 0x2ce41208c0b0c1e 0x1f9c05c83770b4a 0x31402980131062 0x32e23c83b28173)) (q (w 0x1d6c077c9d1106d 0x284c413414b837e 0xc1c47b86410936 0x20dc0df875b0296) (w 0x1d6a0a5c0c50172 0x246c41a81bf054a 0x2e441b8013018a 0x253420184f28303)))) (q (q (q (w 0x182c3d083a90462 0x20ac41780dd0aba 0xb7402980131062 0x2afc56240dd8296) (w 0x161c2b6824904c2 0x70406e86510a56 0x20c405c88370fce 0x17cc1ac85410026)) (q (w 0x1ec206ec1810296 0x3740e48d4b0972 0xb7406280131062 0x3760c085250296) (w 0x1d6a077c0b901dd 0x3963f380ef01ca 0x62c0c780bf05dd 0x33544e986ef146e))) (q (q (w 0x1f9c40a879f1052 0x23dc41a80b9106e 0x23dc41a80e50ef6 0x1e40c6877a817f) (w 0xa640f9853304ba 0x1be410787a10262 0x2fc0e482411796 0x20c405c80531056)) (q (w 0x2fe06e80c50026 0x2ee4072c5030a55 0x150405f891b0382 0x3be3f3801300a6) (w 0x166c279840f0479 0x182c3d083a90412 0x14c077882b0c1a 0x20c42ae80dd018a))))) (q (q (q (q (w 0x1902077c013017e 0xac4176830715a2 0x1f9c2f585e90512 0x1c420a5c053018a) (w 0x1f9c11382690a12 0x20c405c88370f42 0x52c30580131236 0x704077850f165a)) (q (w 0x155c06280530fce 0x4c05f891b1062 0x1e842878b2c81df 0x3bc0e4824118fe) (w 0x4c41880bf0aae 0x2fe06e80c500a6 0x3be1a7820f0a1d 0x52e6a582a7165a))) (q (q (w 0x48a072c0e51659 0x1f340e080e512c6 0x1f9c2ab891b0296 0x3742a080c500a6) (w 0x4c41880bf04c2 0x2fe05f826107be 0x13f428084351a25 0x190c41381ab0936)) (q (w 0xc1c186830906d6 0xe441c78711106a 0x1e7c41483d112f6 0x98405f87e7102a) (w 0x20c206ec0b9106e 0x37405f801319ca 0x9a4688824c81cb 0x1f9c0e080e50e22)))) (q (q (q (w 0x2b8c2868bda81cb 0xf3461941238362 0x2f8a0a5c8a30a1a 0x52c5ed8181845e) (w 0x174c2e7840d1056 0x8e407e83528297 0x20c42e780c5045e 0x25c06e80bf0026)) (q (w 0x106450e858481fb 0x2f6c451850d0a26 0x173c062814b01fa 0x39441681230ba6) (w 0x2e405f80dd047e 0x14e009883100a6 0x20c40298ce50e21 0x14e06e80bf0026))) (q (q (w 0x174a072c8cd04a5 0x394107825b0842 0x4c41880b9017e 0x31402987cd01ba) (w 0xdd41b88bc88027 0x119c02686b480a7 0x14643eb89d7017a 0x4dc0c5818d0032)) (q (w 0x2e627f84fd0786 0x2f624e84a30d79 0x257a05fc4e709fd 0x78c00b82210596) (w 0x4441c880b7021e 0xd8432a4017831e 0x17cc1f98bca816f 0x161443e85050bba)))))) (q (q (q (q (q (w 0xa24442851100c6 0x2ccc1a788bb0de6 0x73433881cf10ea 0x18c1008daa80c7) (w 0x12b431840c590ca 0x17cc44383211062 0x229c3a285ad0386 0x18c062820f0402)) (q (w 0xddc0b2406390ca 0xc02031c06306e6 0x2194648816505ae 0xd1c2db8300818b) (w 0xdd43b380631112 0x14bc21d40dd818a 0xe3418383010512 0x26e4288858106b2))) (q (q (w 0x31411c822b01ba 0x19c2062c063039e 0x1bca06ec0c5039a 0x249a072c15102a6) (w 0x8043b38bcb04c2 0x3140e680dd01ca 0x255207ec0631112 0xc9c0848887192a)) (q (w 0x68c3b3888905b6 0x242c379884309ba 0x219407e8c9102ca 0x1d9c06280631112) (w 0x18e0e680dd01ca 0x29a412b40c58606 0x292c0628063060e 0xc940b240c590ca)))) (q (q (q (w 0x18c062830481bb 0x5e00b838c80c7 0x1e240c7818b0092 0x31643187b7103a) (w 0x38c06284ad1061 0x1d144438063060e 0xc9c0b240dd81ba 0x2a1c1a740dd81ba)) (q (w 0x18c17b830701cb 0x1e2206ec0dd0402 0xd5c07ec1310316 0x95a084c06301c6) (w 0xd6408482fb14e6 0x3f41a9412380c6 0x18c071812301fb 0x1f6c28789c68247))) (q (q (w 0x8341078ad7039e 0x12b419080c48297 0x40c062c7451062 0x221c07182ff16fa) (w 0x48c03180dd041a 0x1bcc08080c482cb 0x221c0718165039a 0x3160918063041a)) (q (w 0x328c0a588c50de5 0xbfa091c0dd00c6 0x1cbc01982011922 0x52e06e806310ca) (w 0x14142ed84531085 0x73c62f88750be6 0x18c0a58b7d05fe 0x48c44280c501ba))))) (q (q (q (q (w 0x1bca062c83110fa 0x18c10788c50e5e 0x27c412a40c5818a 0x38c4328c910462) (w 0x1e24062820d00c6 0x3f206ec0dd05fe 0x18c07180dd041a 0x83408440dd818a)) (q (w 0x37403182fb018a 0x125c6df877c80c7 0xc4440840c58bc6 0x210c0a3880c81bb) (w 0x426594806a81fb 0x48e1f782110b09 0x226209bc1370ed1 0x40c60e40e781ce))) (q (q (w 0x33e0678d9a8297 0x49409483db1349 0x4ac0518128824b 0x4a6192828a8147) (w 0x15220b2c16b02e5 0xf6404d4173912a 0xab43e98a15073e 0x9ec3b8409b853e)) (q (w 0x6fe14f8257036f 0xa7c5a281490e5d 0x70617b89410b3e 0x197c056816b0325) (w 0x52411a823306a6 0x70e14f83770166 0x1b92058c0b10769 0x18d2058c0b101ea)))) (q (q (q (w 0x61c0aa40f58316 0x2c432f823b1a5a 0x2fd41bb81c3032e 0x1f4c058c5110016) (w 0xbec15683d90a7a 0x250401a8027195e 0xe7c06f82f707a6 0xa7c155859f0206)) (q (w 0x18842ad80b08387 0xab40e186410c86 0xf4c4a08027195e 0x40c1cf80df05ee) (w 0x9e14f82ab0b3e 0x1314058c3590dd9 0x3d42ef80670cbe 0x130432085f30c42))) (q (q (w 0x10ac1f884070746 0x13f428084d1085a 0x32bc071828918f6 0xbdc0818027006a) (w 0x2852033c2ad0b3e 0x213a06fc49b00d6 0x37c14e40f5926e 0x19042f985dd01ea)) (q (w 0xa24033849b172e 0x167c17b8103004e 0x1e2c441884481bf 0x70415680df0387) (w 0x20cc530885e81bf 0x34720f8c85503c7 0x10b427f84d7098e 0xe8c07a83f10856))))))) (q (q (q (q (q (q (w 0x19042f986210bba 0x32bc14480670936 0x37c0f88647006a 0xab42cf810305ee) (w 0x204223849480cf 0x37e509818f0316 0x18544c380b10cb9 0x25044248a511956)) (q (w 0x13f426c845a8163 0x106c1418c7b0a02 0xde42c2819307ae 0x197432c849b068a) (w 0x32ac30a8641130e 0x14444a08a5117ea 0x20dc133874a83e3 0x2c40f888590f1e))) (q (q (w 0x9c0e08caf01c6 0x19c28882f70206 0x2a058c59f055a 0x129c06f41f1893e) (w 0x1ce43be88251072 0x191c0f8809a81bf 0x250414f80670162 0xab42cf851105ee)) (q (w 0x552033c1c10392 0x2c658289c31552 0x1e2a0ffc18b0ef5 0x89e0ff85bb10e2) (w 0x205c3d180df1091 0x327463540df908a 0xab463d82270262 0xd4c1ac8796844f)))) (q (q (q (w 0xf844f2423b8262 0x8ec27f842d0856 0x209a11dc29d09ae 0x17cc11d88551912) (w 0x37c113849b0c82 0x5407182ad0666 0x7244a08035195e 0x82405882f70206)) (q (w 0x14fc281850b191e 0x25040e0802700ce 0xbdc14f82ab055a 0x9e2cf803505f6) (w 0x19e057822d042d 0x6fa057c4030fa1 0x408240b1841a 0x2c400382ab01bf))) (q (q (w 0xbec01382f71282 0x21145d688408163 0x70614e8858837f 0x85e42985550d71) (w 0x1d6a113c45510a5 0x246c41788371936 0x177c22981be8477 0x24c48f809a837f)) (q (w 0x9c10680b105ee 0x8f661e877e8163 0x252a126c4ff0efd 0x1a4c06f415382a6) (w 0xaac01382fb000e 0x93c1a38198849f 0x93e17b80271282 0x1c12780b101bd))))) (q (q (q (q (w 0x1cea058c2ab004e 0x8ec06a84ff01d2 0x10b420d86d7049a 0x252c0c980ad0156) (w 0x14943b8871900da 0x2ae00380011906 0x1d2c056c26b16fd 0x20ba06fc7450e86)) (q (w 0x8ee41b8831015a 0x210a126cb030f1d 0x99c4248841015a 0x37c11d84a7049a) (w 0x25e45cf40ad842e 0x1444056c0ad0426 0xab414f81c90156 0x460c85410002))) (q (q (w 0x145c29980ac8157 0x40e485410606 0x2b60e489a115da 0xab4056808b0155) (w 0x10a055c0b1053e 0x1b6003804380da 0x10a056c9a10721 0x64c53480ad0116)) (q (w 0xc1c3b887190392 0x460c80ab0fa6 0x10e003829f055a 0x247c12f82f50135) (w 0x10e021820d0126 0x2b3417a894111d5 0xa7c106809304be 0xc0c0ed81d68137)))) (q (q (q (w 0xcec1b687008157 0x254c130806d071a 0x64c05583070722 0xa7c15687710e32) (w 0x72400080070162 0x34b45a5835280db 0x1b4103805b0842 0x26c0008c190ee2)) (q (w 0x3062021c29f0086 0x160202dc9410652 0xa8c351406d841e 0x1ce4074818e8137) (w 0x2162055c77d104a 0x15ac3bf40ad8cba 0x200c39d88270ebe 0x2264074882681bf))) (q (q (w 0x76e4ad88a68327 0xfca103c09316f9 0x2c418142138c12 0xdc01a89b68163) (w 0x8ee4a98714842f 0x8ac0ed8c8f1211 0x2cbc16b82ad1372 0x20c20edc2ad0602)) (q (w 0x22f43c48745138a 0x6c45f6424d8262 0x9462528854849f 0x1402129c4a51149) (w 0x2c417f4255894a 0x9c6290896c8163 0x1b213ac3250829 0x316c0b9406d82da)))))) (q (q (q (q (q (w 0x5ce35989a882db 0x2b82152c9050815 0xe5c16f419d833a 0x3ce1cb80f28563) (w 0xfc2165c3270d29 0x129431842dd880e 0xddc1b98c8e85bf 0xbb6188877485cb)) (q (w 0x33aa17ac2e50cb9 0x98436842f7829e 0x6cc3058972862b 0x10e411c82310ba2) (w 0x17ba19dcd5b0362 0x106c2c1434794e2 0x174411583470a1e 0x6c421c82390462))) (q (q (w 0x157419d86411ab6 0x215407a852a8677 0x1b4c14e4347909e 0xd1c4a584fb0936) (w 0xd6400080b10372 0x7c46ad8375167a 0x2c459e81d70a22 0x6c42e8842d0676)) (q (w 0x356c11c82310366 0x8c42e741d78a82 0x279a0ebc1d70472 0xddc21c890702da) (w 0x356c11881b103ae 0x10842e841d78472 0x2b3411c823103e3 0x248a0ebc1d70456)))) (q (q (q (w 0x1ce20dfc5df037e 0x13fc253829d09ae 0x11c43c6433b8a02 0xd9635387708693) (w 0x1df43bf83490f1d 0x419843498e52 0x1ec21b5c8f90602 0x80c12f437f840a)) (q (w 0xafc11243b392d6 0x47a112c2f305e2 0xbb43c642bf8662 0x37606e87e285db) (w 0x279a05cc4d90171 0x26121ddc5e70472 0x9dc38143c1896e 0x6544b243cd8f12))) (q (q (w 0x1d5c1b6881287a3 0x184461843d3924a 0xf6e45f825e87af 0xf7e3a5828f0e91) (w 0x100e2bf82710b09 0x14442f0828911f1 0x2d2205c5d50a06 0x103619282751172)) (q (w 0x103e3f880f90f09 0x10563068a391771 0x67202fc54100bd 0xcfc19e804f043a) (w 0x1ca4190878c809f 0x5861e18160843b 0xcf61bc8ca30e2d 0x105e3f9897b1101))))) (q (q (q (q (w 0xd3a20ccaed0c85 0xdcc15382470232 0xd4c067834e8233 0x6cc3598286819f) (w 0x104e6678412883b 0x1ce20e5c3070395 0x13d43f4441f861e 0x241b48aca8847)) (q (w 0x2a2c53b875486d3 0x10ee07c87f8886b 0x210c43e869910e9 0x1ca2220c831110a) (w 0x3492223c78d095a 0x8b445d44518652 0xc4475422d846e 0x17544d640319322))) (q (q (w 0x7a40ee852a846f 0x164416b836e83bb 0xaea16bc5e7120e 0x8c32042bb89da) (w 0x202c282880886df 0x116e60687f288ab 0xd2a233c7b10001 0xeec16b434b878e)) (q (w 0xd9e304836685af 0x1aa21e3c3291a45 0x11c605882ff02b2 0x52223cc147099d) (w 0x25445a4485864a 0x9a403f801e8953 0x12be14f8330803f 0xe41828303007a)))) (q (q (q (w 0x214c30085008967 0x49e23b8126896f 0x20bc3c389c50e85 0x131e4e287468973) (w 0x19a267c78b1066 0x23cc1b240678a9a 0x2e3419d871089bb 0xcee216839112a6)) (q (w 0x1c1ce83d50529 0x219c6448828852b 0xe7628d85151076 0xb7a249c4a50925) (w 0x1386426886d191a 0x13be38d86990e39 0x1e143be86990f0d 0xf8409888d289e7))) (q (q (w 0x31ea27ac58506a6 0x13bc38944fb8a02 0x7244a987110e42 0x142c3568a691a7a) (w 0xc144db83070512 0x99c38a44ef8606 0x1c4438987030dfe 0x1e2c14484f28a27)) (q (w 0x344403f8b3d13da 0x9a44a98b3f060e 0x1fe00085130392 0x13be27781cd03a6) (w 0x8bc2a3833b0ba1 0x32041ba834f0a9a 0x2c3098bdd0392 0x9c0588307064e)))))))) (q (q (q (q (q (q (q (w 0x13bc01680330206 0x2c2013c05b000e 0x1fc1c88033060e 0x804143407f9126) (w 0x2540e68bcf04ba 0x32041ba81868677 0x2f7423080cb08fa 0x33f4156822d136e)) (q (w 0x2c431b850b198a 0x1fc0e981df0d5a 0x9c19d8001032e 0xafa013c0070012) (w 0x142c6518d030d62 0x1c0ef86ad0a3e 0x31c10e407f8002 0x31e289826912a6))) (q (q (w 0x61e01381c90002 0x10b4031841d036d 0xa7c28984fb1192 0x1d4465189ed18f6) (w 0x8b61308aed01c6 0x8b40d184af0609 0x8b60e6825d000e 0xc1c3d0890509c1)) (q (w 0x22e44db8dab068a 0x8b4081840d17ae 0x2f3c10081cd000e 0x9c0c38095039a) (w 0x147c6488304804f 0x61c07184fa830f 0x8242be842b085a 0x43a886ad03be)))) (q (q (q (w 0x74c1db8be50952 0x1714224422d804e 0x106c1ea80af0b06 0x16ec263878a815f) (w 0x271439c41ff83fe 0x4c40ff877d104a 0x1744140823106a6 0x144c1e4821c83ff)) (q (w 0x7240ff88930722 0x61a0ffc0010ea2 0x7fa0c3c3031a06 0x8b4057842b0aee) (w 0x40c380e3005a 0xedc5f281df0952 0x2be356802703a6 0x2bc05885571781))) (q (q (w 0x9c25481d303be 0x7244a98512815f 0x7fe0588187860e 0xc9c0aa85b507cd) (w 0x240038ca303b6 0x127c28b422d8066 0x27b4653829f17ea 0x7fc1168511030e)) (q (w 0x2bc063805b0002 0x9c25481c90002 0x10fc2be83b4804f 0xcc42b2856117ce) (w 0x5c414140af8a1e 0x22ec2e6815502d2 0x10ac2be85771372 0x85c0478009000e))))) (q (q (q (q (w 0x5c645e8852818f 0x31c21684430a02 0x180c3a8850f015e 0xab400083071a06) (w 0x9c04780091946 0x199c39d40af8392 0x1d4428084b710ae 0x724013842d0886)) (q (w 0x1cec1908170818f 0x11cc2fc417190ae 0x221440e87b70442 0x199c4e783910c62) (w 0x13f41fc83210c66 0x99c3c641878a02 0x61c41a884703ff 0x10cc35d82c6830f))) (q (q (w 0x134c6798c290986 0x1d2439587350e8a 0x13f41fc81870e72 0x1d441ce81710a02) (w 0x1d0419084c282e3 0x5c443c8875109e 0x1c243c641718ea2 0x20d444588470e92)) (q (w 0x2bc0b881c8830f 0xfe4269829682e3 0x178c28084fd075a 0x1cd43a387510e76) (w 0x1ce439b873d0e82 0x25e2d98027012e 0x85e04b875113b5 0x20d442381ff10ad)))) (q (q (q (w 0x31c0b88097042e 0xe1204bc001015e 0x9c04b81df0886 0x20c42dd8842815f) (w 0x2c5c1a940c7910a 0x33cc1c88359043a 0x2f9c17f417184d6 0x31c5ab800b1922)) (q (w 0x15f43a88be502e2 0x38c057842b00fe 0x50c35684b30a3e 0x25c0e983b703be) (w 0x1fe013808f0392 0x1cb204bc2950acd 0xbfc0c3829f0642 0x9bc3a88391060e))) (q (q (w 0x1fc0e6825d04c2 0x2433c8027011e 0x1b6c04b81df0a1e 0x7340138a3f011e) (w 0xc9417e409780fe 0x178a057c1491922 0x20ac434883d0bae 0xe41d580af036a)) (q (w 0x25c081803d136e 0x7345e7825d04de 0xe6013808f00fe 0x4ac0c884890c81) (w 0x12ec2f7407f825a 0x9c01e807f097a 0x40c18080070346 0x325a03fc0390652)))))) (q (q (q (q (q (w 0xddc03383f100e2 0x1424215852f17ea 0x14440478007115e 0x18545e940678052) (w 0x31a405940978a5e 0x23c03380970886 0x1dcc653829f0052 0x9c65180b1145e)) (q (w 0x13d2033c07f0072 0x20c442183590412 0x22f41c68441110a 0x72415685110512) (w 0x2cc015842a812f 0x127c63483a307e2 0x144404b84430a12 0x1fc0478007055a))) (q (q (w 0xc9c0058307004e 0x2afa015c03900ce 0x2f7204bc27f0302 0x9c04b807f049a) (w 0xc1c193800b0056 0xae01c81c900ce 0x210c3c4826710a5 0xc1c45e87451062)) (q (w 0x74c0ef80b10aae 0x72403f80390056 0xe842f785908057 0x126c3844067874e) (w 0x27a421885910f06 0x6cc415883d0e7e 0xac0da851d0a46 0x2c2015c07f0072)))) (q (q (q (w 0xac0e6825d0a96 0x9e013808f0072 0x9c5f8805b0015 0xae04a81cd000e) (w 0xe64a584fd01bd 0xac1938af905fd 0x2940be405b839a 0x1ab446b407f8152)) (q (w 0x1fc215857d0f96 0x25412e8bcf050e 0xbfc1698773037a 0x1a7a03fc1cd064e) (w 0x2fc403f86db02b2 0xbfc16982d5037a 0x2540e6896b050a 0x9c003802b064e))) (q (q (w 0x121c4f0872880ff 0xe406f84bf094e 0x38c010805b00fe 0x9c01583270606) (w 0xa8c16a8471039a 0x24015832705fe 0xae0e683c7039a 0xe9442489ef0f1d)) (q (w 0x7c386405b953a 0x20143bb87fd0f32 0x17441308c6900b6 0xac000401f8512) (w 0x338c0c5877680b7 0x23e09f89c480ff 0x203450f8a0f0f12 0x1d1440e88630f6e))))) (q (q (q (q (w 0x72400a839104d6 0x35f44004097860e 0x121c27e807f19c6 0x16c010807f9006) (w 0x179c3c740a5804e 0x13c42dd88990f16 0x33cc0fe816306b2 0x125423484d104d6)) (q (w 0x3f44e28744815f 0x10cc05740c78f12 0x9ac1ff850109fa 0xf7c4838438815f) (w 0x8424d829d094e 0xeec65c40df8c4a 0x2c21c84b90166 0x30b40f581f50672))) (q (q (w 0xa45e9824905aa 0x144c07183030372 0x2324057842d09a2 0x27b406f850109fa) (w 0x7f4679826b195e 0x2be0e48021018e 0x20e439d81930efd 0xac0138067015e)) (q (w 0x2712033c0a500b6 0x19a057ca1f19ba 0xac02d8021012e 0x2bc3c44067804e) (w 0x207443187b7101a 0x155c0ef40978e8a 0x208c0478a0e815f 0x21bc3e1878f0e96)))) (q (q (q (w 0x5a047caff06b6 0x338c3bb818f0102 0x1ff43cc8803090e 0x198a040c8050e66) (w 0x1ac2d2863902da 0x30640058081011e 0x9841328263012e 0xe341c888bd06b2)) (q (w 0x8400a8307064e 0x9c01581c900b6 0xfc429b842a802b 0x156c69284c10746) (w 0xedc00381d317ca 0x77c057863b195e 0x214c5c685c28103 0xfc4215842d0102))) (q (q (w 0x32bc26081c90746 0x156c31d8d251a86 0x2bc01381df0a82 0xedc0e98be5000e) (w 0xbfc2f286408103 0xfdc04086ad03a6 0x1e22040c02b0392 0x214c3a2884304ce)) (q (w 0x9c010805b0102 0x31c0104081815e 0x23c13585c2811f 0x11ac0718968811f) (w 0x25e31284cf0316 0x25c6678aab0705 0x1ca43b7868a812f 0x224437586b7012e))))))) (q (q (q (q (q (q (w 0xe741ae858707f6 0xb140528a9d0b7e 0x33cc1c8801506b2 0x140c28f855b04d6) (w 0x23c356850b0ad2 0x20402d802b0392 0x77c2a0802703a6 0x8402d80c7015e)) (q (w 0x2b92040c0af004e 0xb7400f408f8012 0x2b9c01c401f8d66 0x8cc1d481830c16) (w 0x2d5c2e887c7032e 0x1acc00f83eb0b36 0xac0e480070012 0xa8c013828500b6))) (q (q (w 0x302a00fc1d713da 0x2c0eb801f0b4a 0x7e4f686b30546 0x21243c7879d0e95) (w 0x2aa04bca9d0073 0xcfc11e8243028e 0x25c1b080b71786 0x1e4c2c3807f0072)) (q (w 0xf6426083a307e2 0x56431f81b10d4e 0x144420082b90c82 0x1c0048081003e) (w 0xac0e480270042 0x10ac4f6828900b6 0x2600a8773195e 0x140425389530dfd)))) (q (q (q (w 0x24221842d0476 0xac0e480270042 0x2e8437f401580b6 0x8424384a7053a) (w 0x21645c68a9c803f 0x126c035801f1006 0x171431f401f8886 0x2164554821f0cc6)) (q (w 0xe3c54e875f06b2 0x10fc4018b8d02c6 0x54183801f0a02 0xac02d8c190392) (w 0x19c004842d004e 0x11f409340098102 0x7e00386ae802b 0x180c06880cd03b5))) (q (q (w 0x1f7a015c2ad138e 0x24c363403987de 0x9ec12b405b800e 0x2da033c1cd0402) (w 0x1fe54e84ff0b72 0x25f2040c2770721 0x40c0474097894a 0x2be03685b0814b)) (q (w 0x2ce1f38c8f174d 0x2de1598b370d2d 0x180a063c20d123d 0x1f409f40df8546) (w 0x1bea093c18f0316 0x83c057413f8126 0x50e18581aa815f 0x284c05f81610719))))) (q (q (q (q (w 0x26442a40bf89ce 0xc442a2897a82c7 0x5c643387bb0a86 0x219c3dd83890a89) (w 0xcc01688b282fb 0x60e49e81c28303 0xb820c9c32b1af5 0x186c33041978656)) (q (w 0x6f621f89731552 0x2ec0e9c18b0f15 0x2c0444582730536 0x75e39088670fee) (w 0x1d1c30b80db032d 0x65e188830f1116 0x65c13e85c703ad 0xa240e1827b0862))) (q (q (w 0x222c128862c832f 0xb8441985f30c2e 0x19f20ebc54101b6 0xc8444586170aba) (w 0xc1c43481d70e8e 0x75c0de85cc83af 0xd744948391032e 0x21a4130827b0862)) (q (w 0xa241ac81c30666 0xb9c3ac41978582 0x6f6183828901c6 0x75e55c82a50ba1) (w 0x3dc1f28b77010d 0x62c45889fd01e2 0x1eec3c58833108a 0x70c11f8867103e)))) (q (q (q (w 0x161c2cb887f0ae6 0xb040cb835d03ae 0x22341a1834106b2 0x6f40e94197900e) (w 0x65e1a181970722 0xd0c1c881bd0315 0x133a0dec2610f16 0x27f441941d3821a)) (q (w 0x62c07189010fee 0xa6c18f839083af 0x222c63a817102fa 0x1e2c0c580bb03ae) (w 0xd6c14481d30e8e 0x219c1a0834306ba 0x65c4428877100e 0x13f4454883282e3))) (q (q (w 0x73c0b8417d90aa 0x27f403c87f704ba 0x203c0de81c3031a 0x36ac3fb41719066) (w 0x20cc07480f90e8e 0x5c4100818b01c6 0x65e0e1886903d6 0x1bc40b181531995)) (q (w 0x332444281cd0e42 0x2b3412f826f17f2 0x1fdc03c87250062 0x3a407c818d0e8e) (w 0x70c434818b01c6 0x65e419819710aa 0x21a421883650d45 0x6f45a08884837b)))))) (q (q (q (q (q (w 0x1fdc04380310132 0x1e40258747111a 0x3c407b876909a2 0x99c17480e301f2) (w 0x62c05c8dad1162 0x203c0b88833108a 0x219c40f87bb032e 0x21540e1823f10d2)) (q (w 0x126c504817e8133 0x38c33d80a30142 0x64442a80990262 0x23404486f101ae) (w 0x51c42240898386 0x28604c808d901e 0xa24050805306a1 0x6e4098886905e6))) (q (q (w 0x2644f881c304ba 0x10c458a808c8143 0x26409880a10fee 0xb4c69c840c8143) (w 0x21a401883010862 0x20ca018c1910386 0xc43fb80a381f2 0x4c405080e30112)) (q (w 0x256c04640318132 0x26401884310262 0x4e442240318e42 0xc604c80310ed2) (w 0x1f412e81b90449 0x207c0c780790092 0x22604c80a30386 0x25145a281830169)))) (q (q (q (w 0xccc04487f71036 0x26404680310386 0x10641aa888a8063 0x126c13085c30a82) (w 0x2112044c8550a02 0x79c01d8677080a 0x27c024807d0796 0x36c0c28069013a)) (q (w 0x57c21887690722 0x9f4539872106b2 0x13fc2688089110a 0x70c40f87bb0a02) (w 0x98408680990262 0x1da201dc8550062 0x2a741b6880f14ea 0x222c1c78391060e))) (q (q (w 0x5f44468833094a 0x4c424d84f90862 0x215401882610132 0x2ad453f403b8076) (w 0x135c218880f111a 0x57c3b48845028e 0xec27e84d1071e 0x264098803104c2)) (q (w 0x2c543b4403190aa 0xee54e836d101e 0x22340be84d10f21 0xc843fb888b0076) (w 0xe444b8843106b2 0x2640988261071e 0xb2a01dc0310e8e 0x2bc4147879102da))))) (q (q (q (q (w 0xc1c19087f71116 0x1a60e1839112e2 0x335c24d828f1115 0x222a03ec85509fa) (w 0x5f2044c7910782 0x1a41c4808909a2 0xd6401d80310e8e 0x135c422403b90aa)) (q (w 0xec0f1888c80d3 0x2daa01dc03110aa 0x19541e184b107f6 0x13fc27e8cd70ca6) (w 0x1a442a8747103e 0xaf4018888d10aa 0x4dc40740698076 0x222a044c37306f6))) (q (q (w 0x1fda04ec791139e 0x274268807d16f6 0x26401d80690112 0x2612018c0310e8e) (w 0xc4218403b89a2 0x1da4029880e8063 0x70c4348139028e 0xc404c8231108a)) (q (w 0xc45e6808c80a7 0x1a604c80530386 0x203c54e81631119 0x9e444283530e42) (w 0x1a4130827b0452 0x264098803100a6 0x109c2c240318386 0xb3c47c405384b6)))) (q (q (q (w 0xc6018878a80d3 0x253a03ec1cf1621 0x73c08540898b92 0x3622e800d00ba) (w 0x2612046c2311985 0xd3a04cc321095a 0x73c12b8cbb011a 0x2bc415181b6811b)) (q (w 0x9dc54e409d9976 0xd8454d8afe813f 0x28e0e780b08143 0x240a06bcbe50061) (w 0x1dfa086c4d309aa 0x4de0c58729146a 0x1e243bf81d50bfd 0x58e109803082bf))) (q (q (w 0xc20b6c44b0929 0x281c65b417191c6 0x1fe20becb3306b2 0x1e3441a817d14a6) (w 0x54642381510ed6 0x31dc03c818f0f19 0x25e4553417d86b2 0x19c40a980d482ff)) (q (w 0x4d408e8acf085a 0xf842c3842b0f1a 0x7740fd85750ae2 0x220415485050756) (w 0x32437d804502fe 0xe441c78307058a 0x6e40e688790a22 0x96c12f891f04c2))))))))) (q (q (q (q (q (q (q (q (w 0xc411f833310d6 0xd32022c17d1176 0x25437d81510556 0x1160be80450126) (w 0xd3a064c17d06a5 0x1143fc817d0d4a 0x4fc12f40458372 0x3240a88045179e)) (q (w 0x11407c8834808b 0xaac3fc878d0193 0x6b206ac15106ae 0x8c44c88d41012a) (w 0x354521835318f2 0x1c9421d8834827f 0x21b4118804501c6 0x1fe20a8c0d51506))) (q (q (w 0xd3c4368c910192 0x29e20bec13f02a2 0x68c018811d02a6 0x1fe441a88471176) (w 0x2f7c02280c901c6 0xd3c1ed817d046a 0x4fc541813102a2 0xc2022c78d01aa)) (q (w 0xf341c840c996f2 0x11d436780b281ab 0xc7c5478d34823b 0xcb209fc38b0636) (w 0x16a45e683670002 0xb9417a865b046a 0x20a8c51d191e 0x9e447541538122)))) (q (q (q (w 0x5fe0dc83b282fb 0x323a0c1c09f1001 0xc24027418586e2 0xc2027c1e10526) (w 0x143420a4197922a 0x6de3ec878c8347 0xc20dec2a30061 0x183401841c3854e)) (q (w 0x756308803083a7 0xc20ebc5ed0061 0x233c01841dd8a1a 0x7862ea850a83bf) (w 0xc20f1c5e50061 0x175423141e78c12 0x7ee156803083eb 0xc20fec60b0061))) (q (q (w 0x175428841ff855e 0x85e2ea89b48427 0xc210ec9b70061 0x13dc018421f9492) (w 0x8b652a8030844b 0xc2119c7ab0061 0x29c4018423b9626 0x9262ea85168487)) (q (w 0xc2126c5d51739 0x27a401842518c46 0x99645d803084c7 0x2f52134cc0b0061) (w 0x33f4018426b8baa 0x9fe669803084ef 0xc2140cb310061 0x2c8c018428394de))))) (q (q (q (q (w 0xa566778030850b 0xc214bca390061 0x241c018429f8bce 0xa9630180308547) (w 0x2c32153cd530061 0x91401842ab8baa 0x8e0118030848b 0xc2039c0730061)) (q (w 0x17541684247848e 0xabe3558030855b 0xc2159c69b0061 0x1be401842b98e2e) (w 0x85610a8030857f 0xc20f7c1ef0061 0x246401842c19762 0x7ce0f98030858b))) (q (q (w 0xc2041c0830061 0xd8c01842c798ce 0x76e0ed8030859f 0x93a168c5d5068d) (w 0x2dd4018424f8baa 0xbf62ea844085bb 0xc2185c3bb0061 0x17541b441198232)) (q (w 0xcc61eb8030865b 0xc219cc33d0061 0xd9c01842bb8576 0x37e06f80308677) (w 0xe720dfc5d5037d 0x17540c3433d8baa 0x23e2ea808e830f 0xc2052c5d50149)))) (q (q (q (w 0x175420042d785ae 0xd161b780308683 0x13ea015c02b0061 0x27401843478baa) (w 0x47608e8030813b 0xc2136c26d0061 0x544018409b8136 0xc60d1803082a3)) (q (w 0x1dfc3c4813d0ef9 0x55c3bb876f0e9a 0xd3613c800e8347 0x197c32e85a31899) (w 0x12944234351836a 0x23e46df43559072 0x150c628435781c6 0xd962198d6486c7))) (q (q (w 0xd9e401840909f9 0x5140c6804d11a5 0x13f41de810d0cca 0x16ec07880f70a02) (w 0x1fb400980c5009b 0x1fac24d87e50f2a 0x75a1b4c7e90eea 0x774163436f8512)) (q (w 0xe763e48aa68717 0x2dc21d0c1dd015d 0x193c27e84330c52 0x7a409043a589fe) (w 0x16fc1d285c1078a 0x4861c7839107fe 0x204440180dd05bd 0x6c41bb826a81bb)))))) (q (q (q (q (q (w 0x20442d0836683d3 0x33ac5cc877684d7 0xd9e1018d4085bf 0x1e421d2c2010f61) (w 0x22c463743a786f6 0xed603c87a50f36 0x1f8c3f488b10ee9 0x40a986da8777)) (q (w 0xf1e2ad82c48783 0x1dd21b7c5f306dd 0x176a1e4c7e904ce 0xb621e5c44f08e6) (w 0x114c5af42d9878a 0xf3610281e0878b 0x2ca1eac20f03c1 0x9ec5aa8a4105b6))) (q (q (w 0xf5e54e87fa8167 0x34a21efc59510ad 0x7021eac1ed07aa 0x7062418227155e) (w 0x20f21fbccf30391 0x134447987c509ae 0xfee0da81b3109a 0x6d424d85910bad)) (q (w 0xfec42684fd0366 0x6ec00484468367 0x38c3ff84950dba 0x6d6066877b0896) (w 0x1e340ddc4a50929 0x28843bf83fb8ef6 0x2b44230847b036a 0x6d6066844b01c6)))) (q (q (q (w 0x100604588af0855 0x9c01087510929 0x112c07181050012 0x22645e34405819a) (w 0x6b40d787a504c6 0x11ec20281030352 0x334071846103ea 0xc9409741af836a)) (q (w 0x29e0d9834d014e 0x34453850f01bd 0x29c6a083670c3a 0x360d987ff0002) (w 0x184c0f788f10765 0x104097832505f2 0x2b44003800d12a2 0x7d4230847d073e))) (q (q (w 0x1ffc0008093019a 0x2a8a006c1b3035e 0xb84287817902d2 0x23d400781bd01be) (w 0x25440ca809d0aca 0xa92053c1b3073e 0x2bc4097c2fb0a1e 0x29c054805d0c3a)) (q (w 0x10ac00681150c82 0x118423d847d15a2 0x404980cd03ea 0x97a006c1af0ffe) (w 0xfbc032891f025e 0x1ffc0008093001a 0x3606681f5035e 0x202ec1b30801))))) (q (q (q (q (w 0x126401080a7818e 0xee41d5844b0116 0xa1a054c461073e 0x247c0e7825d0406) (w 0x722063c0010852 0x121404e4115870e 0x24c48f81cf04ba 0x2760d980c7022a)) (q (w 0x2a404e8429014d 0x11840fa839f0772 0xd408281b501c6 0x23a204ec00d019a) (w 0x2741d5844b0932 0x38c066800d006a 0x1dfc36c8120801b 0x1de43b787890f1e))) (q (q (w 0x169c447409d8f02 0x2a64a8842a814f 0x8b405b815702bd 0x15f40ad802300ea) (w 0x2f3c0c0855f0452 0x35c00086d51826 0x4c07180a907e2 0xd40198007020e)) (q (w 0x2b44006810b005a 0xe8c1cf81f517de 0x1d6066846108f6 0x15f42bd83451351) (w 0xcc06b802d0856 0x226a054c1b3006a 0x2a7440140b78376 0x172c31e80b710b2)))) (q (q (q (w 0x304c5e782610152 0x40c0803301c6 0xe7c08380130896 0x11ec03a898715a2) (w 0x42c0fa8bef08c2 0x7ca054c00d019a 0x52429e80c78a1e 0x304c5e78d430b96)) (q (w 0x1c1f8842b0002 0x6cc01680350066 0x42c08380750152 0x11841d181f5001a) (w 0xcc1e04075819a 0x1c0638d428153 0x5f413680b6818f 0x200a05bc1b30002))) (q (q (w 0x31c0c080b71a02 0x5f413685670a7a 0x1d405480011826 0x2b4423081f5073e) (w 0x41c0198035005a 0x112c071810b0026 0x360d9800d019a 0x20ec40081271205)) (q (w 0x135c27188170f46 0x14042368d970706 0x1e3a016c4ff0316 0xcda01acc3d155e) (w 0xea203ac8470622 0x1741f68059007e 0x1660d988af0116 0xea202ec3a308c1))))))) (q (q (q (q (q (q (w 0x6cc008408b8366 0x3e0d9800e8023 0x2ca2005c1b30015 0x6cc57a40a98366) (w 0x31e0d98aa8816f 0x25ca066c1b30ee1 0x6cc5b640d78366 0x41e0d98bc8820b)) (q (w 0x217208ac1b31949 0x6cc09941218366 0x4be0d98daa824f 0x229a099c1b30521) (w 0x6cc29a415b8366 0x47e0d9811e82bf 0xafa0b4c1b30331 0x6cc38c41798366))) (q (q (w 0x6660d988f082fb 0x23aa0d7c1b31219 0x6cc0f741b58366 0x5260d981488377) (w 0x22ba092c1b30249 0x6cc08441ef8366 0x7d60d983e68213 0x64a116c1b30675)) (q (w 0x6cc19141938366 0x4760d9811c84c7 0x2ca148c1b30699 0x11cc69040b38366) (w 0x2a344cf838d071e 0x125422581708367 0x5c607682ef0512 0x1fac48e8c3f0391)))) (q (q (q (w 0x1cec28183cf02e2 0x2dc41382c10116 0x18f4183849b08fe 0x161c42881e704fe) (w 0x5c614f82690822 0x200c0e3835f07ed 0x22c11285330ebe 0x156c4298163018e)) (q (w 0x104440181710aae 0x4420b1c29f04d2 0x43e1fc810f0696 0x29e4265844b0501) (w 0x1344584823c8223 0x1262088c1310222 0x5c63bc881501f2 0x1de41cb839508f1))) (q (q (w 0xe5c1c98492838f 0xe5c1c98170844b 0x2fd40fa8c6482e3 0x7741d082a7052a) (w 0xa562cd86be83eb 0x1ff2119c2430465 0x1d4c0ed41c7838e 0xe541c9849901c6)) (q (w 0x205c0b887e5072e 0x71e40b81c7102a 0x48c0dd842517e1 0x77446382970806) (w 0xe642f041db839e 0x163a0e3c1c7072e 0x2404410429781c6 0x3a41448735044a))))) (q (q (q (q (w 0xa5c40a8003038e 0x5c43f287791032 0xe4418a818e8007 0x18402b868282e3) (w 0x16ec2f98ae880af 0x5e2030c5df05de 0x2cac3bf4185830a 0x18c40641c78e76)) (q (w 0x7a41b98120844b 0x7a62cb8263186a 0x22ca131c6190115 0x290c0da429783b2) (w 0x200a14fc20f17f2 0x13f2152c4fd19fe 0x41a0dbc4d1036e 0x7740188053040a))) (q (q (w 0x1404251802c820f 0xac61588494854f 0x286427e85ab1111 0x27c40142bf8a02) (w 0x27e38a885910a6 0xc0c22f42e1857e 0x12fc27e42f981c6 0xbee0c581391276)) (q (w 0x1fd2121c2430581 0x6ea18ac88712f6 0x62a036c1f300da 0xc8e001818f1b1a) (w 0x1240a0801d1525 0x63c0c584990946 0xcee00184530b76 0x143c1ec81050235)))) (q (q (q (w 0x9fc15188dd045a 0x4160f3830b058e 0x98440083591799 0x46e1c88aff071a) (w 0x17cc2c584e30c9d 0xc34184864102ea 0x86c424811b060e 0x8d40cb411b9082)) (q (w 0x97a083c107040a 0x1e416388dd0a66 0x63c16282d703ce 0xb02083c1070236) (w 0x46c287806b1692 0xd3c0f186408237 0x10dc1c8802d060e 0x1c4c2c0884304d2))) (q (q (w 0x9e411a827b0462 0x46c102837f04c2 0x1df46df828b020e 0x80438f402d8fd2) (w 0x4136802c820f 0x126c00984a3093a 0xdc41ba81ba805b 0x146c5b8411b8572)) (q (w 0x89c2c4842f155e 0x1d4421683c3023a 0x13fc24d84830e0e 0x47600184d709fa) (w 0x143c01580a1090d 0xa0a0bac7510936 0xa145ee83590262 0x135c050848703f6)))))) (q (q (q (q (q (w 0x1d4424d823b0376 0x5d626b8175032f 0x81414a84271599 0x72e0e5838c845b) (w 0xa84693426986be 0x1e4098829e84ff 0x1262141ca7713fa 0xfa142c2a905d6)) (q (w 0x2440c8806f03de 0x1be0018672807f 0x1aea0f7c00314b9 0xc48142958006) (w 0xb0600186bc8543 0x19a2162c0030cc9 0xc67642eb8006 0xd2e0018d1e868b))) (q (q (w 0x1520bbc00302ed 0xc1c040558006 0x4f6001813c869b 0x2f200bc003002d) (w 0xc05c40bd8006 0x21e00180868173 0x5821b2c00306c9 0xc00241618006)) (q (w 0x2fe00180be800b 0x4320d1c0030345 0xc09f410d8006 0x136001804c827f) (w 0xbba001c003021d 0x10aa087c63106de 0x82017c037005e 0x149c01040378666)))) (q (q (q (w 0x4660ea811886df 0x1e321c0c4370e19 0x31421c3c78f0142 0x9fc2a083938372) (w 0x34c568427f8c86 0x34e11d821f064e 0xc4431885d905dd 0xc140de81b4843f)) (q (w 0x1c0e68bf1011e 0x736162866c811f 0x2fe1b680bf071d 0x8f21cac92f0fe9) (w 0xd4a1cbc4d10cbe 0x2e0a114c2290462 0x5841c7406980d2 0x58627e84ff071a))) (q (q (w 0x116416083e500dd 0x132c28c84cd0032 0x4e609c8a8b0316 0xd461bd80c706a1) (w 0x2f721c7c27b0a8d 0xec2a743998262 0x2ff4181439f8642 0x9740a4825e8607)) (q (w 0xe86013801e84bb 0x2f424b83bd0a01 0x62a1a5c4e30696 0x7415443a38282) (w 0x186410b401b8036 0xa4c17942178c7a 0xc9c44e86408753 0xf0600980210773))))) (q (q (q (q (w 0x29e424382890731 0x1ce43948dad13d6 0xf0e39d873709f2 0x13441e7c4ff0e75) (w 0x17cc3a881e70786 0x170456d85bc87b3 0x197c2c385db0a0a 0x2c641be86e7149e)) (q (w 0x136426a8727052a 0x1c1c39c8453079e 0x1cec251849d0e7a 0x1d440f383c30e6e) (w 0x1cec14e83d90be6 0x126c035875086fb 0x1cec14e837d044e 0xa743a886170e5a))) (q (q (w 0x1b3439442278e76 0xd4a1bec73708a6 0x49c4ad865b04e2 0x29e4098837d090e) (w 0x89c320873b053a 0x1cdc39c849b0ea2 0x2354593872c824f 0xdf4268812686fb)) (q (w 0x1d4439d829d044e 0x36b439441278936 0xa74113837d09a2 0x1ccc3a8849b0e76) (w 0x9c413243c38e6e 0x32c1404327864e 0x196c193815112b6 0xf0c065c2c705ca)))) (q (q (q (w 0x89c093864106fa 0x126c3a8873b053a 0x6c1f441278e72 0x7bc03781890676) (w 0x1cdc39587290282 0x1b1402887390e76 0x29141fa80bd0542 0x2734251849d0e7a)) (q (w 0x1cec26b8a7908a6 0x14639b81270e72 0x5d2021c0430b3d 0x29d208ec197023a) (w 0xc8c0cd414192b6 0x27e417982090382 0xa241a985d10392 0xdd41148d2d17f2))) (q (q (w 0x5040dd821b17ba 0x29140988079085a 0x117c09b82fb031e 0xba4243811d0e62) (w 0x1cdc395849b0e52 0x1cec39c84d70c8e 0x1463a88051024e 0x25d205fc0bf097d)) (q (w 0x47601089c306de 0x4c1b7817d0d09 0x136409c41278042 0x4742418127097e) (w 0x12c425a877b0012 0x2094414879f0026 0x14425383c10f42 0x47614e849b0ea2)))))))) (q (q (q (q (q (q (w 0x2f74098836f017d 0x20a43cf80210086 0x47400486470026 0x1d441e080130f42) (w 0x2fe02884a70936 0x20e4028879d0efd 0x1a1208ec0bf104e 0x2714098893b02d2)) (q (w 0x1443a880090efe 0x2fc08e8803104e 0x336c1cc89c4826f 0x241dc877f0086) (w 0x126c08e8803026e 0x2fc41380510ea2 0xc3c1cd877e826f 0x2f740a0815a8273))) (q (q (w 0x71c098893b12ee 0x18440182890efe 0x126c41c811d08a6 0x4dc3f580ed0ea2) (w 0x2fe05f882700a2 0x47615181e70195 0x8411d87a10616 0xdb416741378026)) (q (w 0x4c4004811b097e 0x7ec11d87a117ba 0x4dc14e80210026 0x129c412849b0ea2) (w 0x143a09bc0bf00a2 0xd6403b821502c6 0x79c18382c7071a 0x8ec66d830b0546)))) (q (q (q (w 0x4dc3a880bf0936 0x19d426d82c080ef 0xe3418e83190142 0x86c03b885906c2) (w 0x1e9c24d823b19b6 0x209c25084ab1096 0x1d4405f883900a2 0x1dfa03bc1371006)) (q (w 0x200c03b87eb01ce 0x1de09b883900a2 0x2f7409889c50efd 0x126c11d81fb19b6) (w 0x2fc09b882700a2 0xb5a050c0770ea2 0x70c09c40e7823a 0x50a08ec7eb104e))) (q (q (w 0x72417781770626 0x1e45ee8bf90512 0x71c53b83a30262 0x3b442587a70efe) (w 0x336c076c21b104e 0x1dc05087eb023a 0x4dc05f80511072 0x1de1b081ca80a3)) (q (w 0x2864ad8b5d0c81 0x2fe1078c450495 0xd243bf81b70131 0x211a04cc051030e) (w 0xec41b411d8b76 0x209450c84fd0642 0x5a09bc835104e 0x2ac19089c50092))))) (q (q (q (q (w 0x16ec3d1877d108e 0x3a404c40ab80a2 0xcf402881370156 0xee01d84fc8133) (w 0x110c4888b1b0b05 0x165c53584210836 0x106c47240ab83d2 0x165c0558a6b0426)) (q (w 0x4e61bc82b88157 0x5a09bc051026d 0xe7c1a440178642 0x211a0a0c0510f1a) (w 0x1243d1883b002e 0x3a40c7818b04ce 0x5e09b80510282 0x1dfc19081fb0735))) (q (q (w 0x132c0758054826f 0x18142268473092a 0x200a075c2cd06c2 0x6ac37b80eb026e) (w 0x79411082cd0cea 0x18cc3188391071a 0x1e9c04c80511072 0x215c19088271096)) (q (w 0x5b408740eb802e 0xdd40bc410f862e 0x215a0a0c185026f 0x117c00b87eb021e) (w 0x3ac009809900a2 0x1442dd8736802f 0x9c09c4099802e 0x4c44f988e681d7)))) (q (q (q (w 0x3ac39882230316 0x1c9c04c88990e66 0x26600b873913ea 0x264075ca190e95) (w 0x26600b873900a2 0x1c9c2688b1909b9 0x1ccc0a38d690996 0x43e00b873708a6)) (q (w 0xc04087824d0229 0x5c39480e3060e 0x13b415a410f88be 0x35a406b87270c62) (w 0x2ac2cb873314d6 0x114c08784c30e8a 0x5c39b874900a2 0x12c1a2819c8157))) (q (q (w 0x22c41a1838906ba 0x7ec3998147067e 0xbe418081b90512 0x1cf4183831f0636) (w 0x117c07187490e56 0x1cdc39480f701e2 0x27fc535410f802e 0x43c26187450b2e)) (q (w 0x15a43a480510156 0x1cec04c80eb002e 0x5c39c872900a2 0x2ae10f84948133) (w 0x1ce4026c04d0bc5 0x1cac39e80510e76 0x5c087c7290e6e 0xd0c0fc82c4822b)))))) (q (q (q (q (q (w 0x3dc1ae829b0cda 0x51c44c81cb01e2 0x136439383390e66 0xc44111831f0636) (w 0x14401d84fd060e 0x1cdc3a4872b0e7a 0x1ce439d81150e86 0x26600b87290132)) (q (w 0x2643a580510901 0x5e00b873b002e 0x240938a030eb5 0x4c0d88051104a) (w 0x1d6a04cc827002e 0x10c5ee836f1426 0x5c0288009104e 0x10e41b80210026))) (q (q (w 0x136458481270eb5 0x209427e800909a2 0x84009801700a2 0x28644134115904e) (w 0x454412883700a2 0x1241fc82b0822b 0x63c27e83bd003a 0xd1c41c84970316)) (q (w 0x49e2dd87a31076 0x456028811501d2 0x27d4004811b0eb5 0x840098017104a) (w 0x1a8404c80428237 0x7ec08d80e30602 0x45400980170042 0x26606980168087)))) (q (q (q (w 0xa9208dc1fd01ad 0x79c185827709a2 0x20e4037834a8273 0xe0c26287a31076) (w 0x12540608049054a 0x63c24b801d0316 0x3040fd8bdc8183 0x4c424a844b0272)) (q (w 0x14404c81bb0316 0x45402180e9002e 0x134419884128273 0x50e152818b0182) (w 0x256c23b80470c7d 0xa044e281310142 0x74c07480510286 0x11e0218115002e))) (q (q (w 0x3040b1c4d10615 0x3b43f54169854a 0x107c00140ed9072 0x14041e487a31076) (w 0x74076826709fa 0x62c0c78049092e 0x11c0dd81690272 0x5c08a804301d2)) (q (w 0x16ec400400380a2 0x11e5ac81708087 0x3a613d827905c1 0x303c076c4270369) (w 0x77c118834e822b 0x4e6100874f04ae 0xef41e286910219 0x5b627e85010bc6))))) (q (q (q (q (w 0x1e040bac77d0efe 0xc02885250ef6 0x11941658bd082ef 0x1bd45a789331632) (w 0x178c3a683ad052a 0x134426984d509b2 0x286427e845f0f1e 0x5c31280510b76)) (q (w 0x1dec22987850f02 0xc0bb877d0efe 0x144504830a82ef 0x2dec3aa4185802e) (w 0x13643c8833106b2 0x5c02884fd09a2 0x14404c8a190f1e 0x1e3c0c281bb0efe))) (q (q (w 0x1dfc3be80511432 0x1df2001c00302ee 0xb12093c5bb024e 0x61608681778226) (w 0x1cca087c003021d 0x13440ac80cb1b5a 0x1cec39b81e70616 0x5c08780030e72)) (q (w 0x1ce439d805101d6 0x239a065c72d0006 0x39c14081c30c3e 0x5c50c81430e96) (w 0x2643988a530e4e 0x1cdc39c8051021e 0x26422f80030e76 0x32c0018729021e)))) (w 0x1c0030e52 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1425561),(1,152),(2,143617366974359995321851920390),(4,16711606407),(5,12081004679),(6,1728663),(7,12081004683),(8,12081004691),(9,1491030),(10,7859263322892843270280),(13,517972787932028935),(15,1053944579668435079),(16,1523798),(17,9003029023753044934770),(18,1135035756072149085),(19,12550856839),(21,124257364795506),(22,75262347574966918063013977),(23,114362766647431),(24,1121525515335147634),(26,9297681492835977404446),(27,704571),(28,129758144094347),(29,1139477232688496696),(31,64080484818918030582161553),(33,6862706757761451376662),(34,1116995523670524024),(35,788160724806656022),(38,284756435760206055206260326431),(39,2332739577933629964770504813715502),(41,1058470169058599082),(42,14942272559708702466054),(43,56825823015510043947835531),(44,7822311287950268309643),(45,1035930730847658123),(46,14161649810),(47,128104312660038),(48,616528899539132577154924429334),(49,1080966727188471920),(51,8892172917275381571719),(52,1040432131384664214),(53,139104932995288),(54,1058470169796796530),(55,1841990940500246534),(56,139101979648157),(57,9003029023752843591794),(58,9149990416965685207062),(59,824227455245213722),(62,8523238035801190350995),(63,563012082338594875),(64,7583760401),(65,9003006506854553919602),(66,69823804402924402805981206),(67,13903901385238838151036934),(68,1135037412252459180),(69,14228750536),(70,69823841746828046554751146),(71,6863013050369096925319),(75,4464621029226963460152),(77,824258247879999602),(78,9298240005710694187038),(79,1135039059976126560),(80,1121515067021893786),(81,9187518983037966016687),(82,6863013050369298194547),(83,138555109113945),(84,1139543212648243404),(85,4464630028179209642006),(86,1098999267974938720),(87,9298240006267967332527),(88,1121499123901980838),(89,9187564043225642967215),(90,828762946549137542),(91,136903761952921),(92,30226724568576032986357789),(94,15052993577442018517068),(95,9187537013379595411631),(96,9297996731064655274006),(97,134700644655253),(98,819718360006320198),(99,139103053611165),(100,842266599142613106),(102,12081062060),(103,846779545692635279),(105,136901480063090),(106,131951059468318),(107,16174973137),(110,9150422830153971982394),(111,1017914133247574130),(112,534854175943384603354314457224),(114,102816283967544),(115,1139547609419440242),(116,76169189621750410882277464),(118,111612511248556),(119,8486524694388450672815),(121,2332724718724998253256490438705158),(122,1053968764360220768),(126,1080966172666748955),(127,102815948316811),(130,9335174024060435013746),(131,102816082665528),(132,1139547611097555148),(134,14315123814493904920648),(136,75262532168530984310595614),(137,481935193410887691),(138,8670987630975693217964),(139,842259452384034912),(140,1139542659670909042),(141,1121531013564604530),(142,9150125555743046950934),(143,101167352152236),(144,129758144135340),(145,129207784300683),(146,66800678634040638034854036),(147,63227824889878),(148,833266547921461338),(151,842273747176202390),(153,102816418201756),(154,6936818046012461826194),(155,6899870508620455297138),(156,6899870508621059113074),(157,517972787932512298),(158,34155844189827211689476125),(159,309521583996730913870819229730),(160,8375664078812259500146),(161,56221728846893681352106006),(164,12081045675),(165,824242854582894678),(166,1121498023584800798),(167,3288653839),(168,626472924513706957667309092978),(169,10268844175),(171,102265050619926),(173,12081004715),(174,9335137998015013806255),(175,1139513522142986379),(176,30226724573080182369525786),(177,1139547606533161053),(178,66800826086393288456257672),(179,4243192539750297198647),(180,616550360997818365401763143702),(182,34760380900124920679956567),(184,788221198013292566),(185,9150670557827942711496),(186,4243210559096676343838),(187,963149692687377280480303005702),(188,846779546028163186),(189,1058442131310518414),(190,102816418078859),(191,8633913992245639495719),(192,1058448728514551943),(193,837738257751687185),(194,145657470359732989718342727961833950560262),(201,1121523864255766681),(204,1085496714893582478),(205,1819518574713471015),(208,111613115228333),(209,1080966175620104214),(210,94018043199622),(211,98416089710726),(212,124804368777350),(214,95117554827398),(215,1121498023584948377),(217,309521281802300121994276339746),(218,98967791960206),(221,12081004658),(222,100617462112370),(223,8634112118189758013490),(225,102816485367922),(229,824191721117311002),(230,247603725516224686323537100806),(233,136905640812658),(234,139104664068210),(235,134154512908402),(236,126456052375686),(237,75264303281159090401042546),(238,129208120270962),(240,15705333875),(241,134705409581170),(243,139104933027954),(246,127005338452103),(248,132506990280847),(249,124257364779122),(250,72544220187026724446658674),(251,138550948364302),(253,102816619585650),(254,136905641074802),(255,100617327632498),(259,806240550701359238),(261,828762948696744074),(265,15436898419),(266,9335174026808475754610),(267,9298280537014675087475),(268,1053944578930204810),(270,842273746773524594),(274,1080964527627829306),(276,102816216883354),(278,132506923163821),(281,134155586969714),(283,9298280541962477576307),(286,16912195614),(288,1085470876840091821),(289,1139547610090774642),(290,8338757084265414074482),(291,9335133493863080435826),(292,76171514195260712118812787),(295,9334894774494520754291),(296,9298276030114096889970),(297,4464634545523806445655),(298,66526963753040),(300,6457126068525012869142),(302,98967791911054),(305,1121531011081502901),(306,846779546565165170),(308,824191169482432538),(309,136351925370938),(310,1121515066619011186),(311,842269349196734606),(312,15906275499),(313,8120508433),(314,100617461899411),(319,5050854837628077057980557362552935),(320,1121511768487010418),(321,8670811983986913894431),(322,284758551601733291993645637683),(325,12081004634),(327,1139547609419407541),(328,810745251450986635),(330,1824012830304206920),(331,71032878246906568029356166),(332,76171477306278366437310636),(335,1058448728514576526),(336,1747451636638908488),(339,623978000163542929032113020950),(340,517972787932479526),(341,6936818044912748806259),(342,6973707030560253460595),(343,124255217016946),(345,6936818041062914310258),(347,1121515068766724249),(349,1139527816330846322),(351,9298239956231530438744),(354,1751918947952836614),(360,8634112117639264075814),(364,463924643528056905),(366,1121520566325100658),(367,6862706757209615163430),(372,4612122917624860860447),(373,1769933346462318598),(374,136351656124446),(378,1139544861378838715),(379,3209985700644453081103),(382,8855491124144945102898),(385,100617462005910),(389,1139547609687761010),(394,1117024661197946928),(406,6899902032168512184435),(408,1139531664151781490),(410,9150422830152025587743),(411,265743168031678486),(413,284757040223115861967535071254),(414,942181),(416,1103484175300837491),(422,307045703955184262902748815448),(424,1139543210299138205),(426,136345482371159),(427,8523197499000792277015),(433,4464630041924447559718),(434,279804675603033005058632851490),(435,96768768712843),(436,119309226369078),(437,9150625492691255181462),(447,8671005642625155195053),(448,6862837375895211745338),(449,1135009369000501275),(450,136355549880529),(451,9298131856645998207006),(453,1099007517198622834),(455,1139543208621351069),(457,752164366870970471),(458,8855274924974552252467),(459,129754989305886),(462,71031291804394381372506166),(464,128655142805639),(465,50029859618835),(466,8486344547104082747565),(467,1139547609687826589),(468,517946396431925270),(472,1468229558448218118),(473,8633913992245639692430),(474,6862977005628689563782),(477,102266795638798),(483,9335174024612338540658),(485,517967839459205205),(486,1022413334291767411),(488,455616341874975883689278439560),(489,138550948626493),(490,1040434330004938867),(491,1135007165615358000),(493,806240551976616082),(495,138555109081181),(505,9335151511563211866289),(509,1116946039405002774),(510,1058448728716075162),(511,62128917159984),(513,129207784521908),(516,102265051127866),(517,8375646064413279936594),(518,824258249356419210),(519,1035927976699158551),(521,102265050619931),(523,1117021362663014448),(529,837769589873172507),(538,6715317454405764374542),(542,4612194984015662809105),(546,136351656149022),(552,1121523313090437255),(554,8634112156672665083962),(555,70729023424472431063023751),(557,8634112154473641828406),(558,127005405601927),(563,1035927981665894553),(570,1121528813870252205),(609,544997683829080120),(622,139102986330284),(623,102816485187731),(626,134702725169291),(628,129205167054904),(629,1121523862846480534),(633,8634112117638122848286),(643,194620672491619),(647,15705358563),(652,53332421484570),(660,616565474858486804938088595623),(675,1139543208688459933),(677,1515697),(680,4280162589091381600311),(691,136355549880520),(710,563012082808397901),(713,136904701657289),(714,1135043453593067613),(725,9297807593624872656977),(727,8633913992795529773222),(733,517963990832963606),(747,136351522848857),(763,3837386691975249059863),(771,136351924822074),(789,9187564043223696793773),(821,111060204527687),(822,14315123789751604543522),(823,2312442300355490579888528234397714),(831,66526963794007),(835,6715317457154812338207),(838,55616491349509745386061958),(839,3187043),(844,4243233078744281964594),(849,824258249557745814),(868,32039338462675541940101126),(870,414381199000559647),(875,129206173704365),(878,80273610948638),(879,126455918198886),(882,14832705692),(893,1116972981198831736),(911,102816082640952),(935,842269349196906635),(978,80273610948698),(980,80273610948704),(984,1035927981665935530),(988,8670987631525918793884),(992,127005874855996),(994,138550546104444),(997,1121515066753458342),(1006,62128917241929),(1008,1116978476005122078),(1099,1117019159009239136),(1100,50031738740758),(1101,136351925075990),(1104,837722313356206107),(1106,544999334170386520),(1110,128656485195914),(1112,50031738740750),(1113,1058448728514674830),(1115,842269349196734603),(1116,828762948495417479),(1120,409875398806396959),(1121,1058439924568932382),(1123,1040455772025577647),(1129,517963990765748250),(1130,1139547609688113333),(1133,1139543208419590174),(1135,1139543212648366288),(1138,1139543212648317130),(1140,80273610948694),(1142,1134987379708313724),(1143,1040432131049119914),(1146,1085495065290580110),(1148,1040432131183337622),(1149,136345415245854),(1150,136351656386614),(1151,136351656443961),(1152,1121496924475826326),(1163,9298280537558256320614),(1168,1035891143059628115),(1173,842269348726947979),(1177,1053905541636317214),(1186,842274297670213779),(1189,16912711773),(1190,129206173802669),(1205,8633913992245169733770),(1214,544997684231733304),(1215,1139543212648317098),(1218,1139531660124684344),(1220,517967838720778295),(1223,139104060407989),(1224,103915594293390),(1228,1134992874514653275),(1231,563012083009683516),(1235,131953543487632),(1259,414381198463688735),(1262,8892375597952793968813),(1263,134702725243050),(1269,522480784801194034),(1278,47832447049754),(1284,14831853656),(1286,563013732344275035),(1290,131957033582792),(1292,68725987041368),(1296,1121530462130856089),(1299,14563418204),(1301,8486439133692984148102),(1312,1121530463808970968),(1313,102816485294234),(1314,68725987041360),(1321,409875398537764893),(1323,100067639132214),(1332,1450040),(1333,132506990542904),(1339,47832447049742),(1340,517964540790104090),(1341,10133692442),(1348,134697892724818),(1356,136903694680181),(1358,8389091376),(1360,1139543212648267957),(1374,9150670557827942441133),(1375,132506990280849),(1382,1085463729074946190),(1383,846779546028187787),(1384,14564352146),(1390,136901546647657),(1399,132506923581645),(1400,1040432681274704047),(1401,8486322025257252274310),(1411,1139544860908806325),(1416,842273746773524627),(1419,10402127894),(1427,139104597278893),(1433,103366643761299),(1440,1139543211641249949),(1450,1121528813870317752),(1456,819707914578288666),(1470,98416425255046),(1473,1040432681274695830),(1477,139104060121269),(1495,9335169526511208620205),(1501,396364601467789343),(1503,1139547609419391129),(1507,102266662387770),(1512,12081004574),(1513,1121530463741853880),(1517,9298244509318241452204),(1523,102816753819818),(1531,1139539913509036205),(1532,842269349196808334),(1537,9297978721614351261750),(1543,1058470170803527855),(1544,977328953398583327),(1546,103916399468574),(1549,1085496717980590253),(1553,130303873360038),(1555,563016480385097815),(1563,53332421509149),(1568,1139544862318485692),(1570,1103511113872875695),(1576,517972787999858726),(1585,75264635363083714307678358),(1589,138548934877272),(1596,136351522848888),(1604,522480785270988887),(1628,9298240006267967250602),(1629,1040432681274720431),(1631,127001244287006),(1632,517946396499173398),(1636,846779546028318867),(1637,62128917282833),(1645,12081004640),(1666,563012082338586641),(1669,1067480117562171565),(1682,1040432681274515591),(1683,6863017558368784269427),(1696,96768768688267),(1697,8633913992245169700999),(1699,1121530463808970936),(1716,436899197137412125),(1750,3579082731498989117471),(1759,100061598179351)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2076283 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x24ac00bc9450169 0x63c0b88079060e 0x1d3c0d340518006 0x38c09788f900fa) (w 0x1dec01381cf00a2 0x1f600180130042 0x181c4958d25002d 0x5c444c8079060e)) (q (w 0xc00081cf031e 0x97421488c6802f 0x5c07180690816 0xc00081cf08a6) (w 0xbac0cf8084802f 0xec414f86c103c2 0x4c430383bf003a 0x12641d180790092))) (q (q (w 0x3e453b89fd1182 0xc000801711fa 0xd5447d84530a4a 0x5e001800100fa) (w 0x29dc47f82f70721 0xf34477401d8fd6 0xe442148261118e 0x23e4183825d019a)) (q (w 0x40e78b8300d2 0x5b400e40698006 0x5d419e80f90fd2 0xcf409380e300d2) (w 0x1494001800100fa 0x15c0ab4017802e 0x80c6a3828705a6 0xd0469382ad07b6)))) (q (q (q (w 0x2c4071810116fa 0x11445c18cbb15e2 0xc0008329039e 0xb6c0cc4057802e) (w 0x6d203eca4116aa 0x2002042c0a117f2 0x17742ed829308a6 0x1634150868f0a0e)) (q (w 0x85c32085410be6 0xc5df832b0706 0xc1c2944099867a 0x97c12d8259046a) (w 0x108c04c81b5040a 0x15a414f807d01fa 0x1e40c581310a4a 0x2f6a03ec013031e))) (q (q (w 0x155c059806b11ea 0x193c27c85bc816b 0x19042c485410be6 0xcac04c8383042e) (w 0x127424d8003177e 0xcec40040998946 0x6e4179819f0526 0x3f404c81b50766)) (q (w 0x63c03c818b0846 0x128c03e40998026 0x1f624d8013093a 0x262065c8a11071) (w 0x214065807d016a 0x62c0c7813100f2 0x126c02b85250002 0x63203ec003002e))))) (q (q (q (q (w 0x26628c88d30d92 0x624211839d0869 0x3c42b480990262 0x2d607c879501ee) (w 0x2f408683e30991 0x1fcc089806f058a 0x1e543f584a3016a 0x3e407880f71b7e)) (q (w 0x419e807d091a 0x1f602b80130006 0x3e46df816d0fd5 0x4c03e833d024e) (w 0x13a02bc52500ae 0xd02027ccc10712 0x288465d80b10202 0x419481cf00d2))) (q (q (w 0x266453c40698006 0x2f440988c1506ee 0x230c05f83fd069e 0x1f63bb877b047e) (w 0x2f4436e83771991 0x17cc01a8bbf02be 0xbc43c483070c82 0x14fc29c81b90aae)) (q (w 0xf5403e81e10f0e 0xeac14482930eee 0x1df4229849900c2 0x146201ac0030ef6) (w 0x141c370829500aa 0x2a644f5405582ce 0x1f42748289060e 0x14942b480550eee)))) (q (q (q (w 0x1563bd876f0f02 0xb7c5e8809102fd 0x1904183832b01aa 0x1ddc2a885f31482) (w 0x1f6001877d0ef6 0x2cc035862b17b5 0x44405040918aae 0x267c3c740a18ef6)) (q (w 0xaac1278359047a 0x1e240508bd10402 0x1543c3807d0122 0x1a43ba803501f6) (w 0x5b424d849d0946 0x1e043bf877b0efa 0x1494001800100ae 0x52c0974017802e))) (q (q (w 0x10a01ac0030042 0x4c30387e301f2 0x3e4055811c8087 0x109c36b4037806e) (w 0x156102825704be 0x15e5fb8cb900a5 0xe9a034c1a11299 0x13c54e407d818e)) (q (w 0x24619480a2809f 0x66201ac0350025 0xea2051c003081a 0x157413140ab81f2) (w 0x2f1c19581930c82 0x31e2058c003016e 0x482059c003081a 0x28a05ac5971542)))))) (q (q (q (q (q (w 0x28e09188e5084e 0x2fe001840d178d 0xc47682750f89 0x47a066c003014a) (w 0x3560018129081a 0x47c13a86cd0db9 0x309c26b80b30652 0x114c05f8003014a)) (q (w 0x336a059c03501aa 0x28c06680b3081a 0x5c1098c1b0246 0xfea051c0030002) (w 0x29aa059c45313ae 0x2cc42387e90622 0x4ac2f980e301ba 0x2e2c1bd80db1882))) (q (q (w 0x56c1ee84d10dca 0x42446f8173016a 0x23941f0841b0152 0xd4577859712fe) (w 0x5c10981231836 0x2a605180030002 0x1e32021c0430eed 0x23f425280b39182)) (q (w 0xdc60184ca816b 0x28643c740bf828e 0x114c05a80bf019b 0xd5401b87e8817f) (w 0xd402180bf0efa 0x5c10981231836 0x2a405180030002 0xa4c07c8060806f)))) (q (q (q (w 0x1b32030c4530ff6 0x114c03080bf89ae 0x2f4415b808a80c3 0xd4577823700c2) (w 0x5c10981231836 0x45206ac0030002 0x306c09180a3081a 0xc00080170426)) (q (w 0x22c15b828a8147 0x2c405b823701aa 0x306c57780a9006e 0xc00080170426) (w 0x23043f540378146 0x2a641c877f1006 0x48c60d8035006e 0xc00080170426))) (q (q (w 0x8f453c40378146 0x4ac1b482830efa 0xcb40c0802901b6 0x290c14b88b30262) (w 0x4540ae8be7084e 0x28c01b820f181e 0x40918c1b006a 0xde00b82130006)) (q (w 0x100a02bc20500ad 0x48c001840d01da 0xbb426187888147 0x1e5404c40b18f1a) (w 0x16ec07c80f101ee 0x26605a80b1028e 0x210c3f483110985 0x10c04c8355108e))))) (q (q (q (q (w 0x28c09180350ad2 0x5c109803700ae 0x332a04cc0030002 0x5141628087021a) (w 0xe8c0c783bf075e 0x3e424c81270316 0x202440287990fc6 0x411f8777101a)) (q (w 0x295a05ac4530006 0x28c0308bbf1182 0x48c01b8057006a 0xc00080170426) (w 0x17cc0a6864080c3 0x1843ba82930bbe 0x15c01a84530146 0x5c1098123006e))) (q (q (w 0x16ea030c0030002 0x1fc3c740d581f2 0x3543c480dd847a 0x2dc1f5857f0b3a) (w 0x2d4030849b06d2 0x15c0518123006a 0x400b8213006e 0x6d2030c0990006)) (q (w 0x126c32088490c2e 0x49c1838079009e 0x1fa46df8337031e 0x1843be883b1002) (w 0xd42b4823f0132 0xdc02b80a30246 0xc00080170426 0x28c09180350152)))) (q (q (q (w 0x5c109803700ae 0x592027c0030002 0xa5c58387b9007a 0x290c4ef8373050e) (w 0x2bc02984270836 0x13c1078c0f022a 0x401b80570146 0xde00b82130006)) (q (w 0x220435182890d31 0xc01084a50bae 0x3c407b82c4807b 0x190c02f87ca809f) (w 0x2882029c0030652 0xc24d848b1512 0x3c407b806e80bf 0x5b419d8519017a))) (q (q (w 0x1a8c26e887a80c3 0x132c07184d109ae 0x51c36f80030b76 0xa3c05f89168133) (w 0x126c25288790c86 0x202436f83250132 0xc3c2883f1242 0x38c44d40998042)) (q (w 0x841aa84a5007a 0x9843138390807b 0xf7c01281bf18a2 0x137414481b90532) (w 0x49c07186a30606 0xf427e84d10042 0x5c2d980030132 0x441da40a3806e))))))) (q (q (q (q (q (q (w 0xc000800f036a 0x21040128dac8023 0x17c282893308aa 0x8424d8053051e) (w 0x1504628802480a7 0x13ac26e81b900bf 0x38c26886a30606 0x28c029812709fa)) (q (w 0x26405280210022 0xdc2d980030002 0x44c0304099802e 0x24844398809028e) (w 0x216c030c7af107e 0x8401b80170f0a 0x210461388808147 0x7dc2e9854118a2))) (q (q (w 0x6e456680790842 0x2ebc55e8c23045e 0xc000827b0042 0x82a054c037002e) (w 0xc40586990512 0x151c01240af8042 0x2fe3c387651b5a 0x14146288add0bb5)) (q (w 0x114c0578d69017e 0xca469381b90042 0x2772057c1b10006 0x314413f85410976) (w 0x6e405788410f4a 0xdc05483291a4e 0x9ec1b381b1014a 0x28c00180010132)))) (q (q (q (w 0xd641b080ac8133 0x29e40e585f309a2 0x1dfc22980cb0bb6 0x26440180f51072) (w 0x26601b80170042 0x290a051c1a513bd 0x83400780e3162e 0x1dec0018035025e)) (q (w 0x96c11c81f0801f 0xd613d82010482 0x83402240a5801e 0x139405140a98df6) (w 0x2a41948a21023e 0x4bc080849b094a 0x4bc07181270006 0x405280a38742))) (q (q (w 0xc00080350006 0x40c028877e806b 0x146001800101c6 0x2c44033874f0f51) (w 0xc0008051025e 0x1405d83a280cf 0x1a6408985db0586 0xebc41c877f08a6)) (q (w 0x3d403381b90552 0x209c3d38851109e 0xb8c04c8333006a 0x115a01ac037002e) (w 0x2cc1aa40678066 0x4c252804311fa 0x16bc2e58a2a8133 0x1ac0ec8643046e))))) (q (q (q (q (w 0xdc24d8099035e 0x5c0498af300ca 0xd400380030002 0x140433580c4814b) (w 0x24c5798065014a 0x4c0018001000e 0x1dd2003c017006a 0x63c3be87770aa2)) (q (w 0x190409585f301c6 0x1e41da832b01b2 0x457980110082 0x86400b80130006) (w 0x36c0ca4065806e 0xa4195812d0256 0x1946a1800b00ce 0x1ac3d8823704fa))) (q (q (w 0xc000849b0132 0x1c10c8017006a 0x26241dd4029806e 0xdc02184170a0a) (w 0x235411b80648087 0x86401a87b104fa 0x5c00880030002 0x3e411e4065806e)) (q (w 0x19425e836906a2 0x10c195868d032a 0x4403c83b501b2 0x134420780e315e6) (w 0x49c062849109fa 0x1ec413e82610026 0x86400b80350052 0xc0008037000e)))) (q (q (q (w 0x263c02f85cc8087 0x6e401783f1080e 0x10b40218d430016 0x13f4280840f09a2) (w 0x40038029024e 0x4c01b80170006 0xe4c2074007806a 0xe5c01282a70766)) (q (w 0x134432f8abf0842 0x17442a0842d09fe 0x119c117822b0b9e 0xc000800704f6) (w 0xd40098037002e 0x3d40b38838800f 0x1c005c8030fd6 0xd40098037002e))) (q (q (w 0x4c403c8084800f 0xe92014c18b031e 0x103c19d402f84f6 0x10e3c287af107e) (w 0xb1409d83e30541 0x44c0f5801b0746 0x1efc07c8a7708a6 0x23f41aa80451102)) (q (w 0x1200dc33d0026 0x295c34c8113057a 0x3c407b87950fe6 0xa42468dbf01f2) (w 0x4c00180010036 0x2f42002c49b0666 0x143be878d0142 0x126c252849d0946)))))) (q (q (q (q (q (w 0x6143f9405f8026 0x2eec6df80f10f2a 0x261446d40658026 0x1dd4279823d05ce) (w 0xeb41d7849100ca 0x49c27e80c509a2 0x4c19e804300be 0xd40018001005e)) (q (w 0x17e01b8017000e 0x18941df846f0009 0x745dd85db050a 0x20e43bf84530d32) (w 0x214442787eb01ea 0xbc009803700be 0x1c01a80030002 0xa540cd4005802e))) (q (q (w 0xd60308784800f 0x8401a80530079 0xe8400b8011067a 0xf601b80030002) (w 0x318c1ef83630049 0xb5426e81b905fa 0x134435183030512 0xf409384fd01c6)) (q (w 0x41d08011064a 0xcf401080350006 0x4600b8037000a 0x43407880f702ed) (w 0x22043df84531b5a 0x181c1aa889b0f1a 0xf601084a3094a 0x1154420848f1131)))) (q (q (q (w 0x14ac628852d1266 0x190c69385410372 0xc24d803d0652 0xdc19e8021006a) (w 0xf600881b1002e 0x2c9c22985051511 0x13442ca88471102 0x21043d9804c80a7)) (q (w 0x1edc026884280bf 0x22940cd8362809b 0xb6414a804d012e 0xfe402f85050796) (w 0xd8a026c4fd0a02 0x10cc04b88a5000e 0x1df43c4878709a6 0x14041fc833d009a))) (q (q (w 0xa240df400789fa 0xca463189010be6 0x38c0038053009b 0x86c01e812709fa) (w 0x401080350022 0xdc002833d0006 0x10dc61b4011802e 0x22dc07f87110eb6)) (q (w 0x1c7c183894511d2 0xc412800f0402 0xc0518000801f 0x6fc1448134806b) (w 0x251412485f306ee 0x129402283291442 0x8040d880030936 0x14e0b6883e807b))))) (q (q (q (q (w 0x14c003804d0089 0x80401e812701c6 0x18c00780350436 0x41d0833d0022) (w 0xdc00b80050006 0xc041838080800f 0x44c0718289010e 0x1a6407880f71162)) (q (w 0x20e43bf84531132 0xc000823f1006 0xc12007c7a7104e 0xca45e9401180a2) (w 0x440dc82d1112e 0x1a642ed82890be6 0x3d4007883908a6 0x209c428884f10a6))) (q (q (w 0x5c0028003000e 0xffc0794007806e 0x7142f0814f0092 0xa4c53b89fd0156) (w 0x461ca82fc801f 0x21043f988c11015 0x44c3ca804e806b 0x59c6d68899021a)) (q (w 0x141419e8453016a 0x1fa201ec0130086 0xf43d18801001e 0x10c19e80350a0a) (w 0x1400380110026 0x1dda007c017006e 0x1df43ba893302ce 0x1f7400740358026)))) (q (q (q (w 0x140218011006a 0x1c0098037002e 0x4c01b80170016 0x3e4014400b800e) (w 0x15042fb8028801f 0x3222008c49b0c7a 0x116c00887e90be6 0xc000801b001e)) (q (w 0x2f42008c49b0026 0x17cc3208307020e 0x1e3422980a10bb6 0x128c008877d1266) (w 0x424d84a5093a 0x4c021800b0006 0x4600b8007006e 0xa3417383650721))) (q (q (w 0x1dd43c484f309a6 0x1244032877d0ede 0x140406283ad075e 0x10c008812709fa) (w 0xdc00b8005067a 0x3a002c0070026 0x1dfc229801d1822 0x2c00287eb1072)) (q (w 0xc00080070026 0x21240c18712800b 0x2e21e870a800f 0x73c19281bd05fd) (w 0x1d52007c0050006 0x1e543f587e30172 0x62c07c8dbf0fda 0x351a008c4130042)))))))) (q (q (q (q (q (q (q (w 0x14001832b03a6 0x40078010802f 0x19fc408401b8006 0x2e0a014c8030042) (w 0x1024014832914f6 0xa620980030002 0x108413d8d0b0ba1 0x73c002825d0376)) (q (w 0x2e0c07181a2806b 0x1dac25284c3060e 0x401087670ec2 0x1f0201bc2690006) (w 0xdc3af885306be 0x104c00d8029006a 0xf6a014c0030002 0x32ec578814903fe))) (q (q (w 0x40e780290652 0x6e00d80050006 0x11d42ab842111e9 0x6e00d80108053) (w 0x140018a7b0135 0x7fc0d640378826 0x7c1b38251007b 0x8b45d7827b0a1e)) (q (w 0xd32021c0050376 0x1d843b584a505d2 0x9a43b1875d0ece 0x1262098021000a) (w 0x124026c2690ebd 0xc000826b0086 0xf4c0b040498826 0x1e642048757020a)))) (q (q (q (w 0x104c0028803100a 0xba4082876c809f 0xca413480050eba 0x6ec027804d0006) (w 0x1401b80490652 0x4420980210006 0xe0412a40118036 0x2e0c5788b7d0522)) (q (w 0x130c1838d251976 0x200c4088607044a 0xc000800f0042 0x63c0ff83568037) (w 0x1e404983b51162 0x1402a83b3003e 0x6ec0018001039e 0x3c01a801b000a))) (q (q (w 0xdaa00dc0030002 0x24c0d681ff0202 0x6ec02a801f0766 0x40e7800f000a) (w 0x81c1d9401f8006 0x76c65d8b830376 0x3c00d83290012 0xc0008005039e)) (q (w 0x200450688128037 0xd5424b40359006 0x10aa01bc0211132 0xd401b83ab0112) (w 0x75c2c385f303aa 0x24c1f782111a82 0x38c006850f0072 0x6f406f88b90352))))) (q (q (q (q (w 0x6c419282750136 0xd60018001000a 0x89401bca190699 0x202440288110c0e) (w 0x400288031002 0x29c15f40498006 0x413c82350cbe 0x197c128404d8006)) (q (w 0x81413881ff0a1e 0x1341b3825b034a 0x22c403c8dad09a2 0x1400180010376) (w 0x1ec13981cc809f 0xaec045803f0e2a 0x212c42b885900e2 0x23c0dd804f0f4e))) (q (q (w 0xd641b0835b06ba 0x1e400c80e301e2 0x51c45888990396 0x10c0248021000a) (w 0x4fa00cc0030002 0x11cc326843306ca 0x19fc1a6897d0592 0xd54421825304aa)) (q (w 0x20ec41c883f108e 0x10c01080190f46 0x14008801b006a 0x174200cc0030002) (w 0xfc386403584f6 0xd41128a151a0a 0x17cc0fe864f0b0e 0x10b424d86410c86)))) (q (q (q (w 0x204c26b8a451432 0x44018801020a 0x34c0dd80030652 0xf4122403f800a) (w 0x8b413d850f06ce 0x2400183290002 0xf600280d30376 0xd9c03780bd01d1)) (q (w 0x7fc1a181ad0096 0x3c407b89010512 0x21bc458889901c6 0x134426a830b0f86) (w 0xc00082e91b5a 0x34c0dd80090042 0x6c00c803f028e 0x2162004c0050022))) (q (q (w 0x51c004810500ee 0x34c0dd80030652 0x4400d8019007e 0x6cc0124009800a) (w 0x54c0bd836100fe 0x210c08280071092 0x243d1883b1072 0xca43128001007a)) (q (w 0xfc06981bb0006 0x14008801b0032 0x2619a8020800f 0x36b43fd84d10661) (w 0x226400e80f905d2 0x6601080050012 0x1fa46df80751001 0x96a00cc0190037)))))) (q (q (q (q (q (w 0x2d0432f804d04e2 0x1fec2688a571322 0x1e407c82e91b5a 0x244588899003a) (w 0x6401080030002 0xe2c12340098036 0x14198837b03aa 0x141c781ba8033)) (q (w 0x77402b81ba8037 0x1c004401d800a 0xa45e340098022 0x126c0604025802e) (w 0x14001826d0032 0x19bc17940198042 0xecc184830d0372 0xe8c0c78079008e))) (q (q (w 0x640dd801d0436 0x140018001004a 0x3e43cc88051002 0x126c0a140198042) (w 0x84002800304da 0xbcc0e282c4804b 0x6ec10d866f0cda 0x514184830d004a)) (q (w 0x20241d1818b008e 0x20143cc80f90032 0xc00088010fc6 0x6ea00cc0050042) (w 0x5e00280170052 0x6440a9805912d5 0x14c429985af134e 0xc425d82330c7e)))) (q (q (q (w 0x6c413681d30656 0xc0008005002e 0x36b40b187fa804b 0x2dc1e3402985d2) (w 0xc1858071018e 0x23040144031800a 0xd840d94029800a 0x214c42c8851007b)) (q (w 0x210201fc7a71096 0x20ec4218849007a 0xc401f80290f46 0x5c01281bb003a) (w 0x189401080030002 0x4400380090032 0x27f41eb401d800a 0xf454e8382807b))) (q (q (w 0x166406b85d104c2 0x18fc03e850f142a 0x12f425d80b70466 0xc13681d30656) (w 0xf600c80050042 0x143c01a811b00e5 0x9ec233837f04e2 0xd600280030002)) (q (w 0x79c10a850f0045 0xdfa011c005020a 0x1401f809f04f2 0x5a201fc0030002) (w 0xfc0148dbf005a 0xf40dd80350046 0x243128019003a 0x840018011000e))))) (q (q (q (q (w 0xd844cf4007800a 0x461af84448013 0x443a68a090661 0x140078a190f1e) (w 0x1e3425280030002 0x1f843bf40118efe 0x286400d878e8033 0x4400c801f0162)) (q (w 0x1ddc3be80030002 0x1dfc010878d094a 0x28343c74011800e 0x75c2c385f303aa) (w 0x1034006850f0072 0x9d404d81bd01be 0x663be80050006 0x6e3c080370f11))) (q (q (w 0x1e1400d80190085 0x1df43c68021094a 0xec3c74019800a 0x4400c82ed1432) (w 0x12943be80030002 0x1c3bf80210f1a 0x2611e80088023 0x1dfc012813d0e99)) (q (w 0x1ddc3be876f0f02 0x400880170f12 0x1e3a00cc0070006 0x4f43a680310012) (w 0x32fc3c4801917a2 0x1dfc0018001002e 0x1ddc3be876f0f02 0x260028011000e)))) (q (q (q (w 0x18fc50a88db0199 0x74c195849b097a 0x1df400181b104da 0xe1a00cc0050c4a) (w 0x1e3c11e8a190936 0x18943be8329020a 0xc3bf801917a2 0x8c06e401b800a)) (q (w 0xd43c4813d0e9a 0x2400c8bd10036 0x1df43b787810efe 0x1e00880070eee) (w 0x23408080930349 0x7ec013821d04ba 0xc0e7800f0056 0x20c17a4009800a))) (q (q (w 0x140f9837303aa 0xddc067825a801f 0x3c099820104f6 0x1e34529876a8023) (w 0x13f41aa88fd094a 0x2400cc94b0026 0xc00080070022 0x2400780188023)) (q (w 0x6e0018001000e 0xfcc06181950d19 0x96c0bc810b04de 0xddc0f68b33019e) (w 0x7d419781330402 0x400280070012 0x4400d80190006 0xc00080070012))))))) (q (q (q (q (q (w 0x4c26683548023 0x1294316401989fa 0x75c2f9801907be 0x10ac1f083f100ba) (w 0x74429e85cb0a82 0x4c41db809508ba 0x7740a08acf0566 0x70c26f800f06e2)) (q (w 0x1c004801303e6 0xc00080050022 0x6ec1ba8240801f 0x40038005001e) (w 0x10aa007c0110006 0x14f41c28567115a 0xacc1db809503a2 0x240fa8371159e))) (q (q (w 0x7b41594019800a 0x6ec00dc20106ea 0x440078019000a 0x3e00380030002) (w 0x9b408c849b18d5 0x3c0028017000e 0x90a008c0030002 0x1407381e702a2)) (q (w 0xc1c0f180e4802f 0x80400286430c7a 0x7b409c8533144e 0x252c00281bb0402) (w 0x40488011002e 0x66003800f0006 0x42c070801505b9 0x32200ac0050006)))) (q (q (q (w 0x8ca00ec005055e 0x10400a83d10c72 0x80400e810b032a 0xc00080050376) (w 0x54c1374015800e 0x7b400c8593002a 0x24400881bb0402 0x3c00180070002)) (q (w 0x2b441364011800a 0x14001828109be 0xc00d8000802b 0x1c00880150376) (w 0x16a007c005001e 0x3440068155025e 0x143c62283fd03ae 0xc0d881f30386))) (q (q (w 0x1a4287400d800a 0x804002802b04ca 0x8c466481548023 0x4402d87b10452) (w 0x3400281bb0402 0x3600380030002 0xdc40774019801e 0x6e00281f30386)) (q (w 0x140427e85ab0629 0x5bc0b58124803b 0xdd400180710cbe 0x6b41ed8033003a) (w 0x5e4022832f094a 0x33240178013069e 0x9e4130817d06ea 0x80400887b1046a))))) (q (q (q (w 0x3c00c801b0376 0x140018001000e 0xbc2a58bd2803b 0xd3c0f180110f62) (w 0x6c0dd820106ea 0xc000800f0032 0x7e00e8005000e 0x1fcc3fd800b0fe9)) (q (w 0x7c036809d13fa 0x98413c801d002e 0x4c01787b10262 0x8041ba801102f2) (w 0x3c00c801b0376 0x140018001000e 0x1409b81ba8017 0x1c0048686801f))) (q (q (w 0xc000877f1072 0x1172009c00b104e 0x5415988ff14d2 0x1c002800906e2) (w 0x4c00580030002 0x45c10081ec800b 0x4002800f19b6 0x4c00580070006)) (q (w 0x2d82004c00d000b 0x3c66d81310022 0x1c00d88270efe 0x1400480030002) (w 0x16 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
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
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h31 h32 h55 h59 h61 h64 h79 h84 h95 h96 h97 h103 h119 h123 h125 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u111 Z2382 111)
  have u112 := (R u127 (R u111 (R u103 Z2416 103) 111) 127)
  have u109 := (R u127 (R u111 (R u103 Z2422 103) 111) 127)
  have u107 := (R u127 (R u111 (R u103 Z2425 103) 111) 127)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2076283 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4055 u109 109),(R u1 Z13 1),(R u1 Z13 1)⟩,Z1051,(R u34 Z1923 34),Z2978⟩,⟨⟨Z314,Z4160,Z314,Z314⟩,(R (R Z1229 u84 84) u96 96),(R u98 Z2157 98),Z3428⟩,⟨Z541,(R (R Z1390 u95 95) u123 123),(R (R (R (R Z2460 u16 16) u47 47) u64 64) u176 176),Z3896⟩,⟨Z720,(R Z1548 u96 96),(R (R Z2748 u119 119) u125 125),(R Z3973 u79 79)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4099,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1087 18),(R u111 (R u103 Z1993 103) 111),Z3016⟩,⟨Z380,Z1264,Z2227,Z3553⟩,⟨Z608,(R u32 Z1413 32),(R u98 (R u82 Z2586 82) 98),Z3915⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1737 98),Z2789,(R Z3996 u107 107)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),(R Z4128 u109 109),(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,Z1130,(R u103 Z2044 103),(R (R Z3120 u123 123) u128 128)⟩,⟨(R u1 Z424 1),(R u18 Z1293 18),(R (R Z2271 u107 107) u112 112),Z3644⟩,⟨Z631,(R (R (R Z1471 u31 31) u61 61) u157 157),Z2647,Z3934⟩,⟨Z935,(R u34 Z1802 34),(R (R (R Z2883 u55 55) u64 64) u184 184),Z4014⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4144,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1182,(R (R (R Z2112 u97 97) u107 107) u109 109),(R Z3228 u125 125)⟩,⟨(R Z510 u66 66),Z1337,Z2342,Z3773⟩,⟨(R (R Z694 u16 16) u142 142),(R u32 Z1504 32),(R Z2695 u84 84),Z3953⟩,⟨(R u18 Z981 18),Z1852,(R (R (R Z2938 u59 59) u61 61) u185 185),Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4059,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1058,(R u98 Z1938 98),Z2992⟩,⟨⟨Z329,Z4164,Z329,Z329⟩,Z1235,(R u98 Z2163 98),Z3488⟩,⟨(R (R Z563 u79 79) u107 107),(R u32 Z1395 32),Z2512,Z3900⟩,⟨Z735,(R u32 Z1617 32),Z2755,(R Z3977 u79 79)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4116 u107 107),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1103 82),(R u111 (R u103 Z2002 103) 111),Z3087⟩,⟨Z399,Z1271,Z2231,Z3585⟩,⟨Z614,Z1430,(R (R (R Z2615 u55 55) u59 59) u179 179),(R Z3919 u79 79)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2799,(R Z4000 u112 112)⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4132 u109 109),(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R (R Z1151 u31 31) u55 55) u151 151),(R Z2063 u112 112),Z3194⟩,⟨(R u65 Z443 65),(R u18 Z1303 18),(R (R (R Z2297 u47 47) u61 61) u173 173),Z3670⟩,⟨Z637,Z1481,Z2655,Z3938⟩,⟨Z940,(R u34 Z1813 34),Z2901,Z4018⟩⟩,⟨⟨⟨Z247,Z4148,Z247,Z247⟩,(R u32 Z1190 32),(R u34 Z2122 34),Z3319⟩,⟨Z519,Z1349,Z2348,Z3800⟩,⟨Z700,(R u32 Z1514 32),Z2700,Z3958⟩,⟨(R u18 Z985 18),(R Z1875 u39 39),(R (R Z2959 u123 123) u125 125),(R Z4040 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4063,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1065,(R u98 Z1948 98),Z2998⟩,⟨(R u103 Z336 103),Z1247,Z2185,Z3495⟩,⟨(R (R Z590 u16 16) u140 140),(R u32 Z1401 32),(R Z2538 u97 97),(R Z3907 u107 107)⟩,⟨Z814,(R (R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64) u160 160),Z2776,Z3981⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4120 u107 107),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1113 82),Z2026,(R (R (R Z3094 u59 59) u64 64) u188 188)⟩,⟨Z403,Z1280,Z2236,Z3603⟩,⟨Z618,(R (R Z1446 u84 84) u96 96),Z2623,Z3923⟩,⟨(R u82 Z910 82),(R Z1769 u39 39),Z2805,Z4006⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4136 u112 112),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1156,Z2070,(R (R (R Z3199 u61 61) u64 64) u190 190)⟩,⟨(R u65 Z450 65),(R u82 Z1319 82),Z2329,Z3703⟩,⟨Z650,(R (R Z1496 u95 95) u125 125),Z2670,Z3942⟩,⟨Z962,(R u98 Z1828 98),(R (R Z2909 u119 119) u128 128),(R Z4025 u112 112)⟩⟩,⟨⟨⟨Z288,Z4152,Z288,Z288⟩,(R u32 Z1197 32),(R u34 Z2132 34),Z3325⟩,⟨Z525,(R (R (R Z1366 u31 31) u59 59) u155 155),(R (R Z2376 u109 109) u112 112),Z3823⟩,⟨Z705,Z1532,(R (R (R Z2722 u55 55) u61 61) u181 181),(R Z3962 u79 79)⟩,⟨Z1032,(R (R Z1903 u97 97) u109 109),(R (R Z2964 u123 123) u125 125),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4085 u112 112),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1074,(R u103 Z1985 103),Z3007⟩,⟨Z363,Z1256,(R (R (R Z2196 u47 47) u59 59) u171 171),Z3505⟩,⟨Z603,(R u32 Z1406 32),(R u34 (R u18 Z2560 18) 34),Z3911⟩,⟨Z830,(R u34 (R u1 Z1669 1) 34),Z2782,Z3985⟩⟩,⟨⟨⟨Z139,(R (R Z4124 u109 109) u112 112),Z139,Z139⟩,(R u82 Z1120 82),(R Z2034 u39 39),Z3113⟩,⟨(R u1 Z417 1),Z1286,Z2247,Z3635⟩,⟨Z622,Z1455,(R (R Z2641 u119 119) u123 123),(R Z3930 u109 109)⟩,⟨Z917,(R (R Z1796 u97 97) u107 107),Z2875,Z4010⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4140 u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z1178 u119 119),Z2083,(R (R Z3224 u125 125) u128 128)⟩,⟨Z488,(R u82 Z1328 82),Z2333,Z3745⟩,⟨(R (R Z668 u79 79) u109 109),Z1500,Z2679,Z3947⟩,⟨(R Z967 u84 84),(R u98 Z1839 98),Z2922,Z4029⟩⟩,⟨⟨⟨Z300,Z4156,Z300,Z300⟩,Z1211,(R u98 Z2148 98),Z3357⟩,⟨Z531,Z1375,Z2446,Z3854⟩,⟨Z711,Z1536,Z2733,(R Z3967 u79 79)⟩,⟨Z1043,(R u34 Z1916 34),Z2969,Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4056 u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1052,(R u98 Z1932 98),Z2989⟩,⟨⟨Z317,Z4161,Z317,Z317⟩,(R (R Z1230 u84 84) u96 96),(R u98 Z2158 98),Z3441⟩,⟨Z546,(R (R Z1392 u95 95) u123 123),Z2488,(R Z3897 u79 79)⟩,⟨Z721,(R Z1549 u96 96),(R (R Z2750 u119 119) u125 125),(R Z3974 u79 79)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4101,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1088 18),(R u111 (R u103 Z1995 103) 111),Z3017⟩,⟨Z384,Z1265,Z2228,Z3559⟩,⟨Z610,Z1418,(R u98 (R u82 Z2587 82) 98),Z3916⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1739 98),Z2793,(R Z3997 u109 109)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),(R Z4129 u109 109),(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,Z1132,(R u103 Z2047 103),(R (R Z3122 u123 123) u128 128)⟩,⟨(R u65 Z437 65),(R u18 Z1297 18),Z2281,Z3651⟩,⟨Z632,(R (R (R Z1473 u31 31) u61 61) u157 157),Z2652,Z3935⟩,⟨Z936,(R u34 Z1810 34),(R (R (R Z2884 u55 55) u64 64) u184 184),Z4015⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4145,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u32 Z1184 32),(R (R (R Z2116 u97 97) u107 107) u109 109),(R Z3229 u128 128)⟩,⟨Z512,Z1341,Z2343,Z3774⟩,⟨(R (R Z695 u16 16) u142 142),Z1510,(R Z2696 u84 84),Z3955⟩,⟨(R u18 Z982 18),Z1860,Z2946,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4060,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1059,(R u98 Z1942 98),Z2994⟩,⟨⟨(R u103 Z330 103),Z4165,(R u103 Z330 103),(R u103 Z330 103)⟩,Z1236,Z2172,Z3489⟩,⟨(R (R Z564 u79 79) u107 107),Z1397,Z2513,Z3901⟩,⟨(R (R (R (R Z747 u16 16) u31 31) u47 47) u143 143),(R (R (R u32 (R Z1628 u31 31) 32) u64 64) u160 160),Z2761,(R Z3978 u79 79)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4117 u107 107),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1107 82),(R (R u103 Z2007 103) u119 119),Z3091⟩,⟨Z400,Z1273,Z2232,Z3586⟩,⟨Z615,Z1436,(R (R (R Z2616 u55 55) u59 59) u179 179),Z3920⟩,⟨(R u18 (R Z900 u2 2) 18),Z1746,Z2800,Z4003⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4133 u112 112),(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R (R Z1153 u31 31) u55 55) u151 151),Z2064,Z3195⟩,⟨(R u65 Z446 65),(R u18 Z1305 18),(R (R (R Z2299 u47 47) u61 61) u173 173),Z3690⟩,⟨Z638,Z1490,Z2656,Z3939⟩,⟨Z941,(R u34 Z1814 34),Z2904,Z4020⟩⟩,⟨⟨⟨Z275,Z4149,Z275,Z275⟩,(R u32 Z1191 32),(R u34 Z2125 34),Z3321⟩,⟨Z521,Z1355,Z2354,Z3813⟩,⟨Z701,(R u32 Z1515 32),Z2706,Z3959⟩,⟨Z1023,(R u103 Z1881 103),(R (R Z2960 u123 123) u125 125),(R Z4041 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4064,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1069,(R u98 Z1949 98),Z3001⟩,⟨(R u103 Z342 103),Z1248,(R (R (R Z2191 u47 47) u59 59) u171 171),Z3496⟩,⟨Z595,Z1402,(R Z2539 u97 97),(R Z3908 u109 109)⟩,⟨(R (R (R Z826 u79 79) u96 96) u112 112),(R u34 (R u1 Z1663 1) 34),Z2778,Z3982⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4121 u107 107),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1114 82),Z2028,(R (R (R Z3096 u59 59) u64 64) u188 188)⟩,⟨Z404,Z1282,Z2240,Z3613⟩,⟨Z619,Z1447,Z2624,Z3924⟩,⟨(R u82 Z912 82),(R u103 Z1778 103),Z2859,Z4007⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4137 u112 112),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1167,Z2076,(R (R (R Z3200 u61 61) u64 64) u190 190)⟩,⟨(R u65 Z452 65),(R u82 Z1322 82),Z2330,Z3704⟩,⟨Z652,(R (R Z1497 u95 95) u125 125),Z2671,Z3943⟩,⟨Z963,(R u98 Z1836 98),(R (R Z2910 u119 119) u128 128),Z4026⟩⟩,⟨⟨⟨Z293,Z4153,Z293,Z293⟩,(R u32 Z1199 32),(R u34 Z2134 34),Z3327⟩,⟨Z528,(R (R (R Z1367 u31 31) u59 59) u155 155),(R (R Z2377 u109 109) u112 112),Z3845⟩,⟨Z706,Z1533,(R (R (R Z2724 u55 55) u61 61) u181 181),(R Z3963 u79 79)⟩,⟨Z1037,Z1905,Z2965,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4093,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1076,(R u111 (R u103 Z1986 103) 111),Z3010⟩,⟨(R (R Z374 u16 16) u136 136),Z1259,Z2223,Z3506⟩,⟨Z604,(R u32 Z1407 32),(R u34 (R u18 Z2561 18) 34),Z3912⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 (R Z1729 u2 2) 34),Z2783,Z3986⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z4125 u109 109),(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z1121 82),(R u103 Z2040 103),Z3117⟩,⟨(R u1 Z420 1),Z1287,Z2265,Z3639⟩,⟨Z624,Z1464,(R (R Z2642 u119 119) u123 123),(R Z3931 u112 112)⟩,⟨Z922,Z1799,Z2878,Z4011⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4141,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1179 u95 95) u119 119),Z2086,(R (R Z3225 u125 125) u128 128)⟩,⟨Z497,(R u82 Z1329 82),Z2337,Z3747⟩,⟨(R (R Z670 u79 79) u109 109),(R u32 Z1501 32),Z2681,(R Z3950 u107 107)⟩,⟨(R u18 Z971 18),(R u98 Z1840 98),(R (R (R Z2933 u59 59) u61 61) u185 185),Z4030⟩⟩,⟨⟨⟨Z302,Z4157,Z302,Z302⟩,Z1212,(R u98 Z2151 98),Z3384⟩,⟨Z532,Z1381,(R (R (R Z2456 u47 47) u64 64) u176 176),Z3866⟩,⟨Z713,Z1545,Z2736,(R (R Z3970 u79 79) u107 107)⟩,⟨Z1044,(R u34 Z1917 34),Z2971,Z4049⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4057,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1053,(R u98 Z1936 98),Z2990⟩,⟨⟨(R Z322 u39 39),Z4162,(R Z322 u39 39),(R Z322 u39 39)⟩,(R (R Z1233 u84 84) u96 96),(R u98 Z2160 98),Z3445⟩,⟨(R (R Z560 u79 79) u107 107),(R (R Z1393 u95 95) u123 123),Z2499,Z3898⟩,⟨Z722,(R Z1550 u96 96),(R (R Z2752 u119 119) u125 125),(R Z3975 u79 79)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4114 u107 107) u109 109),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z1089 18),(R u103 Z1997 103),Z3071⟩,⟨Z395,Z1267,Z2229,Z3560⟩,⟨Z612,Z1423,Z2594,Z3917⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1740 98),Z2794,(R Z3998 u109 109)⟩⟩,⟨⟨⟨Z194,(R Z4130 u109 109),Z194,Z194⟩,Z1135,Z2053,(R Z3123 u128 128)⟩,⟨(R u65 Z440 65),(R u18 Z1299 18),Z2283,Z3661⟩,⟨Z633,Z1478,Z2653,Z3936⟩,⟨Z937,(R u34 Z1811 34),Z2897,Z4016⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4146,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u32 Z1187 32),Z2117,Z3317⟩,⟨Z513,Z1343,Z2344,Z3793⟩,⟨Z698,(R u32 Z1512 32),(R Z2697 u84 84),Z3956⟩,⟨(R u18 Z983 18),Z1872,Z2947,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4061,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1063,(R u98 Z1943 98),Z2995⟩,⟨⟨Z332,Z4166,Z332,Z332⟩,Z1239,Z2174,Z3491⟩,⟨Z565,(R u32 Z1399 32),Z2525,Z3902⟩,⟨(R (R (R (R Z748 u16 16) u31 31) u47 47) u143 143),(R (R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64) u160 160),Z2767,(R Z3979 u79 79)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4118 u107 107),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1108 82),Z2011,(R (R (R Z3092 u59 59) u64 64) u188 188)⟩,⟨Z401,Z1274,Z2233,Z3598⟩,⟨Z616,(R (R Z1441 u84 84) u96 96),(R (R (R Z2619 u55 55) u59 59) u179 179),Z3921⟩,⟨(R u82 Z902 82),Z1754,Z2802,Z4004⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4134 u112 112),(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R (R Z1154 u31 31) u55 55) u151 151),Z2065,Z3196⟩,⟨(R u65 Z447 65),(R u18 Z1306 18),(R (R (R Z2300 u47 47) u61 61) u173 173),Z3691⟩,⟨Z640,(R Z1494 u95 95),Z2664,(R Z3940 u79 79)⟩,⟨Z960,(R u98 Z1826 98),(R (R Z2906 u119 119) u128 128),(R Z4023 u107 107)⟩⟩,⟨⟨⟨Z276,Z4150,Z276,Z276⟩,Z1192,(R u34 Z2128 34),Z3323⟩,⟨Z522,(R (R (R Z1363 u31 31) u59 59) u155 155),Z2374,Z3816⟩,⟨Z702,(R u32 Z1516 32),Z2707,Z3960⟩,⟨Z1025,(R u103 Z1882 103),(R (R Z2961 u123 123) u125 125),Z4042⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4081 u107 107),Z88,Z88⟩,Z1070,(R u98 Z1950 98),Z3003⟩,⟨(R u103 Z345 103),Z1251,(R (R (R Z2193 u47 47) u59 59) u171 171),Z3498⟩,⟨Z597,Z1403,(R u34 (R u18 Z2551 18) 34),(R Z3909 u112 112)⟩,⟨(R (R (R Z827 u79 79) u96 96) u112 112),(R u34 (R u1 Z1666 1) 34),Z2779,Z3983⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4122 u107 107),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1115 82),Z2029,Z3111⟩,⟨Z405,Z1283,Z2241,Z3632⟩,⟨Z620,Z1452,Z2630,Z3926⟩,⟨(R u82 Z914 82),(R u103 Z1779 103),Z2871,Z4008⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4138 u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,(R Z1176 u95 95),Z2077,(R (R (R Z3201 u61 61) u64 64) u190 190)⟩,⟨Z455,(R u82 Z1323 82),Z2331,Z3706⟩,⟨(R (R Z666 u79 79) u109 109),(R Z1498 u125 125),Z2673,Z3944⟩,⟨(R Z964 u84 84),(R u98 Z1837 98),Z2912,Z4027⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4154,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u32 Z1200 32),(R u34 Z2135 34),Z3328⟩,⟨Z529,Z1369,(R (R Z2378 u109 109) u112 112),Z3848⟩,⟨Z707,Z1534,(R (R (R Z2726 u55 55) u61 61) u181 181),(R Z3964 u79 79)⟩,⟨Z1038,(R u34 Z1906 34),Z2966,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4095,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1077 18),(R u111 (R u103 Z1989 103) 111),Z3013⟩,⟨(R (R Z377 u16 16) u136 136),Z1260,Z2224,Z3517⟩,⟨Z605,(R u32 Z1411 32),(R u98 (R u82 Z2577 82) 98),Z3913⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1735 98),Z2787,Z3991⟩⟩,⟨⟨⟨Z172,(R Z4126 u109 109),Z172,Z172⟩,Z1126,(R u103 Z2041 103),(R (R Z3118 u123 123) u128 128)⟩,⟨(R u1 Z421 1),Z1288,Z2269,Z3641⟩,⟨Z628,(R (R (R Z1469 u31 31) u61 61) u157 157),(R (R Z2645 u119 119) u123 123),Z3932⟩,⟨Z924,(R u34 Z1800 34),(R (R (R Z2880 u55 55) u64 64) u184 184),Z4012⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4142,(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1180 u95 95) u119 119),Z2089,(R (R Z3226 u125 125) u128 128)⟩,⟨Z498,(R u82 Z1332 82),Z2339,Z3756⟩,⟨Z671,(R u32 Z1502 32),Z2690,(R Z3951 u109 109)⟩,⟨(R u18 Z972 18),(R u98 Z1841 98),(R (R (R Z2934 u59 59) u61 61) u185 185),Z4031⟩⟩,⟨⟨⟨Z305,Z4158,Z305,Z305⟩,Z1218,(R u98 Z2152 98),Z3385⟩,⟨Z534,(R Z1388 u95 95),(R (R (R (R Z2458 u16 16) u47 47) u64 64) u176 176),Z3868⟩,⟨Z718,Z1546,Z2745,(R (R Z3971 u79 79) u109 109)⟩,⟨Z1046,(R u34 Z1918 34),Z2972,Z4051⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4058,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1057,(R u98 Z1937 98),Z2991⟩,⟨⟨(R Z323 u39 39),Z4163,(R Z323 u39 39),(R Z323 u39 39)⟩,(R (R Z1234 u84 84) u96 96),(R u98 Z2161 98),Z3449⟩,⟨(R (R Z561 u79 79) u107 107),Z1394,Z2511,Z3899⟩,⟨Z723,(R Z1552 u96 96),Z2753,(R Z3976 u79 79)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4115 u107 107) u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z1094 18),(R u111 (R u103 Z1999 103) 111),Z3086⟩,⟨Z398,Z1268,Z2230,Z3582⟩,⟨Z613,Z1424,Z2598,Z3918⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1742 98),Z2795,(R Z3999 u112 112)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4131 u109 109),(R u1 Z199 1),(R u1 Z199 1)⟩,(R (R Z1150 u31 31) u151 151),Z2056,Z3177⟩,⟨(R u65 Z441 65),(R u18 Z1302 18),Z2285,Z3665⟩,⟨Z634,Z1479,Z2654,Z3937⟩,⟨Z938,(R u34 Z1812 34),Z2898,Z4017⟩⟩,⟨⟨⟨Z244,Z4147,Z244,Z244⟩,Z1189,(R u34 Z2119 34),Z3318⟩,⟨Z518,Z1344,Z2345,Z3799⟩,⟨Z699,(R u32 Z1513 32),(R Z2699 u84 84),Z3957⟩,⟨(R u18 Z984 18),(R Z1874 u39 39),Z2948,(R Z4039 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4062,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1064,(R u98 Z1944 98),Z2997⟩,⟨⟨(R u103 Z333 103),Z4167,(R u103 Z333 103),(R u103 Z333 103)⟩,Z1242,Z2179,Z3493⟩,⟨(R (R Z588 u16 16) u140 140),(R u32 Z1400 32),(R Z2537 u97 97),Z3904⟩,⟨(R (R (R (R Z749 u16 16) u31 31) u47 47) u143 143),(R (R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64) u160 160),Z2768,(R Z3980 u79 79)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4119 u107 107),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1109 82),Z2025,(R (R (R Z3093 u59 59) u64 64) u188 188)⟩,⟨Z402,Z1277,Z2235,Z3602⟩,⟨Z617,(R (R Z1442 u84 84) u96 96),(R (R (R Z2620 u55 55) u59 59) u179 179),Z3922⟩,⟨(R u82 Z903 82),Z1766,Z2804,Z4005⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4135 u112 112),(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R (R Z1155 u31 31) u55 55) u151 151),Z2067,(R (R (R Z3198 u61 61) u64 64) u190 190)⟩,⟨(R u65 Z449 65),(R u82 Z1316 82),(R (R (R Z2302 u47 47) u61 61) u173 173),Z3697⟩,⟨Z643,(R (R Z1495 u95 95) u125 125),Z2665,Z3941⟩,⟨Z961,(R u98 Z1827 98),(R (R Z2907 u119 119) u128 128),(R Z4024 u109 109)⟩⟩,⟨⟨⟨Z287,Z4151,Z287,Z287⟩,(R u32 Z1196 32),(R u34 Z2131 34),Z3324⟩,⟨Z524,(R (R (R Z1364 u31 31) u59 59) u155 155),Z2375,Z3817⟩,⟨Z704,Z1525,(R (R (R Z2721 u55 55) u61 61) u181 181),(R Z3961 u79 79)⟩,⟨Z1027,(R u103 Z1894 103),(R Z2962 u123 123),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4083 u109 109),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1072,Z1955,Z3004⟩,⟨Z353,Z1254,(R (R (R Z2195 u47 47) u59 59) u171 171),Z3500⟩,⟨Z598,Z1404,(R u34 (R u18 Z2557 18) 34),Z3910⟩,⟨(R (R (R Z828 u79 79) u96 96) u112 112),(R u34 (R u1 Z1668 1) 34),Z2781,Z3984⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4123 u107 107),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1119 82),Z2031,Z3112⟩,⟨(R u1 Z411 1),Z1285,Z2242,Z3633⟩,⟨Z621,Z1453,Z2636,(R Z3929 u107 107)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u84 84),(R u103 Z1791 103),Z2872,Z4009⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4139 u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R Z1177 u95 95) u119 119),Z2080,Z3220⟩,⟨Z486,(R u82 Z1325 82),Z2332,Z3726⟩,⟨(R (R Z667 u79 79) u109 109),(R (R Z1499 u95 95) u125 125),Z2678,Z3945⟩,⟨(R Z966 u84 84),(R u98 Z1838 98),Z2921,Z4028⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4155,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u32 Z1202 32),(R u98 Z2145 98),Z3351⟩,⟨Z530,Z1370,(R (R Z2379 u109 109) u112 112),Z3849⟩,⟨Z710,Z1535,Z2732,(R Z3965 u79 79)⟩,⟨Z1039,(R u34 Z1911 34),Z2968,Z4047⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4097,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1081 18),(R u103 Z1991 103),Z3015⟩,⟨(R (R Z379 u16 16) u136 136),Z1262,Z2226,Z3521⟩,⟨Z606,(R u32 Z1412 32),(R u98 (R u82 Z2583 82) 98),Z3914⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1736 98),Z2788,(R Z3995 u107 107)⟩⟩,⟨⟨⟨Z185,(R Z4127 u109 109),Z185,Z185⟩,Z1129,(R u103 Z2043 103),(R (R Z3119 u123 123) u128 128)⟩,⟨(R u1 Z423 1),(R u18 Z1290 18),(R (R Z2270 u107 107) u112 112),Z3642⟩,⟨Z630,(R (R (R Z1470 u31 31) u61 61) u157 157),(R (R Z2646 u119 119) u123 123),Z3933⟩,⟨Z934,(R u34 Z1801 34),(R (R (R Z2881 u55 55) u64 64) u184 184),Z4013⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4143,(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1181 u95 95) u119 119),Z2100,(R (R Z3227 u125 125) u128 128)⟩,⟨(R Z509 u66 66),(R u82 Z1334 82),Z2341,Z3765⟩,⟨Z681,(R u32 Z1503 32),Z2694,(R Z3952 u112 112)⟩,⟨(R u18 Z974 18),Z1850,(R (R (R Z2935 u59 59) u61 61) u185 185),Z4032⟩⟩,⟨⟨⟨Z308,Z4159,Z308,Z308⟩,Z1224,(R u98 Z2154 98),Z3422⟩,⟨Z536,(R (R Z1389 u95 95) u123 123),(R (R (R (R Z2459 u16 16) u47 47) u64 64) u176 176),Z3895⟩,⟨Z719,(R Z1547 u96 96),(R (R Z2747 u119 119) u125 125),(R (R Z3972 u79 79) u112 112)⟩,⟨Z1048,(R u34 Z1922 34),Z2977,(R Z4054 u107 107)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
