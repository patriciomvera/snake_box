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
private def s2559980 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 4094074931) (lf 121510733455517) (lf 138550948364346)) (node (lf 1204243) (lf 4094124061) (lf 16309174450) (lf 1204243)) (node (lf 3959644171) (lf 14832738507) (lf 3408159) (lf 3959644171)) (node (lf 1400875) (lf 119311441748167) (lf 3482023) (lf 1400875))) (node (node (lf 11208417415) (lf 1396146674501828646) (lf 6376087639) (lf 2031736)) (node (lf 86321931657363) (lf 851282596235411612) (lf 1117027414004367540) (lf 86321931657363)) (node (lf 103914654638235) (lf 1513254010118275088) (lf 3359031) (lf 103914654638235)) (node (lf 11879686315) (lf 136903762043093) (lf 3359103) (lf 11879686315))) (node (node (lf 5033385995) (lf 8120639543) (lf 196819561267238) (lf 5033385995)) (node (lf 118207768879251) (lf 13490512007) (lf 2072701) (lf 118207768879251)) (node (lf 88521156264080) (lf 133605092925651) (lf 3178821) (lf 88521156264080)) (node (lf 166029477330958) (lf 8265118743802991411352) (lf 136349106503696) (lf 166029477330958))) (node (node (lf 1171471) (lf 33539064487963) (lf 8389501005) (lf 1171471)) (node (lf 119307280507029) (lf 8560262142083443769480) (lf 3260675) (lf 119307280507029)) (node (lf 3825541159) (lf 14564368595) (lf 3440993) (lf 3825541159)) (node (lf 32439284424723) (lf 120410617757850) (lf 1277980) (lf 32439284424723)))) (node (node (node (lf 9799024774) (lf 4094074901) (lf 139103322218709) (lf 136353804124246)) (node (lf 5570224147) (lf 33539064438813) (lf 68727329415221) (lf 5570224147)) (node (lf 102814874558611) (lf 15906513101) (lf 3178789) (lf 102814874558611)) (node (lf 352267) (lf 118761685926086) (lf 3277173) (lf 352267))) (node (node (lf 84122371432583) (lf 101717107957911) (lf 1585320401457348696) (lf 84122371432583)) (node (lf 1237015) (lf 21475328048) (lf 66528305946681) (lf 1237015)) (node (lf 8117288054694580748428) (lf 14027399313) (lf 3359035) (lf 8117288054694580748428)) (node (lf 12685025453) (lf 123709622509721) (lf 3473791) (lf 12685025453))) (node (node (lf 10403045515) (lf 8120639541) (lf 8121032745) (lf 10403045515)) (node (lf 118209782145171) (lf 5436416071) (lf 1711436585662906428) (lf 118209782145171)) (node (lf 1482921) (lf 120410953375891) (lf 3162439) (lf 1482921)) (node (lf 401449) (lf 51133398212635) (lf 102264782405656) (lf 401449))) (node (node (lf 122891) (lf 1414163272303001626) (lf 16913375436) (lf 122891)) (node (lf 119307280507017) (lf 14698520779) (lf 3350935) (lf 119307280507017)) (node (lf 7046897705) (lf 14832836821) (lf 3424615) (lf 7046897705)) (node (lf 11289920813158069854226) (lf 68725987057755) (lf 102266795671606) (lf 11289920813158069854226)))) (node (node (node (lf 2617368583) (lf 12148170901) (lf 139103322218653) (lf 133055537627226)) (node (lf 12013707411) (lf 8389107765) (lf 13724936103172250435636) (lf 12013707411)) (node (lf 120409073885339) (lf 14027415751) (lf 3309861) (lf 120409073885339)) (node (lf 11544125578) (lf 1777753) (lf 3375481) (lf 11544125578))) (node (node (lf 92919001391241) (lf 101167352135830) (lf 1013430876934635680) (lf 92919001391241)) (node (lf 5838675991) (lf 1679561) (lf 136905641238745) (lf 5838675991)) (node (lf 1812127759) (lf 1008921229187940496) (lf 3277117) (lf 1812127759)) (node (lf 15906218125) (lf 136904298930389) (lf 85771570872336) (lf 15906218125))) (node (node (lf 13624500363) (lf 136901614297269) (lf 15638003880) (lf 13624500363)) (node (lf 963870386017198226) (lf 7047159881) (lf 139104597409980) (lf 963870386017198226)) (node (lf 335911) (lf 1089988771796639890) (lf 3490135) (lf 335911)) (node (lf 11879678120) (lf 12765570287405265141786) (lf 1245208) (lf 11879678120))) (node (node (lf 79174434898054) (lf 103916399648923) (lf 1666395641519816786) (lf 79174434898054)) (node (lf 7969822190145161576584) (lf 119860459298954) (lf 3547567) (lf 7969822190145161576584)) (node (lf 15637749927) (lf 14832803989) (lf 3342697) (lf 15637749927)) (node (lf 102816619585683) (lf 68725987057741) (lf 1490998) (lf 102816619585683)))) (node (node (node (lf 10134560903) (lf 12685058197) (lf 9298154428528259072156) (lf 133055940280416)) (node (lf 12013756563) (lf 139100906021045) (lf 139104664576213) (lf 12013756563)) (node (lf 981870491076804746) (lf 114362766901390) (lf 3522863) (lf 981870491076804746)) (node (lf 7315234859) (lf 53332287348761) (lf 3219847) (lf 7315234859))) (node (node (lf 1812062219) (lf 3825655861) (lf 1013430876934635680) (lf 1812062219)) (node (lf 5838659591) (lf 1630279) (lf 136905574121656) (lf 5838659591)) (node (lf 88521223381137) (lf 63228026216531) (lf 3473729) (lf 88521223381137)) (node (lf 3288653839) (lf 123709622395033) (lf 119856431841296) (lf 3288653839))) (node (node (lf 95118293082253) (lf 136901614280857) (lf 199018853187626) (lf 95118293082253)) (node (lf 10330573028832560988180) (lf 14564335817) (lf 3129438) (lf 10330573028832560988180)) (node (lf 3691307015) (lf 6241820755) (lf 3490139) (lf 3691307015)) (node (lf 32439284441139) (lf 120410684874907) (lf 102265050841116) (lf 32439284441139))) (node (node (lf 7674638247921714299016) (lf 102816283967642) (lf 134706483585203) (lf 7674638247921714299016)) (node (lf 3959660571) (lf 7315497035) (lf 3424537) (lf 3959660571)) (node (lf 12416524425) (lf 12617996333166656897094) (lf 3178861) (lf 12416524425)) (node (lf 837769598330101906) (lf 123709890977997) (lf 119859250413626) (lf 837769598330101906))))) (node (node (node (node (lf 1138823) (lf 7852171315) (lf 139103053766861) (lf 119861129461846)) (node (lf 1812111379) (lf 8389107771) (lf 2007157) (lf 1812111379)) (node (lf 6107127819) (lf 15906480331) (lf 3440927) (lf 6107127819)) (node (lf 368683) (lf 119311441748119) (lf 3359091) (lf 368683))) (node (node (lf 13355901063) (lf 1396146674501828630) (lf 778331) (lf 2064508)) (node (lf 99516339658901) (lf 1135011022027194524) (lf 1135041812513849524) (lf 99516339658901)) (node (lf 121506840682645) (lf 15101206733) (lf 3408183) (lf 121506840682645)) (node (lf 12684992683) (lf 119311441764505) (lf 3383707) (lf 12684992683))) (node (node (lf 9597722763) (lf 66524279136297) (lf 196819158614054) (lf 9597722763)) (node (lf 100615582834823) (lf 118210990497927) (lf 68727329366077) (lf 100615582834823)) (node (lf 123156108116120) (lf 118211795902611) (lf 3227973) (lf 123156108116120)) (node (lf 166029074677774) (lf 9150562459341049888920) (lf 138548129792016) (lf 166029074677774))) (node (node (lf 1140973579) (lf 33539064422427) (lf 8389500973) (lf 1140973579)) (node (lf 88520954929289) (lf 1663051) (lf 3285391) (lf 88520954929289)) (node (lf 3825606697) (lf 14832804051) (lf 3490145) (lf 3825606697)) (node (lf 63225878470707) (lf 1810525) (lf 133051376877596) (lf 63225878470707)))) (node (node (node (lf 1105927) (lf 7852236853) (lf 123709890928797) (lf 138552827412566)) (node (lf 3422773267) (lf 68723570860077) (lf 68727597867061) (lf 3422773267)) (node (lf 120407060603027) (lf 14027432077) (lf 3195173) (lf 120407060603027)) (node (lf 3959775243) (lf 118761685926038) (lf 3309941) (lf 3959775243))) (node (node (lf 110510650499207) (lf 101717107859607) (lf 1585320401457348688) (lf 110510650499207)) (node (lf 1677910035) (lf 21475295280) (lf 1693419988130267224) (lf 1677910035)) (node (lf 8117414157133615939724) (lf 15101206673) (lf 3391803) (lf 8117414157133615939724)) (node (lf 11879686285) (lf 136903762043081) (lf 3506559) (lf 11879686285))) (node (node (lf 11476787339) (lf 8120639529) (lf 1621361843598065704) (lf 11476787339)) (node (lf 118209782145159) (lf 5973286983) (lf 1711436585126035516) (lf 118209782145159)) (node (lf 1482925) (lf 133605092909203) (lf 3244363) (lf 1482925)) (node (lf 401425) (lf 12765570287955625001034) (lf 117657945423896) (lf 401425))) (node (node (lf 122887) (lf 1414163272302936090) (lf 15906472108) (lf 122887)) (node (lf 119307280490633) (lf 13758980235) (lf 3449251) (lf 119307280490633)) (node (lf 11879653543) (lf 16443449557) (lf 3457383) (lf 11879653543)) (node (lf 11289920815357093109778) (lf 53332555816989) (lf 117659958689846) (lf 11289920815357093109778)))) (node (node (node (lf 4764852231) (lf 16443154611) (lf 139103053717661) (lf 136354072559706)) (node (lf 10403111059) (lf 8389107757) (lf 139104933028083) (lf 10403111059)) (node (lf 120409073868947) (lf 1712331) (lf 3326245) (lf 120409073868947)) (node (lf 12483649674) (lf 53332287348821) (lf 3424633) (lf 12483649674))) (node (node (lf 110511187435657) (lf 101167352037526) (lf 123709823844512) (lf 110511187435657)) (node (lf 3691175955) (lf 1745097) (lf 136905641238713) (lf 3691175955)) (node (lf 157236471218198) (lf 1728595) (lf 3350935) (lf 157236471218198)) (node (lf 8707709976289488486540) (lf 123709622493337) (lf 100065222246416) (lf 8707709976289488486540))) (node (node (lf 7453250302387237781643) (lf 101717107875993) (lf 7315677259) (lf 7453250302387237781643)) (node (lf 963870386017198214) (lf 14564270279) (lf 139104597278908) (lf 963870386017198214)) (node (lf 3691323431) (lf 1089990970819895442) (lf 3539287) (lf 3691323431)) (node (lf 11879678096) (lf 121510733439179) (lf 136349643374616) (lf 11879678096))) (node (node (lf 114908697043081) (lf 103366643826858) (lf 1666395641519816754) (lf 114908697043081)) (node (lf 7969822190145161560200) (lf 1679437) (lf 3383707) (lf 7969822190145161560200)) (node (lf 12416589993) (lf 16443416725) (lf 3391851) (lf 12416589993)) (node (lf 133603213631667) (lf 68725987057693) (lf 136351656640566) (lf 133603213631667)))) (node (node (node (lf 11208302727) (lf 16443220149) (lf 9298167940976408625308) (lf 136354475212896)) (node (lf 14161240211) (lf 103916399599773) (lf 139104933028053) (lf 14161240211)) (node (lf 981886983751221386) (lf 1712209) (lf 3162419) (lf 981886983751221386)) (node (lf 4094042157) (lf 66526426882073) (lf 3375485) (lf 4094042157))) (node (node (lf 2885804043) (lf 31339772813337) (lf 942179) (lf 2885804043)) (node (lf 5838921751) (lf 5839069255) (lf 136905573990584) (lf 5838921751)) (node (lf 123705863938201) (lf 63227757748243) (lf 3506497) (lf 123705863938201)) (node (lf 2886000655) (lf 136904298930329) (lf 123154966773776) (lf 2886000655))) (node (node (lf 112710479126669) (lf 1116994424494424216) (lf 199018852991018) (lf 112710479126669)) (node (lf 10330573028832560988168) (lf 15638077641) (lf 3162371) (lf 10330573028832560988168)) (node (lf 100616656707719) (lf 7852433491) (lf 3244381) (lf 100616656707719)) (node (lf 63225610018867) (lf 120960977617098) (lf 117658213859356) (lf 63225610018867))) (node (node (lf 7674638256168252850316) (lf 1548349) (lf 16376553682) (lf 7674638256168252850316)) (node (lf 6107144219) (lf 6241787981) (lf 3522841) (lf 6107144219)) (node (lf 15637881001) (lf 12617996333166656897046) (lf 3244397) (lf 15637881001)) (node (lf 1089971177462849682) (lf 139103322218715) (lf 123157785346106) (lf 1089971177462849682))))) (node (node (node (node (lf 1204359) (lf 4094107701) (lf 121510733389981) (lf 123159664394326)) (node (lf 1812127763) (lf 33539064504349) (lf 68727597867123) (lf 1812127763)) (node (lf 6107389979) (lf 13758980237) (lf 3490079) (lf 6107389979)) (node (lf 3959791659) (lf 119311441649815) (lf 3391859) (lf 3959791659))) (node (node (lf 13356032135) (lf 1396146674501730326) (lf 778327) (lf 136355683172466)) (node (lf 954862087250813074) (lf 4094107697) (lf 1135043461982617780) (lf 954862087250813074)) (node (lf 121508719763613) (lf 14027432081) (lf 3424567) (lf 121508719763613)) (node (lf 11611234445) (lf 123709622509769) (lf 3408255) (lf 11611234445))) (node (node (lf 11476770955) (lf 66524279136281) (lf 1908841) (lf 11476770955)) (node (lf 118207768879239) (lf 14430036103) (lf 1711436585663037532) (lf 118207768879239)) (node (lf 160532187676712) (lf 133605361361107) (lf 3293509) (lf 160532187676712)) (node (lf 1450033) (lf 1794139) (lf 85772107743256) (lf 1450033))) (node (node (lf 1140973575) (lf 32439015923739) (lf 1639378441399271468) (lf 1140973575)) (node (lf 101715631349911) (lf 6107521035) (lf 3293443) (lf 101715631349911)) (node (lf 3288670217) (lf 16443416787) (lf 3514795) (lf 3288670217)) (node (lf 63225878437907) (lf 53332555817045) (lf 136349911810076) (lf 63225878437907)))) (node (node (node (lf 1006706695) (lf 12416622771) (lf 139103322218701) (lf 123159932829786)) (node (lf 5570256915) (lf 68723570860061) (lf 13724918087124272185396) (lf 5570256915)) (node (lf 102814874558603) (lf 15906611405) (lf 3227941) (lf 102814874558603)) (node (lf 102815948431499) (lf 118761685827734) (lf 3342709) (lf 102815948431499))) (node (node (lf 92919001325703) (lf 100617327796375) (lf 1585320401457315920) (lf 92919001325703)) (node (lf 1677910023) (lf 696393) (lf 1693419988130136120) (lf 1677910023)) (node (lf 8117414155484147122316) (lf 123709085556881) (lf 3506491) (lf 8117414155484147122316)) (node (lf 12684992653) (lf 119311441666201) (lf 3539327) (lf 12684992653))) (node (node (lf 11476885643) (lf 8120639513) (lf 136904835670185) (lf 11476885643)) (node (lf 819738705199775878) (lf 7047028807) (lf 139104664395965) (lf 819738705199775878)) (node (lf 12081004712) (lf 133605361344659) (lf 3178833) (lf 12081004712)) (node (lf 3288702993) (lf 12765570287955625000986) (lf 119856968712216) (lf 3288702993))) (node (node (lf 9731956875) (lf 1414162721943142426) (lf 1990771) (lf 9731956875)) (node (lf 6789122479188201341064) (lf 120410282221707) (lf 3482023) (lf 6789122479188201341064)) (node (lf 12416524455) (lf 14564368533) (lf 3178857) (lf 12416524455)) (node (lf 102816619602099) (lf 68725718605853) (lf 119858981978166) (lf 102816619602099)))) (node (node (node (lf 2617434119) (lf 12685090997) (lf 139103053652125) (lf 138553095848026)) (node (lf 12013723795) (lf 8389107741) (lf 136905641320661) (lf 12013723795)) (node (lf 120409073868939) (lf 1712327) (lf 3359023) (lf 120409073868939)) (node (lf 3288703019) (lf 53332287348809) (lf 3449251) (lf 3288703019))) (node (node (lf 900812294652502150) (lf 100617260679318) (lf 123709823778976) (lf 900812294652502150)) (node (lf 5838659603) (lf 1745101) (lf 136905641107641) (lf 5838659603)) (node (lf 157236471218190) (lf 63227757764691) (lf 3375425) (lf 157236471218190)) (node (lf 3288686631) (lf 136903762026649) (lf 102264245534736) (lf 3288686631))) (node (node (lf 86321394720907) (lf 136901614297257) (lf 6644391979) (lf 86321394720907)) (node (lf 963870385950048390) (lf 15638012103) (lf 139104060407996) (lf 963870385950048390)) (node (lf 450599) (lf 1089990970954113170) (lf 3359067) (lf 450599)) (node (lf 11879645328) (lf 121510733439131) (lf 138548666662936) (lf 11879645328))) (node (node (lf 6493974569610265067656) (lf 103366643826842) (lf 1666395641519685682) (lf 6493974569610265067656)) (node (lf 1269787) (lf 5436448843) (lf 3277079) (lf 1269787)) (node (lf 11879653513) (lf 1761367) (lf 3441003) (lf 11879653513)) (node (lf 133602945163411) (lf 105181121517887267174711324) (lf 138550679928886) (lf 133602945163411)))) (node (node (node (lf 10134610055) (lf 1499191) (lf 6510338139) (lf 138553498501216)) (node (lf 14161436819) (lf 139100906021037) (lf 139104933028021) (lf 14161436819)) (node (lf 51131384569877) (lf 53331750395921) (lf 3277107) (lf 51131384569877)) (node (lf 7315267629) (lf 66526963769369) (lf 3391869) (lf 7315267629))) (node (node (lf 5033287691) (lf 3825655849) (lf 196819561496646) (lf 5033287691)) (node (lf 84023517546404981246148614) (lf 1468220762355195910) (lf 1121530463204868280) (lf 84023517546404981246148614)) (node (lf 123705863938193) (lf 63228026183699) (lf 3522881) (lf 123705863938193)) (node (lf 166029477363750) (lf 136903761928345) (lf 1179664) (lf 166029477363750))) (node (node (lf 112711552868493) (lf 1531963) (lf 199018181902378) (lf 112711552868493)) (node (lf 88520954929301) (lf 15638143177) (lf 3187075) (lf 88520954929301)) (node (lf 11275657350) (lf 7852466261) (lf 3318163) (lf 11275657350)) (node (lf 63225878454323) (lf 120960977617050) (lf 119857237147676) (lf 63225878454323))) (node (node (lf 7674638256168252850312) (lf 4094124085) (lf 16376553650) (lf 7674638256168252850312)) (node (lf 3959644179) (lf 7315628109) (lf 3244315) (lf 3959644179)) (node (lf 15637749897) (lf 12617996333166656798742) (lf 3342701) (lf 15637749897)) (node (lf 1089973376486105234) (lf 123709890977949) (lf 1523770) (lf 1089973376486105234))))) (node (node (node (node (lf 1204363) (lf 7852204085) (lf 139103053766813) (lf 1753174)) (node (lf 3422740499) (lf 68723570860085) (lf 66528306159669) (lf 3422740499)) (node (lf 85232590957988797898440714) (lf 14832771277) (lf 3522847) (lf 85232590957988797898440714)) (node (lf 483371) (lf 118211661586583) (lf 3424627) (lf 483371))) (node (node (lf 7305658333200028598407) (lf 1396146124410372118) (lf 1843297) (lf 138555109113976)) (node (lf 954862087519248530) (lf 21475328056) (lf 2039929) (lf 954862087519248530)) (node (lf 121508719730837) (lf 15101206729) (lf 3522871) (lf 121508719730837)) (node (lf 15906218155) (lf 136904298930391) (lf 3441023) (lf 15906218155))) (node (node (lf 13624254603) (lf 3825639449) (lf 8121032777) (lf 13624254603)) (node (lf 118209782161559) (lf 117661167575174) (lf 1711436585663037500) (lf 118209782161559)) (node (lf 1417385) (lf 133605361377491) (lf 3342661) (lf 1417385)) (node (lf 401453) (lf 51133398278171) (lf 100065759117336) (lf 401453))) (node (node (lf 139279) (lf 1414163272303001642) (lf 139104127393965) (lf 139279)) (node (lf 119307817394327) (lf 1486237360156401674) (lf 3326211) (lf 119307817394327)) (node (lf 7046832169) (lf 14295916693) (lf 3539297) (lf 7046832169)) (node (lf 11289668611578937106450) (lf 53332555817037) (lf 138548935098396) (lf 11289668611578937106450)))) (node (node (node (lf 1543626759) (lf 12685058227) (lf 123709890863261) (lf 1785946)) (node (lf 5570453523) (lf 4094074909) (lf 13724936101522781667380) (lf 5570453523)) (node (lf 120407060603019) (lf 14832738445) (lf 3260709) (lf 120407060603019)) (node (lf 12483657899) (lf 118211594469526) (lf 3252619) (lf 12483657899))) (node (node (lf 110511187370119) (lf 101167352135846) (lf 123709823844560) (lf 110511187370119)) (node (lf 3691192343) (lf 178126521466952) (lf 1693419987324829752) (lf 3691192343)) (node (lf 8117414157133615890572) (lf 123709085524113) (lf 3522875) (lf 8117414157133615890572)) (node (lf 15906349229) (lf 136903762043033) (lf 83572547584016) (lf 15906349229))) (node (node (lf 13624369291) (lf 101717107974297) (lf 16644907176) (lf 13624369291)) (node (lf 963853893275631750) (lf 5973352521) (lf 139104597410012) (lf 963853893275631750)) (node (lf 1368103) (lf 981902380739747986) (lf 3424599) (lf 1368103)) (node (lf 3288670225) (lf 12765570287955624935450) (lf 123155503644696) (lf 3288670225))) (node (node (lf 9731956871) (lf 103916399648939) (lf 64329148555347) (lf 9731956871)) (node (lf 7969822186296669536392) (lf 14698504331) (lf 3514795) (lf 7969822186296669536392)) (node (lf 11342766217) (lf 16443482325) (lf 3211625) (lf 11342766217)) (node (lf 133602945179827) (lf 68725987057749) (lf 123157516910646) (lf 133602945179827)))) (node (node (node (lf 4764917767) (lf 16443187381) (lf 8265136760400524181660) (lf 1835104)) (node (lf 14161207443) (lf 95509714816837451367415836) (lf 136905641320629) (lf 14161207443)) (node (lf 837755303000948874) (lf 1630351) (lf 3457327) (lf 837755303000948874)) (node (lf 4094009387) (lf 66526963769431) (lf 3187075) (lf 4094009387))) (node (node (lf 1138699) (lf 1515577) (lf 123709555343520) (lf 1138699)) (node (lf 3691175943) (lf 14228750536) (lf 136905574121688) (lf 3691175943)) (node (lf 157236471185422) (lf 63227623530515) (lf 3440961) (lf 157236471185422)) (node (lf 3288686607) (lf 136904298930377) (lf 117657408552976) (lf 3288686607))) (node (node (lf 112709673787531) (lf 136901614297241) (lf 199018853187658) (lf 112709673787531)) (node (lf 1253401) (lf 13490512009) (lf 1139544861982818492) (lf 1253401)) (node (lf 319495) (lf 5973385299) (lf 3391835) (lf 319495)) (node (lf 1466419) (lf 121510733373595) (lf 100066027552796) (lf 1466419))) (node (node (lf 7674566190327676371080) (lf 103366643761306) (lf 1666395090623021106) (lf 7674566190327676371080)) (node (lf 1946378259) (lf 6241755211) (lf 3375385) (lf 1946378259)) (node (lf 15637815465) (lf 48934106587159) (lf 3457387) (lf 15637815465)) (node (lf 133603213598867) (lf 123709890978005) (lf 117660227125306) (lf 133603213598867)))) (node (node (node (lf 11208351879) (lf 31339772796967) (lf 794719) (lf 1982578)) (node (lf 7748434236364146507923) (lf 139100906021021) (lf 136905641074869) (lf 7748434236364146507923)) (node (lf 88521223397525) (lf 53331750363153) (lf 3309875) (lf 88521223397525)) (node (lf 7315365933) (lf 123709622509781) (lf 3416479) (lf 7315365933))) (node (node (lf 2885902347) (lf 3825655833) (lf 196819561496614) (lf 2885902347)) (node (lf 100615582834835) (lf 14430052551) (lf 136904768684216) (lf 100615582834835)) (node (lf 123705863905425) (lf 120410953392339) (lf 3547567) (lf 123705863905425)) (node (lf 166029477363726) (lf 9150593986187843240136) (lf 133050571571216) (lf 166029477363726))) (node (node (lf 918828892453707914) (lf 33539064487979) (lf 1941613) (lf 918828892453707914)) (node (lf 84122774184073) (lf 15638012041) (lf 3227907) (lf 84122774184073)) (node (lf 3288670247) (lf 7852499029) (lf 3375457) (lf 3288670247)) (node (lf 63225475784723) (lf 120960977551514) (lf 123155772080156) (lf 63225475784723))) (node (node (lf 7674638256168252833928) (lf 4094124077) (lf 134156727763122) (lf 7674638256168252833928)) (node (lf 6107127827) (lf 14027432139) (lf 3359007) (lf 6107127827)) (node (lf 8560118009301034123400) (lf 12617996332616565440534) (lf 3285391) (lf 8560118009301034123400)) (node (lf 3825639475) (lf 139103053766869) (lf 136351925076026) (lf 3825639475))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13fa314c2d9056d 0x18ae29a84ff8b46 0x168c29a462d8266 0x185c1ce85d08c5f) (w 0x41409946318c42 0x184c2ff841d0c67 0x1c602580708c6b 0x14f231bc09304e9)) (q (w 0x16542c9453d89e2 0xeb415b45378a6e 0x164c2ca8560875b 0x164e27f855e8ac3) (w 0x13bc2d5c5ab09b1 0x18ee09b86398a0a 0x13ce27985a109b1 0x168c2d0463d8b22))) (q (q (w 0x10b431fc4d90abe 0x14a62d185288c83 0x5142a2855d0a21 0x18f42564643855e) (w 0x15ae276856a8c8b 0x5b411846478886 0x145631785148c93 0xada325c2ff0c51)) (q (w 0x141a326c3250652 0x5540de450789e2 0x19460f982728c9f 0x194e30783eb0bc1) (w 0x195626c84f10b59 0x8c232bc2810bc1 0x169c26c46598152 0x196e062838c8b4f)))) (q (q (q (w 0x2232ec1050269 0x165c28d41f783ee 0x146e0a281e90a12 0x129232fc2410441) (w 0x6c01a4661842e 0x199605781368cc7 0x199e0d181a709a1 0x10cc21a83610c95)) (q (w 0x11fa325c3df07ba 0x18ac09b46698926 0x94c076462b8552 0x158e2b2856281db) (w 0x13ac292466b8a76 0x14962c9842a89d7 0x14aa2aac5a30aa9 0x19be280866d8b3e))) (q (q (w 0xada2aac5550b35 0x149a338c3f9064e 0x102415b46558caa 0xba41ef4673881a) (w 0xe8c1d646758806 0xeb627685168747 0xada276c5390382 0x168c29045398646)) (q (w 0x14de29b84ac8a43 0x153a290c5210a69 0x13ac281454f8b2a 0x145c2c085a88cef) (w 0x13c428c451789b2 0x19e620182b68a33 0x17bc2f583970be5 0x19f62cf859c8cf7))))) (q (q (q (q (w 0x12ea277c4ef0a09 0x138c28e4505875e 0xaba271c50f03d6 0x13a4289467f8a82) (w 0xbbc1ef44e9828a 0x1a0624984ba8a27 0x1a0e13a804d04e5 0xe2a342c66b0551)) (q (w 0x124c23e46878692 0x13b627682a88d13 0x12da345c59f0aad 0x49c053468d8926) (w 0x180a093c21906e2 0xf6a1b8c4250846 0xa042f3460385de 0x18bc2d0468f8506))) (q (q (w 0x29a317c4d90552 0x3ec30642118422 0x7c411846918bbe 0xfb43064693817e) (w 0xcc234ac5df0c3a 0x9aa198c2b3056a 0x161a34bc28d030e 0x168c2c146998b2a)) (q (w 0x16142cf85228b07 0x83410a82748a47 0x1a762cb84da8d37 0x1a7e0a280010a12) (w 0x16120c4c1830312 0x160c2c845858b3e 0x6fc28a82a88b07 0x1a8e0e582830d43)))) (q (q (q (w 0x136e26e84db0001 0x174a26ec3630835 0x17fa352c23f0482 0x13c429746a7830e) (w 0x14be24284c889e3 0x1aa6241827b09a5 0x128233cc3ff0cf1 0x19c2dd46ab86d6)) (q (w 0x1abe08983dc8d5b 0x15ca2bbc5810aed 0xd941a845738b3e 0x1ac621d845c8b03) (w 0x15d62c385950ae9 0x19c22c3c4f104cd 0x72c2de467187ee 0xafc1cf82b68d67))) (q (q (w 0xe3235ac38f0716 0xf8235bc3a5057e 0x16542b446b9868e 0x1926324815c8ad3) (w 0xe3a35dc3f9056d 0xada35ec021004a 0x9418c46bf86d2 0xc041ee46c1803e)) (q (w 0x1b161b582b68d87 0xe7c363c3a5056d 0x1b26162838e873f 0x12b21dbc3b7056d) (w 0x51c12d45838b06 0x1b361b182b68d97 0x12dc25f82170945 0x1b461fb86ba8d9f)))))) (q (q (q (q (q (w 0x74a369c39b0959 0xe220e9c1d5028e 0x5ec22841d58622 0x14e2188c4b70976) (w 0x5b40ae4539864e 0x1b5e32482348dab 0xabc000869d0a81 0x7640f0869e8a83)) (q (w 0x133410d84a48d3b 0x1b6e0f982348db3 0x10ca36ec1f304f1 0x133a36fc43505b2) (w 0x86c15146e186d6 0x1a1421446e3899a 0x1b961a3838a8d0b 0x11ea32dc3a30cb5))) (q (q (w 0x1b9e1a283dd06de 0x12ea374c3fb09a5 0x16ca0bdc4b702f6 0x138c0a244b780ce) (w 0x4cc2c9842889c7 0x1b0e36183e08b27 0x1bae21280b10265 0x1402376c1f30901)) (q (w 0x121432246ef8b3e 0x18fe31f84288de3 0xf2c379c68b0b49 0x1bd620e83e909b2) (w 0x1bde10984790941 0x11da29bc537054d 0x155a37cc45d04ca 0x16a426c45578dde)))) (q (q (q (w 0xee41d982b68b53 0xec61d883b68ddf 0x13621dbc0f90265 0x18f425745a58b4a) (w 0x1bee0f9847c8c7b 0x4ca32ac6550445 0x9ec13b46fd8c72 0x1c061f1863e8dff)) (q (w 0x16742cfc59f0b49 0x18e631c86328b3b 0x18fa381c3f30c7d 0x151c157470587d2) (w 0x15462b285508a8f 0x136413684f10b59 0x149e29f85268e0f 0x1c261c480230715))) (q (q (w 0x10ba385c3a70621 0x840ae470d874e 0x4ca387c22f0462 0xc2421747118176) (w 0x5cc1194713861a 0x150e2a182ae8e2b 0x9ac295c59f0a55 0x1c5e10d82748b3f)) (q (w 0x9b238cc493099d 0x157c215426d820a 0x168626c85a10b46 0x13222d1c17108a1) (w 0x1514157471b8906 0x120410984a4855f 0x15942ac454588f6 0x159608a83e08ab3))))) (q (q (q (q (w 0x9a238ec0bb0445 0x1bcc1e6452b8a56 0xda421b46f389b2 0x84117471f886a) (w 0x5bc33147218462 0x24604882108cc7 0x1992108c36f0db1 0x108c3194665883e)) (q (w 0x1b6620f865c8c67 0x2382c41d0e09 0x139c00044e589ca 0x137e26f800089cf) (w 0x512000c4e10001 0x142c0a244e18a12 0x142e28681448a13 0x512286c50f0289))) (q (q (w 0x16b426c41458a22 0x13e62ca84f889b3 0x152227dc53f09f5 0x1664284450f8b2e) (w 0x137e2c784de8a13 0x150a285c58f0a15 0x15fc00045118b1e 0x14362bf850c8003)) (q (w 0xaba272c55d09c9 0x14cc27342af8aba 0x14ce1b286f689cf 0xe2229fc4250e21) (w 0x6c0ae4315862a 0xd3c04e847c8a87 0x111c22486428a93 0x1404b86d68893)))) (q (q (q (w 0x15fe0d182a28abb 0x163e13a81a30321 0x1c04d859584f2 0x166627985348b2f) (w 0xf7a2d6c4e50a3d 0x3e413442ed85da 0x1202388c2810def 0x11aa391c47d06ca)) (q (w 0x13a2392c4d3035e 0x166415547278526 0x1cae34181908e53 0x103c196813d0869) (w 0x7cc2c786dc8e5b 0x16662cc82a68b1f 0x1962397c36509a5 0x75c239465983ae))) (q (q (w 0x1c9639284ce8e63 0x3d41ef47338936 0x1cde199838a8e6b 0xf3239cc2830c5d) (w 0x157239dc0fb07da 0x86c250455d813a 0xada39ec4cf09aa 0x15f2209c413082a)) (q (w 0xda4370473f89d2 0x25c1a946e18e7a 0x123a3a0c38d0712 0x11ea103c4af040e) (w 0x12aa247c4990682 0x156c1fa4207840e 0xc1403b43f58a22 0xbf417b84568ab7))))))) (q (q (q (q (q (q (w 0xa9c335842885ef 0x9e414e819088af 0x9dc10781fa8e87 0xb0c15b474584f2) (w 0x149629281328e8f 0xd423a4c5350555 0x13223a5c3df0136 0x2742cb44a98952)) (q (w 0x1cde05487368b2f 0x1d360eb833308e9 0xa9a3a7c1f3045d 0xada354c6450d52) (w 0x7f23a8c4050802 0x83611a8233041a 0xe861d583a1056d 0x1d4e1de83b5056d))) (q (q (w 0x18a61b483070c51 0xa9a3a5c74b07b5 0x1a6423847558506 0x7c411a47578b4e) (w 0x86e10d84a28eb3 0x3c23adc0f50df9 0xc04386475d8062 0x524251475f85fe)) (q (w 0xd34240476188a2 0x1d960d784d28ec7 0xf6a3b3c0af0265 0xada3b4c30d0606) (w 0x7cc13a476b860e 0x15262a4847a8edb 0xc423a5c2e90e95 0xada3b7c2b30936)))) (q (q (q (w 0xad43a547718e66 0x1dd63a883de8ee7 0x1dde15982bf0e81 0x4da2b0c5610851) (w 0x7fc28d47798176 0xabc2c5848c8ef7 0x1df618086be891b 0xd76105835d0919)) (q (w 0x1312246c49508f5 0xefa1aec4cb06ba 0x1b321dfc2b1056a 0x14740f344c58602) (w 0x132e0eb847683cf 0x11aa28ec36106a5 0xce41bd46cd856a 0x1e0619c83788eff))) (q (q (w 0xd2e15f834b0711 0x1e0e1a382bf0711 0xd423c2c5270449 0xc8c1d84787813a) (w 0x1e2e1b584a28f13 0xb141c6478d8972 0x17d414f85d68f1f 0x18ba2fac3e907d6)) (q (w 0x9342f947918502 0xe7412684568f27 0x92414882a688af 0x71c0e484e08f2b) (w 0x103c20582b68f2f 0xa9a3cdc42f0f33 0x512123c27d048e 0x9da3cec1c70392))))) (q (q (q (q (w 0xd8423d479f8222 0xd841a747a186d6 0x1e9610784d28f47 0xf6a35dc3690d75) (w 0x1bba3d3c3df0136 0x26413947a98e5a 0x108c09a47ab84ee 0x1bc18c47ad81f6)) (q (w 0x19e41ee47af858a 0xadc1b483dc8f63 0x32406580088f67 0x1b3c3b083108f6b) (w 0x142e285854a8d9f 0x185a291c5230449 0x83c151454b883e 0x223dbc1a90ec3))) (q (q (w 0xd8c3b547b9812a 0x131a3b5c3e107be 0xd1c240446388c6 0x11ec10984808f77) (w 0x65c34f47bd868e 0x1ef40fc8480832f 0xb4c3d947bd868e 0x1ece1c7838b0d86)) (q (w 0xb1436483610719 0x5b40fe82308f7f 0x1f06106815d0292 0x5460ab81510d3d) (w 0x6f223ac58508e9 0x78c11047c38a32 0x145628a81bc8f8b 0x14a3e3c4cd0435)))) (q (q (q (w 0x8320d8c1a70362 0x1a8a3e4c7c1003e 0x17f42de8623030e 0x1d0e3a182748d47) (w 0x15941a8836307bd 0x1f361b183508f97 0x1f3e15b83450f61 0xacc1ff872f0f61)) (q (w 0x1f461b584b88e5f 0x7660ec828704cd 0xa1e21b840b0a71 0xb1a3e9c46709a9) (w 0xb4c16347d585aa 0x1f6621d84728faf 0x70a3edc4930df5 0x5542f745178a2e))) (q (q (w 0x17f407c85e08fbb 0x161e2c384d88fbf 0xdbc25047e18506 0x19823f1c4d509a2) (w 0x12b2330c47d0e46 0x68c13a45618ac2 0xd8c1a747e584f2 0x1d963b284ce8fcf)) (q (w 0x179e1f483eb0bcd 0x1736309839d0b99 0x18521a1c343056d 0x179e2f385dd07e6) (w 0x1062186c30d08d5 0x1a523f4c2b10566 0xc3426945e78bce 0x1c24066430d89a2)))))) (q (q (q (q (q (w 0xcbc15b46958716 0x19e420b432d865a 0xdbc20983070ce6 0x12ec16e85a28fd7) (w 0x168c25f47ed8972 0x1fb4251836b0566 0x1e7e14f879e86d7 0x1fae26887eb09a9)) (q (w 0x1fbe213854b0c7d 0x11623f8c11107b9 0x191c2d447f3830e 0xe6c2e746478876) (w 0xe6430d47f5872e 0x172a3fac7f50ba6 0x7f21cec605073a 0x1fde1098479013a))) (q (q (w 0xe763fa839d0c11 0x7f23fac213045d 0x1fe6119822f012a 0xad4204846b09ad) (w 0xe2416a84be89af 0x1ff6023805e8ff7 0x10da325c3fd0c95 0x28c07947ff873e)) (q (w 0x151c03484e69003 0x1d4c12c88009007 0x1aee1d286ba9003 0x1dfa3e3c36f0f8d) (w 0x108c39d477f8842 0x1976211865c8e77 0x16aa3bcc4250ef1 0xeac3fd4805883e)))) (q (q (q (w 0x34400280d28ff7 0x34e210878081a3 0xbc2210c1a708d5 0x11f23c0c04f07ae) (w 0x45a252c723094a 0xf72403c003000a 0x10ec21f480987c6 0x7f4002815c9017)) (q (w 0x203e04d8480901b 0xbb63e7867905d9 0x1864306877f0c09 0x1cec2aa84c88f9f) (w 0x1cee0f986608aab 0x128a408c1ed0299 0x121430f481386ca 0x143429848158c46))) (q (q (w 0x9dc02781188a63 0x2c43bf48178f56 0x206e1b786ce9033 0xf7a40ec3470e11) (w 0xa6c13b481f8222 0x8ca410c2791022 0x8411848238046 0x8c2412c1f30e9e)) (q (w 0x209e010815b1022 0xe2c1c782d30d7d 0x1f8c36684a085a7 0xf5c40b438f861a) (w 0x7c00e823287af 0xb6c16c84be8d7f 0x1b36160831885b3 0x128e0f981ed0945))))) (q (q (q (q (w 0x2022414c09304f1 0x167429748098666 0x16760f182228a5f 0x1bea415c29904e9) (w 0x1b40a047178e2e 0x20be07c85dc905b 0x10ec3f9857508e5 0x124c25c457583c6)) (q (w 0x20be082882e8fe7 0x172e05d80af0b95 0x17da418c0fb0bb1 0x17aa419c5c90162) (w 0x172e2e585c70162 0x17ca2f5c7c309b1 0xd1c3d947c382aa 0x16ec0e582a88f67))) (q (q (w 0x20de05d8224906b 0x1f3a41cc23f054d 0x5cc0e847cf8aa2 0x1ca612087289077) (w 0xfb614a83ed0aa9 0x16da2aac14b0d95 0xfbc15746cb80ce 0x20f612682a6855f)) (q (w 0x151a393c2910e4d 0xaba41fc3f107de 0x30c11942af87e2 0x210e2bb84589083) (w 0x12ea080c10109b5 0x107c2cc48458776 0x21261958436908f 0x102c19647a98f52)))) (q (q (q (w 0xd3a425c4370866 0x1d2a426c4810e46 0x136a3a5c2b507f2 0xc8c377484f816e) (w 0x10ba428c433086a 0xd6c24848538a72 0x4be1b6812e86b7 0x10cc21a83b30659)) (q (w 0x124624984d28767 0x21560aa81870379 0x10fc22182cd0895 0x40607e810090af) (w 0x161a059c0b3109d 0x103c1d84587830e 0x11da427c435086e 0x13921adc47306b6))) (q (q (w 0x7e242cc06b00d2 0x61c13341f9813a 0x99c045877a90b7 0x84c1b5477b84d6) (w 0x854268485d8fda 0x10ec23b485f842e 0x218e05f800890c3 0x52c24e820f0619)) (q (w 0x1cfe39f8464893b 0x1172432c2f908c9 0x219e21d85a50ae6 0x21a6274857110ad) (w 0x83e1078215045d 0x1e72435c6ef085d 0x4fc1d9486d90b2 0x175e12085d68767)))))))) (q (q (q (q (q (q (q (w 0x9e20f5c5ad03d5 0x41a2bfc2750afe 0x1e72083c4df09fa 0x22c0f544df89ca) (w 0x13f60e782aa83d7 0xa5a2d6c27b108d 0x8e427042978a62 0x21be03385b08a63)) (q (w 0x12fa2c9c0fb0b25 0xdbc251478d8f1a 0xda416e83c090e3 0x171a1b4c4bb0972) (w 0x172a3c9c6a50f26 0x124c2a4437586ea 0x15641bb83cc8a93 0xbd4035880286ef))) (q (q (w 0xf3c3d6833d06ae 0x1a2c1678507079a 0x16942d084d90c7e 0x1bf2167c0fb07d6) (w 0xbd631f85ab06ee 0xdea19ec3eb0b25 0x18fc37e8551078e 0x1cac13943578b56)) (q (w 0x170412085b286ef 0x170c1f485b8878f 0xf3e1b98090879b 0xfae2f082950c45) (w 0x183a2c9c0490231 0x187a2e1c5e101f6 0xb3e2f0860f059e 0x197217ac10505e9)))) (q (q (q (w 0x1ce42cf84ef036e 0x1a2e08282830b56 0x1cae0a782370465 0xaaa131c263037d) (w 0x1eb2395c1c10e56 0x16403b47ad89de 0xc00281189007 0x21d61f582a690e7)) (q (w 0x204441548778a7a 0x1408d4811829a 0x9ec0d9411b8006 0x21e608285e89057) (w 0x1d7243dc1b70b3d 0x15403b475d84a6 0x128e25184ba90fb 0x604119814f0bd5))) (q (q (w 0x96424b84ba90ff 0x125e01d84e484b3 0x13522ebc5d70bc9 0x5bc2a14881880e) (w 0x1d4c02b80748a87 0xcd42a0405781d2 0x9b60c3826c81d3 0xb9608182e507a1)) (q (w 0x202a19ac1a10299 0x3e434b488382aa 0x1a5e2ff86270bca 0x183a442c1870bf9) (w 0xd5a443c60706ae 0x16d21abc3990162 0xfcc2f2488980ce 0x223617886cc9117))))) (q (q (q (q (w 0x17562ea83990c15 0x1142305c88b0c4d 0x11341e0488b85ba 0x223e3f986810f42) (w 0x1e1a448c01d0db5 0x101c3f882750e5e 0x41430a472f8222 0x19c1e647878c02)) (q (w 0x16e408285b4879b 0x1fc609b813300ce 0x1bc631186f10c3d 0x1f02449c1870c01) (w 0x22562ae820d004a 0x1fb2378c6f10c41 0x84c0fe48978926 0x176407d85f883fb))) (q (q (w 0x226e1b587f89133 0x2036387880d0ff1 0x227630f88150fb1 0x177244fc1510bd5) (w 0x222eec3b70c66 0xe6430348a185de 0xe642ed48a38ba2 0xe642db45db8b8a)) (q (w 0xc043c048a58b5e 0xb9621182e48f03 0x1c5a31bc0950c6d 0x4e43d4471783da) (w 0x107e20f85248f53 0x1cba19ec41d0679 0xf5c13b441d853e 0x15e073805687af)))) (q (q (q (w 0x1b4a292c89d0c41 0x17443108607102a 0x1cbe0d3814c8da7 0x64244ec8a107bd) (w 0xe6c2d748a78342 0x2c41db48a98b82 0x10dc38f83c29157 0x102c09784328787)) (q (w 0x102e1fd8434825f 0x17ea456c1f10011 0x79a2fbc5f7072e 0x22ac2f041e78002) (w 0x22ae30385fd0ba2 0x185a37bc28d0ded 0x188430388af872e 0x17de2fb85fe9163))) (q (q (w 0x1bc2459c4870891 0x32434348b58c62 0x1e402a81428d0f 0x5bc0ae48b780fa) (w 0x22e612685d082df 0x1c5e0f987170949 0x22ee0f986490db5 0x1122380c70107bd)) (q (w 0x190417d83ef0916 0x18fc322863d038e 0x17f42e8824d0e72 0x22e445a44498c46) (w 0x32436b448b884e 0x1d6c38b48b583e2 0x122c0f986d70152 0x112621386310892)))))) (q (q (q (q (q (w 0x2fc34986d50eb1 0xf8c0868512817f 0x1c1431f85e10c1e 0x2fc00486230e06) (w 0x1e74317448b8892 0x18fc41f82af0e4e 0xe2c3a686d68d27 0x205430f88b1018e)) (q (w 0x112421385a50b0a 0x2132245c48b0722 0x2438b86d5822a 0x7cc45d80bf018e) (w 0x1a4a245c4490916 0x188c40a84ab088e 0x1644378824b0492 0x22541c5469389e6))) (q (q (w 0xe5c30380c7071a 0x122c22486930722 0x1a4e08787748893 0x7240e388850ef5) (w 0xa0c2368739054e 0x136427884f30a6a 0x122c311821d0bfa 0x19243ac44498892)) (q (w 0x13341ef448b83e2 0x9e402886fb109a 0xa74408464984ea 0xbbc3e546f184ee) (w 0x19260f986488e07 0x3ba380c0510e01 0x19d41ef83a3024e 0x63440843a385de)))) (q (q (q (w 0x1c32446f18de2 0xafc33a82b68c93 0x1c9e43f82768e2f 0x1ac23a6c8ad04e9) (w 0x1bf430f85730792 0x6040f985a50c7e 0x178414f827704ea 0x151a1e4c60f067a)) (q (w 0x139c1f383e5088e 0x2ac056863f0c7a 0x93401b860f0792 0x1c042d68276815b) (w 0x18c42e8824d015a 0x221a056c449084e 0x31c45886490e06 0xf2600384270152))) (q (q (w 0x1acc018813900e9 0x1c9c022804b038a 0x94c167829f04ee 0x1c38140318de2) (w 0x1c041d1827680eb 0x1d4119816f000e 0x5be37882531176 0xe441c682b90c8d)) (q (w 0x1d4119814f02de 0xf2445d861f0062 0x112437880ad04a6 0x194c2ae83dc8063) (w 0xaa203ac45707c6 0x2fc2e840ad8a2a 0x1d3413d829f00ea 0xc622480310012))))) (q (q (q (q (w 0xcf431880c71161 0x183c16788bb0152 0x109c08681150bc2 0x42445d82ce80eb) (w 0x1d400480930226 0x11b43e040318062 0xe5c1c5860680eb 0x137c44f40bf8722)) (q (w 0x9ac100808704fe 0x1364278888504da 0x1ac084c5fd020a 0x183c31c86d902df) (w 0x16ac27780370bfa 0xa0443d879084db 0x1f7c140c5e1026a 0x9b417783df080e))) (q (q (w 0x11242fe85ab09de 0x5bc09a426d8062 0x3d401b860f0dfa 0xa020b7c5ab09de) (w 0x16ac277816f021e 0xc413680f50bfa 0x1ac034810882df 0x17f430786390db2)) (q (w 0x219a084c5ab09de 0xb8c1a6861f110a 0x18fc1f183df07ba 0x218c1a480be84db) (w 0x42413686311162 0x2f2084c009084e 0x10f4126846f06f2 0xb2431e84ab040e)))) (q (q (q (w 0x13d419082ad088e 0x136c000858b0a9a 0x19c035806910b2 0x15a417d86fd026a) (w 0x18fc2c884ef0aa2 0x13cc2d585a70c82 0x26c05f80f50102 0x5bc00481090126)) (q (w 0xc422484c1043a 0xc61a0847e8003 0x1da05ec40707b9 0x3c24b40bf8066) (w 0x43104109828a 0x5be0fa87628003 0x2182103c27d03d1 0x92c27e426d8672))) (q (q (w 0xab638286008503 0xb3e27985350d51 0x1e92190c55d0f81 0x65428d433d8426) (w 0xf2604c880e8747 0x1eca074c33b01d1 0x109430344278192 0x1b3c38987ea884b)) (q (w 0x832224c54b056e 0x9c411a420d800a 0xb0c3868449041a 0xe341ea833f004a) (w 0x32c1d3838b103a 0xdc4106c54b084a 0xd4c1b2870a8893 0x94161811b0db6))))))) (q (q (q (q (q (q (w 0x32c1d3838b071a 0x152c002820d0892 0x112617483b0841b 0xadc3af83f907bd) (w 0xe2c1c6833f0586 0x152c21280cb074e 0x1e3a106c371041a 0x834161c0cb074e)) (q (w 0xd841a8420d8a96 0x115e39d882486e3 0x109406583470d91 0xba43e4831888df) (w 0xb143df8539056e 0x109406580050d6e 0x152a24bc46f0a96 0xcfc3a344df873e))) (q (q (w 0x152c1cf8709071a 0x4443d7814089eb 0xc0c1d4843507be 0xad439e87130612) (w 0x8342a583fb09ea 0x125c23784250196 0x20542c18524892f 0x8d411b81d70c42)) (q (w 0xba418c86c10d7e 0x11bc10684df0646 0xe341c8854b092e 0x83621280cb058a) (w 0x834211c4230c1d 0x1efc1a986c8841b 0x1fec15b446f800a 0xfec1fc83f70a8a)))) (q (q (q (w 0x152c11488a107b6 0xd1c240816f041a 0x241fc8602892f 0x8342a584970d6a) (w 0x125e212834702de 0x108a27ac82d0631 0x12640184497892e 0x14e41a086b48063)) (q (w 0xa8418644998646 0x1c08a87ca8543 0x1456106800889fb 0xd0e35b83430d69) (w 0xf6c19f838310a5 0x7541ed451b8a96 0xd0e174834283ab 0xd0c3d383f909bd))) (q (q (w 0x152c28a80c90d0e 0x1f02064c423084a 0x83428d83df022a 0xbbc0038425092e) (w 0xafc27a420d8192 0x14e415b839f086e 0x109406380c90a96 0xfdc1fc80c905de)) (q (w 0x3262a5820d07fa 0xfdc06486b7056d 0x10942a5820d07f2 0x8361d287768193) (w 0xe7a064c0c90845 0xba426f434385d2 0x9140578522874b 0x174421d815508e2))))) (q (q (q (q (w 0x32430f85f1102a 0xe941ed83330c42 0xe962a5870d0752 0x120c30f85750be1) (w 0x97408b81210dd2 0x50208bc54b0192 0x1ebc00441218222 0x12408b85fd0242)) (q (w 0xf6c1ef83810632 0x10d41a1845f0f4e 0xea438683a50dc2 0x10942a5842f0a96) (w 0xc8c26f81d4822f 0x14e2090c54b022e 0x152c08b8121067e 0x48617784fc822f))) (q (q (w 0xf6a08bc1170849 0x45c21141418626 0x152c1a1842e822f 0xe9608b834707b6) (w 0xf6c1d2834303a9 0x109408b854b068e 0x1f0c27641178846 0x32431385e5052a)) (q (w 0x86c13b86a283ab 0x1c435981d50976 0x18400e80cd027e 0xd241e983d50632) (w 0xadc15f86b70712 0x10dc1fe83fb0192 0x45c1fc83f70d8e 0x1aec08b41d58a96)))) (q (q (q (w 0x9e4351421b8a96 0x129c227814903f6 0x38c03881d505c2 0x74066813f01ca) (w 0xf4c1ea831900c2 0xafc35b83890692 0xfe41fd80c9056e 0x45c10d843707ee)) (q (w 0x1e0c15b40718a96 0xfdc1fc8071073e 0x152a038c54b022e 0x109403881170ce2) (w 0x3261e9831880e3 0x108a071c2bf0ce5 0x206c188407180e2 0x39434087e8822f))) (q (q (w 0x55432f41d58276 0x6ac02f421b8be2 0xd2603b807d0687 0x1ce21d2c07109e5) (w 0x2bc31643f780e2 0x12a2211c0711072 0x169431f88470cfa 0x55428b442580e2)) (q (w 0x54c112444f80e2 0x4fc21b445f8486 0x6b4268432f865e 0x125e12484e088e3) (w 0x1662254c0710c5d 0x5542d944df80e2 0x13ce0aa85f089db 0x1ca227ac0710b4d)))))) (q (q (q (q (q (w 0x1c437944fd80e2 0x1db402686508a2b 0x145e0388560809b 0x4da099c0710265) (w 0x1c41bc413780e2 0x10b6038842c86f3 0x4d2214c0710851 0x1c41e5413580e2)) (q (w 0x10ae038842a8797 0xdfa1bec07106f9 0x1c41bd437f80e2 0xf4603883d086f7) (w 0x18ea28dc0710c55 0x1c4342452380e2 0xede03883b68a8f 0x19122a5c0710ca9))) (q (q (w 0x1c426c454d80e2 0x157603885a489b3 0x16a22b0c0710b55 0x1c4383457580e2) (w 0x166603886fc8b07 0x1f822d2c0710c81 0x1c432345a780e2 0x16ae03887568b53)) (q (w 0x1d9a2d0c0710b41 0x1c429745ad80e2 0x14ae038852a8a5f 0x219a2c3c0710b0d) (w 0x1c42f5460380e2 0xbd603882f48bd7 0x1a2a2cfc0710b3d 0x1c41ab462780e2)))) (q (q (q (w 0x177603885dc86af 0x1fc2315c0711155 0x1c4000462d80e2 0x18be03886388003) (w 0x1582038c071059d 0x15441be42cf8f5a 0x18c6012882286fb 0x18e609986331061)) (q (w 0x4a231dc14f10ad 0x1fd425d463d80aa 0x32c3c7463f84a2 0x191607c81348c83) (w 0x191e0018007019d 0x2361ac808d0a81 0x65a0dec1610379 0x21401f801502c2))) (q (q (w 0x4dc09a81c1037e 0xaa410285070a32 0x4ca00ac53d0556 0x20e05580d90106) (w 0x2ae29e85190e55 0x21f20cbc50709b1 0x19f42ae454180da 0x4a4075807e8cab)) (q (w 0x714254407f80b6 0x19c60c3858281d7 0x10e2342c27b0951 0x7c441446878dde) (w 0xa8c09283de8d17 0x1db40f98649109a 0x19263c08318824b 0xf42351c55101a5))))) (q (q (q (q (w 0x155c1e846a98672 0x155e2bc846487a3 0x9aa358c4fd0b81 0x10ca0ccc19f0332) (w 0x1d2235ac411027a 0x18429146c7874a 0x1ba607a85988db3 0x17762ee86390bf1)) (q (w 0x12cc3874639832e 0x1a405981328967 0xe6c058837a8de7 0x1c060f1854a8dfb) (w 0x1f4a1bfc55106fd 0x15442b04703853a 0x1c2605d85988e0f 0x4d223ac4750ab9))) (q (q (w 0x30c076470d8d96 0xfa4214402d805a 0x1c4e054859881db 0x15d2393c5770ae9) (w 0xad439947298ad6 0xee419743ff87fe 0x19ce1d98673065f 0x14e2271c20109c5)) (q (w 0x1cae21784d30936 0x215a11dc23b03d5 0x22140e1421f843e 0x3c0c2869e8e67) (w 0x166409a826b0076 0x1574336856109de 0x1cf6336855c8e73 0x1a7a1f9c3f30b41)))) (q (q (q (w 0x594006819b0412 0x36c155808301b2 0x73c24b400d826e 0x20e15482a7039a) (w 0x36e18e831f0cfd 0xa640b2c29d0299 0x93c129814c839b 0x3600682a6839f)) (q (w 0x17fa104c72708b9 0xcac21a424f8482 0x20ea14cc3b90efa 0x212218ec0f30356) (w 0x5426c42998532 0x1f5a18fc061038a 0xc7c03b83190052 0xecc1d486ef061e))) (q (q (w 0xa6614c832b1092 0xc3e30781050bf9 0x1bda18fc1e30b05 0x14843aa43b38cde) (w 0x9f40a243b98b3a 0x125e0cb865c88bb 0x2cc134827d09c1 0x40429845218262)) (q (w 0x1a7429085990a96 0xa9a290c4d909e2 0x57c0b1822104be 0xbfe17f855a8a63) (w 0x3ba2a5c0af0c5d 0xa7c440455b805e 0x164e04c85928b3b 0x13761ef84dd07c1))))))))) (q (q (q (q (q (q (q (q (w 0x33a317c383022d 0x128a32ec3a7108a 0x1e3422882b305ba 0xda2251c1ed03e6) (w 0xd8425d466f90e2 0x1c4a34ec81306a2 0x7b434e83dd01ea 0x32c33781f303e2)) (q (w 0x19be11488ad0186 0x10a4453807d1149 0xda426683d70626 0x19c1ee83e107c6) (w 0x1664291856301ea 0x50c1ff83510ac2 0x7c40f9866f083a 0x30c11486bf0152))) (q (q (w 0xda645680190196 0x153c3f7880906f5 0xda430b44cd89ea 0x19be451842c86d3) (w 0x9ec03c86b30551 0x1b3c22884d502ee 0xc0c18283c1097e 0xbc415882b50602)) (q (w 0x14f4337831b0632 0x642b0856309b2 0x32c01183690186 0x7cc11488ad0d7e) (w 0x13d434c88608cdf 0x1864302860d0672 0xda406581d70cde 0x9da1b4c8ad03e6)))) (q (q (q (w 0x53419a81a90dd2 0x7cc3c680a902ee 0x1ff20d4c1ed0452 0x51c09e8335860a) (w 0x128c03c807d0632 0x148c03385bd0656 0x6411486bf0152 0x181645683690046)) (q (w 0x186603c81a50321 0x1dba0d4c1a90c09 0xbc2302c5390f12 0x5fa337c3fb081a) (w 0xa74258814d01d6 0xc0c26a84cf04f6 0xc64337842f0762 0x103438140eb8c0a))) (q (q (w 0x7b407581a882ff 0x8c00c86bf045a 0x3ae456822906d2 0x6a61d08753019d) (w 0x178a116c7d90c21 0x161411680fb0fb2 0x158207dc55d0b32 0xd941a9422d86fa)) (q (w 0xdf6022827686d3 0xaa2206c78b0cb9 0xda425d43eb87d6 0x10ec30f44b18a3a) (w 0xae427a8569087a 0x45408685e68a3b 0x184635984a88bc7 0x1924378465d80da))))) (q (q (q (q (w 0xb5616c844d05aa 0xb5433c841301f5 0xb5625d8483097e 0x14409683df01f5) (w 0x166407a8277008a 0xc08a889c808b 0x2a405280448827 0x4ae1be812a8d3b)) (q (w 0x11407d80dd021a 0x126c16a84130d3a 0x2a40eb84bb0906 0x3ac0f981ed0452) (w 0xe14163404583e2 0xc6418487ea85ab 0x6a415882eb05aa 0x7c40758003008a))) (q (q (w 0x14c1858318808b 0x6a415882eb05aa 0x104c07d42d58006 0xb5425d84830f8e) (w 0x9bc138829f0152 0x8a407581d7008a 0x1972022c1f303e2 0x124025827704f6)) (q (w 0x1b62022c0eb008a 0x18bc1ef426f8152 0x45409088a10aca 0xc9445b42d58006) (w 0xdf6001840d0352 0x31c1be851d0711 0xdf6258878d088a 0xdcc079813901f5)))) (q (q (q (w 0x15c25d86cf0906 0xc054837d019e 0x3ee03385bc80af 0xb5402b837d8a46) (w 0x128c0bb844d02fa 0x3ac05481f103ae 0x7cc0f682290f1a 0x1b1a022c26f008a)) (q (w 0x217411940578d66 0x7b40f9814d04aa 0xe643f740eb808a 0xb561f482f482fb) (w 0x5321ccc5070265 0x213a206c16d0d36 0x1b0411944a38656 0xece1d983b68a3b))) (q (q (w 0x20343f9888b0d01 0x19c45486ca8c5f 0x166432c852a8d37 0x1a761fd81188cb3) (w 0x1b6a34fc0450465 0x2242012c0250046 0x68c31b46c1803e 0x68c20646cf8d16)) (q (w 0x13fc09a41a38dba 0x22206c2a70a6a 0x1b3c0c846378c6e 0x1db2345c0070d16) (w 0x7cc11882350346 0x1434588ba8347 0xc6432680568d17 0x1bc642686db87b2)))))) (q (q (q (q (q (w 0xa7422b84b5071a 0x1c8c0d182370d16 0x53436080250dda 0x8c40b6847d042e) (w 0x1bc222bc1f3046a 0x7cc3768723046e 0x21ca378c6c1004a 0x129432d84d5082a)) (q (w 0x19041a384b504b6 0x115c328872f0de2 0x5b40d1868b004a 0x11f410b86ed046a) (w 0x5b645d81f30462 0x9436086db10e5 0x68e37681f30e46 0x14e42f1841f0d59))) (q (q (w 0x103418c831b0c9a 0x33c0278049070e 0x8dc12b81a30012 0x1c3c37687230e76) (w 0x51c13d80a90d16 0x7cc14d857f01ea 0x83a10bc14b053a 0x220aec14902ba)) (q (w 0x7cc34586d50d16 0x16ec033851a841f 0xc6432685390d66 0x1bb43ed83870002) (w 0x13c02482a30062 0x85c13d80a9021a 0x5b410781f302ba 0x1ab2018c68b0012)))) (q (q (q (w 0x53c3a782550002 0x14e435986a1015a 0x33c1c383190c9a 0x10140d480f28093) (w 0x150c10886e3024e 0x494426874f0826 0x53402480c704a6 0x144376847d0e46)) (q (w 0x1b740c080090096 0x85c13d868b0062 0xc60f9815d02da 0x14dc2a9837b0c11) (w 0x95429c839d0732 0x120c1ec814d0632 0x1c8c42680f50666 0x7cc2c786ed08fa))) (q (q (w 0x1b0401280030d16 0x32c10a8825046e 0x85c01888250186 0x960b680a904f6) (w 0x7cc0d181111099 0x209411b80cb0d16 0x943b6804d0c6e 0x1bac303402582da)) (q (w 0x3d426c85070ba2 0x9d438782570063 0xccc1f04049828e 0x180c307847705c6) (w 0x13d434c826d0876 0x181c30f818103ae 0x9412b803104ee 0x95c3a9855a815b))))) (q (q (q (q (w 0x49e22684b2824b 0xc620aec4030ee5 0xe5c214416d85d2 0x6a634f822e8347) (w 0x83e159833f0f61 0x8460ad82550351 0x1ec03c80290285 0x10bc073840a842b)) (q (w 0x124c23d421787f6 0x9d600288b484a7 0xa62202c0050915 0xeec0ea4299827e) (w 0x1fe09c807e83ab 0x492205c4a70001 0x1bcc09a41258186 0x41c01c8778881b))) (q (q (w 0x104e16082b6820f 0x68a08fc11f014d 0xa2c23144158cd6 0x107e05481368517) (w 0x1322226c4ef0c55 0x1fdc3f644578caa 0x17541f985da88c7 0x10b441a43f38b4a)) (q (w 0x14b429485630a6a 0x72c1f4854688f7 0x17ec30085b50bf2 0x53223dc47b10b6) (w 0x9342ff433d867a 0x152c2fd448b8b92 0x129630685ef0b9e 0x7aa259c16b0e29)))) (q (q (q (w 0x89c112851b83fe 0x93e12785e88a5b 0x14de2f882410c41 0x6be24881af0e31) (w 0x150e30982410ea9 0x18022a3c6b10b65 0xa5634785d9052a 0xe222a5c5930c91)) (q (w 0x1f341f040e381c6 0x143c2b6455387be 0x156e17786928a1f 0x3c22b6c3af0715) (w 0x30c12b802f023e 0x1b7c362411f824a 0x1ffa2bfc4110d6a 0x1dfa2c7c72d0656))) (q (q (w 0x120c22b45938e0e 0x173e417889888af 0x167a2eac2370cb1 0x21e42f64187830e) (w 0x176e35980148bb3 0xac415984a10e49 0x178e29b82a68943 0xa740bf83b10e55)) (q (w 0x9cc29981408c57 0x10bc14e84d5034e 0x52c3b2862b0d56 0x187c136860e8283) (w 0x18de27a86990c0e 0x1956139864983ae 0x50414e84d5034e 0x14cc355842f062a))))))) (q (q (q (q (q (q (w 0x9cc3b2814b0c56 0x50614e84d5034e 0xfec0d3829d0ca9 0xe142a543158282) (w 0x5fc18a82d301c6 0x9dc139840906a6 0xfec0d3829d0f56 0x102429c81410822)) (q (w 0x192402443158282 0xfec202836901c6 0x1f8c26883b10282 0x5fc14e814b062a) (w 0xda40718048870b 0xec41c286cf008a 0x52c18a87e309a2 0x5041fd829d02fe))) (q (q (w 0x1354208869c808b 0x1343b6868b034e 0x12614e80450ca2 0x38e0d5807703a5) (w 0x5060b48161087d 0x11aa0b4c5710895 0x5fe26787650606 0x69e26c85070c89)) (q (w 0x210218ac32b0d65 0xe5c2d2438584ae 0xcac09e871e880b 0x67c28582e68813) (w 0x10ec22c42e785f2 0x17ac01e816105ce 0x15dc26c8519037e 0x6220b0c2050aea)))) (q (q (q (w 0x75c23b833b0282 0x5840c0845504e6 0x15742c285750ad6 0x12a413d86c7040a) (w 0xb9e033801482c3 0x13640b0843f8b7e 0x9cc19d84ca82c3 0x180c0a081810312)) (q (w 0x16142ba856b0876 0x1364139c43f0aba 0x9ec36382050e1a 0x3d438681610952) (w 0x9cc3654161878a 0x9ec13b8181037e 0x146436384a9040a 0x5842a982e309b2))) (q (q (w 0x942b084ef0016 0x72c17341618d66 0x185c45885a4837f 0x1dc419581cb8636) (w 0x9ce19483250cf2 0xe5c07782570c15 0xfcc30380c30052 0x16841ed881f06ce)) (q (w 0x15842b1842d0722 0x3bc1b984bc85cf 0xcee061802904ae 0xc6c326831305cd) (w 0x1682173c32b0c2e 0x185c17383f387c6 0x9ce18d832b04e6 0xff4218837107b9))))) (q (q (q (q (w 0x136411b887685cf 0xac33180190466 0x229c30c43718052 0x2c40db8136885b) (w 0x187c30385d10c06 0x13bc28e82e307d6 0x14f443a82370ac2 0x14921f5c02509b2)) (q (w 0x6a4117843183ae 0x942ae85850042 0x75c42e85248897 0xfaa22ac0270462) (w 0x4fc43a82370896 0x14f403783710692 0x4f417343eb89b2 0x943a583eb0222))) (q (q (w 0x1652173c16104e6 0xfae2ae85850862 0x229c03d4431804a 0x1654075882100b2) (w 0x10c603784310422 0x2b401586630351 0x3ac410829b085a 0xfac03782110b2a)) (q (w 0x44401284310272 0x1472015c16104e6 0x18c2056c3190046 0x1aac217429b846e) (w 0xd240a1866f02fe 0x8bc061801903da 0xcf20bfc0030466 0xcf6012866f008a)))) (q (q (q (w 0xadc1b986ab01dd 0xf5a1b9c4a10e4a 0xcf40a1837302ca 0x1c3c216834903da) (w 0x5fc0ad80210036 0x2b417480250006 0xef4077416580de 0xd241e782b70286)) (q (w 0x6c3f683ff067a 0x8440d4870f0042 0xba4012841d02ca 0x1bc1398237015a) (w 0x86001800502c2 0xd240a180c308a9 0x84173802b06e2 0xba414d855d0b0a))) (q (q (w 0x9cc0128237015a 0xc002816100de 0xac43b84d88043 0xae00280030042) (w 0x2d409a828f10d9 0x3d41cc86070bc2 0x85402f81a504ee 0x1b1c26f81c504f6)) (q (w 0xc139802100de 0x1584277802b02ba 0x1672010c02509b2 0x574010879f0842) (w 0x1b82010c0250056 0x12421783b108d6 0x574139802107f6 0x140b080250056)))))) (q (q (q (q (q (w 0xac416d888c8043 0x8dc02b402b8006 0x13640df85b680af 0x2b400e851c80bf) (w 0x9b40df85b8815b 0x15742c284d900be 0x1364359843f0042 0x75c390405f804a)) (q (w 0x1f3a02fc05700be 0x22ca077c5610b4a 0x12b430f819b06be 0x934257883d0d8e) (w 0xe942c884d90a7a 0x50e2d287ef05f6 0x50c30483570c25 0xe7430b85d10042))) (q (q (w 0x114241830c8287 0x137c36984ad04f6 0x50c1d28591049a 0x184c40c85d2808b) (w 0x17420a1c6090c4a 0x15842a88143008a 0xe6c30340458042 0x9402286210ba2)) (q (w 0x50e14c807c808b 0x104a0aec32b027e 0x1d7401383bf06da 0x38c0e8816b005a) (w 0xa40ae80c300fa 0x12cc0e8402780de 0x205a016c0450186 0x9ec056802d0342)))) (q (q (q (w 0x71415584a9046e 0x4e401084d90a7a 0xb6022805f004e 0x38e19a81cf0159) (w 0x38c0d681a504ed 0x4e4439802d00f2 0x1bc0148021004e 0x5740e5804500be)) (q (w 0x17c03780450052 0x11443a9833a804f 0x10b419483250c9a 0xc014821100de) (w 0x46409c8802805b 0xa7424d82770c9a 0xb40a6885d0fda 0x20940d4823103da))) (q (q (w 0x14061802904ae 0x17c03780210006 0x18da016c0270422 0x1c3c0eb88250042) (w 0x1922022c0270422 0x1f92010c02103e6 0x534010802d0062 0x9c108804504a2)) (q (w 0x17ec1fb861c8043 0x18540828582804f 0x17e2016c3f71126 0x9e013802d055a) (w 0x1acc037807f0429 0x224c2c1402d838a 0x1160df84d88063 0xb7c092812301e1))))) (q (q (q (q (w 0x95c06182b70836 0x9ec23d405f8ea6 0x12fc1ed81b30722 0x74c183830b0612) (w 0xb6432682b708a2 0xc0c9831b0626 0x84359802680ff 0x201c016802681c7)) (q (w 0x8407182ff0272 0xe4418282e90602 0x7c1588451097e 0x125403f80ad0036) (w 0x84c317814d06d6 0x8c40eb87ed0fee 0x841c2815b0186 0x17c1ee401b84ae))) (q (q (w 0xadc17884bf023e 0x1fc056801b0ea6 0x18bc0a6836b092a 0x1fb40eb87f70426) (w 0x95c1c2815b0462 0x8400180050186 0x7e41985988037 0x3d400f82830061)) (q (w 0x1cf413485fc803f 0x185a00fc0f5003e 0xf741f185d102fa 0x84c015862f003e) (w 0x12fc25d84510fee 0x1afc00d80210c0e 0xf72013c70f03ae 0x12e417887f7003e)))) (q (q (q (w 0xc16c82dd0d9a 0x11443e8401f83ae 0xac400f402b8782 0x18bc30b87ef07c6) (w 0xac16e84b90426 0x1afc38780270722 0x1baa00fc01b0042 0x17f412387970202)) (q (w 0x1b1c277853d0ba2 0x8dc005856109b2 0x84303801f004f 0x169c311401f8036) (w 0x75c44785fd110a 0x56c12a822f0ff2 0x6c010801f0292 0xc3c37585d08037))) (q (q (w 0xae13d8610803f 0xb612b80c30461 0x10bc09d83010831 0x123429c851d086e) (w 0xb43fb81fd04a6 0x30c12b88450776 0xc04178402d800a 0x13bc00f4031885e)) (q (w 0xb0c01686070ac2 0x8dc22480ac805b 0x84016842f0d8e 0x8dc44d405f8586) (w 0xc4424a849f0d8e 0xc9c1d882b70c0a 0xa54154407f8646 0x1fc02f83fb07fa)))))))) (q (q (q (q (q (q (q (w 0x8401684d90a7a 0x1324311405f8586 0x137c11b84bb0906 0xa541f183a50b36) (w 0x8401683fd07f6 0xb41fc83b10586 0x2b203fc2c30042 0x10bc1dd8449004e)) (q (w 0x84016860700fe 0x9e02f83150586 0x53c44b83cd0381 0x13643f782330a32) (w 0x32c36486b3068e 0x9c00d86410722 0x11bc17482b6805b 0x1efc18d80ad005a))) (q (q (w 0x6c32083ab0196 0x19041c885a5004e 0xb602b80270036 0x169418d816d056d) (w 0x1efc23783910756 0x1bc32080cb058a 0x15e013801b005a 0x20aa02fc0270035)) (q (w 0x1fe15582a7038a 0x216c2fc80ed0c01 0x179c08d812d04f6 0x14ec29485630852) (w 0x75c0d7807f0a6a 0x1ebc23e84c50606 0x5341d0864d00ba 0x12d41a380a50326)))) (q (q (q (w 0x1efc01283910756 0x17c32080cb0d92 0x95c128825500ae 0x9c0028003046e) (w 0x118c118402d805a 0x6c06586c90466 0xa7420184d48037 0x209c42e83a108ce)) (q (w 0x1c3c32080cb08de 0x8410888250352 0x185c013802d0036 0x1142dd401b804e) (w 0xb0401782e0804f 0xbe06586c8805b 0xcac03780290285 0x9ec02682948053))) (q (q (w 0x7fc0438738809b 0x4cc032810080af 0x4f42c7405d826e 0x4bc02c84d680bf) (w 0x10d4396832d0afe 0x3dc26d40598822 0x19611e84e1081a 0x1fba037c24b0d8d)) (q (w 0xf8c03840a587c6 0x2b612684de80e3 0x14440ef833708ed 0x1cfc2bc857b09b6) (w 0x4c0ce816708ca 0x70c2f582cd007a 0x15ac26c85191016 0xbe42ae85850aea))))) (q (q (q (q (w 0x4ca071c43b0412 0x9c426a40ed820e 0x3de37f84a881e3 0x41e1f283e70cfd) (w 0x222208cc7bb0c3d 0x21bc2cc852301f2 0xfec1ee411b8a46 0x48e240861e823f)) (q (w 0x187a092c6890c3d 0x195c254412d8cd2 0x12142d5412f8bfa 0xd1c30f41438672) (w 0x56e0f7861e8293 0x187a0b0c47d0c3d 0x7dc30f416588fe 0x5b623681fa82d7))) (q (q (w 0x187a0bec46d06a5 0xd0430f417f8926 0x6961a2861e8327 0xd520d7c46d06a1) (w 0xd3430f41b388da 0x72e23c861e837f 0x187a0e7c1f30c3d 0x1ae430f41d183ea)) (q (w 0x77e236858083a7 0x187a0f7c6e70c3d 0x11b43a041f38a8a 0x7de247861e83eb) (w 0x1dda0fdc7230c3d 0x1e8430f41fd88da 0x84e1a5861e8423 0x187a10ac7830c3d)))) (q (q (q (w 0x198430f42478f7a 0x9b640e861e84a3 0x2052138c2ed0c3d 0x1bec30f427388da) (w 0xa763a7861e8537 0x187a155c46d071d 0x124430f42ad8f66 0xb0e340861e8583)) (q (w 0x1492162c84d0c3d 0x11b410642db88da 0x5be0b7861e841b 0x11ba16ec46d0641) (w 0x126430f42df88da 0xbb6213861e85cf 0x187a090c46d0241 0xf2430f41d583aa))) (q (q (w 0x45e236811685ff 0x187a180c5490c3d 0x1a3430f425384a6 0x96012861e8607) (w 0x1d12183c46d0961 0x11b41b4430988da 0xc3623685528617 0x187a026c04d0c3d)) (q (w 0x11b407743218dca 0x96612c861e81df 0x210a191c6570bf9 0x184a192c5750876) (w 0x11d219ac60d072e 0x13c40ee885b0416 0x220c2f4420b89b2 0x4d401e86a8866f)))))) (q (q (q (q (q (w 0xb2408384db0206 0x2d405c85a50fde 0x15842ac84ef0b26 0x16c03986868677) (w 0x96202dc0330f32 0x1e4c00640738776 0x2c41cd86eb0206 0x212a058c5f301ae)) (q (w 0x2c42e340d7827a 0x13bc1d284f70a6a 0xff42f686070ac2 0x17c251832b086a) (w 0x10ca058c13d0f52 0x1142d94259850e 0x1682058c0b1050f 0x87c1ad433d87d2))) (q (q (w 0x143427485890ae2 0x21a210fc239047a 0x25415643418392 0x91e123811905fe) (w 0xfe43b480f10d85 0x5241d3839f03e6 0xa9a078c2110232 0xdfc2b042118482)) (q (w 0xbfe20a82108483 0x102a16fc0cb05bd 0x4840d943458c82 0x1c1c1bd4347804a) (w 0x1b432683188693 0xd3600086168697 0x193419483650622 0x1b6432083190656)))) (q (q (q (w 0x13621a8c3830152 0x19c29143538bb6 0x8bc0d487f686ab 0x12ec16c84bf0b46) (w 0xd542d7824d0b82 0xe0c05486c7046e 0x9bc18c86b3018e 0x4141e8422f86a2)) (q (w 0x16e42da862d04df 0x144027835501ee 0xccc359800905de 0x9bc31940f785c6) (w 0x25c05480f684df 0x3de11783830c82 0x14d427f830f0265 0x1fe092846900fe))) (q (q (w 0x1fc0fe830b0621 0x8dc31f8255029a 0x7f4128407f84f2 0x5e412d803510be) (w 0x1554235883b00f2 0x1b4320831300fe 0x13c02382ef05d6 0x31c1c180970152)) (q (w 0x1ed407b82290456 0x8bc3da8051045e 0x4217861680ff 0x19040fa830706c6) (w 0x12fc0e5812682f3 0x35c31c41278976 0x64c15b8127069a 0xc4c3208179004a))))) (q (q (q (q (w 0x25c05482eb05de 0x1fc07b822f0706 0x25c1c186410012 0x25c061800880ff) (w 0x326064842e8187 0xe4434d839d0656 0x148c27a854f06f6 0x33c00d801d0c0e)) (q (w 0x25c19980a90186 0x10241ce40cf80fe 0x13bc2e7837b0c5a 0x13d42b085990a9e) (w 0x9418886070186 0xacc3d183330152 0x25c0d9834f06ca 0x4a2061c07f019e))) (q (q (w 0x18b2067c047009e 0x1ba409440d7832e 0x18e406b813900aa 0xd3c1b3834701ef) (w 0x30c32380a90fce 0x46a0bcc09700fe 0xd320cbc2ef0696 0x95c09342298006)) (q (w 0xf7c1fe8229077a 0x6940cb810f0ab6 0x25c1a386470152 0x30c0bc82ef00fe) (w 0x65e39a8598824f 0x49c0d7822986c6 0x30c0bc82ef0152 0x90203fc07f012e)))) (q (q (q (w 0x2a430382b90666 0x18f203fc07f070e 0x4fc21c40c38272 0x19c2a341278656) (w 0x1daa0bcc32b062a 0xc4c19381af8dd2 0xf4c174886a8457 0x344054822b0632)) (q (w 0x25c06a801d0046 0x220c2d9422b80fe 0x6440a5816c845f 0x1f720a5c3090b2a) (w 0xd220b6c7c3072e 0x5dc01641918722 0x6ac15b80a3029a 0x1dc03e82e90686))) (q (q (w 0xd9c070864d0632 0x7400c80230006 0x1dc18e807c805b 0xc4c19481ae8147) (w 0x3840c880a281c3 0x181c19980a9005a 0x35400e801901a2 0x1e2016c07f012e)) (q (w 0x9dc3db8761035a 0x22bc34b40a384f2 0xedc2f240a38146 0x185c2ca83970bee) (w 0x10b405187250a66 0xdec26c84f109de 0x181c19985610aa2 0x3863ef85988147))))))) (q (q (q (q (q (q (w 0x12ec0ef81cb0b2a 0xf641e982e90146 0x1932051c0030632 0x4e405183130452) (w 0x2a401680e701ca 0x74011801901a2 0x1fc115809701aa 0xb6054837c8047)) (q (w 0x5b411340238046 0x1544293837b0cf6 0x7ec2b084d903ae 0x49c15986070622) (w 0xd3c0d98365005a 0x34401187a30fce 0x1fc04b83330152 0x2a403081368047))) (q (q (w 0x185c1f981968147 0x13bc05183190636 0x8c1c380a90ac2 0x80c04581e68147) (w 0x16ac23b86f90072 0x10ec00585230b32 0x15cc27a86990012 0x554113408b8aba)) (q (w 0xb84222833703c6 0x15a40a580090032 0x136427a808b0a4e 0xccc054802d0c9a) (w 0xb8c1c38383012e 0xcfc17482b707b2 0x52403f80a305de 0x9bc2f4402d8046)))) (q (q (q (w 0x30c2ee408b8bda 0xcc418c40a38c5a 0x4a406180cf0086 0xc07b80cc8087) (w 0xd8c1b380970152 0xb41c1838703ea 0x1732067c07f0046 0xc443c385a5067a)) (q (w 0xc6c2cc84a50e4a 0x2a400e80c50632 0x7f406782f10012 0xd8c15a80970616) (w 0xb41c1838703ea 0x52a067c07f0046 0x25c054859901ea 0xc22068c0cf00fe))) (q (q (w 0x3562cc80f500a2 0xc6c21587250bcd 0x157c34880d50632 0x148c0308599074a) (w 0x111425e83c681ab 0x13b411780e5044a 0x3540618043096e 0x166429180f500ce)) (q (w 0x136427a85270ad2 0x33c0688003019a 0xc2c15a836706c6 0x1fc04b80a903ea) (w 0x8c01683870706 0x1ac276852c8087 0x97401b84b700ce 0x13642cc85230a4e))))) (q (q (q (q (w 0x2a408680c3006f 0x25c03f8003019a 0x1c943db40c38086 0x13c13c40cf8396) (w 0x205c0198079019e 0xbac0288047056e 0xdc326806d0696 0x64c01680a90186)) (q (w 0x33401183870086 0x11e04b807f0006 0x24405382190d05 0xac095404f8326) (w 0x19342a0402b821a 0x37406f804f0056 0x8c0218193008e 0x25c03f8003019a))) (q (q (w 0x4e405f84c48057 0x1934036834b00aa 0x13e0c98037008f 0xda028c17f0621) (w 0x13c20b82eb0696 0x64c01680a90056 0x33401183870086 0xae04b807f0006)) (q (w 0x16642e7804701ad 0x37c2a040478326 0x173c051862d01ba 0x15842cc84ef01ea) (w 0x193406b404f8152 0xac023804f0326 0xe1c021802d0152 0x1fc00180cd0046)))) (q (q (q (w 0x2a406b402b812e 0x8ec1124047805a 0x19c0aa85af044e 0x148c2938039096e) (w 0x2c06284d90b32 0x2a4023825d0012 0x10c015807f012e 0x17d413b40478046)) (q (w 0x17b42f7808b0796 0x894132851a809f 0x13c0aa864f044e 0x146429380f50072) (w 0x13642cc85230ab2 0x71400583330ac2 0xb8c178830500f2 0x6400e87af085a))) (q (q (w 0xac016807f0152 0x10c0c980470c9a 0xac04b80090046 0xcfc29c80c88033) (w 0xb601883188057 0xac016832b06f9 0xb400e8008805b 0xe1c1c180970152)) (q (w 0x148a00ec0190046 0xdc08d402d82f2 0xc2414a403182fa 0xf5410b804b0cba) (w 0xd8c01881490056 0x10dc217813f0276 0x3341c380a9005a 0x25c03f801d0006)))))) (q (q (q (q (q (w 0xb601183830032 0x6405486d90055 0xae0118383070e 0x51c2e782a306ed) (w 0xb0c0e584510b32 0xac0be81d500e6 0x3941b18505097e 0x2a421b842f0276)) (q (w 0x1fc00e8003019a 0x8c1c18019012e 0x394219402b805a 0xcfc0c98363060e) (w 0xe0c016802b0a72 0xc06680190046 0x6604b807f003a 0x1f5a00ec3a10d29))) (q (q (w 0x9fc26f40238702 0xb6046837a8057 0xc60ce81c90e7d 0xde1d285350bc5) (w 0x21640e1803f0269 0x8043cb879d0166 0x13bc10d8225010e 0xdc27e84eb075a)) (q (w 0x13cc27a85750ac2 0x10e29b86210be2 0x111c21e82cb0955 0x13e2ea84de808f) (w 0x19e11186770265 0x1ce08981150011 0x1912045c32309bd 0x4bc2cf84ef036e)))) (q (q (q (w 0xc8c2f085fd0ac2 0x1912048c0f5011b 0x7740ca81630212 0x167c045812f09de) (w 0x17f42b085990a56 0x5bc045c3230bc2 0x42c08980f50102 0x90c2b686208147)) (q (w 0x136c27081530f8a 0x14fc05b803b0c0e 0x16b42e885990c8a 0x13bc2758289050a) (w 0x158427a852b063e 0x24c07a808103c6 0x178408985fd0136 0xee05185f10216))) (q (q (w 0x181a049c0990231 0x17c407a80930e12 0x1dea01dc03b0146 0x13c415482a702c6) (w 0x91428b40998a7a 0xeac35d86210c2e 0xadc10983e30722 0x17440b2848306de)) (q (w 0x1b0c15680c1012a 0x2560df803b07ba 0xec1ba88a30999 0x26e2f880950c0e) (w 0x53202ec05d01b5 0x200407981730356 0x4e4019807d00ee 0x1d44050805d0b7a))))) (q (q (q (q (w 0xc6c1c980610fbe 0x1fbc291859909de 0x17f41f185610b42 0x185c04d80bb0ea6) (w 0x6fc01d83dd0d86 0xce2f880950c0e 0x75c33e871b02c9 0x2ec1db83b30a02)) (q (w 0x47c2f08623051a 0xf741f1803307fa 0x181c2fe81bf0076 0x382019c5f1012a) (w 0x188a02ec0bb07fa 0xbfc1918283017a 0xf741f1805d0c2e 0x181c2fe81bf0076))) (q (q (w 0x115a02ec621012a 0x6fc0e881650506 0xcc02e40958c46 0x2542fe40338be2) (w 0x185c45887ee80bb 0xf8c02e812d07f6 0x74401d82ed07ba 0x48a019c1bf0066)) (q (w 0x6fc019800502d6 0x22143014033800e 0xf84171805d8066 0x22a04ac03b013a) (w 0x67c254408b8fbe 0x3b422d823900ca 0x1ac03481bb0372 0x2ec38e8779044e)))) (q (q (q (w 0x13d427585750aee 0x1584277825d078a 0x194169860680cb 0x1c3dc81d70102) (w 0x17c436186af000a 0x2541f082e303e2 0x1652032c03b013a 0x7c42ca409b800e)) (q (w 0xf84171805d000e 0x3ec1a9405d8076 0x26e01d809a813b 0x165c04b800505b9) (w 0x78c43040978066 0x15742c280970be2 0xcc2cb85fd0666 0x89c0088522812f))) (q (w 0x138408084f509d6 0x1c042fe823d0472 0x99c2fe818503c6 0x78c054873d04d2) (w 0x2f431182830066 0x462fe803b012e 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,136351723864161),(6,792368073669318850753991983114),(8,8080511660137271943223),(10,29058531342),(12,1728663),(13,16711606407),(14,75263565316830445381550226),(15,1288149352678883415),(16,117660295028871),(17,119311173214342),(18,12550856818),(19,15033565280),(20,1013397887357427847),(21,3959881773),(22,56826383301802037027020098710056026118),(23,118211594346631),(24,558506282278354993),(25,14698045554),(27,16644489276),(29,14698111123),(33,2031798),(34,17),(35,13873563898624420364361),(36,1139534413333717165),(38,9297983257652658847805),(39,100609340956698),(40,1139547609419546738),(43,18136064266753354338877463),(44,9335065914578023194769),(45,68007981018575742002372745),(46,120410617602195),(47,123709487816849),(50,14698307731),(51,252231819058167830),(55,8120565801),(56,1139477232420061240),(57,120409073868934),(58,6863013036624933077107),(63,14161469591),(65,1747572585400860689),(69,102265051308050),(70,12483526682),(72,12483526811),(73,986406526297202802),(74,120409006956691),(75,14698569875),(76,130870426101180830799200298),(77,120409074057363),(78,144),(82,14831853656),(85,1950159254032089102),(86,8120664089),(88,123707273224246),(89,213858702778378),(94,1139531116342124698),(105,12618090910408166268998),(113,4575310504165265195046),(116,34759827421229969580310534),(117,9298280512273448853676),(119,67707889642668919230169110),(120,8302021240799133917298),(125,1179663),(128,213858971246598),(131,1747449987975569480),(139,9298280530967361290355),(143,1139534415481421978),(144,986405978688807027),(145,14094319730),(146,139104932479090),(153,19193348118),(154,19193348110),(155,19193315342),(160,196819158507561),(161,4612231017210795745367),(162,222104838832168),(164,120410953375858),(168,234211372496470026),(173,100617462112370),(174,1013394038529835144),(176,16376021106),(180,1837534625711849512),(183,120408805367922),(189,136905573990569),(191,139104933027954),(195,4027015194),(196,234210822807764998),(201,118211795902578),(204,1414190210337841178),(209,1585333595798208599),(210,120410819158130),(211,3959660558),(212,1121499123901980838),(216,8744666513181148037259),(222,1360118426768850985),(229,134704335839346),(230,139100906021032),(231,102816619585650),(233,986406529451376754),(236,11585118260682304167978),(243,17531416866987303042629638),(245,34456525915544701768908806),(247,120410818691186),(249,1135043459768008818),(251,139102651064434),(252,950361788171845811),(259,92487031332919954129707026),(260,6577274922),(261,63227422007349),(262,1013429777355841651),(263,1139531116678127770),(264,175929981108279),(266,986407080079990898),(271,7505377955900374533736342500073516),(278,48384350666774),(288,47834259308566),(291,986406528377864306),(295,1116994974383554617),(297,139104932741234),(300,123709554950301),(305,11142108172536653242382),(310,986407080079450226),(312,9335038899576925937778),(313,138546586230899),(314,118210050842771),(320,175929980952593),(323,12214992950),(325,1711436585662636077),(330,138550948626493),(331,37478951172067865624117276),(332,123706937647249),(333,134152969445490),(334,842274297670320242),(336,9335151481872773906588),(341,9335169497370795016307),(342,986406526230118514),(343,1824026575072108616),(352,1139547609687883890),(354,981902378457514098),(359,6107144206),(362,563003285842878523),(365,1666470417236123698),(367,981902928548782195),(370,190221619183627),(371,1013428127685329010),(378,436899747497435195),(379,199018182058061),(384,9335174017465378832498),(385,1139547610493419634),(388,6899902032168378056819),(390,8080637785666051260531),(391,14631256091),(399,517946396431958042),(400,986407080079573106),(401,12483526717),(402,7718404138),(406,123709286916241),(407,123708548259985),(410,9150593986729276547159),(413,4243188036150737166407),(416,108203288515468355501916198),(418,972895729293926497),(421,954874184965693579),(422,136354475729030),(429,921139219441970303187357696050),(430,7707625170669437038695704552898632),(443,103366643826860),(444,1540279456911474758),(464,136903762043084),(465,282266651374322594358569009170),(466,413),(470,3481903),(475,157234122432534),(476,4612203964823887077398),(481,74961702814824861019668632),(502,563013731203301405),(506,37480131907821365445066780),(507,8389091376),(514,66526963753040),(517,100614307520609),(527,19194372110),(529,32989040033817),(530,563016480385105980),(532,193520556802136),(550,1932161900369641624),(551,3691331598),(558,1819487788522111016),(559,1396182408629657622),(568,1139544861982433421),(581,1116994972370288697),(587,6107389966),(590,139104932503731),(596,491568),(614,8080367511959618904086),(620,432),(621,213856219643910),(622,76170591763467142023053466),(623,491576),(624,213308745809960),(625,34456636623030742931537938),(626,222652312666118),(627,224851335921670),(628,224853617901608),(629,3449143),(631,3514655),(632,3547451),(633,1490983),(634,420),(636,3449113),(637,3547417),(638,8120623152),(639,3383583),(643,3547423),(644,216057524879400),(647,2957639),(649,120960977158283),(650,50583642456090),(652,3547439),(656,17833685179344263221166086),(657,180238),(659,3547447),(661,32989308665882),(662,6287829244992428595538186706436102),(663,563016481593065532),(664,96725502816238651771805737),(667,16644489273),(668,15101231313),(670,3547457),(671,157236001693722),(672,7674566196924947456136),(673,96723216136084338197880887),(678,66528238829624),(680,3514711),(683,1747464832456163372),(684,3514715),(685,120409946300555),(686,416),(688,428),(690,986403780672577675),(692,3449191),(693,3481959),(697,3416427),(698,424),(705,32438948806682),(706,3416435),(707,4027015218),(713,517963990832963606),(716,213014),(719,32989308600346),(722,6510280784),(723,68723436568618),(724,7718092838),(725,63779392733266),(726,157233853972505),(737,14631010331),(741,117659959230487),(747,1116992773615460380),(748,981886985562406939),(763,9150593984536695742522),(776,1179708),(787,8389353531),(788,14832836817),(794,86447346669393527331102742),(797,13283268113554750586920),(800,118761685704839),(801,3099395317540793450536),(805,1013430323420307610),(806,14228791441),(807,166029947174954),(809,119857237205085),(812,828762940777127962),(815,1396182408629731366),(818,1288082823433101326),(819,139104596893867),(822,3416379),(824,3959832602),(825,139103321661585),(826,139102919434394),(828,139103053766856),(829,9150593984536427307062),(830,3416445),(834,1548336),(844,3449203),(848,32988570402830),(849,15827824379233628250182),(850,136349642858551),(851,136351925076011),(857,1179697),(859,123709488177302),(861,1013431426891849943),(862,118211594215559),(865,120410617782426),(867,458800),(868,118211594076295),(872,123709890977992),(875,100617260548230),(879,123709823721632),(884,1269782),(887,123709622419609),(890,563003285842837578),(894,1540297598853333017),(898,68725987041368),(901,1121530462735098056),(904,172627285393437),(907,9335038907827155951770),(910,1396163716999209010),(916,359),(918,123708816728209),(920,1666430276203339874),(921,166038738354190),(923,118761684885527),(927,4575283464424284061736),(929,1139513522008572042),(938,175930249535544),(949,986403230916870298),(962,1950089428668301334),(963,1135026965348057115),(970,175930250043445),(971,26038665265),(972,123709890822301),(973,1013428677374443677),(974,27112407089),(983,968388282651123847),(984,1139531116342476954),(994,11437499272096421175334),(1002,128107467563142),(1003,119311374540934),(1006,123157516910631),(1007,12483526683),(1014,136905573728423),(1015,6510313560),(1019,134704335896755),(1026,3506273),(1029,196820299743270),(1051,1396163716999208998),(1060,123709554950289),(1064,123709823385753),(1066,166030215667760),(1067,13283268087714750464038),(1068,27179237391),(1072,203417369329714),(1074,1639378441399263276),(1076,108203288515468355166339110),(1090,1523755)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2559980,get4 s2559980 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2559980 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x174411f80af0771 0xcc008809f0142 0x2f431180950bfa 0x204045803b012e) (w 0x1742f840118066 0x19404d80970022 0x1bbc20788508023 0x16c03d403384b2)) (q (w 0xee195829900fa 0xca027c30f009d 0x78c03340338276 0xc0202dc5fd061e) (w 0x8fc2e883af076a 0x12e40b8829d0be2 0x159c29e82a7046e 0x734329817b0852))) (q (q (w 0x1760bf827b053e 0x188c02e80a50581 0x136202ec705078a 0x1962f884f30f0a) (w 0x3433280390265 0x159c29e850709f6 0x17c42e884290d4a 0x32c06283e3003a)) (q (w 0xab41ee86c30152 0x9b41c880110292 0x36408e8428801b 0x140c27f84f90abe) (w 0x8fc05784230b5a 0x73c0658234803b 0x174406286c880cf 0x3d408885e1003a)))) (q (q (q (w 0x9b41c88617001a 0x52435e80670be2 0x7617783e0801b 0x52400680730012) (w 0x854368400d8022 0x52400683dd0d76 0xc82033c0a90dd2 0x36006806701e2)) (q (w 0x17c40eb80af0445 0x13ac241829b02c2 0x9341c884f50a9a 0xea42e883a70c42) (w 0x188c1f685e080cf 0x1c2c028879b0906 0x1adc29c80250086 0x64c199800d0c1e))) (q (q (w 0xd72033c0670716 0x188c1f486f508a6 0x129c02e805105a2 0x13cc22184410086) (w 0x157427a867d0ad2 0xafc01282b705e6 0xae430b800d0c1e 0xe341c583330326)) (q (w 0x94021405180ce 0x183c028839100ba 0x360338617001a 0x13ac11381d70245) (w 0x6405484f309ea 0x3601285f1001a 0x14608780250121 0x16d202ec0450b61))))) (q (q (q (q (w 0x19e02e81a7008a 0x63a039c2630551 0xb5c02980790342 0x1b4326834b00aa) (w 0x1fb4119407985de 0x1b1c30b82370002 0xc35986d70fee 0xf840d2807900fe)) (q (w 0x19a03cc02505de 0x14a03ec02500c2 0xa8433381b108e2 0xc36b87f702b6) (w 0xbbc1f0807f004a 0x14c036807c80a7 0x69415880790836 0x14e17783df07c2))) (q (q (w 0x1b435988850d41 0xb1c18c407980c2 0x1dac2ad829500f2 0x94001805304e2) (w 0x1582029c2ef03a6 0xb5c308815d089a 0x14e401281d30632 0x13436883e1034a)) (q (w 0xf7c02983fb07fa 0x1b4033404d85de 0x14c1fe804d00c2 0x14401282ef07be) (w 0xf8400c8074809b 0x13417780070006 0x142029c09100a3 0x1843994051821e)))) (q (q (q (w 0x146028805280cf 0x3ac013c001004d 0x184413d8277031a 0x45c1a640538006) (w 0x14c1a582bf0046 0x14e00c80030dae 0x14a03ac6b70da1 0x159400c8075067e)) (q (w 0x48408a82ef07be 0x9a029c04d00a2 0xfec1a5838d0742 0x83c1ef80190e2e) (w 0x48408a85650cea 0x14c02682ef0006 0x3d4087808c804f 0x9e0138050809b))) (q (q (w 0x1463eb86290631 0xc6401181170085 0x741ef876b0cf2 0x7601382ef0006) (w 0xacc1a582bf0619 0x2741778007003a 0x21242a084dc803b 0xac432683df00a2)) (q (w 0x74c00182c705ae 0x741f081a50696 0x902011c2ef013a 0x181c09c80538b96) (w 0x106c197805280f3 0x181c199802300f2 0xac415c83df004e 0xd2c0e98003058e)))))) (q (q (q (q (q (w 0x27400e83e1034a 0x19ec1bc402385de 0x9042b080bb0aa2 0xf8415c86070666) (w 0xc0c1ef83fb03a6 0x1441a587d50046 0x74c1f083df034a 0xbbc001809d003a)) (q (w 0x2ec143401d804e 0x18401386070a46 0x1d2011c01d00da 0x144c01183e10032) (w 0x1fbc3ee405185de 0xe34184839100ce 0x14640258007062e 0x9c1ef83e309b2))) (q (q (w 0xbbc0e98051003a 0x8c17783e10032 0x1c08a804c800f 0x760a483dc800f) (w 0x1382011c7291015 0x12a436382930496 0x9e1d285350f2a 0x232014c13f0051)) (q (w 0x1a6410f404b8fbe 0x1b1c21d827f0ad6 0xfdc254857509ea 0x14c4290404d89fa) (w 0x125c29a85270316 0x1341d284d9063e 0x16c05b860f0056 0xc92015c5fd061e)))) (q (q (q (w 0x136c083404d81c6 0x1ec0ba803480a3 0x641c4403580ee 0x10e43cc86b7057e) (w 0x166439b85148033 0xfc020820880a7 0x1060b181bc807f 0x1a8a02dc0710fdd)) (q (w 0xb2030c8050676 0xb24009803905f6 0x166429187ef0aa2 0x3bc3068561045a) (w 0xb9426d402d8b26 0x46008800880cf 0x41c05a80b900cd 0xcd431a833905ea))) (q (q (w 0x181c1ca83970bee 0x1c60e3809880cf 0x18203ac29509bd 0x1172030c6070bee) (w 0x1394041828104fe 0x216428f407789b6 0xb542f7407983d2 0x17fc0d185fa80f7)) (q (w 0x1cc080879680fb 0x15c1db4073826a 0x175c0b180f90e22 0x13bc14a84df0952) (w 0x15e26c84f10ac2 0x34c03482c900a1 0x1fbc2b08551092e 0x1842fd40518b4a))))) (q (q (q (q (w 0x14430740618bf2 0x19c01680b500c2 0x400582df0c0e 0x2e2b0855909de) (w 0x2c29b802b0be1 0x1bc39f400b8c2e 0x3d410581990062 0xbe41ed83df0666)) (q (w 0x101c104845905c6 0x130402588850876 0x15742b984d909e2 0x2e00585fd0c42) (w 0x674321843b008d 0x109426383f107de 0x58c31084850f2a 0x188c14183f70eaa))) (q (q (w 0x14d42c8859b0ad2 0x2c2fe83a509ea 0xb61ac86428057 0x11c145816305ee) (w 0x15cc26f852f0f2a 0x14d42c8859b0ad2 0x157414183f70b56 0x187424283a509ea)) (q (w 0xac21d85fb0c36 0x2194104400b8016 0x16341ad825f08b2 0x9f413f84e90afa) (w 0x8a015c4f50d32 0x1b1c015816702be 0x1392015c43b09be 0x4d4104800f007a)))) (q (q (q (w 0x794130825f0b32 0x13a40a2858d06b6 0x1584277827d04fe 0xc8a018c4f50d32) (w 0xf612685d10066 0xc8c359813d00b1 0xf601e86c704f6 0xcc2f080f9030d)) (q (w 0xf426f824d0ba2 0x188c310800b0bfa 0x16ac023802c8017 0x131c17e819d0876) (w 0x166c2b481630492 0xfdc26f852f0b22 0xa0c24283a509ea 0x2e00586210bfa))) (q (q (w 0xf0a016c1530cbd 0x17c09e832d0dbe 0x177a019c4110ce6 0x17201ec11f017a) (w 0x11e2ef85c50ce6 0xf8c3f783910429 0x1460a4801d0f62 0xd7c2a6824900e5)) (q (w 0xccc1bc82c907ea 0xbec09880b907ba 0x10140d184cd07c6 0xf140288607072e) (w 0xe942af853501f2 0x14642b0855109de 0x3d42fe862109b2 0x11a028c00b061e))))))) (q (q (q (q (q (q (w 0x1142d7404781f2 0x185c32580330276 0x181c37e81a5008e 0xf4199800b0292) (w 0x15842a880f501f2 0xc3c2fe862100a2 0x32c20540338c46 0x18c03b403d855a)) (q (w 0x9ec0e584d2808f 0x8dc1f186590462 0xbc1c8805b0fde 0x102c2cc80a9068a) (w 0xb140eb867080a3 0x1884205800500a2 0x16019800b0bfa 0xadc025872d01f5))) (q (q (w 0x2a40fb86170d6e 0x11c33985bc8097 0x181c05a8617003e 0x4d400780050096) (w 0x15842cc853509de 0x17f4310800b074a 0x1631180430066 0x24c00fc02f0011)) (q (w 0x7a023c0070292 0x7e0b780070292 0x19c40c3851f040d 0x181c05a821d10b2) (w 0x16642778135003e 0xcc00585fd0ac2 0x14fc2f8404b800a 0x2c00282470c0e)))) (q (q (q (w 0xcc025856109de 0x40c0ac81ea800b 0x93c29f88370e3a 0xce00585f90bd2) (w 0x142fe8283009d 0x117c27182228097 0x7ac01684e0809f 0x3fc02780b70166)) (q (w 0xe44029402d8206 0x62027c3e90e0a 0x17ec1d4813b05ce 0x2a405785c9009e) (w 0xa54149802d0b32 0x17a412787950422 0x13d427585ff0bf2 0x1426083a50a6a))) (q (q (w 0x150a00cc00b0096 0x61c016c5d9020a 0xe9429a80190506 0xca00cc04b000a) (w 0x1ea019c5ff0f2a 0xb429f85ed0162 0x64303803300ae 0x13d429a84ef09d6)) (q (w 0x130402583a50ac2 0xff403a4019800a 0xf406385fb0916 0xb62ff801d055a) (w 0xaec157879d0029 0x4c41ee833306f2 0x17dc03e84cd07c6 0x15442af84d90bf6))))) (q (q (q (q (w 0xe9429a87950ac2 0xce30380f50bfe 0x1142e480290b69 0x240f983330dfa) (w 0xcc003816f03de 0x130407a802d0c0e 0x17fc0058019000a 0xab2014c5610aa2)) (q (w 0x1e74013402d808e 0x1e54034885909b6 0x2d4013c3a50a6a 0x2a4007802d0c0e) (w 0x13bc0148599026a 0x6400580050ac2 0x10040f9400f8bfe 0x2b42e840298bca))) (q (q (w 0xab400e80c70052 0x1c200ec0f50292 0x13641fb821d0d4e 0x4c01340298506) (w 0x1ca009c5230482 0xccc00981310172 0x3f407a81ef03e6 0x13bc1d285350c0e)) (q (w 0x92426c85190ac2 0x3e400e84df0052 0x6400582830982 0xe8a009c005001e) (w 0x167c0b180b503fe 0xfdc26f85990a56 0xa0c009801f0c0e 0x14005821d001e)))) (q (q (q (w 0xa0c01b400b8032 0x16002800b0bfa 0x21c10080790269 0x19c40c3859909de) (w 0x1ac296400b8ac2 0x4cc09b803902aa 0x94a007c5070a4e 0x183a009c12503f2)) (q (w 0xa943e240198c4e 0x78c2c3815510aa 0x136429385190bfa 0x49424e8012803b) (w 0x4e002801d043a 0x169c3ce81e110b1 0x22141fb81d9089e 0x17f426c84f10c46))) (q (q (w 0x76c14b40138026 0x1b1c110819b0392 0x7626c852709be 0x7e0c181c70c9d) (w 0xa9c36382910681 0x13d42b483a50a6a 0xa611e8868804f 0xd6a016c0130be1)) (q (w 0x1a442c81e70b16 0x6c008403380d6 0xde003802d000a 0xac020803104d5) (w 0x1464442843b061e 0x157426c866d0ae6 0xdc2fe8005094e 0xac00c85fc8057)))))) (q (q (q (q (q (w 0x1c008402b806e 0x46002801b000f 0x75c442830f0b05 0x1400885fd024a) (w 0x143c3800a800b 0x4c00885fd0032 0x974002c02b005a 0x460f680048017)) (q (w 0x12009c2790009 0x9d400240198e86 0xb61bb80048057 0x12012c0250009) (w 0x12400240318352 0x860108004806f 0x3a002c00d0009 0x2c00e400d8016))) (q (q (w 0x2e0058032801f 0x76043808910c1 0x7405b828f0311 0x1b1c03284df0392) (w 0x13400f821f001e 0x16a42c283ad0ad6 0x13cc21d855d0aea 0x10c25384c10be2)) (q (w 0x76c11c8220801f 0x7c0148026803b 0x15ac275801d0876 0x13cc2ba84f5075a) (w 0x129c00785f10c46 0x136c2ab400f8086 0xc94104815705f2 0x762ba83ad0386)))) (q (q (q (w 0xb340b384e702d1 0x16a401181c1002e 0x8e02685a8803f 0x4601680110555) (w 0x9e283841f0155 0xfc00e81b5003d 0x136428c80850876 0xb3428782bc8053)) (q (w 0x6e42d4880b10ae 0x1cc2016c43b00d6 0x53c0a882350912 0x2a4042803f003e) (w 0x7240168523026a 0x1584277843b038e 0x1a642b484d90a32 0x15bc31d401f89ea))) (q (q (w 0x8dc0a085090062 0x12a436382930522 0xb627a8569094e 0x5c23984870311) (w 0x6d400985a903ae 0x71c0e4801d0302 0x5407a8085007e 0x13bc26c8523026a)) (q (w 0x10ec27a86990ac2 0x6dc0dc80228027 0x8dc26184de802b 0x53c0da8031064a) (w 0x1224284856f10ae 0x71c27a8569094e 0xa200bc02d0392 0x148c09a8027038e))))) (q (q (q (q (w 0x158427784d9094e 0x11cc04785aa803b 0x1fb410284830016 0x12a436382370062) (w 0x130400e843b002a 0x13d434c84a7043a 0x5c398400b801e 0x74054843b0dae)) (q (w 0x7627a86990a46 0xc9415d846101d1 0x6dc00f85ab0b52 0x10ec01680170372) (w 0x74034806b0c46 0x3c005801b094e 0x4601b80108017 0x4f402a803b0069))) (q (q (w 0x5434240178656 0x75c16d84c10022 0xb3c2cc80a90dae 0x1b400b85e10b86) (w 0x83430785bd0012 0x1a6401580450c2e 0x26003800109ea 0xaa431080150025)) (q (w 0x14f4260801104f6 0x50c311401189b2 0x1884303860f0876 0x1c00486170022) (w 0x6007800b0002 0x9cc0eb83d90031 0x19342d584770f5e 0x11431085bd0876)))) (q (q (w 0x190416f833306c2 0x40018021005e 0x2c00784f50d32 0x1362001c0250003) (w 0x40024007801a 0x2ec0008006800b 0xc2f880050c0e 0x0)) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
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
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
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
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h31 h32 h55 h56 h59 h61 h64 h79 h95 h96 h97 h103 h119 h123 h125 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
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
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u120 := (R u127 (R u119 (R u103 Z2840 103) 119) 127)
  have u117 := (R u127 (R u119 (R u103 Z2846 103) 119) 127)
  have u115 := (R u127 (R u119 (R u103 Z2849 103) 119) 127)
  have u87 := (R u127 (R u119 (R u103 Z2852 103) 119) 127)
  have u15 := (R (R (R Z3977 u56 56) u79 79) u120 120)
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u23 := (R (R (R Z4030 u56 56) u87 87) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u50 := (R (R Z4145 u56 56) u120 120)
  have u114 := (R (R Z4146 u56 56) u120 120)
  have u51 := (R (R (R Z4154 u56 56) u115 115) u120 120)
  have u53 := (R (R (R Z4158 u56 56) u117 117) u120 120)
  have u113 := (R (R (R (R (R Z2537 u81 81) u97 97) u114 114) u115 115) u117 117)
  have good : Claims4 f s2559980 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u18 Z1293 18),Z2362,Z4064⟩,⟨Z406,(R u32 Z1503 32),(R (R (R Z2964 u113 113) u123 123) u125 125),Z406⟩,⟨(R u15 Z632 15),(R u98 Z1936 98),Z3462,(R u15 Z632 15)⟩,⟨Z1023,Z2198,Z3830,Z1023⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1363 u31 31) u59 59),(R u63 Z2394 63),(R (R Z4163 u56 56) u120 120)⟩,⟨Z486,(R Z1547 u96 96),(R Z3015 u114 114),Z486⟩,⟨Z700,(R (R Z2034 u39 39) u56 56),Z3572,Z700⟩,⟨(R u82 Z1103 82),Z2252,Z3880,(R u82 Z1103 82)⟩⟩,⟨⟨(R u1 Z212 1),(R u32 Z1401 32),(R (R (R u51 Z2619 51) u55 55) u59 59),(R u1 Z212 1)⟩,⟨Z542,(R u103 Z1779 103),Z3177,Z542⟩,⟨(R (R Z824 u79 79) u96 96),Z2093,Z3632,(R (R Z824 u79 79) u96 96)⟩,⟨(R (R (R u23 Z1154 23) u31 31) u55 55),Z2271,Z3916,(R (R (R u23 Z1154 23) u31 31) u55 55)⟩⟩,⟨⟨Z300,Z1453,(R u53 Z2761 53),Z300⟩,⟨Z595,Z1850,Z3323,Z595⟩,⟨(R u18 Z972 18),(R u98 Z2145 98),Z3760,(R u18 Z972 18)⟩,⟨Z1247,(R (R Z2328 u111 111) u125 125),(R (R Z3957 u56 56) u120 120),Z1247⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u18 Z1305 18),Z2367,Z4122⟩,⟨(R u1 Z421 1),Z1508,Z2972,(R u1 Z421 1)⟩,⟨Z650,(R u98 Z1943 98),Z3488,Z650⟩,⟨(R u53 (R u23 Z1039 23) 53),(R (R Z2217 u111 111) u123 123),Z3847,(R u53 (R u23 Z1039 23) 53)⟩⟩,⟨⟨Z172,Z1370,(R (R Z2458 u16 16) u64 64),Z172⟩,⟨Z512,(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),Z3087,Z512⟩,⟨Z719,(R u103 Z2044 103),Z3589,Z719⟩,⟨(R u82 Z1113 82),Z2256,Z3884,(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z231 65),(R u32 Z1407 32),(R u51 Z2656 51),(R u65 Z231 65)⟩,⟨Z554,(R u34 Z1800 34),(R (R Z3200 u61 61) u64 64),Z554⟩,⟨(R u82 Z907 82),Z2103,Z3642,(R u82 Z907 82)⟩,⟨(R u32 (R u23 Z1187 23) 32),Z2285,Z3924,(R u32 (R u23 Z1187 23) 32)⟩⟩,⟨⟨(R u23 (R u15 Z314 15) 23),(R (R Z1470 u31 31) u61 61),(R (R (R Z2800 u114 114) u117 117) u120 120),(R u23 (R u15 Z314 15) 23)⟩,⟨Z600,(R u103 Z1880 103),Z3328,Z600⟩,⟨(R u18 Z985 18),(R u98 Z2154 98),Z3787,(R u18 Z985 18)⟩,⟨(R Z1259 u17 17),Z2332,Z4034,(R Z1259 u17 17)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1322 82),Z2371,Z4130⟩,⟨(R u65 Z440 65),(R u32 Z1513 32),(R Z2991 u50 50),(R u65 Z440 65)⟩,⟨Z654,(R u103 Z1985 103),Z3495,Z654⟩,⟨(R (R (R Z1072 u81 81) u87 87) u117 117),Z2223,Z3858,(R (R (R Z1072 u81 81) u87 87) u117 117)⟩⟩,⟨⟨Z184,(R (R Z1390 u95 95) u123 123),(R Z2483 u111 111),Z184⟩,⟨(R u15 Z519 15),(R u98 Z1735 98),Z3111,(R u15 Z519 15)⟩,⟨(R u15 Z735 15),(R Z2063 u120 120),Z3602,(R u15 Z735 15)⟩,⟨(R u82 Z1121 82),Z2261,Z3896,(R u82 Z1121 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1424,(R (R (R Z2696 u114 114) u115 115) u120 120),(R u65 Z239 65)⟩,⟨(R Z561 u79 79),(R u34 Z1813 34),(R (R Z3225 u125 125) u128 128),(R Z561 u79 79)⟩,⟨(R u51 (R u23 Z924 23) 51),(R Z2114 u97 97),Z3722,(R u51 (R u23 Z924 23) 51)⟩,⟨(R (R (R Z1230 u87 87) u96 96) u120 120),(R Z2302 u61 61),(R (R Z3936 u56 56) u120 120),(R (R (R Z1230 u87 87) u96 96) u120 120)⟩⟩,⟨⟨(R (R Z347 u79 79) u87 87),Z1479,(R (R Z2933 u59 59) u61 61),(R (R Z347 u79 79) u87 87)⟩,⟨Z616,(R (R Z1903 u97 97) u117 117),Z3339,Z616⟩,⟨(R u82 Z1000 82),(R u98 Z2161 98),Z3800,(R u82 Z1000 82)⟩,⟨Z1273,Z2343,(R (R Z4046 u56 56) u120 120),Z1273⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u82 Z1331 82),Z2380,Z4138⟩,⟨(R u65 Z449 65),Z1533,Z2997,(R u65 Z449 65)⟩,⟨(R Z666 u79 79),(R (R u103 Z2006 103) u111 111),Z3543,(R Z666 u79 79)⟩,⟨(R u18 Z1083 18),Z2230,Z3868,(R u18 Z1083 18)⟩⟩,⟨⟨(R u1 Z205 1),(R u32 Z1395 32),(R Z2487 u128 128),(R u1 Z205 1)⟩,⟨(R u15 Z530 15),Z1746,(R (R Z3119 u123 123) u128 128),(R u15 Z530 15)⟩,⟨Z814,Z2076,Z3617,Z814⟩,⟨(R u23 Z1135 23),Z2267,Z3908,(R u23 Z1135 23)⟩⟩,⟨⟨Z287,Z1436,(R (R (R u53 Z2722 53) u55 55) u61 61),Z287⟩,⟨(R Z588 u16 16),(R u98 Z1836 98),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),(R Z588 u16 16)⟩,⟨(R u51 Z937 51),(R u34 Z2122 34),Z3739,(R u51 Z937 51)⟩,⟨Z1236,Z2320,Z3945,Z1236⟩⟩,⟨⟨Z402,(R (R Z1499 u95 95) u125 125),Z2948,Z402⟩,⟨(R u15 Z621 15),(R u34 Z1911 34),Z3434,(R u15 Z621 15)⟩,⟨(R u82 Z1010 82),(R Z2191 u59 59),Z3810,(R u82 Z1010 82)⟩,⟨(R Z1282 u81 81),Z2357,Z4055,(R Z1282 u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u18 Z1297 18),Z2363,Z4114⟩,⟨(R u1 Z411 1),(R u32 Z1504 32),Z2965,(R u1 Z411 1)⟩,⟨(R u15 Z633 15),(R u98 Z1937 98),Z3463,(R u15 Z633 15)⟩,⟨(R u53 (R u23 Z1027 23) 53),Z2200,Z3833,(R u53 (R u23 Z1027 23) 53)⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1364 u31 31) u59 59),(R u63 (R u15 Z2398 15) 63),(R (R Z4164 u56 56) u120 120)⟩,⟨Z497,(R Z1552 u96 96),(R Z3016 u114 114),Z497⟩,⟨Z710,(R u103 Z2039 103),Z3574,Z710⟩,⟨(R u82 Z1107 82),Z2253,Z3881,(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z221 65),Z1403,(R (R (R u51 Z2620 51) u55 55) u59 59),(R u65 Z221 65)⟩,⟨Z546,Z1781,Z3195,Z546⟩,⟨(R (R Z826 u79 79) u96 96),Z2094,Z3635,(R (R Z826 u79 79) u96 96)⟩,⟨(R (R (R u23 Z1155 23) u31 31) u55 55),Z2273,Z3917,(R (R (R u23 Z1155 23) u31 31) u55 55)⟩⟩,⟨⟨(R u15 Z302 15),Z1455,(R u53 Z2762 53),(R u15 Z302 15)⟩,⟨Z596,Z1852,Z3324,Z596⟩,⟨(R u18 Z981 18),(R u98 Z2148 98),Z3762,(R u18 Z981 18)⟩,⟨Z1248,Z2329,Z3958,Z1248⟩⟩⟩,⟨⟨⟨Z88,(R u18 Z1306 18),Z2368,Z4123⟩,⟨(R u1 Z423 1),Z1509,Z2978,(R u1 Z423 1)⟩,⟨Z651,(R u98 Z1944 98),Z3489,Z651⟩,⟨(R u53 Z1043 53),(R (R Z2219 u111 111) u123 123),Z3848,(R u53 Z1043 53)⟩⟩,⟨⟨Z174,Z1375,(R (R Z2459 u16 16) u64 64),Z174⟩,⟨(R u15 Z513 15),(R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64),(R (R Z3092 u59 59) u64 64),(R u15 Z513 15)⟩,⟨Z721,(R u103 Z2046 103),Z3591,Z721⟩,⟨(R u82 Z1114 82),Z2257,Z3885,(R u82 Z1114 82)⟩⟩,⟨⟨(R u65 Z232 65),(R u32 Z1412 32),(R (R Z2673 u50 50) u56 56),(R u65 Z232 65)⟩,⟨Z558,(R u34 Z1801 34),(R (R Z3201 u61 61) u64 64),Z558⟩,⟨(R u82 Z910 82),Z2106,Z3665,(R u82 Z910 82)⟩,⟨(R u32 (R u23 Z1190 23) 32),(R Z2297 u61 61),Z3929,(R u32 (R u23 Z1190 23) 32)⟩⟩,⟨⟨(R u23 (R u15 Z317 15) 23),(R (R Z1471 u31 31) u61 61),(R (R (R Z2802 u114 114) u117 117) u120 120),(R u23 (R u15 Z317 15) 23)⟩,⟨Z606,(R u103 Z1882 103),Z3333,Z606⟩,⟨(R u82 Z997 82),(R u98 Z2157 98),Z3789,(R u82 Z997 82)⟩,⟨(R Z1260 u17 17),Z2333,Z4039,(R Z1260 u17 17)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1323 82),Z2374,Z4131⟩,⟨(R u65 Z443 65),(R u32 Z1515 32),Z2992,(R u65 Z443 65)⟩,⟨Z663,(R u119 (R u103 Z1987 103) 119),Z3496,Z663⟩,⟨(R (R (R Z1075 u81 81) u87 87) u117 117),Z2224,Z3860,(R (R (R Z1075 u81 81) u87 87) u117 117)⟩⟩,⟨⟨Z185,(R (R Z1392 u95 95) u123 123),(R (R Z2484 u111 111) u128 128),Z185⟩,⟨(R u15 Z524 15),(R u98 Z1736 98),Z3112,(R u15 Z524 15)⟩,⟨(R (R (R u15 Z747 15) u16 16) u31 31),Z2064,Z3613,(R (R (R u15 Z747 15) u16 16) u31 31)⟩,⟨Z1126,Z2262,Z3901,Z1126⟩⟩,⟨⟨Z244,Z1428,(R u53 Z2706 53),Z244⟩,⟨(R Z563 u79 79),(R u98 Z1827 98),(R (R Z3226 u125 125) u128 128),(R Z563 u79 79)⟩,⟨(R u51 Z926 51),(R Z2115 u97 97),Z3724,(R u51 Z926 51)⟩,⟨(R (R (R Z1232 u87 87) u96 96) u120 120),Z2307,Z3938,(R (R (R Z1232 u87 87) u96 96) u120 120)⟩⟩,⟨⟨Z392,(R (R Z1495 u95 95) u125 125),(R (R Z2934 u59 59) u61 61),Z392⟩,⟨Z617,Z1905,Z3341,Z617⟩,⟨(R u82 Z1007 82),(R u98 Z2163 98),Z3803,(R u82 Z1007 82)⟩,⟨Z1274,Z2345,Z4048,Z1274⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1332 82),Z2381,Z4139⟩,⟨(R u65 Z450 65),Z1534,Z3003,(R u65 Z450 65)⟩,⟨(R Z670 u79 79),Z2011,Z3553,(R Z670 u79 79)⟩,⟨(R u18 Z1087 18),Z2233,Z3873,(R u18 Z1087 18)⟩⟩,⟨⟨(R u1 Z206 1),Z1397,(R u53 (R u51 Z2499 51) 53),(R u1 Z206 1)⟩,⟨(R u15 Z531 15),(R u51 Z1754 51),(R (R Z3120 u123 123) u128 128),(R u15 Z531 15)⟩,⟨Z816,Z2080,Z3618,Z816⟩,⟨(R u23 Z1141 23),Z2268,Z3909,(R u23 Z1141 23)⟩⟩,⟨⟨Z288,(R Z1446 u96 96),(R (R (R u53 Z2724 53) u55 55) u61 61),Z288⟩,⟨(R Z590 u16 16),(R u98 Z1837 98),Z3317,(R Z590 u16 16)⟩,⟨Z951,(R u34 Z2125 34),Z3745,Z951⟩,⟨Z1239,(R (R Z2323 u111 111) u125 125),Z3950,Z1239⟩⟩,⟨⟨Z403,Z1500,(R (R (R Z2959 u113 113) u123 123) u125 125),Z403⟩,⟨(R u15 Z622 15),(R u34 Z1916 34),Z3439,(R u15 Z622 15)⟩,⟨(R u82 Z1011 82),(R Z2193 u59 59),Z3813,(R u82 Z1011 82)⟩,⟨(R Z1285 u81 81),Z2358,Z4056,(R Z1285 u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u18 Z1299 18),Z2364,Z4115⟩,⟨(R u1 Z417 1),Z1506,Z2966,(R u1 Z417 1)⟩,⟨(R u15 Z634 15),(R u98 Z1938 98),Z3465,(R u15 Z634 15)⟩,⟨(R u53 Z1032 53),Z2205,Z3835,(R u53 Z1032 53)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1366 u31 31) u59 59),(R u63 (R u15 Z2401 15) 63),Z4165⟩,⟨(R Z509 u66 66),(R u32 Z1617 32),(R Z3017 u114 114),(R Z509 u66 66)⟩,⟨Z713,(R u103 Z2041 103),Z3575,Z713⟩,⟨(R u82 Z1108 82),Z2254,Z3882,(R u82 Z1108 82)⟩⟩,⟨⟨(R u65 Z226 65),Z1404,Z2647,(R u65 Z226 65)⟩,⟨Z547,(R u103 Z1790 103),(R (R Z3198 u61 61) u64 64),Z547⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2096,Z3639,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1182,Z2276,Z3918,Z1182⟩⟩,⟨⟨(R u15 Z305 15),Z1464,(R (R Z2779 u50 50) u56 56),(R u15 Z305 15)⟩,⟨Z597,(R u53 Z1872 53),Z3325,Z597⟩,⟨(R u18 Z982 18),(R u98 Z2151 98),Z3763,(R u18 Z982 18)⟩,⟨Z1254,Z2330,Z3959,Z1254⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u82 Z1316 82),Z2369,Z4124⟩,⟨(R u1 Z424 1),Z1510,(R Z2989 u50 50),(R u1 Z424 1)⟩,⟨Z652,(R u98 Z1948 98),Z3491,Z652⟩,⟨Z1057,(R (R Z2221 u111 111) u123 123),Z3849,Z1057⟩⟩,⟨⟨Z175,Z1381,(R (R Z2460 u16 16) u64 64),Z175⟩,⟨(R u15 Z517 15),(R u34 Z1720 34),(R (R Z3094 u59 59) u64 64),(R u15 Z517 15)⟩,⟨Z722,Z2052,Z3595,Z722⟩,⟨(R u82 Z1119 82),Z2258,Z3886,(R u82 Z1119 82)⟩⟩,⟨⟨(R u65 Z237 65),(R u32 Z1413 32),Z2693,(R u65 Z237 65)⟩,⟨(R Z559 u79 79),(R u34 Z1802 34),Z3222,(R Z559 u79 79)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2109,Z3689,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u32 Z1196 32),(R Z2299 u61 61),Z3930,(R u32 Z1196 32)⟩⟩,⟨⟨(R u103 Z330 103),(R (R Z1473 u31 31) u61 61),Z2912,(R u103 Z330 103)⟩,⟨Z612,Z1887,Z3335,Z612⟩,⟨(R u82 Z998 82),(R u98 Z2158 98),Z3793,(R u82 Z998 82)⟩,⟨Z1262,Z2339,Z4040,Z1262⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z1325 82),Z2375,Z4132⟩,⟨(R u65 Z446 65),(R u32 Z1516 32),Z2994,(R u65 Z446 65)⟩,⟨Z664,(R u119 (R u103 Z1990 103) 119),Z3536,Z664⟩,⟨(R u18 Z1077 18),Z2228,Z3861,(R u18 Z1077 18)⟩⟩,⟨⟨(R Z191 u66 66),(R (R Z1393 u95 95) u123 123),(R (R Z2485 u111 111) u128 128),(R Z191 u66 66)⟩,⟨(R u15 Z525 15),(R u98 Z1739 98),Z3113,(R u15 Z525 15)⟩,⟨(R (R (R u15 Z748 15) u16 16) u31 31),Z2067,Z3614,(R (R (R u15 Z748 15) u16 16) u31 31)⟩,⟨(R u23 Z1130 23),Z2265,Z3902,(R u23 Z1130 23)⟩⟩,⟨⟨Z275,Z1429,(R u53 Z2719 53),Z275⟩,⟨(R Z564 u79 79),(R u98 Z1828 98),(R (R Z3227 u125 125) u128 128),(R Z564 u79 79)⟩,⟨(R u51 (R u23 Z935 23) 51),(R Z2116 u97 97),Z3733,(R u51 (R u23 Z935 23) 51)⟩,⟨(R (R (R Z1233 u87 87) u96 96) u120 120),Z2309,Z3939,(R (R (R Z1233 u87 87) u96 96) u120 120)⟩⟩,⟨⟨Z400,(R (R Z1496 u95 95) u125 125),(R (R Z2935 u59 59) u61 61),Z400⟩,⟨Z618,(R u34 Z1906 34),Z3427,Z618⟩,⟨(R u82 Z1008 82),Z2170,Z3805,(R u82 Z1008 82)⟩,⟨Z1277,Z2354,Z4049,Z1277⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1341,(R u63 Z2385 63),Z4140⟩,⟨(R u65 Z452 65),Z1535,Z3004,(R u65 Z452 65)⟩,⟨Z690,Z2026,Z3559,Z690⟩,⟨(R u18 Z1089 18),Z2242,Z3874,(R u18 Z1089 18)⟩⟩,⟨⟨(R u1 Z207 1),(R u32 Z1399 32),(R (R (R u51 Z2615 51) u55 55) u59 59),(R u1 Z207 1)⟩,⟨Z536,(R (R Z1768 u33 33) u39 39),(R Z3121 u123 123),Z536⟩,⟨Z818,Z2083,Z3619,Z818⟩,⟨(R (R (R u23 Z1151 23) u31 31) u55 55),Z2269,(R (R Z3914 u56 56) u120 120),(R (R (R u23 Z1151 23) u31 31) u55 55)⟩⟩,⟨⟨Z289,Z1447,(R (R (R u53 Z2726 53) u55 55) u61 61),Z289⟩,⟨Z592,(R u98 Z1839 98),Z3318,Z592⟩,⟨(R (R (R Z966 u81 81) u87 87) u115 115),(R u34 Z2131 34),Z3756,(R (R (R Z966 u81 81) u87 87) u115 115)⟩,⟨Z1242,(R (R Z2325 u111 111) u125 125),Z3951,Z1242⟩⟩,⟨⟨Z404,(R u32 Z1501 32),(R (R (R Z2960 u113 113) u123 123) u125 125),Z404⟩,⟨(R u15 Z630 15),(R u34 Z1922 34),Z3445,(R u15 Z630 15)⟩,⟨(R u82 Z1012 82),(R Z2195 u59 59),Z3817,(R u82 Z1012 82)⟩,⟨(R Z1286 u81 81),Z2359,(R (R Z4061 u56 56) u120 120),(R Z1286 u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u18 Z1303 18),Z2365,(R (R Z4120 u56 56) u120 120)⟩,⟨(R u1 Z420 1),Z1507,Z2969,(R u1 Z420 1)⟩,⟨Z643,(R u98 Z1942 98),Z3467,Z643⟩,⟨(R u53 (R u23 Z1038 23) 53),Z2211,Z3837,(R u53 (R u23 Z1038 23) 53)⟩⟩,⟨⟨Z139,(R (R Z1367 u31 31) u59 59),Z2435,Z4167⟩,⟨(R Z510 u66 66),(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64),Z3071,(R Z510 u66 66)⟩,⟨Z716,(R u103 Z2042 103),Z3579,Z716⟩,⟨(R u82 Z1109 82),Z2255,Z3883,(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z227 65),(R u32 Z1406 32),(R u51 Z2655 51),(R u65 Z227 65)⟩,⟨Z548,(R (R Z1796 u97 97) u115 115),(R (R Z3199 u61 61) u64 64),Z548⟩,⟨(R u82 Z906 82),Z2102,Z3641,(R u82 Z906 82)⟩,⟨(R u32 (R u23 Z1184 23) 32),Z2283,Z3923,(R u32 (R u23 Z1184 23) 32)⟩⟩,⟨⟨(R u23 (R u15 Z308 15) 23),(R (R Z1469 u31 31) u61 61),Z2799,(R u23 (R u15 Z308 15) 23)⟩,⟨Z598,(R (R Z1874 u33 33) u39 39),Z3327,Z598⟩,⟨(R u18 Z983 18),(R u98 Z2152 98),Z3764,(R u18 Z983 18)⟩,⟨(R Z1256 u17 17),Z2331,Z3960,(R Z1256 u17 17)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1319 82),Z2370,(R (R Z4129 u56 56) u120 120)⟩,⟨(R u1 Z426 1),(R u32 Z1512 32),(R Z2990 u50 50),(R u1 Z426 1)⟩,⟨Z653,(R u98 Z1949 98),Z3493,Z653⟩,⟨(R (R (R Z1071 u81 81) u87 87) u117 117),(R (R Z2222 u111 111) u123 123),Z3854,(R (R (R Z1071 u81 81) u87 87) u117 117)⟩⟩,⟨⟨Z176,(R (R Z1389 u95 95) u123 123),(R (R Z2482 u111 111) u128 128),Z176⟩,⟨(R u15 Z518 15),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z3096 u59 59) u64 64),(R u15 Z518 15)⟩,⟨Z723,Z2055,Z3596,Z723⟩,⟨(R u82 Z1120 82),Z2259,Z3895,(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1423,(R (R (R Z2695 u114 114) u115 115) u120 120),(R u65 Z238 65)⟩,⟨(R Z560 u79 79),(R u34 Z1810 34),(R (R Z3224 u125 125) u128 128),(R Z560 u79 79)⟩,⟨Z917,(R Z2112 u97 97),Z3719,Z917⟩,⟨(R u32 Z1199 32),(R Z2300 u61 61),Z3931,(R u32 Z1199 32)⟩⟩,⟨⟨(R u103 Z333 103),Z1478,Z2920,(R u103 Z333 103)⟩,⟨Z615,(R u103 Z1893 103),Z3337,Z615⟩,⟨(R u82 Z999 82),(R u98 Z2160 98),Z3794,(R u82 Z999 82)⟩,⟨Z1265,Z2341,Z4041,Z1265⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u82 Z1329 82),Z2377,(R (R Z4137 u56 56) u120 120)⟩,⟨(R u65 Z447 65),Z1525,Z2995,(R u65 Z447 65)⟩,⟨(R Z665 u79 79),(R u119 (R u103 Z2003 103) 119),Z3540,(R Z665 u79 79)⟩,⟨(R u18 Z1081 18),Z2229,Z3866,(R u18 Z1081 18)⟩⟩,⟨⟨Z194,Z1394,(R (R Z2486 u111 111) u128 128),Z194⟩,⟨(R u15 Z529 15),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z3118 u123 123) u128 128),(R u15 Z529 15)⟩,⟨(R (R (R u15 Z749 15) u16 16) u31 31),Z2074,Z3616,(R (R (R u15 Z749 15) u16 16) u31 31)⟩,⟨(R u23 Z1132 23),Z2266,Z3907,(R u23 Z1132 23)⟩⟩,⟨⟨Z277,Z1430,(R (R (R u53 Z2721 53) u55 55) u61 61),Z277⟩,⟨Z565,(R u98 Z1829 98),(R Z3229 u128 128),Z565⟩,⟨(R u51 (R u23 Z936 23) 51),(R u34 Z2119 34),Z3735,(R u51 (R u23 Z936 23) 51)⟩,⟨Z1235,Z2311,Z3944,Z1235⟩⟩,⟨⟨Z401,(R (R Z1497 u95 95) u125 125),(R (R Z2938 u59 59) u61 61),Z401⟩,⟨(R u15 Z619 15),(R u34 Z1910 34),Z3432,(R u15 Z619 15)⟩,⟨(R u82 Z1009 82),Z2174,Z3806,(R u82 Z1009 82)⟩,⟨Z1280,Z2356,Z4054,Z1280⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1343,(R u63 (R u15 Z2392 15) 63),(R (R Z4162 u56 56) u120 120)⟩,⟨Z455,Z1536,Z3007,Z455⟩,⟨Z698,Z2029,Z3560,Z698⟩,⟨(R u18 Z1094 18),Z2250,Z3875,(R u18 Z1094 18)⟩⟩,⟨⟨(R u1 Z211 1),(R u32 Z1400 32),(R (R (R u51 Z2616 51) u55 55) u59 59),(R u1 Z211 1)⟩,⟨Z541,(R u103 Z1777 103),(R (R Z3122 u123 123) u128 128),Z541⟩,⟨Z821,Z2091,Z3620,Z821⟩,⟨(R (R (R u23 Z1153 23) u31 31) u55 55),Z2270,Z3915,(R (R (R u23 Z1153 23) u31 31) u55 55)⟩⟩,⟨⟨(R Z298 u66 66),Z1452,Z2753,(R Z298 u66 66)⟩,⟨Z593,(R u98 Z1841 98),Z3321,Z593⟩,⟨(R u18 Z971 18),(R u34 Z2134 34),Z3758,(R u18 Z971 18)⟩,⟨Z1245,(R (R Z2326 u111 111) u125 125),Z3952,Z1245⟩⟩,⟨⟨Z405,(R u32 Z1502 32),(R (R Z2961 u123 123) u125 125),Z405⟩,⟨(R u15 Z631 15),(R u98 Z1932 98),Z3460,(R u15 Z631 15)⟩,⟨Z1021,(R Z2196 u59 59),Z3823,Z1021⟩,⟨(R u18 Z1290 18),Z2361,Z4063,(R u18 Z1290 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
