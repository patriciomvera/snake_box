import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2574694 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 16241279054) (lf 90119) (lf 90119)) (lf 58827026554891) (lf 53332555817045) (lf 3391803)) (node (lf 43432789811215) (lf 7852171315) (lf 860261) (lf 3506545)) (node (lf 100615985488019) (lf 1876181) (lf 7315726417) (lf 136349643374616)) (node (lf 18144022454287) (lf 5436465169) (lf 139104597410012) (lf 100067235512366))) (node (node (node (lf 4764852231) (lf 136354475212896) (lf 4764852231) (lf 4764852231)) (lf 4094009387) (lf 123709890977949) (lf 3293511)) (node (lf 783713206245908618) (lf 100617260679318) (lf 128108608643271) (lf 3375485)) (node (lf 17044376608787) (lf 7047028745) (lf 134706483585203) (lf 128653330300956)) (node (lf 53328528793629) (lf 16309199059) (lf 3350935) (lf 13087719478))) (node (node (node (lf 110511187435657) (lf 133056611369066) (lf 110511187435657) (lf 110511187435657)) (lf 1360112928808026126) (lf 9298167940976811278492) (lf 3473755)) (node (lf 10403094675) (lf 1414162721943142426) (lf 136355080077512) (lf 10939924496)) (node (lf 120407194837147) (lf 120410282221707) (lf 112434676557187076642734132) (lf 126454441230366)) (node (lf 1466531) (lf 16443416787) (lf 3522841) (lf 12483076154))) (node (node (lf 11476885643) (lf 92487031301390908245950482) (lf 106390194929471084095471648) (lf 3359079)) (node (lf 1237015) (lf 614467) (lf 7315742797) (lf 85772107743256)) (node (lf 8043618172539944263818) (lf 15906513101) (lf 1693423836756607064) (lf 14631067738)) (node (lf 56628540203047) (lf 66526963769369) (lf 3162411) (lf 15435874371)))) (node (node (node (node (lf 1335431) (lf 14630559834) (lf 1335431) (lf 1335431)) (lf 102816082665643) (lf 68725718605901) (lf 3178813)) (node (lf 43433863536651) (lf 16443154611) (lf 1908965) (lf 3424627)) (node (lf 10671546503) (lf 12027628456416746422278) (lf 202318730330216) (lf 10940022812)) (node (lf 10551960966121102983190) (lf 123709085556881) (lf 1056893) (lf 11677581358))) (node (node (node (lf 13355786375) (lf 15704342629) (lf 13355786375) (lf 13355786375)) (lf 7315365933) (lf 121510733389981) (lf 3359055)) (node (lf 9731956877) (lf 1482905) (lf 15503777959) (lf 3539325)) (node (lf 50031738724379) (lf 15638077641) (lf 134156727763122) (lf 10603487262)) (node (lf 18143888220177) (lf 16309182611) (lf 3547567) (lf 12214640694))) (node (node (node (lf 1812062219) (lf 138554706460786) (lf 1812062219) (lf 1812062219)) (lf 1433773) (lf 6510338127) (lf 3342685)) (node (lf 12013723795) (lf 12550815898) (lf 58830516477995) (lf 9664225296)) (node (lf 120407060603019) (lf 1053954476615417994) (lf 139104664576213) (lf 138549069316126)) (node (lf 10773348927599370633250) (lf 14161600663) (lf 3408159) (lf 133053390143546))) (node (node (lf 9887797121271134814221) (lf 102816485367955) (lf 15101296848) (lf 3359083)) (node (lf 30238650343447) (lf 1663171) (lf 8389500973) (lf 95667712540696)) (node (lf 51131384569883) (lf 44535523139599) (lf 16712106216) (lf 1335397)) (node (lf 100617059360903) (lf 12765570287955625001034) (lf 3408175) (lf 16241279043)))) (node (node (node (node (lf 1597579) (lf 133055537627226) (lf 1597579) (lf 1597579)) (lf 102816082649227) (lf 68725987057741) (lf 3178821)) (node (lf 43433863667727) (lf 30239992635415) (lf 57731273482311) (lf 3252619)) (node (lf 1253401) (lf 15503777927) (lf 64329148555347) (lf 10469531676)) (node (lf 87421577519247) (lf 123159329734800) (lf 1056865) (lf 15369355310))) (node (node (node (lf 11208417415) (lf 16643981413) (lf 11208417415) (lf 11208417415)) (lf 1417357) (lf 139103322218701) (lf 3490127)) (node (lf 1204243) (lf 1531963) (lf 7047274569) (lf 3441023)) (node (lf 50029859659787) (lf 1663051) (lf 68727597867123) (lf 102265185058846)) (node (lf 10625756950164884652048) (lf 5973385299) (lf 3244303) (lf 133053121708086))) (node (node (lf 5033385995) (lf 1466419) (lf 6375989279) (lf 3440993)) (node (lf 14161436819) (lf 68723570860085) (lf 1630361895557480490) (lf 123154966773776)) (node (lf 102815008776331) (lf 7315497035) (lf 9298276040563618513076) (lf 12215148598)) (node (lf 1876141) (lf 14094483606) (lf 3522847) (lf 1597518))) (node (node (lf 112711552966797) (lf 133602945163411) (lf 106993846205060452603936802) (lf 3178861)) (node (lf 10256632912558071889926) (lf 1646787) (lf 130307900154029) (lf 10201186328)) (node (lf 121506572230797) (lf 12322848423588720590862) (lf 14020102025498824900700) (lf 15704342563)) (node (lf 7046766631) (lf 121510733439179) (lf 3522863) (lf 16912449603)))) (node (node (node (node (lf 1006706695) (lf 15369764960) (lf 1006706695) (lf 1006706695)) (lf 8633859947400709554314) (lf 105181121517887267174711324) (lf 3293509)) (node (lf 96217938927759) (lf 1396146124410372118) (lf 1612345848116297766) (lf 3506553)) (node (lf 10330573015638421454856) (lf 5973352521) (lf 1666395641519685682) (lf 123155772080156)) (node (lf 10671538318) (lf 63228026183699) (lf 3227907) (lf 136351119769646))) (node (node (node (lf 1122313) (lf 128658296356966) (lf 1122313) (lf 1122313)) (lf 25841409253391) (lf 139103053652125) (lf 3342675)) (node (lf 5570224147) (lf 32439015923739) (lf 8121032745) (lf 83572547584016)) (node (lf 85232590957988797898440714) (lf 58829979607051) (lf 68727597867093) (lf 119857371365406)) (node (lf 417827) (lf 7852499029) (lf 3211543) (lf 13087752250))) (node (node (lf 11476770955) (lf 32439284424723) (lf 53332555735073) (lf 3539297)) (node (lf 99516339658901) (lf 68723570810909) (lf 15772442795) (lf 128652524994576)) (node (lf 120409073868939) (lf 14027432139) (lf 2039929) (lf 1597603)) (node (lf 30239724216359) (lf 53332287332377) (lf 3326245) (lf 15033983072))) (node (node (lf 17043571204103) (lf 8929043885775664726162) (lf 8634112179769926238370) (lf 3408241)) (node (lf 100615985504407) (lf 1745097) (lf 1925351) (lf 15369175064)) (node (lf 120956816408716) (lf 5436465229) (lf 139104597410012) (lf 16643981347)) (node (lf 58827026571307) (lf 120960977617050) (lf 3424567) (lf 827470))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16643981390) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 58827831861259) (lf 53332555817037) (lf 3473723)) (node (lf 43433863553039) (lf 7852236853) (lf 893029) (lf 3539313)) (node (lf 10671546515) (lf 1026937276964864194) (lf 8657936465) (lf 138548666662936)) (node (lf 18144022421519) (lf 6510223437) (lf 1056863) (lf 102266258800686))) (node (node (node (lf 2617434119) (lf 138553498501216) (lf 2617434119) (lf 2617434119)) (lf 3020251149) (lf 139103053766869) (lf 3342663)) (node (lf 783713206245908614) (lf 1499317) (lf 15638257863) (lf 3391869)) (node (lf 17044376608779) (lf 14027399367) (lf 133605898215603) (lf 133051376877596)) (node (lf 18144022437905) (lf 14295916691) (lf 3449251) (lf 12214452278))) (node (node (node (lf 109960827576454) (lf 136355146301546) (lf 109960827576454) (lf 109960827576454)) (lf 1433771) (lf 9298154428528259072156) (lf 3490139)) (node (lf 12013707411) (lf 102816351084699) (lf 1925227) (lf 95667175669776)) (node (lf 102814874558611) (lf 129206375243915) (lf 139104933028083) (lf 128653464518686)) (node (lf 1859747) (lf 14295916693) (lf 3244315) (lf 15369453626))) (node (node (lf 13624369291) (lf 92487031319405306755432466) (lf 106390194929471083827036192) (lf 3424615)) (node (lf 17044108140563) (lf 680003) (lf 7315742765) (lf 86871619387416)) (node (lf 8043618171440365453450) (lf 14027432077) (lf 1693423836756508760) (lf 15033172003)) (node (lf 56628540137479) (lf 66526426767385) (lf 3309867) (lf 15436636262)))) (node (node (node (node (lf 1597575) (lf 15369715802) (lf 1597575) (lf 1597575)) (lf 102815948431499) (lf 68725718605853) (lf 3309885)) (node (lf 25840603750407) (lf 1482901) (lf 1941733) (lf 3178869)) (node (lf 12282224791) (lf 12027736542807803314182) (lf 202318730330192) (lf 95667980976156)) (node (lf 10551960966121102983182) (lf 123709085524113) (lf 8658067553) (lf 119858445107246))) (node (node (node (lf 10134610055) (lf 15705350250) (lf 10134610055) (lf 10134610055)) (lf 1417387) (lf 139103053766813) (lf 3408207)) (node (lf 114908697059465) (lf 2039989) (lf 1044962122311188646) (lf 3359103)) (node (lf 32437673615379) (lf 14027399305) (lf 1099011914909499570) (lf 10940039198)) (node (lf 53328528777241) (lf 133605361344659) (lf 3383707) (lf 15369420854))) (node (node (node (lf 2885804043) (lf 138555109113976) (lf 2885804043) (lf 2885804043)) (lf 1433745) (lf 6510338079) (lf 3318163)) (node (lf 14161207443) (lf 12550750362) (lf 1630362445917470794) (lf 13087408144)) (node (lf 120409073885339) (lf 1679437) (lf 139104664576181) (lf 11677319203)) (node (lf 1417379) (lf 1720518) (lf 3440927) (lf 136351925076026))) (node (node (lf 86321394720907) (lf 133603213615283) (lf 1843408) (lf 3391851)) (node (lf 30238247673863) (lf 1728707) (lf 110016824868412175078228012) (lf 100065759117336)) (node (lf 85835946946058649289785356) (lf 43435743043599) (lf 2072701) (lf 1876131)) (node (lf 127005875298439) (lf 12765570287955625000986) (lf 3440943) (lf 16241942642)))) (node (node (node (node (lf 1335443) (lf 136354072559706) (lf 1335443) (lf 1335443)) (lf 129205167055019) (lf 53332555702301) (lf 3195205)) (node (lf 81605370723237347941498886) (lf 170427993702438) (lf 57731273482279) (lf 3375481)) (node (lf 48930482233367) (lf 1035937878814244998) (lf 64329148424243) (lf 13087506460)) (node (lf 87421510402190) (lf 123159329702032) (lf 3162371) (lf 126455514972206))) (node (node (node (lf 13355901063) (lf 16644874360) (lf 13355901063) (lf 13355901063)) (lf 1941677) (lf 123709890863261) (lf 3539279)) (node (lf 1812111379) (lf 33539064487979) (lf 7047274537) (lf 3473791)) (node (lf 50031738740763) (lf 50033081294923) (lf 66528306159701) (lf 10603749406)) (node (lf 1335331) (lf 7852433491) (lf 3522833) (lf 136351656640566))) (node (node (lf 80396297311661228071944203) (lf 32439284441139) (lf 1843297) (lf 3473761)) (node (lf 10182981059645284720658) (lf 33539064438813) (lf 15906726115) (lf 9664503824)) (node (lf 120407194820747) (lf 6241787981) (lf 9150688575524852891828) (lf 12482723875)) (node (lf 1876149) (lf 1622166) (lf 3178785) (lf 14630469699))) (node (node (lf 918828891648401546) (lf 133603213598867) (lf 106994141352965631956762658) (lf 3244397)) (node (lf 87421443301523) (lf 1679555) (lf 139104127393965) (lf 119856968712216)) (node (lf 121506572181645) (lf 12322848423038629232654) (lf 14020102025498824900668) (lf 15704809578)) (node (lf 7046766601) (lf 121510733439131) (lf 3162419) (lf 16913031292)))) (node (node (node (node (lf 2617319431) (lf 126458870415456) (lf 2617319431) (lf 2617319431)) (lf 8633913990596238000266) (lf 123709890978005) (lf 3342661)) (node (lf 96217938911371) (lf 12282388647) (lf 1612345848116068390) (lf 3539321)) (node (lf 10268893333) (lf 7047094345) (lf 1666395090623021106) (lf 10469810204)) (node (lf 87421510402190) (lf 12470404363979179180050) (lf 3260675) (lf 138550143057966))) (node (node (node (lf 84122371432583) (lf 133056342933606) (lf 84122371432583) (lf 84122371432583)) (lf 166029410254886) (lf 9298167940976811344076) (lf 3359067)) (node (lf 3422773267) (lf 1414163272303001642) (lf 136904835915977) (lf 85771570872336)) (node (lf 87421711769747) (lf 99739700883462732043010058) (lf 68727597867061) (lf 123155906297886)) (node (lf 811043) (lf 6241820693) (lf 3375385) (lf 12482887738))) (node (node (lf 10403045515) (lf 63225878470707) (lf 53332287299617) (lf 3162467)) (node (lf 117108525703317) (lf 11658900734476825231388) (lf 1062978719843958954) (lf 133050571571216)) (node (lf 6862900449933387776138) (lf 14832738507) (lf 66528306077785) (lf 639011)) (node (lf 56628003282983) (lf 66526426865689) (lf 3162407) (lf 1876035))) (node (node (lf 25839664226311) (lf 8929061900174174208146) (lf 8929260084949279064226) (lf 3441009)) (node (lf 10671562903) (lf 1876169) (lf 1925295) (lf 126454038577176)) (node (lf 120956816359564) (lf 53331750412361) (lf 16980541676) (lf 16644333688)) (node (lf 58827831877675) (lf 120960977551514) (lf 3506487) (lf 1876046))))) (node (node (node (node (node (lf 1138823) (lf 16912449614) (lf 1138823) (lf 1138823)) (lf 90067113590792198824411146) (lf 68725987057755) (lf 3506491)) (node (lf 25840603750411) (lf 1482931) (lf 958565) (lf 3359091)) (node (lf 12282159251) (lf 1630279) (lf 8657903697) (lf 86871887822876)) (node (lf 17044242358287) (lf 6510223433) (lf 25636634718) (lf 11677491246))) (node (node (node (lf 4765048839) (lf 15435874405) (lf 4765048839) (lf 4765048839)) (lf 7315234859) (lf 121510733455517) (lf 3244363)) (node (lf 1187857) (lf 1499289) (lf 15504007367) (lf 3416479)) (node (lf 32437673631771) (lf 15638012103) (lf 134156727894226) (lf 136349911810076)) (node (lf 53328528793625) (lf 16309248211) (lf 3482023) (lf 119858981978166))) (node (node (node (lf 109961364447366) (lf 138554169589866) (lf 109961364447366) (lf 109961364447366)) (lf 11745419407) (lf 9298167940976408625308) (lf 3539291)) (node (lf 14161191059) (lf 102816283967642) (lf 59930565173323) (lf 100065222246416)) (node (lf 120407060603027) (lf 129207314768011) (lf 136905641320661) (lf 133051511095326)) (node (lf 368681) (lf 16443482325) (lf 3375389) (lf 126456320278586))) (node (node (lf 13624500363) (lf 102816619602099) (lf 15101296848) (lf 3457383)) (node (lf 30238247673875) (lf 811075) (lf 68726792478765) (lf 10200834072)) (node (lf 8043618172539877081226) (lf 15906611405) (lf 13872528070710125199448) (lf 15033720928)) (node (lf 88859811084653856798556166) (lf 1794139) (lf 3326251) (lf 15704342595)))) (node (node (node (node (lf 1204363) (lf 126458467762266) (lf 1204363) (lf 1204363)) (lf 129205167038635) (lf 68725987057749) (lf 3350935)) (node (lf 43432789794823) (lf 2007221) (lf 2007269) (lf 3277173)) (node (lf 12282159239) (lf 15503794375) (lf 202318730297424) (lf 100066027552796)) (node (lf 10551960966121102950414) (lf 123159329734856) (lf 1056889) (lf 123156980039726))) (node (node (node (lf 11208351879) (lf 16241279077) (lf 11208351879) (lf 11208351879)) (lf 11611234445) (lf 139103322218709) (lf 3440975)) (node (lf 14026940559) (lf 2039961) (lf 1908841) (lf 3383707)) (node (lf 50029859659795) (lf 15638012041) (lf 133605831098546) (lf 95668115193886)) (node (lf 53328528777233) (lf 8929206032956583854226) (lf 3490059) (lf 126456051843126))) (node (node (lf 5033287691) (lf 1417361) (lf 6376087631) (lf 3375457)) (node (lf 12013756563) (lf 102816283967642) (lf 1630362445917470762) (lf 9664315408)) (node (lf 102815008776339) (lf 5436448843) (lf 139104933028053) (lf 11678277678)) (node (lf 1482915) (lf 14094483606) (lf 3473695) (lf 138550948364346))) (node (node (lf 95118293049483) (lf 102816619585683) (lf 1859683) (lf 3457387)) (node (lf 30238650327059) (lf 1859779) (lf 139104127639757) (lf 102264782405656)) (node (lf 85837127663781805736280076) (lf 12322848423588720623686) (lf 68727329366109) (lf 15435874339)) (node (lf 819750800901554310) (lf 12765570287955624935450) (lf 3457327) (lf 16643981379)))) (node (node (node (node (lf 1597587) (lf 138553095848026) (lf 1597587) (lf 1597587)) (lf 129205167022219) (lf 68725987057693) (lf 3227973)) (node (lf 87420906365067) (lf 170427993702422) (lf 57731273252903) (lf 3424633)) (node (lf 48929945346057) (lf 1646665) (lf 1666395641519816786) (lf 10469621788)) (node (lf 10671571094) (lf 1728595) (lf 3187075) (lf 128654538260526))) (node (node (node (lf 13356032135) (lf 16912449637) (lf 13356032135) (lf 13356032135)) (lf 15906218125) (lf 139103322218653) (lf 3162451)) (node (lf 3422724115) (lf 33539064487963) (lf 66527500754985) (lf 3506559)) (node (lf 50031738707987) (lf 58829979639883) (lf 66528306159669) (lf 13087522846)) (node (lf 319523) (lf 6241853525) (lf 3178773) (lf 138550679928886))) (node (node (lf 9597722763) (lf 63225610018867) (lf 53332555800657) (lf 3490145)) (node (lf 10182981059645553156114) (lf 68723570860077) (lf 15906726059) (lf 15369109520)) (node (lf 120409073901723) (lf 7315529805) (lf 9298262528114529304756) (lf 12483584058)) (node (lf 125356406571170) (lf 14094483606) (lf 3178789) (lf 14631329882))) (node (node (lf 1171471) (lf 6863008549520194945170) (lf 106994141370980030466244642) (lf 3285391)) (node (lf 10268893331) (lf 1745091) (lf 1067481769849749676) (lf 123155503644696)) (node (lf 86321998758028) (lf 1712209) (lf 14020102025498824769596) (lf 16241279011)) (node (lf 1400875) (lf 120960977617098) (lf 3309875) (lf 14630469710)))) (node (node (node (node (lf 1543626759) (lf 128657893703776) (lf 1543626759) (lf 1543626759)) (lf 8633913991695749628042) (lf 123709890977997) (lf 3162439)) (node (lf 96217938911367) (lf 12282388631) (lf 1612345298024710182) (lf 3187075)) (node (lf 84122707067016) (lf 5436416009) (lf 134706483716307) (lf 15369207836)) (node (lf 18144022470681) (lf 12470512450370236071954) (lf 3293443) (lf 102266795671606))) (node (node (node (lf 110510650499207) (lf 136354877866086) (lf 110510650499207) (lf 110510650499207)) (lf 166029410254862) (lf 8265136760400524181660) (lf 3391835)) (node (lf 5570256915) (lf 1414163272303001626) (lf 136355080093924) (lf 86871082516496)) (node (lf 87421711769739) (lf 99740291233316286277107722) (lf 112434528969722038816768052) (lf 10604027934)) (node (lf 1368227) (lf 7852433429) (lf 3424537) (lf 119859250413626))) (node (node (lf 11476787339) (lf 63225610002451) (lf 106390194929471084095537232) (lf 3309923)) (node (lf 954862087250813074) (lf 1597507) (lf 1941613) (lf 136349106503696)) (node (lf 8043492070650799079562) (lf 15906480331) (lf 13872528070710125199448) (lf 1335374)) (node (lf 56628540153895) (lf 66526963769417) (lf 3211559) (lf 1597541))) (node (node (lf 43431850270727) (lf 1482805) (lf 8929278099347788546210) (lf 3457393)) (node (lf 10268893319) (lf 1745101) (lf 1892527) (lf 128653061865496)) (node (lf 1302559) (lf 6510223439) (lf 16980541660) (lf 16912449571)) (node (lf 32438747488267) (lf 120410617757850) (lf 3522871) (lf 15435874382))))) (node (node (node (node (node (lf 1204359) (lf 123159932829786) (lf 1204359) (lf 1204359)) (lf 90068884478223274941366282) (lf 53332555816989) (lf 3522875)) (node (lf 43432789794827) (lf 12148170901) (lf 1876195) (lf 3391859)) (node (lf 100615985488007) (lf 56630151012359) (lf 1657395038865129552) (lf 10469269532)) (node (lf 10551681742394114621454) (lf 6510223377) (lf 8658067577) (lf 13087653934))) (node (node (node (lf 9597689991) (lf 15436914790) (lf 9597689991) (lf 9597689991)) (lf 4094009357) (lf 139103053766861) (lf 3342667)) (node (lf 10035389081661512728584) (lf 2039991) (lf 15504007335) (lf 3441021)) (node (lf 50029859676187) (lf 13490512009) (lf 134156727894194) (lf 138548935098396)) (node (lf 53328528793617) (lf 14698569875) (lf 3514795) (lf 123157516910646))) (node (node (node (lf 1138699) (lf 136355683172466) (lf 1138699) (lf 1138699)) (lf 1433743) (lf 6510338139) (lf 3244381)) (node (lf 10403111059) (lf 12550815914) (lf 59930564976683) (lf 102264245534736)) (node (lf 102814874558603) (lf 981896882577490058) (lf 136905641320629) (lf 136350046027806)) (node (lf 434217) (lf 14832803989) (lf 3359007) (lf 128655343566906))) (node (node (lf 7453250302387237781643) (lf 133602945179827) (lf 1843420) (lf 3506535)) (node (lf 17044108140551) (lf 1630403) (lf 8389501005) (lf 10939990040)) (node (lf 1286173) (lf 14832738445) (lf 16712114409) (lf 1876003)) (node (lf 88859811120682653817520134) (lf 51133398212635) (lf 3359023) (lf 15705071722)))) (node (node (node (node (lf 1335435) (lf 128657491050586) (lf 1335435) (lf 1335435)) (lf 129204227498123) (lf 53332555767837) (lf 3547567)) (node (lf 43433863536647) (lf 1499191) (lf 1892455) (lf 3309941)) (node (lf 6715326495144419672198) (lf 13490512007) (lf 1990771) (lf 102265050841116)) (node (lf 10551960965571011592206) (lf 114912656949392) (lf 8658034785) (lf 11677769774))) (node (node (node (lf 13355835527) (lf 16242221170) (lf 13355835527) (lf 13355835527)) (lf 15906218155) (lf 123709890928797) (lf 3457359)) (node (lf 936828446616682632) (lf 136351657132184) (lf 8121032807) (lf 3408255)) (node (lf 32437673615371) (lf 1044949476249747592) (lf 2007157) (lf 100066161770526)) (node (lf 53328528744465) (lf 1744981) (lf 3326221) (lf 128655075131446))) (node (node (lf 2885902347) (lf 11678351504) (lf 6376087583) (lf 3408225)) (node (lf 14161240211) (lf 33539064504349) (lf 1630362445917274154) (lf 119856431841296)) (node (lf 120407194820755) (lf 6241755211) (lf 139104933028021) (lf 12214255651)) (node (lf 1482925) (lf 1720470) (lf 3490079) (lf 639043))) (node (node (lf 95118293082253) (lf 133603213631667) (lf 63229100089443) (lf 3539307)) (node (lf 30238650327047) (lf 11953940565911115726914) (lf 139104127639725) (lf 13087473688)) (node (lf 121506572230805) (lf 12322848423588720623630) (lf 68727329235005) (lf 15436374118)) (node (lf 1035923583015338118) (lf 12765570287405265141786) (lf 3506479) (lf 16644595832)))) (node (node (node (node (lf 873787397950750854) (lf 15033213024) (lf 873787397950750854) (lf 873787397950750854)) (lf 6862972516324592599178) (lf 68725718491165) (lf 3260741)) (node (lf 87420906365063) (lf 170427993604118) (lf 1612345848116297798) (lf 3449251)) (node (lf 10330573015638421454868) (lf 5973286983) (lf 1666395641519816754) (lf 119857237147676)) (node (lf 10671571086) (lf 63228026200147) (lf 3195139) (lf 133052584837166))) (node (node (node (lf 7305658333200028598407) (lf 16913309820) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1433647) (lf 139103053717661) (lf 3277139)) (node (lf 3422740499) (lf 33539064422427) (lf 8121032777) (lf 3539327)) (node (lf 85231410240267290920763402) (lf 50033081278475) (lf 68727329415253) (lf 10603839518)) (node (lf 352291) (lf 7852466261) (lf 3277077) (lf 12482797626))) (node (node (lf 10403029131) (lf 63225878454323) (lf 53332555800609) (lf 3514795)) (node (lf 86321931657363) (lf 68723570860061) (lf 15772442827) (lf 126453501706256)) (node (lf 120409073868947) (lf 7315628109) (lf 9298276040562678857908) (lf 1597475)) (node (lf 1368103) (lf 66526963769429) (lf 3309861) (lf 15033172035))) (node (node (lf 25839664226315) (lf 8929061901273753084066) (lf 133606435250403) (lf 3375473)) (node (lf 87421443301511) (lf 1679561) (lf 1135037413527748780) (lf 10201374744)) (node (lf 120956816408724) (lf 53331750412365) (lf 14020102025498287898684) (lf 16241680498)) (node (lf 32438747504683) (lf 990912328639266970) (lf 3408183) (lf 15033172046)))) (node (node (node (node (lf 2617368583) (lf 133055940280416) (lf 2617368583) (lf 2617368583)) (lf 1417261) (lf 139103322218715) (lf 3211591)) (node (lf 783705509597364358) (lf 12282290327) (lf 15638257891) (lf 3219847)) (node (lf 1269787) (lf 7047159881) (lf 134706483716275) (lf 126454307012636)) (node (lf 18144022470673) (lf 14698586323) (lf 3326211) (lf 12214362166))) (node (node (node (lf 110511187370119) (lf 138553901154406) (lf 110511187370119) (lf 110511187370119)) (lf 166029410222094) (lf 9298167940976811344028) (lf 3440987)) (node (lf 5570453523) (lf 1414163272302936090) (lf 128108541542600) (lf 9663963152)) (node (lf 102815008792731) (lf 129207314784459) (lf 112434676543674628493180980) (lf 15369224222)) (node (lf 1400995) (lf 14832804051) (lf 3490073) (lf 123157785346106))) (node (node (lf 13624270987) (lf 63225878437907) (lf 106390194929471084095537184) (lf 3342691)) (node (lf 954862087519248530) (lf 581699) (lf 8389501035) (lf 138548129792016)) (node (lf 8043618172539944263826) (lf 14832771277) (lf 1693423836756607080) (lf 14630469667)) (node (lf 30239724199943) (lf 53332287234073) (lf 3326247) (lf 1876163))) (node (node (lf 25840603766799) (lf 4094074931) (lf 827491) (lf 3482023)) (node (lf 12282175639) (lf 1876173) (lf 15705358510) (lf 133051108442136)) (node (lf 18144022454295) (lf 53331750412305) (lf 16980476124) (lf 16912769148)) (node (lf 58827831894059) (lf 1810525) (lf 3359035) (lf 15704342606))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13aa426c3a50795 0x11241b6484f8906 0x6ec24c485186fa 0x1ab43304853836a) (w 0x215635685c68cc3 0x208242bc6970bd5 0x1bea42cc81b095e 0x216e41e881b07c2)) (q (w 0x19ea42ec6970d29 0x179a42fc6950d2e 0x1a5c32848618d5a 0x1572328c4630d2a) (w 0x4cc3e24695895e 0x21543264863901a 0x1612433c18d10cb 0x1932434c5ab0d56))) (q (q (w 0x1ab4355486b8d5a 0x1614437c64d10db 0x17fa439c46310e3 0xe1c36b45ff8d5a) (w 0x186432585d690eb 0x199243bc2ef0392 0x21e624e86658b4a 0x1614436c86d0d25)) (q (w 0x21f61d283f490f7 0x14b243fc6ad0ced 0x16a42e84881819a 0x185434886728ba3) (w 0x8ea275c2ef09d6 0x7d4165467383c2 0x19da441c23d023e 0x1ad42c2488590c2)))) (q (q (q (w 0x22262e785a7110f 0x222e2f6867f0b99 0x62a446c0fd07a5 0x7fc11e488f8266) (w 0x224e39687311123 0x22560e08273002d 0x66a2f9c69d0be5 0xa342ab48978216)) (q (w 0x14ec16885729133 0x12e4284489b8b0e 0x227e19183d2913b 0x62a450c4a907a5) (w 0x3a40c648a39116 0xa1413a48a5834a 0x22a6117857a914f 0x14a2455c41f08cd))) (q (q (w 0xaa40ea48ad8a86 0x22c607d8194915f 0x1cb2459c0fb0331 0x26c00b48b59162) (w 0x22de3bf87f30f36 0x195245cc5ab0d41 0x19fc31748bb8cae 0x22fe15c8298917b)) (q (w 0x18c2460c2ad1065 0x230e2f786318cae 0xa5c462c5a30bf1 0x23264328460918f) (w 0x232e0a28149002d 0x193431dc6ad0c75 0x18162d38604919b 0x190a467c6a50c01))))) (q (q (q (q (w 0x232c3de46058c0a 0x5a465c7b90eaa 0x51c3b0c7d50ec2 0x232e465814b0286) (w 0x5a468c63b0d41 0x5a469c77f0fe6 0x5a46ac7650fb2 0x4f446bc7b90eaa)) (q (w 0x168430d48d98276 0x1ac6358858491b7 0x10b418148dd8b46 0x8cc2bf48df8862) (w 0x238e2d285ec91c3 0x340af48e5847e 0x540ad415f82c2 0x1dac00b41618022))) (q (q (w 0xfd2473c3030ed7 0xaf2474c2e905d6 0x12342bc48eb84a2 0x21fc2e348ed8916) (w 0x23142e545c78a1a 0x14342d4868291df 0x1e843a8801691e3 0x17b433f86b28ea3)) (q (w 0x23ce11f85ed8b0a 0xc0a47ac5a90be1 0x1a943514427884e 0x169e2d385ce91ef) (w 0x1e6c47cc24903a9 0xbba47dc8370efe 0x70416348fd8c22 0x12342bd48ff837e)))) (q (q (q (w 0x23fc45789018916 0x20dc3bf81d4915f 0x23fe15488af0eff 0x16860e485a10bb1) (w 0x6522ecc09b032d 0x24160a6890381e6 0x241e243848d0a4d 0xa82484c3a7079d)) (q (w 0x1d82485c1bd0382 0x24360aa8151029a 0x243e17382eb07a9 0x24460a8814d002d) (w 0x149a2fbc8cf0bed 0x22e431449138a86 0x245e0a78194922b 0x193448cc6ad0c51))) (q (q (w 0x2476352863c9237 0x173248fc5430ad1 0x248e1b88921917a 0x24962c585871041) (w 0x249e2c685911041 0x1d9440c88f90f19 0x215e42b85f88ecb 0x1a5c31648f9847e)) (q (w 0x1e24228872c9253 0x24b6257849a9257 0x24be3a384511005 0x24c63a68787002d) (w 0x242e487890b002d 0x3041e3816f01bd 0x1f443ae80168183 0x24ce23787428ebb)))))) (q (q (q (q (q (w 0x123429249358e8a 0x222c0c64937890e 0xe8c1e74939847e 0x7be0de81ee8747) (w 0x1f143a081250e3d 0x173c32b86b49277 0x1ad6444818c8b9f 0x19f249ec265058d)) (q (w 0x102c40345a58b4a 0x13da49fc7191046 0x19a24a0c48b06c2 0x7fc15f46698d5a) (w 0x73c157494385ae 0x1a2634b8688928b 0x20324a3c6ad0d09 0x1a124a4c7a503c2))) (q (q (w 0x158a342c5751172 0x40c00b48b98d26 0xa14164494b8212 0x1fdc2268806929b) (w 0x254634e8592929f 0x254e0e480030baa 0x1582100c1f90402 0xf842b045338a66)) (q (w 0x255e298874692ab 0x1d22343c6a50d0d 0x164c001495792ae 0x23dc33c45938b2a) (w 0x19e629885188b2b 0x18044acc6a50bd1 0x1f2c0ff87988c03 0x207c224880092b7)))) (q (q (q (w 0x1e9c22487a292bb 0x2014224882292bf 0x111c22487f492c3 0x78414b494f929e) (w 0x259618283cc92c7 0x181a4b3c25b0581 0x78424e45a98b52 0x70c243847a893b)) (q (w 0x17fe2ff86a088f7 0x1efa303c4150ae1 0x25a6128825b059a 0x8fa4b5c10911a9) (w 0xe1c286496d910a 0x25c6257856292df 0x18a24b9c52f0a2d 0x112c39b462990fe))) (q (q (w 0x114439d487f8892 0x15e243fc87f0fee 0x96c3df49758a5e 0x25e6297857c92ef) (w 0x65a4bdc25b0a35 0x109a4bec06100ba 0x32c0ca44278846 0x260607a83cc92ff)) (q (w 0x25d24c1c2890af9 0x1b424bac51509ba 0xffc4bc498580fe 0x19b633f866c930f) (w 0x7fc26749898c06 0x133c4c482be9317 0x2636352866a9313 0x263e46a84490eb9))))) (q (q (q (q (w 0x264626e852f0af5 0x8f24c9c4dd0afd 0x25643354995910a 0x25661e2857e8cd7) (w 0x265e17482eb07f9 0x266640d84490ff9 0x184431ac69d0c69 0x267629888049337)) (q (w 0xff24cfc4df0aed 0x137c28549a1874a 0x269634b86629347 0xf4a4d3c41d0605) (w 0x53c0cd49a9806a 0x26b612882a09357 0x15524d7c3bf0605 0x269a2aac569051a))) (q (q (w 0x33c0ca49a78836 0x14624d9c3cf1363 0x160c12d82d70d0a 0x17de2fb82948d0b) (w 0x15a24bac9750995 0x15a24dac4ad0a5e 0x19b426749b7897e 0x250611989409373)) (q (w 0x17c24ddc2e70795 0x7bc15045f191e2 0x1bbc373801691e3 0x26f617589ba8dcf) (w 0x1d724dfc3bf0795 0x40c4e0c761089a 0x1fec226880a9387 0x259c12d85f6938b)))) (q (q (q (w 0x271e0e7824e8bef 0x272604a8045015d 0xbbc00189510c21 0x25460ff85f68c23) (w 0x1ffc3c488010f76 0x25443de49cb8f46 0x1e94407878b1022 0x47c48889cb089a)) (q (w 0xe3c2928095032e 0x13e427e84a5078a 0xc8c1af83130606 0x38423584670796) (w 0x2714008800f0216 0x13ec23c49119386 0x9644a9495189fa 0x138c0ef89cb84a6))) (q (q (w 0x142c14b829503e2 0x168c33b85f90a1a 0x8f42f385eb0b56 0x7520f8c58303fe) (w 0x5d22d1c945051a 0x179e09e85ab80da 0x151c22180dd03aa 0x273600785690a86)) (q (w 0x93c14289510a4d 0x27342d18945055e 0xeb4181838b0652 0x11ac23383bf06be) (w 0x3c00889c51222 0x42c07d81031386 0xf3c1df84668b47 0x270e48783031223))))))) (q (q (q (q (q (q (w 0x270c1c48247013d 0x11ac02d889f138a 0x168e2d18199032a 0x1d524e1c3f308cd) (w 0x1dec29882cd0d0a 0x6fc0e087770e12 0x1a1600b875111a6 0x2543aac9c7055d)) (q (w 0x1a160cb86850136 0x27162b4848d0aa9 0x271424483290605 0x108420f841d0d0a) (w 0x3ec235846707fe 0xe9c4e181950216 0xbac1ca83a5073e 0x2540cb46858b46))) (q (q (w 0x239c0a9838f1387 0x11ac1e581030646 0x26ec20e841b079e 0x168e23385a30d0a) (w 0xf4a342c26f0541 0x27360cc89bb805e 0x168e2d189cf8212 0x2746235835f08cd)) (q (w 0x6624e9c60112cd 0xb324eac197018e 0xca423549d784de 0x11e6243847893b3) (w 0x276e3ff84491039 0x10fe21f82fd0881 0x1a02220c38708c5 0x9bc16446818cae)))) (q (q (q (w 0x277e1d283ce93bb 0x1b124f0c3c50a49 0xfe24f1c78100fe 0x14b24f2c3fd06b6) (w 0x1a942e449e784de 0x1614436856093d3 0x117a4f6c53113d7 0x247435749ef90e2)) (q (w 0x27ce2c283e913e3 0x27d619983370c21 0xfe41fa80630691 0xa54477818c93ef) (w 0xa24290855293f3 0x27f626f84ca93f7 0x27fe01483270089 0x18f2500c1330311))) (q (q (w 0xfb4500863d93d2 0x49c1f649e98266 0x4940c44a03866a 0xf843288562940b) (w 0xe7c1a34651895e 0x1b82503c2e90606 0x117a504c6b9033e 0x62a466c3eb119a)) (q (w 0x19522e7c5850b9e 0x9bc29346558d02 0x12c41c285068d03 0x282e0a081968963) (w 0x17e614a88dd0bf1 0x141a46ec8890311 0x4f43854a0d86fa 0x283e0d281ab0e5a))))) (q (q (q (q (w 0x118a4ebc21513ad 0xf8422f4a1186f6 0x28560d286e89427 0x27ba50bc6af0b09) (w 0x1a943574a19882a 0x1a962c286a38d46 0x186c17746af8ae2 0x286e35085728c37)) (q (w 0x21ae355886b08b9 0x1ada50ec37506d9 0x16141608a1f8b52 0x288e18983ca9443) (w 0x217c2834a258f0e 0x17f630785fc90bf 0xce1e58033079d 0x2892513c0970d85))) (q (q (w 0x1a8c2b94a258066 0xb5c15e46a38b0a 0x289627c8a249453 0x288a515c5fd0531) (w 0x21ec34a4a238066 0x28be3598584945b 0x141c33ec67d0cfe 0xd941b084649463)) (q (w 0x1864325868e9467 0x125a29fc2ef0a7e 0x18541774a35895e 0x141c2ca85708c2b) (w 0xd0e1a184da946f 0x15e251cc5430af5 0x285439645798a86 0x5c4a580f5142b)))) (q (q (q (w 0x1e023a6c7870e9a 0x4cc160494b854e 0x28f615686e89477 0x19342308a3f834a) (w 0x1aae2c286ab0d5a 0x10741fa46ad880a 0x4cc1f64a41867e 0x186630c82ee9487)) (q (w 0x158a522c44f0b09 0x11b4292486d90da 0x14b41448556948f 0x236c2ef4a498a4a) (w 0x85416545df85de 0x21ae435858491b7 0x190a4cdc99b05dd 0x5641fe46438cae))) (q (q (w 0xaf450f85849497 0x198e4948662943f 0x1014522886f08c1 0x24a6438846090df) (w 0x27c62c289f107d5 0xe845124a458252 0xc0c1af846a949b 0x29363c88787149a)) (q (w 0x293e0ca805b0331 0x119a436c86d0b09 0x20435a4a4d949a 0x294e040818a94a3) (w 0xdc21b1c36302f5 0xf4c3178a55860a 0x1ad435980e10cfe 0x248c0c5462f8b0a)))))) (q (q (q (q (q (w 0xbb423d467f8102 0x11e60e1847888f7 0x7b213dc1c104f5 0x12342a941ed837a) (w 0x11f60e1847c8aa7 0xeb213cc1c104f1 0x6fc10b43ad85d6 0x86e0df821a842f)) (q (w 0xd1a10cc1bf0431 0xb9c189434785d2 0x154624685508627 0x9d213bc1c104ed) (w 0x123444c42758382 0x155e24685568d67 0x13d210ec1bf0439 0xba41a444f58916))) (q (q (w 0x12f624484bc8693 0x130225fc489097d 0x122c27b44c18912 0x22660e088a689ef) (w 0x27ea453c1c312a1 0x6dc1034951891a 0x1a562c68694840f 0xcf2185c2df0615)) (q (w 0xb8419d433d85c2 0x150624285408677 0x98a29ec4850a79 0x6e413042638372) (w 0xe6e171839a84c3 0x8121cec2e30739 0x6d40f34205836e 0x7960da81e483cf)))) (q (q (q (w 0x11ca184c2df0611 0x6ec23844738376 0x11d60dd847488e3 0xe8a452c44b1149) (w 0x163c4aa43a381ea 0x27ee2278a0092ab 0x110244ec58d1139 0x10bc23344418b22)) (q (w 0x8060db82009403 0x23324fac2e113e9 0x114433f48cd888e 0x21be225886e8cff) (w 0xa328c58f0ca1 0x167c001459d8b3a 0x165e2cb80028b3f 0xa2ccc5990005))) (q (q (w 0x16b402940038b36 0x166e2ea81c880a7 0xbba0e4c5d70391 0x185c17745ad8c26) (w 0x161635b858485df 0x16fa2dec6970b79 0x195c02945bf8cae 0x16ce30785b280a7)) (q (w 0x196a2e0c60f0b81 0x1a7430e45d58d3a 0x176e34e85da8baf 0x165a2f0c69d0bc1) (w 0x1a7c2d645978d3e 0x166634885988b5b 0xa307c6910c29 0x19d417740038cea))))) (q (q (q (q (w 0x184e325862085df 0x18622cec64b0b39 0x18342d746158c96 0x179630685e48b5f) (w 0x5a2cfc60d0b3d 0x73400b41bd837a 0x70e0e18016839b 0x5a0d9c1b3002d)) (q (w 0x70400b41bf837e 0x72e0e580168383 0x5a306c769002d 0x1dbc00b46178e56) (w 0x18763bb80168c33 0x5a310c709002d 0x1dcc00b464b8ef6 0x5e36080168caf))) (q (q (w 0x752004c00903a9 0x4c0ea400f801e 0x7563ac81d48027 0x11c2239c2e508e5) (w 0xb9423a447185ca 0x11ce23f847288eb 0x11d2238c47f08e1 0x1f7c3b5447588fe)) (q (w 0x19d617684788cb7 0x229a23ec48708f9 0xf044a84691890e 0x70e17681c28d2f) (w 0x18320d9c7570365 0x1f7c0ea460d8fba 0x1a761b084f483ab 0x186230bc7350c2d)))) (q (q (q (w 0x1fac30e46198fc6 0x188638986208c3b 0x195a325c7ef0c95 0x1b2c00b46578fce) (w 0x1a7e22789e8802f 0x70235bc58b10dd 0x18aa360c0d10622 0x4a45144709923a)) (q (w 0x1d5e14e88988e57 0x14923acc0c9079d 0x11e6526878708f2 0xc0c23c83c508cd) (w 0xc0c1d087870f22 0x70223cc7870f22 0x11e23b4c00f0012 0x247450b447993a2))) (q (q (w 0x1dbe19a89f28ed7 0x23c23b9c0610431 0x5723bbc0070196 0xb223bdc2c900c2) (w 0x19f428547dd819e 0x229e07083ce90df 0x11a24a8c59d0be9 0xe9420e83f506b2)) (q (w 0x27861df89e093d3 0x27ce29383c10a59 0x65a526c9210315 0x296603a8a57823e) (w 0x278452dc4a50795 0xc0c23c8467077e 0x11aa23cc7870f22 0x23441f64a5d86ea)))))))) (q (q (q (q (q (q (q (w 0xb5c20581290aee 0x29862058a0294bf 0x11e2523c395148d 0x1304255447993a2) (w 0x4c004893094c7 0xe542944a65801e 0x29a61b0857e94cf 0x58a526ca4d06dd)) (q (w 0x654527809f000e 0xe045264a6b8332 0x1dac1f64a4d8102 0x29be0d18a4c94db) (w 0xfe2437c4df10dd 0xc441ea4a71872a 0xe661cc89f494e7 0x288a53ac30506d9))) (q (q (w 0x1e441818a77877e 0x23441f54a798f0e 0x15c448a836c94f7 0x1e5248ac4df066a) (w 0xc1448a8a7d89f2 0x1e6c1ff83cb0f12 0x1e643cd853106ea 0x1e2c53c842d077e)) (q (w 0x1e1c3c883030836 0x245623584790f2e 0x24543c5844d0f11 0x1e1c3c883030836) (w 0xc0c1e289b6922b 0x29e648a87870f22 0x29e42b484a30795 0x1e4418183c5077e)))) (q (q (q (w 0x299248ac9150f0e 0x15d253cc7910556 0x144c1f54a7b94f6 0x142a53fc5750e56) (w 0xf042be4a8189ba 0x245648a84669507 0x1cb2542c0e111b9 0x29d41e54a878312)) (q (w 0x2a2607083d294eb 0x662545c52f0a29 0xe7c5114a8d812e 0xcc0638930951f) (w 0xfe40318a91879e 0x2a561cf8a9387ea 0x21de27484e710ed 0x2a5e0a9814f1261))) (q (q (w 0xfd254cc4df0a0d 0xe541e74a9b8662 0x28de2978a36953b 0x29fe205812914fd) (w 0x1dda54fc9d11229 0x1a2431f477781a2 0x2a8602e82ca8c7f 0x1e62551c5a50a19)) (q (w 0xc2a552c79713da 0xe541e54aa78c3e 0x2aae1f48aa9860a 0x15f2532c79114c9) (w 0x266c1ce4aad8a92 0x266e19a83e8873b 0xc2a557c3ff0afd 0xdf42854ab18042))))) (q (q (q (q (w 0x264c43486771567 0x21ae1be886a956b 0xc0a55bc0fb079d 0x143255cc4370872) (w 0x2af61be8abb895e 0x118455b81810e59 0x22ec1ca83ed06de 0x221c3b7891d0c62)) (q (w 0x29f20c0c335142e 0x187c5584a7d866a 0x11542d6836f06da 0x12e42864abf87ba) (w 0x157c25784709583 0x2b1626f85709587 0xeb2555caab10a1 0x2b1e1e983cb0196))) (q (q (w 0xe541f54ac9861a 0x2b361928ac69597 0x13e4567cabd0f25 0x6042d2879515a3) (w 0xdf41f086e9145e 0xaa453241818f32 0x2b5607d83d295a7 0x2ac61b78ab106d9)) (q (w 0x21aa56bc3111119 0x29f455f41818302 0x169428384af0f26 0x11544438a2f0c62) (w 0x100420187850f1e 0x1e6c1ff857f09ba 0x29f60c08799080a 0x2b662a483a10a49)))) (q (q (q (w 0xffc3cd897913d5 0x6043cc840515b7 0x152c293418194fa 0xd4c1a7836c94fb) (w 0x13400e859e95bb 0x106256fc37106da 0x1492323c60f0c8e 0x2fc1cd4ae1872a)) (q (w 0x2a42571c5170a2a 0x2b961fa83f9068a 0xfec1d381491261 0x3f41ea4ae787ea) (w 0x13419e4ae98622 0x2a4a575c37106da 0x2bb61ff8a93874a 0x2a960c0878b154a))) (q (q (w 0x2b4e0d58ad30dd1 0x2a965528adb0f31 0x1d3408480fd1429 0x28560868a728e9b) (w 0xc0c498830d1119 0x1e443c3833f068a 0x2bac000830a94e7 0x2afc30f8625067a)) (q (w 0xf5c1ee85ad0c1e 0x2234573400188aa 0x104c56e870b060a 0x2b941d38a730002) (w 0x1ba43c2878f0986 0x1e2c3c98a9507c2 0x3ec543400187fe 0x13245104a7381c2)))))) (q (q (q (q (q (w 0x237456f825f0a36 0x2a5c0ac872d0f06 0xf4c18283111262 0xe541d3811f14e6) (w 0x2afc19883f507f6 0x1d2c3c2878f0c36 0x115c1eb83dd07fe 0x17441f086e908aa)) (q (w 0x18c435886890b0a 0x142a12fc793110e 0x43ca825f06ae 0x1694443863108aa) (w 0x1e2c3cc8aa5145e 0x2aec3cc40018302 0x132618283d284bf 0xd3c2654a73892e))) (q (q (w 0x97c0004a8786ae 0x2a9422a8a2f0b4a 0x1e2c1ff8a930f2e 0x52422240018302) (w 0xc341e5425f9342 0x2afe000886a954b 0xd1417b82f904bd 0x1e6212fc3a5144a)) (q (w 0x2b4651785a515a2 0x2a6a56dc5311589 0xc141868851084e 0x1ac0bc4a9b8796) (w 0x1c2c36181590856 0x96c0d081a70f06 0x3ec3a687810e5a 0x2b4c3854adf81fe)))) (q (q (q (w 0xcc42bf8ae709e6 0xc3442884270606 0x1e443c383050622 0x2b962fc878095a7) (w 0xf4c07080ff15be 0x1e1c54d839f15a6 0x1ba40c0878b0f22 0x11843188abf07c2)) (q (w 0x1e6c1be88871176 0x1e5c568879515b6 0x1e640008a1711ee 0x28bc2d28799159e) (w 0x2b460a489a0959f 0x21440d083310e16 0x2adc3a683050e5a 0x2b3c1d283cf0796))) (q (q (w 0x221c31888bb08c2 0x6043c5800106fa 0x1e6455f83e10dd2 0x6061a283fa8003) (w 0x184255fc31107a5 0x115c0c580870826 0x2b4e18783d2959f 0x62256fc30f0605)) (q (w 0x51c1654aef9192 0x24c210ac21515e3 0x1f72579c0fd01ea 0x8ac3b947dd81a2) (w 0x8341654af58592 0xde4273850695ef 0x2be61918ac686f3 0xbe45644afb85f2))))) (q (q (q (q (w 0x2bf657d846a9593 0x1e3257fc0e11539 0xfea580c00108ce 0x2a7c3c64b038662) (w 0x11c428a4b058002 0x168425783b10cbe 0x2b0428689ed10ee 0x1a24298846b06ea)) (q (w 0x13a451785a50d62 0x1e3c210870b05b2 0x2c1418a874b0f0a 0x2b6c2b880010f1a) (w 0x23dc58083ff0aea 0x1e5c3cc8531142e 0x1e345828afd0f36 0x2a8c5174b018002))) (q (q (w 0x1dbc3ca4aa3895e 0x1e2c551879309f2 0xc8c1e58395074a 0x119c23583ff06ea) (w 0x2c04582c4790f32 0x2bf2580c0010f1a 0x1e1c23388df083e 0x43c68b010f22)) (q (w 0x6000878d160a 0xc0a490c92106dd 0x28f2580c429084a 0x42455f4a3d8356) (w 0xc3c08483d2960b 0xcfc1a28a071262 0x5041fc83fb074e 0x22ec23084150e16)))) (q (q (q (w 0x1cb43c8837d110e 0xd143a64b078f36 0x289a584c3fb032a 0x4243858199035a) (w 0x2c1c5848a970282 0xdf44944a278e5a 0x289c584c3ff160f 0x6bc3614b0b8f1a)) (q (w 0x65c3a686e9012a 0x22d63968195116a 0x22d41f98033152d 0x1cb43c68a271616) (w 0x44708a78944f 0x2c3651e84609617 0x1c2c44388bb06fa 0x2c2c587c3ff0856))) (q (q (w 0x1e2c3c68001144e 0x2c2e0a08194944f 0x1e6c3ca837d10dd 0x2c4e1be84609623) (w 0xac04a81031261 0xdfc3618195032e 0x289c588878c8d87 0x1c2c0a088b4944f)) (q (w 0x1d40cb4a3d947a 0xe541988974962b 0x9ea4bac3f907f6 0x7ac58bc2a1050a) (w 0x2a042bf4b19820e 0x2c764d482a09637 0x94412d8781020e 0x1e3455a8a26963f))))))) (q (q (q (q (q (q (w 0x1c2c58f8a28944f 0x55454b81410f06 0x1e6c23086c3023e 0x221c45d8a17119e) (w 0x1b0c51e872c8d87 0x1b0e1ff872d0002 0x444388bb1619 0x2c3c3614a2986fa)) (q (w 0x1e343cb8001144e 0x1d452a46c38f16 0x28f60cd8a2787a6 0x143254bc10d157d) (w 0x16943c88555095a 0x454a837d145e 0x155255ac78b0f1a 0xfc453a4b0d8976))) (q (q (w 0xdf43554a758662 0x2ad41ff878d0002 0x13b418146ab8d86 0x2a2c2b444ed8afe) (w 0xe5428684ad0922 0xcc41b683050796 0xc7c286449186fa 0x2b7457586250c1e)) (q (w 0x3841da83d3060a 0xdf4231818908c2 0x12441fd811f147e 0x1a2426187850f1e) (w 0x28bc2d288bd0d62 0x1e2c44388bb0b4e 0x1e5c27c87930002 0x2c22248c6c30f1a)))) (q (q (q (w 0x183e215870b0342 0x1e343c586ab0922 0x4540c644918d86 0x5141fc4625814e) (w 0xd0449883a7156b 0x21c2c94add95ce 0x2b9e35a88dd0176 0xc1428a89b5092d)) (q (w 0x3841e783d3072a 0x44ba811f11ba 0x26343588689134a 0x141a4bac46f142e) (w 0x7b2575c4ad1326 0xf4c2558031053e 0x47c18f8ace853f 0xfec283870b04ba))) (q (q (w 0xcc42628add0f02 0xf2442883030542 0xc14188830d0952 0x145428c8251053e) (w 0xe5457585690a5e 0x2a543178a9b011a 0x1e442318461076a 0x19343a587850f1e)) (q (w 0x18c42d388690cee 0xdf43588689110e 0x1e543c3847d0d56 0x1e5c3c586c30922) (w 0x451f80010f1a 0x25d218fc78d0d86 0x1e5c18f8793147e 0x12443ca86c30f1a))))) (q (q (q (q (w 0xc7e3c586ab0002 0x124418f860f1621 0xc7e361878d0f16 0x15f2248c4ef0afd) (w 0x33413c44c58a9e 0x11ea307c2c70596 0xca42aa462f89f2 0x119c18f46ab85f2)) (q (w 0x1e44355846a8d87 0x1e2c361841d122a 0x812361c001063e 0x136a2f0c59b0bc2) (w 0x22ac361497588f6 0x145218fc31f0f16 0x2ada361c6b10d12 0x283c3744a3f872a))) (q (q (w 0xfac1ca8ab71522 0xdf423088b5023e 0x21a4443864d0c86 0x1e34396831f080a) (w 0xdf43564a0f8f36 0xc7c3c6879b141e 0x26d42834a0f8002 0x23dc32985a50ae2)) (q (w 0x153c53249b58c9e 0x2a562778a7894cb 0x12fa532ca650001 0x8ac26d4a9b959a) (w 0x2b1c18288510662 0x221c318854d14ca 0xc7c1f2847b152a 0x43c68a0f09f2)))) (q (q (q (w 0x26dc17c8a9a94cb 0x1e4427c8a650ad2 0x299618f83e50002 0x2a5617c82fd1229) (w 0x2a7a54dc33109b5 0x299418f83e515fa 0x16042a68ac694cb 0x2b3618283e507fe)) (q (w 0x2142559c4dd1565 0x19dc3188ab3159a 0x1e5419a8869110e 0x283c3c6831f14ca) (w 0x190c5554a0f8002 0x1e5419a88870c62 0x283c3c6831f14ca 0x1e445868a9e941f))) (q (q (w 0x2a7e5078a950002 0x2712559c305158d 0x26945598497095a 0x2a7c3c9846f0d62) (w 0x29943ca879707ca 0x283c54a8001063e 0x12ec46f8466953f 0x2a7c50787910f0e)) (q (w 0x28742324acd8002 0x2b2414f88df060a 0xf943c888870c62 0x1e5419a878708fa) (w 0x2b3454f831f14ca 0x14042654a1d941e 0x26944c6836d092e 0x221c3588a170c62)))))) (q (q (q (q (q (w 0x28743c9846f1566 0x1e5419a8a0f152a 0x1e5c18f83e514ca 0xe661cb8398863f) (w 0xf42507c11f0329 0xf2a50eca25064a 0xe94532ca25064a 0x2a7e1d5852c952b)) (q (w 0x2aae48c863b1555 0x622559c4dd0af5 0x8c40bd4acd81d2 0x149426f8a36959f) (w 0xc94511837d0942 0x1e6c3ca8787095a 0x2a6251bc3cb07fe 0xa745724a9986fa))) (q (q (w 0x14a450e825101c2 0x1ab445a4a1d863e 0x1ab61ca83eb023e 0x2a642308795143a) (w 0x19343c6840506fa 0x221c32188690cee 0x159c00084ad0f36 0x1ab400045678002)) (q (w 0xdf423088870c86 0x1e3420288690c9a 0x2fc05c85f88d5b 0xf3a45ac3b1073a) (w 0x5e453c806d0e9a 0x10ec45a83eb023e 0x1ab451282f7062a 0x1c2c3ca82a70f02)))) (q (q (q (w 0x28a426f84e708c2 0x1e143c7837d10d6 0x221c32183e50a1e 0x15a429785710a8a) (w 0x4326831f0ace 0x21a4350878d080a 0x2a5451b45678f36 0x23f2356c3a51526)) (q (w 0x1cb41ec81e315ce 0x1ba414a829706ee 0x1e0422f84610206 0x24c457983150f26) (w 0x289427c82a70e9a 0x1d2c3c2878f04be 0xcc54986b1118a 0x1e2c1d283cf01c2))) (q (q (w 0x1e34434864d0ace 0x1e5212fc001063e 0x14bc2b8825f09be 0x1e3400086ad0ad2) (w 0xc7c2b3878b0f36 0x1e2c57688690d42 0x141a12fc31f0ace 0xdf443486771566)) (q (w 0x150c2b484ad0f1a 0x97e000825f063e 0xc7c12f89d908f1 0xad42fc894a8acf) (w 0xfac08f82c90f06 0xf2c07083950a42 0x190c3c5800107a6 0x21a43508575110e))))) (q (q (q (q (w 0x11aa356c31f0a5e 0x15a4356874b8646 0x97c18f84790ace 0xfaa356c79b0002) (w 0xb5c3c1474d830a 0x108454881590e16 0xe945498a7507fa 0x221c35086310aea)) (q (w 0x14bc3cd86ad10d2 0xc7c12f85670ad2 0x159e12f8a5d0002 0x159c356c3ff08cd) (w 0xa9c000456784be 0x1e0c26c82cc8f1f 0xfac293811f0252 0x221c2fc864304a2))) (q (q (w 0xe54070878f0f02 0x1c2c1928a6507a6 0x119420f878b086a 0x11e42a185690652) (w 0x159c12f8001063e 0x150c2b484bb09fe 0xc7c12f84790ace 0xca423283ff0002)) (q (w 0x11e42b385430ad2 0x6000831f04be 0x65212fc2d714fd 0x26da18fc1030276) (w 0x15022b3c2f90a9a 0x1e0e28a851b0502 0x15a23c7c4ef0af5 0x32416447938652)))) (q (q (q (w 0x22d658083fa8f2b 0x25c2498c5310ae9 0x187a4a5c8690d26 0xbe421e45ad8b5a) (w 0x12d40ee849892e3 0x1854347853c896b 0xf3a1dbc283076e 0x15c229ec3a9020a)) (q (w 0xf3a1dbc577076e 0x18c0cb468f8752 0x287631e818e93b3 0x2ad24d7c35b135d) (w 0x1a4c2ae43ab8756 0x28a617e84f4944b 0xf2a51bc6550a19 0x22541644a658752))) (q (q (w 0x29e607a811c94eb 0xafa53fc1010329 0x43c446058c0a 0x2a4620f84688003) (w 0x27e2549c5910f19 0x152c2be49f981d2 0x42358a92952b 0x2ad62c480009567)) (q (w 0x1e4a56ec5a9057d 0x2a4a23cc4790a86 0x237a572c00108ce 0x11e45728ae795f6) (w 0x2ad43cd87910f0e 0x11e60008a931566 0x423c858d0f31 0x42c4879a88f3))))))))) (q (q (q (q (q (q (q (q (w 0x1e342c880008f0f 0x11e445587868003 0x8cc2bd40018002 0x1e1e146857a88f3) (w 0x1e6e27c833112e9 0x25d629d853910ed 0x6f2549c12907d5 0x1d42018c0310196)) (q (w 0x29541e94ab38276 0x2ad616b857694ab 0x21de25b84b910ed 0x2aca572c1090331) (w 0x4bc2cf4ab3827a 0x10bc1814aeb8256 0x5541fe4aed8866 0x4c007875095e7))) (q (q (w 0x52c1654b098f56 0xb412281ec961b 0x2c260048b08848b 0xb1a587c13f032d) (w 0x246c1b74b1184d6 0x2c263d58b08963f 0x2ba590c2730591 0x225454f49ff93fe)) (q (w 0x149a54fc7a10ea2 0x15c2591c26b0a8e 0x291c4fe4b258ab6 0xb2c06682c6948f) (w 0x2ca60948942964f 0x62a595c2a91611 0x1c12596c127089e 0x17fc4cf4b2f835a)))) (q (q (q (w 0xfe2598c2d71286 0x75c11f4b33884e 0x12fe25f8554966b 0xf4a2aac28904f1) (w 0x702018c3cb0062 0x8f259bc0c90056 0x17c411f4b3991ea 0x268c0ff89948be3)) (q (w 0x245e0818916932b 0x7024d5c1031355 0x54c0cb4b3b8192 0x14941448274967b) (w 0xea44404b3f8a5a 0x139627285729103 0x263a5a0c13d032d 0x6640cb810902a6))) (q (q (w 0x2d0e4a7887f1356 0x26c04e8917131d 0x2d164a7887f1686 0x14b25a3c3a50a59) (w 0x2d261d285250512 0xe945a482750a59 0x54c0a7898e9697 0x1d825a6c94f10fe)) (q (w 0xafa5a7c1090206 0x7fc40e46018c02 0xa844af4b518f7e 0x78427c881a96a7) (w 0x2d143c68861047e 0x136c1c08a8096ab 0x19dc2c184f908f6 0x231414a4b5596aa))))) (q (q (q (q (w 0x7fc11e85eb8bd6 0x3845a2878d13b6 0xb2c3df895d12d2 0x263c02f805d1342) (w 0x42c4af81090206 0x21fc5a18075032a 0x1d43fb8b55129e 0x26844af80950da2)) (q (w 0x4244c7805d00be 0x65408581031686 0x2d4a4b4c94f10fe 0x233c160896704a2) (w 0x1e340ff823d0bd2 0x1efc08f8075168a 0xe944ae802d02aa 0x6445a6802f07aa))) (q (q (w 0x253c43f8b4312d2 0x274e4e9823c92cf 0xb5c4b088e1049d 0x78411f4961968a) (w 0x1e3427c899916a7 0xaf430188e3168a 0x2c5c4af825b12c2 0xe944ae8967103a)) (q (w 0xb401783d507e6 0x6443df8719012e 0x5540a0814f169a 0x2d0c03a8969023e) (w 0x133a4b3c87f129e 0x40c0ca466b8cd6 0x1fe41c381f092d3 0x2d143c4875b0f9e)))) (q (q (q (w 0xa620f8c9670892 0x13e44cc81e111f2 0x1eec12d81f113b6 0x25402e86cd0596) (w 0x1e243ae895d008e 0x32c4d0810b12be 0x259c2248b4507fa 0xac070894f00ea)) (q (w 0x263a065c87f032a 0xac065805f0206 0x180a065c87f032a 0x266415e81e111ca) (w 0x2d143c484f912c2 0x274a0f8c9670892 0x96c0f889db03fe 0xe9458b895d12be))) (q (q (w 0xb401783d507e6 0x2d343dd8715012e 0x259c2248b450f12 0x5040aa811f00ea) (w 0x32c0c8894f029e 0x40c37340cb90fe 0x1e26186830283e3 0x2c5a065c0cb1685)) (q (w 0xd9421e487f83de 0x1452472c57d0af6 0x16b4184451588de 0x1a1c28c45ad85be) (w 0x253e47a823a91f3 0xf4a4aec25b0525 0x784238495f864a 0x259e041823e92c3)))))) (q (q (q (q (q (w 0x263e43f802d162d 0x206a4ccc30d07a5 0x2a0c59949d383c2 0xaea211c2f90846) (w 0x15ca129c25305a2 0x11bc28b49db89be 0x12243c787689507 0xbac0688569050a)) (q (w 0x2d0e2a185270a4a 0x2d1604180910d79 0x2d1439b807f0d99 0x2d561c0850c969b) (w 0x1ad25abc5ed0481 0x7844794b598122 0x274e4e987a691e7 0x16441be8b1f08c5))) (q (q (w 0x2d6e1d28524963f 0x1c525aec13f0329 0x2d7e3dd8737024a 0x28325b0c37d06dd) (w 0x16742f14a0d8b22 0x2430e4205840a 0x225b1c82f001e 0x9243b44b658492)) (q (w 0x3c00488d696cf 0x5541664b698f86 0x2db604e819896d7 0xb1a5b4c01316d1) (w 0xefc1d64b6f8382 0x3c30b43f387e6 0xdba5b8c73f0012 0xe0419a89a30c52)))) (q (q (q (w 0x1cfc0098b7096e7 0x15ec1e2855296e3 0x149c4f986b296eb 0x2de61d383cc96ef) (w 0x2dee04d809d0399 0x2df615080cd14fd 0x2dd62778b750921 0xd261fe89e50691)) (q (w 0x4724acc9590aa5 0xd9427a403f807e 0x2e062be857b16ff 0x8bc27a4b839152) (w 0xbf41e2857f170b 0xa141634b879706 0x15464ac85509713 0x256620284070e4d))) (q (q (w 0x1efc0a8814d11a9 0x5343e180129717 0x2e3e1d28162971b 0x1ba25c8c10b0331) (w 0x149a385c70b0356 0xf843704b938d22 0xf843794b958e4a 0x136c27f4b979026)) (q (w 0x2e6e06783ce9733 0x2e763df84070e1d 0x11ca5cfc1031365 0xdb25d0c5a10cbe) (w 0xcd41b74ba3866a 0x10cc1b18468974b 0x2e9e12586c686c7 0x66a5d4c14d12d1))))) (q (q (q (q (w 0xd220cdc109013a 0x265c0cd81bf074e 0x66e109821102aa 0x225d5c10b1215) (w 0x25c4854bad8556 0x242a5d7c10b012a 0xb2a5d8c1511376 0xeb41e74bb382aa)) (q (w 0x105440a4bb585fa 0x20025dbc9590e2e 0x14c436d4bb9933a 0x2a840cb4bbb8dbe) (w 0x9e41664bbd82a2 0x2f064e88442977f 0xa141624bc388ce 0x65c59b82c8978b))) (q (q (w 0x2f1e23787ac966f 0x1b1259bcbbd166d 0x2745724bc98106 0x2f361218b889797) (w 0x15f42bd821316fd 0x299a5bfc28d1712 0x25fc1a44a678a5e 0xbe4221497f801a)) (q (w 0x2edc49f4bcf85ee 0x2f465e78466927f 0x1eb25e9c4df0e85 0xcc0874bd5957e) (w 0x13e43a14bd7879e 0xe241c5830297b3 0xe4417b83928713 0xe4e25785088723)))) (q (q (q (w 0x4725edc51f08f5 0x18c0ad40418082 0x2f7e344851a97bb 0xfb25f0c3350e71) (w 0x1c1894be3866a 0x28c25f2c3ad158e 0x1332518c58909be 0x101439c4be783fe)) (q (w 0x2fae25d830297d3 0x2494411858f1095 0x11bc43c8a2e924b 0x29b60948a6c90f3) (w 0x2dc25f6c24916e1 0xf843714bef8546 0x4060808b7c97e3 0xa2429080d104f5))) (q (q (w 0xbe417e838e96fb 0x2fd619a884497e7 0x288a5fbc6770a0d 0xf4a192c3cb064a) (w 0xaac5b84bf9864e 0x2b360ce8acc97f7 0x2eb400780130cad 0x10a5fec2ab1056)) (q (w 0xffc58d4bff864e 0xdf4434886b0cee 0x30061be87a29637 0x119a601c24d1611) (w 0xe241274c058842 0x302604887a2980f 0x302e07980f70ea1 0x1a4223ec2ed08f9))))))) (q (q (q (q (q (q (w 0x8cc34e469185da 0x168e2d180ca8d3b 0x2caa1f9c0cf07e5 0xbac4d74b2b854a) (w 0x3e607c8c0a935f 0x268a521c44f1485 0x4c3b449a38b12 0x24c62c389308ed3)) (q (w 0x2a324cfc589133d 0x11345014c0b81ee 0x1b0617586c09407 0x2982529c45114a5) (w 0x113c4474a61889a 0x30360658000911f 0x2dd2589c5911625 0x23a44fb4c0f839e))) (q (q (w 0x292649b8a4893ef 0x159a1cec2e30739 0x1c58c45678602 0x2a662c88a989633) (w 0x812598c5891661 0x73c5bf4205836e 0x304601583ce96ff 0x28b24bfc14f12fd)) (q (w 0x144e44a2d8b1a 0x27b62c389ec9393 0x2932435c59110d5 0x16345604a4d88a2) (w 0x21de24088769583 0x22e24bac48312e9 0x16244da48b98b1a 0x2c6e2248b1a936b)))) (q (q (q (w 0x28605080050145 0x12c2051c1d50ed1 0x16241bc44b18b22 0x1da62248b6086f3) (w 0x2b6a589c4491625 0x112458f4adb8b1a 0x21ae224886a963f 0x29ba3b7c44d0edd)) (q (w 0x16244ca4a6f88a2 0x2d862c68aba932b 0x1c9a58dc5911635 0x2da2609c8230342) (w 0x155c2934b698f86 0x11bc24c4c1593e6 0x20141bf86de982f 0x306e18983d29833))) (q (q (w 0xdc253fc13b14fd 0x3340ca46638cc6 0x20fc257884a983b 0x308604d8b40983f) (w 0xbf41df838f08c9 0xe043fb4c2385f2 0x2640cc4c258da2 0x30a616b8930984f)) (q (w 0x211a615c2a70e8d 0x1862616c83b095e 0x9245b2800f0026 0x3c009864a985f) (w 0x30ce4198c318012 0x30d612482a3054e 0xf3a61bc33509a1 0x31c0874c398782))))) (q (q (q (q (w 0x248619a89209877 0xb22022c32d0089 0xcb60e7893d0ee6 0x157a61ec26f16ed) (w 0x12bc5aa485f90be 0x20bc2988836987f 0x14c45b14c419066 0x3c009864b11a6)) (q (w 0xb1a621cc410012 0x3c0098c45837e 0x311e0ea80090146 0x2400780130385) (w 0x9940514c49890e 0x1b6c1c088009897 0x1c942058812989b 0xb2c031815c989f))) (q (q (w 0xf1425f4c51964e 0x3156257855e98a7 0x167a62bc3a50065 0xfea090c1230242) (w 0xd1452541238296 0x16562ca89a298b3 0xb1a317c62f09b5 0x50c1624c5b84de)) (q (w 0x317e115821898bb 0x8cc2a8c5510af5 0x318e5aa86bc98c3 0x2e042a88a290aa5) (w 0x28a2632c28d1453 0x31c30b4a2998c2 0x319e19883fc98c3 0x31a62c386a51261)))) (q (q (q (w 0x299e1f58a670ae9 0x221c43486430d42 0x31b612d829498d7 0x862637c2ab1891) (w 0x31c611784fd09aa 0x31ce03080651341 0x7c2300c6010479 0x4c37341f18212)) (q (w 0x1be400486f9001e 0x3c004865698eb 0x223a63bc82b0026 0x6fa63cc0811112) (w 0x305263dc0130012 0x1d7263ec2a71892 0x1fec009800f0012 0x1ff40f087a298ff))) (q (q (w 0x320e09287169903 0x2242642c18b111e 0x2242335c1ff0cd6 0x4943904c8791ea) (w 0x233c15d82bd03fe 0x2622644cc850b92 0x11bc406498983fe 0x1fdc19a88069917)) (q (w 0x320e0998c82991b 0x2002647c3350d3d 0x7fc3d74c918106 0x163c4944c938f3a) (w 0x163c1f089ee992b 0x325e06587bf0dda 0x3c009800911a9 0x6b40d586b89933)))))) (q (q (q (q (q (w 0x5dc02b80729937 0x4cc382407382f6 0x113c39b4c9d8252 0x49c3874c9f889a) (w 0x328e48e8a029943 0x32960d181a50da1 0x222e11e888b111d 0x1172653c00f002d)) (q (w 0x3262654c3e10b1e 0x2430c4c999032 0x32ae413800f0026 0xdba5b1c01316c5) (w 0x133a461c23d1186 0x222a656c4dd0662 0x253c2c24caf80fe 0x32ce64385849963))) (q (q (w 0x219a65ac3231099 0x28ba65bcb130122 0x9ac53e4cb98b12 0x32f61068c5a9977) (w 0x65c65fc02b0329 0x3d407e81be9983 0x331604887f69987 0x2ae19580ab0085)) (q (w 0x331e24684890ad1 0x2f9a664c1e11071 0xbd45244ccb89be 0x316a666c2ed05d6) (w 0xe044374ccf8416 0x18141f64cd18b12 0x4cc03f818a8c0b 0x335643d855e99a7)))) (q (q (q (w 0x65266bc40d0c29 0x103430d4b37966e 0xf745084cd98822 0x335e2088cd69423) (w 0x2e8266dc65d08e5 0x79a66ec5310a76 0x337e11d823d003e 0x792670c2690591)) (q (w 0x2c9422e40238046 0x12bc0f0849883cb 0x338e04c8196964b 0x1332275c35709d5) (w 0x10142304ce58cda 0x33a609e89c299cf 0x32e2675c12f0b25 0x1612676c4df19ca))) (q (q (w 0x10bc1c44add95ba 0xa62677c46b08ce 0xfb2678c0e103ae 0x29ea263c577098e) (w 0x299a53dc3950a5e 0x32e2533c8f7123a 0xe1c6734cf38b4a 0x3bc2c94ce78b12)) (q (w 0x4cc2028aee99eb 0xfaa67bc58b0896 0x8c40ba4cf9873a 0x157c4c8850899f7) (w 0x2b2e48e8aca9323 0x150267ec4071525 0xeec06945418766 0x33fe2a1857c81a7))))) (q (q (q (q (w 0x3152680c37d0ca1 0x22245294d038b1a 0x341e20389289a0b 0xa62684c1d90525) (w 0x33aa685c241030a 0x7642cd8ceb8256 0x94c68582d503be 0x17f447a8a210576)) (q (w 0x33d2129c5850b52 0x11d424c4cf581da 0x77c0ec89ca9a1b 0x1172687c1f703fa) (w 0x1d411f4d1187ba 0x166c2ea84709a27 0x145c2a0851a9a2b 0x11c429a85168a83))) (q (q (w 0x167268bc65d0392 0x9d268cc08b010a 0x11f42554d1b81a2 0x4cc5334d1d89f2) (w 0x23ae09988eb080a 0x33b215dc1ff0575 0xffc4f74d1f88de 0x99e1338a7c9a43)) (q (w 0x64c08f89ad0581 0x224411d807503ae 0x64e47a85a903fe 0x262a11dc091111d) (w 0xe2c46f498b866a 0x348e23589ad88ce 0x98a300c1ff0c01 0x1014409495192a2)))) (q (q (q (w 0x219c2314d259096 0x2bc61088af090cf 0x4e62cc85c30271 0x25460dc80bb12a1) (w 0x1b321a5c34b0605 0x1fd2693c38706fa 0x117c231840506fe 0x3026604872e9a53)) (q (w 0x31ea695c0910319 0x57263dc1d5001e 0x1462696c013001e 0x24dc4174d2f92f2) (w 0x2d8e4178b629a63 0x28de1be8a371625 0x34ce36f84050d9d 0xb325f4cbe90e91))) (q (q (w 0xf4269ac0a318f6 0x202432343d18626 0x104c207861a9a6f 0x1f4c3b787e4881f) (w 0x1744596441385c6 0x34ee09988dc9a73 0x157269ec251143d 0x1b622aec4850902)) (q (w 0x8343074d3f866a 0x24741a683ec9a83 0x350e2018a171252 0x5726a2c375015d) (w 0x329a0aec005000e 0x592653c0090026 0x1e726a3c005000e 0x3640bb4d498266)))))))) (q (q (q (q (q (q (q (w 0x5240a2875c9a97 0x256e4ad8842828b 0x2352078c5b901e1 0x14322dcc1470286) (w 0x96c50f4d4d90ee 0x16642e181369a9f 0xdec68840bd817a 0xfb41cc83ea826f)) (q (w 0x170e1e3811c8733 0x1ffa688c26b0591 0x4c3104d5189be 0x28ea6a9c00f0012) (w 0x101c5014a3b83fe 0x4c419c83ee9407 0x234646885708673 0x305a6aac22b18f5))) (q (q (w 0x34e43224d5783c2 0x280e50181a11a73 0x293619a81271499 0x1f1c3a18cd30db1) (w 0x1cdc66986cc9ab3 0x2440d08c8499a7 0x1ef43fa87390e2e 0x1f1462a87ca9ab7)) (q (w 0x101c4648b2c9abb 0x6840d386ba9abf 0x358e0e78b809ac3 0x212c3928b291025) (w 0x356a594c7cb1086 0x304c3a44b2d965a 0x309404189949827 0x1b426b2c7f70da2)))) (q (q (q (w 0x34e45304d6799a2 0x358459786bc94c3 0x1eec0488730965f 0x1cc44ca87489a73) (w 0x35a64448c849ac3 0x1c3a6b5c1a11409 0x35b66428b2d965a 0x35be39b81a70d99)) (q (w 0x1aea6b8c19f0e31 0x203a6b9c6c7024a 0x8ec3714d599ab2 0x35d637886f30dda) (w 0x35de12682a31865 0x4c00780090ec1 0x35ee1268c749af3 0x35f60d381a50d72))) (q (q (w 0x35fe0d281a10dc1 0x35fc37181ab0e09 0x1bc41f088029b03 0x36161be88729b07) (w 0x1f2a6bcc80b1af1 0x35d411d8d8787c2 0x1ae26bacb971b06 0x360c1bf86dd07c2)) (q (w 0x18926c4c45f08c2 0xb1a312c5d10b66 0x362e4808c4b18f6 0x1aea6c6c6d5194d) (w 0x326e64d86e1035e 0x363e63a81ab1aa5 0x364638183e11095 0x2cb63988d391659))))) (q (q (q (q (w 0x1c926c3cd870dd9 0x101460c4d93882a 0x364260cc46308be 0x212a6cacd89080a) (w 0x365460c4d939b26 0x11841be8d829833 0x21c64388d9588be 0x365e0d381af0dc5)) (q (w 0x365c35e81a50d71 0x1fd404186ce9b33 0x20126cec23f1b37 0x6ac38a4d9f9aa2) (w 0x10143814da18de2 0x368e69981af0de6 0x1c726d2c9ed16c5 0x363e6c78c750356))) (q (q (w 0x15de4028d510aed 0x18f60c5863d17c5 0x5d40bc83c701b9 0x369e1268d26878f) (w 0x219e5a68d2710cd 0x23726d4c0a31225 0x31ea6d5cb5916be 0x36b662582c70546)) (q (w 0xffc0c488651b29 0xf52432c3f5023e 0x21941fe44a98952 0x36be17c8a2290cb) (w 0x135c35983c507e9 0xfd26d8cb770a52 0xa744ef4db389ae 0x36c61d28db11b6b)))) (q (q (q (w 0x36de5bb84a51099 0x1aca6dcc29d079d 0xf144fb4dbb9b5e 0x36c26dec6b305fa) (w 0x36d42944db1854e 0xa9c1d28db11b7a 0x1fc1c389949b63 0x2cb44fd8d5a9b6b)) (q (w 0x24fc6ca86590ba2 0x3706036817a9b7f 0x2bba6dfc4531b7d 0xffc6d38175023e) (w 0x3846df806d1b82 0x2bbe11b88f10386 0x18ec6b6874d1ab5 0x365432c864d0ba2))) (q (q (w 0x1d36229893f1b7e 0x31f4577810d1639 0x2bbe15180dd16ee 0x31fc6198d01104d) (w 0xd941a14b1d8146 0x1b4107817b0876 0xd1c26d420f88a6 0x8b61168071046a)) (q (w 0x2c74107816502ea 0x3743a68aef0a46 0xe541d483a10546 0x36c415384f90222) (w 0x36e4294420f834a 0xa9c666820f1b76 0x2e5c694420f89f2 0x362460c8d33102a)))))) (q (q (q (q (q (w 0x19345098b28846b 0x24fc2e48855119e 0x4cc466434388a6 0xd0c6ba8b2d1ab6) (w 0x6940888453127e 0x4cc1f088cc8687 0x934433474d880a 0x365432c85d11aea)) (q (w 0x72c036817b07fe 0x129c15080e1021a 0x3746668b7718fa 0x1d346194a138546) (w 0x6946bc877f16d2 0x257e4af84aa8e9b 0x1c403683030d82 0x47c67d407183a2))) (q (q (w 0x19642e88b4d0316 0x9340bd83ff1b2a 0xa6c14e874d00e2 0xa8c06e8a130a46) (w 0xe841d48ccd0222 0x69415383950686 0x83c27f8db1041e 0x28c63e4071846e)) (q (w 0x296c5bb43438546 0x1b0603882a71b72 0x1b0433a8daf1491 0x83c1538ccd00e2) (w 0xf641ef839c80e3 0x28ec1f5845f017e 0xd34467891d0c9a 0x1a7c67b85c910aa)))) (q (q (q (w 0x4cc20281a513f6 0x1f340998814841f 0x210c6da86dc8d3f 0x361c6c883e10d83) (w 0x32f41518c7c8e9b 0x70a52dc26f1427 0xb240638aef821a 0x2ca660a8c49199e)) (q (w 0x9bc52d832d054e 0x30f42538674965b 0x2cb460cc685054e 0x4145774a5b94b6) (w 0x8dc52d807095df 0x6945a686b480e3 0x1dfc6d28c3294b7 0x360a63ec24d165b))) (q (q (w 0x31f40d2811116b2 0x38403882a314b6 0x4443a64a5b854e 0x20cc1268c308e9b) (w 0x1b6a618cc7d07c2 0x1fd263ec80106fe 0x2cb2667c7bb19a6 0xf3a596cc3307c2)) (q (w 0x296c58b82a101a2 0x24458f4cd380e2 0x13e44d481ee963f 0x26a652d823719a6) (w 0x212a52dc2a31861 0x2eea360c7cb0d82 0x1b0443989eb070e 0x1c40d282a70e9a))))) (q (q (q (q (w 0x7fc42246c19352 0x296c360474d8f9a 0x347a360c071054e 0x211c41e884312b6) (w 0xc5418549a99096 0xfec39286231602 0x204c08f812515d6 0x8ec0c5837101ce)) (q (w 0x19342e88919031a 0x2c7c23183310cb2 0x1fb40d2809106fa 0x242a185c7791066) (w 0x200a311cb1703d6 0x21fa185c7cb0616 0xf4c3bb8b17006a 0x30c65ac88028eef))) (q (q (w 0x219a196c2650659 0x69415380e114b6 0x2afc4854cd380e2 0xb2c136820b19ef) (w 0x62c680c11f0592 0x349c23186590ba2 0xa8c596824d169a 0x1c436082a719a6)) (q (w 0x361463f46c1834a 0x21d45dd8694965b 0xa9c52d46958dba 0x21d4220869490eb) (w 0x221c43488bb0d26 0x69436082a710e6 0x144308407180e2 0xc141b98371069a)))) (q (q (q (w 0x38c073818b07a6 0x360c618809101c2 0x4441ef83d9034a 0xf8441887790fda) (w 0xa9c44385a70c62 0x24478407180e2 0x12b443646958146 0xc2e3f7830a8d83)) (q (w 0x2d1c43ac24d1891 0x21d643a886694b7 0x24469c81330fe9 0xa7a618c18d0312) (w 0x14bc1e48565095a 0x8dc43a857d0a5a 0x117c1ff85cb10ba 0x38461888550c9a))) (q (q (w 0x38414e886714b6 0x2e9466745658546 0x174448c8d9d1ab2 0x19346938b4d11ea) (w 0xffc22f824d0cb2 0x149c246800f11c2 0x75c0f584a7037a 0xe9448784f90542)) (q (w 0x219e1e783a90546 0xd94181830d12bd 0x2e040e8857d0af6 0x219c14d852316fa) (w 0x159448783cf0742 0x123c27c82a70616 0x2e0214dc071034a 0x135c432447988f2))))))) (q (q (q (q (q (q (w 0x15fa2b2c3a5168e 0xcbc276486789a6 0x14b44f982eb0792 0xffc1ba88ed10ce) (w 0x46422f84630072 0x172c42a85bd0c9a 0x8dc27f85651862 0x12f407081a50222)) (q (w 0xa6c03882a7053a 0xcbe4448c308073 0x23c400280350061 0xc611b890f0542) (w 0xc458e8b7d0f1d 0x8dc27f82a30072 0x69414d82a700e2 0x23f2018c039079e))) (q (q (w 0x164c1d0830d0696 0x38c07383cf07a6 0x72c35a804701c2 0x30cc54b853d0122) (w 0x1fb43bc88311b06 0xa8c15388330fde 0xf7c1ec81a50222 0x13bc557403587c2)) (q (w 0xa9c6c18c33196e 0x38411b84ff0546 0xc144918d748073 0x277c1e9809106fa) (w 0xd401c82a71b06 0x694088803107c2 0x1b0414f403180e2 0x2cca01ac2370792)))) (q (q (q (w 0x2c7c3fd875d00c6 0xcc417483cb061a 0x13e423e803510ca 0x38424781110616) (w 0x414153832f034a 0xc403881a5021a 0xefc2c0403581c2 0x2ed41d681cf09ea)) (q (w 0xe60688b7d04f6 0xe7c2a98d210af9 0x22841504047879e 0x11c1e784f90072) (w 0xc40d282a3054e 0x35d201ac03500e2 0x360c0488b971242 0x13cc1e089f68073))) (q (q (w 0x11e2be857f0aa6 0x109c65b830d1511 0xdf401c804707fe 0x360c41987ef1086) (w 0x44415182a71866 0xd41f084f9034a 0x13fa01ac03100e2 0xa8c1538b2d16ea)) (q (w 0x18c452a4039846e 0x2d641be888701c2 0xe41538d830122 0xc403881a50222) (w 0x2e743de4031806a 0xe661c8552806b 0x7ac0de87dd079d 0x38404886850fa2))))) (q (q (q (q (w 0x19642e881890316 0x31c42bf83ff08be 0x9bc1648061023e 0x99c63d41bd98b6) (w 0x240427f8cbd09b2 0x2a5c325426798b6 0x6f451c83e10a7a 0x69411b826718e2)) (q (w 0x316c13782c900c2 0x28a20dec0710062 0x8dc27c832d054e 0x13fc6078dac84f7) (w 0x9ec1538901046e 0xa6e151869484f7 0x6f4038827b0061 0xc46c287368063))) (q (q (w 0x21a42b68bf680e3 0xdf42578a2d10d6 0x9ee1268b70837b 0x365c35e80310546) (w 0x1c6018811100e2 0xc403883e11855 0x1b541548ca68063 0x8cc1274071834e)) (q (w 0xc2e6a6850a8223 0x25ba197c67d16a9 0xd14568434b895e 0xf2633b850c8783) (w 0x1b7c36c84df0725 0x20e429889da897b 0x173a276c83f1076 0x27ec38b44f3824a)))) (q (q (q (w 0x137c3574565940a 0x1bc41bf83708adb 0x18c407083d3060a 0x1ae403f88870d6a) (w 0xa8c63a824d0062 0xa8c6bd45bd8062 0xc42de81a70d72 0x173e451823c8b7b)) (q (w 0x16f2360c71d1aa5 0xa9437145bd854a 0x58a018c0310b7a 0x42c0ca45bd800a) (w 0x85e4be82168fdb 0x2cf2432c5a51345 0x2544ec4867812a 0x22865d78b9090eb))) (q (q (w 0x228e4f7886b1b41 0x23c60188a7f1755 0x27323f6c13d0fd9 0xc43f688f1020e) (w 0x1c844c58714820f 0x325c3e547ed8e2e 0xa842538b7691e3 0x248629184aa894f)) (q (w 0x2852491c05b013d 0x16c4918007171e 0x8dc08581950332 0x4024afc1070062) (w 0x30420f7c00703de 0x58c485897d874a 0x42c0ca819900b6 0x8dc083895f03de)))))) (q (q (q (q (q (w 0x14f445041078062 0x652083c031020e 0x29fc0858623027a 0x654491819892bf) (w 0x2c644ecc10b1317 0x41c018823713b7 0x7bc4c7819893e7 0x8dc4f9898f8216)) (q (w 0x2282083c1070062 0x26cc45049f394fe 0x41e01881070216 0x2aa52acc910db5) (w 0x3ec0f84027804e 0x7c64138c2e8157 0x33f252dc44d1745 0x112c6b54aaf888e))) (q (q (w 0xce622783388897 0x2842132c2650591 0x162c303444f8892 0xe4e2c683928c0f) (w 0x4da508c44719cd 0x16341a541378b1e 0x1aae17d86aa8697 0x33722f0c1b70bc1)) (q (w 0x120c2754ad18376 0x2c760dc8d0e89d7 0x293258fc7d31a6d 0x265c45a4a4d833e) (w 0x2cb62248cb6916b 0x2d620dcc1b91395 0x111c6af49cb88a2 0x2d662288d04967b)))) (q (q (q (w 0x792312c1a30c49 0x161c18541e58b1e 0x111e22388ea8617 0x4da227c58f089d) (w 0x11345f141378892 0x23ae2428ad08893 0x21ba51bc591146d 0x68459e486f8b12)) (q (w 0xe66226839895a3 0x111a226c44d18f1 0xdfc1b744478b16 0x6545d88198967b) (w 0x42c0838b759752 0x8bc63d40318062 0x1eec0418b3c820f 0x134c33a4b3d8d8e))) (q (q (w 0x1b3c1a58812973b 0x2ebc1274ba3901a 0xa8c2a88ba90466 0x263c5cd8622974b) (w 0x6540cc805b174a 0x4442bd46238216 0x304401682a10a42 0x66402d8baf1216)) (q (w 0x1a3c016c10b032a 0x2072150c10b0c46 0x5a42b9462389be 0xb225cdc4df15b6) (w 0x9c45ee4ba58296 0x9c629683f907ea 0x2ebe35e8b550e6d 0xe4a5d8c2eb0a49))))) (q (q (q (q (w 0x235233ec4df0cfa 0x238c4484bb599d2 0x21244208cb917c7 0x165456d4bf78f92) (w 0x30ae09487268b2b 0x702507c0e1141d 0xb2c1638b27028e 0x9b61368c5c985f)) (q (w 0x30e643689ed183d 0x317637e81a30db1 0x1ce436781a30de5 0x31e60d186ba98e3) (w 0x1c9a504ca090dc5 0x31e2648c749033a 0xb1a63cca09033a 0x28a427781071896))) (q (q (w 0x177a083c9010aa2 0x133c66f834d05ca 0x137c0ff89a31996 0x12bc25b85390bbf) (w 0x27ac2ae8c1f0972 0x21a4349867710da 0x28bc4718a17131a 0x312e26f83928abb)) (q (w 0x227444d847f1741 0x1bc25d0c4df1996 0x325e35c86fb187e 0x2cc2653c3811329) (w 0x105c30a4b318252 0x362a20bcab50392 0x32de1518c5b0456 0x32f64368c391859)))) (q (q (q (w 0x13b641f82d709d9 0x2cbc3688d710e75 0x208c33e881c99a7 0x143233ec81b1042) (w 0x337e2578cdd94ba 0x157a673ca5d10dd 0x20aa67ec67b10ba 0xc0c62088370ada)) (q (w 0x108457d8ac705ce 0x11ac23383ff085e 0x942d64d0593a2 0x67438c45ad8932) (w 0x2dd60858b749a1f 0x208c298885919a9 0x2eba66ac81f1042 0x2ebe3a38741095e))) (q (q (w 0x19dc64b81131979 0x68c36e4c9790d2 0x62c0c78c970e02 0x93c57b811f175e) (w 0x169c4348677169a 0x3c5034baf910e 0x209c0fa84db1446 0x12bc11e84f70716)) (q (w 0x157c04889d108d6 0x7546218c7f16e2 0x238c5d78d77049a 0x11ec4348a2f0d26) (w 0x13fc5ba8cd50546 0x33f45aa4a078062 0x281e503800096eb 0x9bc33a832d1829)))))))))) (q (q (q (q (q (w 0x281e503826f1426 0x31da509c4af16e9 0x2dd612481f11896 0x310c2af84af1955) (w 0x2a261828a88975f 0x1a4c5038249175d 0x281c61a82a310d2 0x281c27d8675187a)) (q (w 0x33cc5ba4a07854a 0x1c7a47dc23711f6 0x341466f87c509da 0x19f443486770d42) (w 0x281c47d80010062 0x30d44d444ed8546 0x208a276ca0709da 0xdd423586238c46))) (q (q (w 0x19dc25783930a1a 0x7142ef439390d2 0x15745d083e307b6 0x20fc3e288390df6) (w 0x26341c9876d104a 0x285c47a86770d42 0x4018858510d2 0x143c503828f11f6)) (q (w 0x71615282a309da 0x256c66584931961 0x30cc12485090002 0x32e42d2866d0546) (w 0x212c42184df0f96 0x1fc5c887468727 0xe4c41e449380ea 0x11aa0e2ca07038a)))) (q (q (q (w 0x21ec6ae4393871e 0x31a2276c7c90a62 0x2aec41d871f05ae 0x11ac233837507fe) (w 0x32e42d2803119aa 0x2276ca0709da 0x714276855d89f6 0x364466e882289db)) (q (w 0x21244348c390cee 0x13b615284ed183e 0x168432e81db1a19 0x76e29d861b0c2a) (w 0x1efc434867719bd 0x76c2af45df8f8a 0x1694332869306f2 0x32e443483e307b6))) (q (q (w 0x1f5c3b1894b043e 0x326437a88590fee 0x105a0edc81b102e 0x12dc29c853b12ea) (w 0x1a8443689eb0972 0x14ec185437990d2 0x119c1ba83ff0aea 0x87c1bc83db08d6)) (q (w 0x1c7c65586fb05ae 0x337c3b687e1104a 0x32e443485a50d42 0x105e1d08a2286f3) (w 0x14e65e88cb508d5 0x76a2bac3a51445 0xa8c26185df06f2 0x4018850f054a))))) (q (q (q (q (w 0x281c0e284ed09f6 0x177e128872a86f3 0x14e42ba84171785 0x333401883791046) (w 0x71427684fb0002 0x105e1268b6886f3 0xf84276c24918e9 0x19f60188001197a)) (q (w 0x2bec56382e70605 0x2ebc210842f03a2 0x1a4c4e8846b08ce 0xde433e886919aa) (w 0x337a33ec2a50546 0x262a3b6ccb90b4a 0x21b608581991376 0x62c1e58acb0b91))) (q (q (w 0x108408f8323101a 0x119c1e3830307fe 0x209c29e89d108d6 0x21b43a081a31402) (w 0x93436b82310106 0x1db437d87fd1956 0xa941518001199a 0x3844ef476d89f6)) (q (w 0xa943b681da90f7 0x143c1bc84c30546 0x19f427d80010062 0x18942b141db838a) (w 0x19ec436885d0e92 0xe040418b550d06 0xd0c381824d0dbe 0x20dc60f8805054a)))) (q (q (q (w 0x19f427d800103b6 0x6740c541db838a 0x263c3a381250122 0x13ec00082a50e02) (w 0x17440e287251006 0x76c50387cb0b0a 0x1896602881286f3 0x208403f81a3111e)) (q (w 0x44c780310e8e 0x1c0412682490dba 0xde415182a51866 0x281c3e585850ba2) (w 0x293c0b1437983b6 0x42c0f7867b832a 0x233c2ef8a668cfb 0x1d1c0ce823b0b92))) (q (w 0x313c40981290cfa 0x14e415285750e02 0x1f2c3f7872505ae 0xc441088031096) (w 0x7141bc84fb0002 0x2efc1db140e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,11677712430),(1,14794586003383372562438),(4,125356406571143),(7,125356406571147),(9,125356406571155),(11,657604719695413264),(17,10847144907794660253719),(19,14026924169),(22,9335146976623476334738),(24,824229107063308335),(25,1720455),(26,8265123232005697019962),(28,1117027414004105366),(31,905307647808536711),(32,905307647808536721),(34,128103306305670),(35,626472622208496621056993689773),(41,129660024460957366941220875),(56,6346369091270420471839),(57,8117486221324723585168),(80,95668115996815),(81,125356406628524),(85,87421308977176),(94,1683603422718953213516427619811334),(96,121508115734677),(101,1835103),(105,10183021592041931055122),(120,14462490561363849658374),(124,716156463526002742),(128,100616455315603),(131,9335169527058078818484),(136,15906226320),(144,123615100178952994481725446),(145,990912328102273181),(155,12987052816778924777545),(156,1825580289944514897476308764278790),(162,986374640459890766),(174,981871590655615111),(175,981886983952629915),(176,878304192523108507),(192,1058466873409224843),(201,130872972197769397162958895),(205,986391134476787871),(217,80273610948643),(220,2028404386284037923462673126735878),(222,316950433453496297467838922831),(223,873792345753075846),(224,873796743799586950),(225,124804368777350),(226,76171477274750966867951710),(228,14905419600110310195234),(229,873793445264703622),(230,873797843311214726),(234,13087703212),(237,76171477256710726144172126),(242,63145469517485573163278127267844948048),(243,10847144912192706764806),(246,100067236438150),(247,1035928531287400595),(248,126455918223462),(256,2170465435547780508135207559380998),(258,163425616307353245215308726278),(259,10994736874783114616842),(263,11693407050408671278448536379123954359634059534358),(266,129205166907531),(267,837765199746654367),(268,1053937981860438154),(269,1053944578930204810),(270,1053944579064422538),(278,71032730812560617791135882),(282,58491143595840570179890746128945889312),(285,86441553765684210439553055),(290,12215181455),(297,1427417850506677007530128195947216313386287135),(303,63145348290971402350547985950191345693),(304,11289920813158069854226),(305,11289920815357093109778),(306,102816619602074),(307,9335147002462872199342),(310,842273747042017427),(312,4929185149084113603470514470502556),(314,837769598330101906),(315,1089973376620331187),(316,1089971177462849682),(317,98966650888222),(333,8486529195238426509462),(335,1044962122311188654),(336,1139547057448927391),(349,11585037196439035723823),(375,14794739153262386675778),(388,1468216364308684806),(389,911161652310393251678770331682),(393,126457260597382),(399,10671595667),(402,128108541395138),(406,1053945129424298158),(407,576517933216948241),(412,12765628834200420605963),(413,12175256455500821782538),(414,12175328519691929477130),(417,1135040712062460076),(419,119860459298954),(420,1053962723422060682),(421,1657391190238830609),(433,123708816728212),(444,76171477310779763886915678),(452,8412728724089973784721),(456,15034097808),(457,123708749971600),(460,57491443542417847953778846112267059206),(461,1522266157712302098),(462,34458075586179676921987090),(465,14295441555),(469,1094495670428213395),(470,1089990970819895442),(475,4237315833064303522959802078134545244209348674),(480,1094503916765421707),(483,6641535016349532831884),(484,226507986108496),(488,1035943376439132294),(505,133055739748507),(519,123314123386407213708361757),(521,8634058081589755764803),(523,102266662166586),(529,9335079442422892609690),(531,9335079443522806939842),(543,1135030266232520860),(544,12986944728738331623441),(547,8458542304514273450104985848602655),(548,12765628834750780792858),(549,10551974491763392094230),(550,38688983890906357032017937),(551,12987052816778052313120),(568,194620672491619),(569,194621209362531),(570,194621209395299),(572,16980541674),(573,16242229475),(574,16242262243),(584,139103993299117),(585,9150409285265598324751),(590,13208332681418425950255),(595,76171477315283913270509718),(596,127007687237782),(600,1657384043413250121),(602,13208413748962376736809),(606,911200039874400419183038619664),(607,76171514204267914326606024),(608,16644907208),(610,139104932823221),(611,517286689427102108695301729244003095109658),(612,1228871),(626,114852675792886373519163437),(629,307042076882487431396084695084),(630,98967791796248),(633,38689094481283963267817486),(634,130307833036972),(635,138554371571884),(650,13651113095330943262802),(665,13872528070710057959509),(668,1135040711861280924),(670,16308953235),(671,2515308503280075497729613917339700),(672,921139219441970303187357696050),(680,1139547061408858292),(681,1117027414004367540),(682,1103514961828012178),(683,1135043461982617780),(686,15771353134),(690,708167594684214036332414230550),(691,139104932905173),(694,4722929496601922355292),(698,1094501167986704578),(699,114857251076315608934629436),(700,1139547611231781084),(706,28992077918),(713,14351864145614343323654),(714,4612231017211399733328),(715,14499438098204019736582),(716,14647012050793696149510),(717,14315123789751604543522),(718,14942159955973048975366),(719,15089733908562725388294),(720,15089887040847405711394),(721,1302623),(722,3481969),(723,3514655),(724,3547451),(725,779209057533853835),(726,59485062437019639940388342522091995207),(727,3350797),(729,3547409),(732,8264983604474263158880),(734,8043618171440365453447),(735,3514649),(736,3547417),(737,995412625906122888),(739,157788509372496),(743,28411490944055492919640078),(744,3547423),(746,3187043),(747,3187015),(748,96217939001483),(749,3186983),(751,76171477256710728023277662),(752,247605539200129040543652315146),(754,3350827),(755,779210157246808203),(757,166579703005206),(758,20335034462),(760,4722834901214511284238),(761,3186995),(763,4243016879570600280086),(764,576512433041326102),(766,3547447),(767,3121467),(768,3947873480190233624590),(770,232760536037143348928926007322),(771,14020088509751603503133),(774,80273610948709),(775,1089973926376145066),(776,2028448957264014187361744988487686),(777,3318087),(778,14942313105852063088706),(779,711649014735487006),(780,1035908187906162790),(781,15052993570294320398402),(782,1089951383434608754),(784,702641815480746012),(785,1135035763991093344),(786,1117016413183082586),(788,3023183),(791,1090000867967975594),(792,3514703),(794,3187027),(797,3383643),(798,2170450588126765901213887908495374),(799,3039579),(801,3514715),(803,2515266406971510306941989988876316),(805,1116972981198831736),(808,36573806509522562972909593),(810,3023201),(811,1053922586415644778),(813,125903880405126),(816,3383655),(817,13245185627274198171662),(818,3481959),(820,3383659),(821,3984978645767281827854),(822,3481963),(825,1360143716006092842),(826,15705358563),(828,13651153631026661179442),(829,8043618173089700036754),(831,24181431293125797785845777),(832,1099011914909311159),(834,1094477526070509718),(835,3416435),(836,3449203),(839,16308682899),(840,1859759),(842,69521647167396488634794134),(843,136355885244595),(846,15906717905),(847,9298140900131283918875),(849,4722929496601989464124),(850,25569525854),(853,1135044011537080521),(854,1843293),(855,4722929496601989464156),(856,28186771550),(857,138555110105300),(858,4722789838828884639758),(859,4612122917624390877215),(864,98967590502428),(865,4722888963654916227154),(883,684627416971264024),(900,2842959),(901,6420169582762187407393),(917,11585118278274758623261),(933,15101141191),(934,9298212957725321977899),(936,819735405792378934),(938,1116992774824198288),(939,102266595106962),(940,14094327955),(942,80273610948686),(944,981864992377716826),(946,123157382692910),(948,1504255607157899278),(949,23287824478),(951,4722848418613416312911),(953,1053937981860438171),(955,73148498539320759702372502),(957,65893357053015609914392722),(959,138550546104444),(961,921139219441970303187357958226),(963,16980476085),(964,8523422699330777702594),(967,139104597401773),(969,136905573933257),(970,102814673199251),(973,1090000867967713355),(1006,14161502355),(1014,896339318646545811890508259356),(1062,16309248198),(1063,13429788191944845393964),(1064,1504255607157899334),(1065,196819561537571),(1066,3383583),(1067,2548015),(1068,1117019166458323040),(1069,9150621011629736509529),(1070,3449209),(1071,4722911482203480064080),(1072,3383599),(1073,8486484160886587252763),(1074,233654610387024),(1075,120407194738827),(1076,27717009502),(1077,53332488683599),(1078,100616992186512),(1079,68726658154576),(1080,74959009202819501461831712),(1081,4722803383716452892704),(1082,111611101716619),(1083,309521583849251543470790049826),(1084,38689869460746878073749542),(1085,16309248023),(1086,133605428519114),(1087,599232499111764944048062873734),(1088,133605830647955),(1089,1360189894957424654),(1090,3023151),(1091,28723642462),(1092,19261292638),(1093,27505239323725785829990414),(1094,13288808583),(1095,10551947470165694996494),(1096,1360145915297783822),(1097,91280762353413126405472270),(1098,8965991420966902775942),(1099,100615985512590),(1100,102266796662930),(1101,14020088512500382261301),(1102,202318260568105),(1103,14027399318),(1104,100615985447057),(1105,47153715351683030443589720),(1106,10551974489564368805902),(1107,1720343),(1108,139104596893867),(1109,16980386011),(1110,1139547611231568050),(1111,139100771680409),(1112,10671571097),(1113,10671562894),(1114,8412701696994047139994),(1115,76168193357941247314985006),(1116,226507516346456),(1117,3514721),(1118,3481935),(1119,93693927983656080322551830),(1120,15369183352),(1121,28412708595820634780811278),(1122,3449143),(1123,231450888945686),(1124,86745150360733360006496288),(1125,707150362641645626),(1126,316941969902793790644325449754),(1127,3416379),(1128,12802616916633994494044),(1129,1134987379708313724),(1130,1008886590141939808),(1131,837749804301860922),(1132,6862904954082770862138),(1133,129205166882955),(1134,4722789838828884672534),(1135,9335079445721964413122),(1136,16980345005),(1137,3481903),(1138,9335151502766045298844),(1139,64080595611984007657504902),(1140,14765744323),(1141,37783396502000237560561704),(1142,16980418780),(1143,2547999),(1144,74961665795205130460020768),(1145,4722830405312002252814),(1146,3547439),(1147,3416445),(1148,1878064824006098994),(1150,14315123807345938333762),(1151,102815881175164),(1152,2072805),(1153,87421510426771),(1154,102815008759955),(1155,16309330098),(1156,14698070163),(1157,824241204979908742),(1158,842260551895662682),(1159,1597590),(1160,15101239446),(1161,1139547611231699122),(1162,8301953677456122576942),(1163,14698143891),(1164,3383631),(1165,2892111),(1166,3416411),(1167,139104933011688),(1168,73450803871286449283686566),(1169,783711556978466950),(1170,138555109933185),(1171,16644833409),(1172,4722803383716721328160),(1173,95668115595310),(1174,1612355193964904486),(1175,136350046027871),(1176,14020088512500852293692),(1177,8633787858466026315806),(1178,8929278060856559296542),(1179,16309330130),(1180,28411490926041094410125326),(1181,8486340030308973068315),(1182,102816619602090),(1183,1135030266030686301),(1184,16913375441),(1185,94905289007684416478355482),(1186,136351657074840),(1187,3383667),(1188,8486484158686758821927),(1189,576527279669887064),(1190,12550840474),(1191,238047421874214),(1192,282270278373146871828672757766),(1193,2028404384168011861222355525255174),(1194,1693419988130209817),(1195,9298275992726473170974),(1196,1134992874514653275),(1198,1396179110363324454),(1199,8929264565456209174685),(1200,13060772240176380764199),(1201,1396172513025056790),(1202,14094090311),(1203,1360130521329614865),(1204,10671571091),(1205,8264857500385557954656),(1206,202863049752590),(1207,1657395038596636689),(1208,8265136760399987286172),(1209,1666466560019808306),(1210,309521584144417456451582492706),(1211,8264979077780931534899),(1212,16980344949),(1213,13651108582383788974135),(1214,133605360787591),(1215,128657558593683),(1216,115462009725075),(1217,139102986346675),(1218,8264789916147932979215),(1219,16979501149),(1220,32644945066126123295170586),(1222,3416427),(1223,8929260061856581927071),(1224,13873609007189266997352),(1225,16980344941),(1226,4612167947571941466126),(1227,14698438810),(1228,15503794326),(1229,104576031423286146071412815),(1230,1134973634403524686),(1231,1711436585058926652),(1232,133605361270938),(1233,202318528995408),(1234,3449191),(1235,8412728729038447247554),(1237,120407194755214),(1238,9335079445721159057553),(1239,1026942225236975816),(1240,116009148268691),(1241,10671538323),(1242,13024522781072883941456),(1243,1121530463070748872),(1244,1914089222441615402),(1246,195),(1247,14832804038),(1248,981864992377716831),(1249,87421510361227),(1250,1135044011537268948),(1251,12148129936),(1252,62871522033746114272919691),(1253,4722722293080878473238),(1254,10671538311),(1255,1302663),(1256,1843405),(1257,8486511180284925698087),(1258,10671513742),(1259,8966176068551893532811),(1260,824254399991906438),(1261,73148535320217266565669008),(1262,133603213631642),(1263,16309248150),(1264,133605831188693),(1265,6715398548333900587023),(1266,120410617782426),(1267,1094498968359362743),(1268,133605764063437),(1269,576527280542302296),(1270,563016481593081944),(1271,4722803383716721393696),(1272,4722789871818260496410),(1273,100615985537169),(1274,2028466290842674116885172300431366),(1275,1053963273782313164),(1276,28411786127989469291421710),(1277,10551947470165694996502),(1278,1630371791766306890),(1279,7674741834561635860620),(1280,15101239453),(1281,32342344752912628957028366),(1282,86441664356061815668711446),(1283,76171477256712928858472542),(1284,5829873772406635765784),(1285,120407194837134),(1286,1657384043480358991),(1287,10670530583),(1288,12987070831177366765585),(1289,4722911482203144314897),(1290,127007687368839),(1291,27918336094),(1292,38690238350587407785787421),(1293,15200693646216236204092),(1294,12802463742563576889358),(1295,4722789854223926706202),(1296,4722789853673566847002),(1297,126457931694274),(1298,15200693644017212915800),(1299,12323100659803476328527),(1300,1139547061408841908),(1301,1950088878576943126),(1302,544999333499224152),(1303,28455207006),(1304,563008784273490000),(1305,15906644173),(1306,1612355193965133894),(1307,468427693735141408),(1308,139104933011692),(1309,94904624852840169098043423),(1310,100951172696073788021407823),(1311,10671562835),(1312,1058469622188753101),(1313,12765561280205473407007),(1314,38689094629935189986861085),(1315,109416789780675346681192522),(1316,9298276039463033012434),(1317,986403780672577675),(1318,3948013102772724670481),(1319,10671538315),(1320,38689094571355955815170065),(1321,10551893412126692425745),(1322,1089950282311655439),(1323,10671472667),(1324,10670530575),(1325,12322906976431257542726),(1326,1843281),(1327,316950432973840415854866948125),(1328,309517351944682983435171766286),(1329,9150625516332097519782),(1330,16309076115),(1331,69290938346567771454956415572857290778),(1332,139102986576077),(1333,65893320141506466781773968),(1334,38689094629935189449990173),(1335,2914918847062709837841),(1336,120960977158227),(1337,1612371136950886498),(1338,8965991420965225054342),(1339,1035949424625909954),(1340,84122572841096),(1341,4969712802281476021418593589100570),(1342,1139544311555596466),(1343,100615985537171),(1344,202326045360208),(1345,13651113095330943262770),(1346,5571493222691782254618),(1347,1630361895557636173),(1348,581655),(1349,1666466560019808338),(1350,87421241925767),(1351,1035948325114282178),(1352,139103322202320),(1353,104575551798932480008347677),(1354,139104530170037),(1355,15503646855),(1356,13577366647034503503951),(1357,1062978719843696715),(1358,1228883),(1359,601707171482019217629267410998),(1360,102814673133707),(1361,576527279669887056),(1362,15503868105),(1363,1765467133854670854),(1364,680007),(1365,124825169966949710556684362),(1366,139104530170069),(1367,12765583798204147130397),(1368,827042477460491789297842208840),(1369,6715331001493094449206),(1370,114852675792881974466011165),(1371,14094164121),(1372,9335079443521531822237),(1373,1657395039737536592),(1374,13577380165529899901007),(1375,15503376519),(1376,202318260338729),(1377,113652087915106609327325283),(1378,14020102025498824892508),(1379,133055538430150),(1380,133056410894537),(1382,86441664338046867269173273),(1383,120957890175124),(1384,38689205305889981880049678),(1385,13490110599),(1386,13288857753),(1387,15503401095),(1388,139104530219221),(1389,14020088512500852416604),(1390,4722789854223926640666),(1391,8412670172896100368519),(1392,134156727894099),(1393,111838108835827811588194388),(1394,10671472775),(1395,626470808303217833202406793410),(1396,127007687123079),(1397,123615100291544634567647238),(1398,8412728729037172129949),(1399,124806851911818),(1400,102816082534539),(1401,986403780672577695),(1402,1053945129088696491),(1403,129205167038618),(1404,1089990970819879113),(1405,133055538405577),(1406,133056008241353),(1407,679959),(1408,8412710713539151020189),(1409,120960977158219),(1410,15503450247),(1411,4722803383716721319968),(1412,100067639132214),(1413,120407194837142),(1414,120409073991837),(1415,102815008792718),(1416,133603213615274),(1417,1585320401323024416),(1418,10671570959),(1419,8929061901822569136274),(1420,8929264565456209174663),(1421,139094731194447),(1422,247607957310063223079140941863),(1423,539779337260333621221463228444),(1424,133603213394067),(1425,1121529913046163637),(1426,13208413748962376736815),(1427,12550750355),(1428,623996742166607659128545755287),(1429,11543978038),(1430,29319845682374531277381654),(1431,711654512695975969),(1432,37782879880570133010571293),(1433,76472970792326687394119834),(1434,166037463359502),(1435,106665178554522),(1436,238047421874190),(1437,873796744135131270),(1438,827000166606345297963457658927),(1439,8966135548799832473746),(1440,87421711663243),(1441,1139547611231772898),(1442,711647911263723535),(1443,133605831172274),(1444,133605831172277),(1445,8966135553747634798738),(1446,86871082655759),(1447,981872140075745370),(1448,8634085135073625366571),(1449,1360143716006092814),(1450,1657395038596489233),(1451,4722789847075960176654),(1452,4722722284834474115089),(1453,134156727894235),(1454,102815008792726),(1455,837756402579128347),(1456,202318260527184),(1457,133052987965554),(1458,125356406595719),(1459,8412589094907325833362),(1460,102266662387770),(1461,986391134678106271),(1462,96217938968711),(1463,7158178967197911695494),(1464,98967590518814),(1465,316950432936946927707783045134),(1467,1135043461848514738),(1468,120409812025491),(1469,7158151948349799022735),(1470,134704335896755),(1471,139100771754159),(1472,139104597393580),(1473,139104597393579),(1474,130307833036971),(1475,139103926132907),(1476,12550840490),(1477,8264857502583775559738),(1478,6641602573092923793466),(1479,73450028905343130795131018),(1481,1099011912761753775),(1482,9150287705671201398812),(1483,9150566928848098377817),(1484,8707899154963574931626),(1485,7707632599821088315954114960007195),(1486,15906685155),(1487,1302675),(1489,111230326025554214737682522),(1490,120409074057373),(1491,102266325909520),(1492,12550660243),(1493,824246152782233734),(1494,136904499888263),(1496,134156727894211),(1497,120409073991839),(1498,67705712670180088998838368),(1499,1135026963334570077),(1500,1135040155125456974),(1501,9298248963432396005392),(1502,12550660235),(1503,73146911988722732079726738),(1504,9298172444576438714524),(1505,1135030815786959004),(1506,102816485294234),(1507,8486321992267675230262),(1508,6715263404610951700495),(1509,11745353863),(1510,12550840495),(1511,1135028616763613340),(1512,1135030815786868892),(1513,1053929182612791326),(1514,819737604614045750),(1515,945855987910377618),(1516,127004197077022),(1517,134705611301043),(1518,7490215850328657715346),(1519,1896078671618916402),(1520,8043492043707663343646),(1521,1914088669464354830),(1522,8929260079450714431688),(1523,13355929156955920621615),(1524,9298140884736309698590),(1525,75264229494205887253414082),(1526,98967791845406),(1527,100616857960478),(1528,5829855740962542395422),(1529,14295900304),(1530,9298212923638247186507),(1531,623994928445832302319460802574),(1532,13490110601),(1533,136900741677086),(1534,136904902541418),(1535,109411071762566),(1536,100062068351030),(1537,100067638911030),(1538,15101288605),(1539,68917073707745065244672172),(1540,819741997224288271),(1541,87421443252359),(1542,15033810990),(1543,1139547061408850093),(1544,14094033031),(1545,9298167906338033598497),(1546,9298276039463032750258),(1547,13208386729564038815782),(1548,9298253516514476351638),(1549,126457260195974),(1550,98416962224275),(1552,96217939026059),(1553,123709354041488),(1554,123154966773841),(1555,96217938968721),(1556,114852565094406981989916701),(1557,9297861642867312123931),(1558,1117025763930816617),(1559,873801143456866438),(1560,5801308944722386373620524371927062),(1561,136351522848888),(1563,13355924648408021327914),(1565,6715326496793754263686),(1566,9298276039463032807607),(1567,13577380165529899753489),(1568,1135043461781430389),(1569,9298276038910189863029),(1570,7158178971595958206598),(1571,125356876398764),(1572,15235186860),(1574,133050571571281),(1576,8043694749677467713692),(1577,623997044472097262901927846088),(1578,1693423836756607079),(1579,16309248135),(1580,1058466323049701515),(1581,133603213631658),(1582,8633760852811381481503),(1583,128654538793098),(1584,5829869268256850755614),(1585,111227005224261898356776990),(1586,9335169528711037665452),(1587,120410617364555),(1588,4612231017210527318076),(1589,4929066279031579845472555744329754),(1590,1396179110363324438),(1591,16711966892),(1592,8043492068451037167649),(1593,133605361016971),(1594,98967590469656),(1595,128654941454442),(1596,5829873772406635765791),(1597,125356406571179),(1598,1089950282312065105),(1599,12081004622),(1600,1035927975088218151),(1601,981870484633411611),(1602,708167594684214036332414230542),(1603,1950117466483318798),(1604,318540520065172189792365734151937308483598),(1605,8486484121854260568154),(1606,1008926170479853643),(1607,264946977058585753522872246294),(1608,9297870667660967288857),(1609,8633913996085943459883),(1610,4464548966684787605536),(1612,123157383315552),(1613,702645114417979425),(1614,711654509138894875),(1615,10603978843),(1616,6862891406993494630427),(1617,126034464712438064106168349),(1618,1008885483583037465),(1619,37782879822005744863158286),(1620,106389936675054052161749017),(1621,126455918198886),(1622,1630433370859986986),(1623,27505239323725785829990417),(1624,576512432504389670),(1625,4722848419710780170254),(1626,133605361328329),(1627,139104529899703),(1628,28455182430),(1629,1139544311555645621),(1630,623996742129907795524573708376),(1631,87421510344839),(1632,10671571079),(1633,873792346222944394),(1634,1008859096243494927),(1635,2040037),(1636,8634112112688173015079),(1637,13356005718149585920047),(1638,138555110088899),(1639,5801308944722386598826347350843424),(1640,563008783602278417),(1641,1008893188419747873),(1643,122408351372412926619615298),(1644,123315045737123898500644930),(1645,222109000056931),(1647,1657448366521393255),(1648,102816485163155),(1649,96217939001489),(1650,1914089222441812010),(1651,123703447609438),(1652,87421711687819),(1653,117570471193471488694116358),(1654,563008783870836778),(1655,1026944423119003793),(1656,1396207703839662130),(1658,117570471175457090184601610),(1659,1040432129304051850),(1660,470969739345992489385703566724623493185554),(1661,95118293155988),(1663,139104933011676),(1664,8523238035801056133147),(1665,206716307144807),(1666,623996742129925863251813335134),(1667,38689205319406831364472861),(1668,1396146124410445865),(1669,6288294709540321106910483858055195),(1671,8264843959342521901081),(1672,133603213615258),(1673,166035852746790),(1674,262474119626695491017844785186),(1675,549957784193497929607120731413282958934050),(1676,122406174417886809864421391),(1677,950361788171845811),(1678,1089998668676251814),(1681,1139536065151385745),(1682,9298276025712023183453),(1683,9664471121),(1685,86441664446142054620454934),(1686,68916815309192501853913243),(1687,13651730146204790177842),(1688,15369650290),(1689,9298140877039728304144),(1690,1026923531458674842),(1692,837756396002205711),(1693,38689094625413994817773590),(1694,6604510890821396422682),(1695,8633724794875492786192),(1696,8929282580404407533741),(1697,38689205319406831163146266),(1698,653100020690649169),(1699,981886983952621703),(1700,6863008500583537827867),(1701,990891434361176217),(1703,38689869402176441069002778),(1704,128651249950798),(1706,15302295723),(1707,108203104088588605979025455),(1708,47524647472956074956047890093449797664),(1709,5801308944722386652871193220825135),(1712,623978000680096795241748873230),(1713,139104597393589),(1714,67705159123721245870743599),(1715,67705159123721245871030351),(1716,539789009958180624066190499854),(1719,711647912471937057),(1721,6862891436128740794384),(1723,136351723954296),(1724,119858848432218),(1725,98966248235032),(1726,810731502320230431),(1727,702645111263338527),(1728,711654513232846881),(1730,4722803383716452884512),(1731,9150422813660022513722),(1733,1139513522344329388),(1734,98967590404112),(1735,6641602571443454615585),(1737,9298275991627162722397),(1738,871584746666110533030445285408),(1740,711652313672720417),(1741,981863889644150799),(1742,11142815284410213326886),(1743,138554169466958),(1745,76170370100764090078830625),(1747,11610628177),(1748,76473745663674071601545388),(1749,3772919422484454633838669965025302),(1753,1058470721767563474),(1755,9298276039463368614066),(1756,14094360755),(1758,9298276040563081568466)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574694,get4 s2574694 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574694 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d1c0d1844d0c49 0x1c0412686dd10da 0x20842ef82a50686 0x13ec00088030062) (w 0x76c41987cb06f2 0x1cda0e2ca07038a 0x76e3a186bd19a2 0x1aea1a1cb4d0d6a)) (q (w 0x1b6c36c8bbb1736 0x76c441818a86f3 0x2d342c288f50ba2 0x29c08a86fc889b) (w 0x2fdc1c08cd113da 0x1a840c58b5f06f2 0x21a40ed85d10b66 0x29e1a18b4d0b0a))) (q (q (w 0x1b7c08ac12516b1 0x1f3439388050e92 0xcb459440a7814e 0x13e413784fd1832) (w 0x1cdc1c08d60865b 0xd0e5a687430d7a 0x944407840b14cd 0xb5c0928c891286)) (q (w 0xde664285c9119e 0xde439084df0fd9 0xde664285c9131a 0x1c1439c840b1661) (w 0xf522d9c7310e86 0xa7429285df894a 0xe4a312cdb71b7a 0x2afc491467d93a2)))) (q (q (q (w 0x2ea40ca81991142 0x76c3a4476d8216 0x76c63c844c83b7 0x11ac44f838e889b) (w 0x38468047ed93a2 0x201436f8a5116b2 0x76c63c844d0efe 0x1db400082a50546)) (q (w 0x1dfa226c1c509f2 0x326423383ff0ada 0x11341268c4318ee 0x71427c80010062) (w 0x33c254444d8546 0x6544ec88a10202 0x29a436cb190216 0x1a8a053c1db18f2))) (q (q (w 0x1c1426f895705ae 0x1d2439887430e8a 0x49404886008d47 0x31dc63f8b6905ae) (w 0xe22300c24d0d82 0x1802441c90f1222 0x1dfa47dc0010546 0x1a8c47d8911849a)) (q (w 0xa8c0e2886d014e 0x13e42268001054a 0x2e3c60840a7838a 0x242a226c05b000e) (w 0x66402d844d0a7a 0x1b1a226c10b032a 0x1a8e3e387bb19a2 0x31e42d98b4d06f2))))) (q (q (q (q (w 0x293440a43798b66 0x1c9c3a488050dbe 0x18921bcc379108a 0x16ca312c4f9074a) (w 0x244400082a30c02 0xa94226862506f2 0x13e419680010546 0x71427e81c5014e)) (q (w 0x20746b387f6814f 0x1d74668865686f3 0x28041d68a15002e 0x68c5ac437986f2) (w 0xde440287030dbe 0xf1c08f814b028e 0x76c118822b04da 0x1db415182a5049e))) (q (q (w 0x9b627c80010062 0x9341bccd051931 0xa8c000803104da 0x29c0e284f9065a) (w 0x12e42ce8d1684db 0x157c0fe81f70572 0x38c448823d0316 0x1744349868701ce)) (q (w 0x21a450b86b511ea 0x210437e85310b0a 0x32cc3b887e51052 0x11346598c5c889b) (w 0x11360008b4d0d46 0x11344228cb30f99 0x257c2478b4d03b6 0x9b41528001014e)))) (q (q (q (w 0x76e0e284f9038a 0x401882a306f1 0x13e405381db049a 0x4f467b41db838a) (w 0xde60858a7f032a 0x11363df8d651039 0x1b7c40a81a31115 0x16ce3e6874d0e06)) (q (w 0x1b1c3dd8b730f79 0x266418146018f8e 0xea414e80dd06c6 0x1acc666852516ee) (w 0x24741f5880e8d47 0xffc1ba85c9132a 0x47c0bd846b031e 0x14a41e380dd072a))) (q (q (w 0x2804070829d020a 0xf5429184a68b93 0x1acc35184a50b92 0x93c11881d11402) (w 0x2d3415282a309f2 0xc0a253c62506f2 0x129c3004523954a 0xd0c3128b4d089a)) (q (w 0x71427c83790062 0x2d3415285b30002 0x13e41bc83430c4a 0x19aa1a1c001038a) (w 0x35e426f8091066a 0x2da43bf8c7718fe 0x9345f782a30c4a 0x76c27c83790686)))))) (q (q (q (q (q (w 0x29c0e2826d0002 0xb2a053c1c509fa 0x17441158a53023e 0x1c0461986830346) (w 0xe0415182a51346 0x200c27c88430dba 0x76e3b687471aee 0x329c136cd770db9)) (q (w 0x210c3a388030122 0x76c3e5879910da 0x29c0e284f91096 0x124c653880283b7) (w 0xcb442187cb04da 0x7143cc81db09f2 0x71427e80a71096 0x7162058c28814f))) (q (q (w 0x64a0edc9e11491 0x17320c9c5850216 0xa8c083426d97c6 0x41e0538267014e) (w 0x99e51482431279 0x99a196c41f008d 0x99e053810709f6 0x19d453e82091b15)) (q (w 0x99c27d826f18b6 0x2612083c0a7020e 0x207439d8891049a 0x1d0a133c7bf1932) (w 0x154c23c43439126 0x23d41338467085a 0x29c151898f0b0a 0xde608380010062)))) (q (q (q (w 0x12bc33b86931321 0xa8c6558c3310d2 0xde60538379181e 0x1b04048819d09e5) (w 0x113663a8c7f16e2 0x9c61d2841f04e1 0x1d0435e8a130e6d 0x284c3dd44938e8e)) (q (w 0x21ec40344a78f96 0x1a6c2e8823b031a 0x2443c7852f0abe 0x1fdc39d8c9910b2) (w 0x149a279c7bf1042 0x15ec624848b0146 0x129c363448b8f1e 0x2d6436b44a79ad2))) (q (q (w 0x124c25387fd1276 0x36cc13844a7969a 0xb22d9c3a5083e 0x6a435e41ef83de) (w 0x172663c8a090e0a 0x13cc37a824d1949 0x2a12279c73b1932 0x1b045b88695024a)) (q (w 0x16cc253824d16d2 0x7541c444a78002 0x15fc23484910222 0x6745b845b3886a) (w 0x17241268c750d82 0x152427985b3094e 0xc4245852f091a 0x7bc15284ff0546))))) (q (q (q (q (w 0x29c083800106f2 0xde6203881283df 0x924655894b1865 0x2d1a253c1ef0546) (w 0x31d2279c3a51b72 0x1d9461983e1054a 0x8dc25382a30492 0x10b41d644a783de)) (q (w 0xf2c2338105083e 0x11bc51a830507a6 0x1ac44d28c7716c6 0x180609484488b67) (w 0xffc21a8d790d82 0x16cc63f846709e6 0x2da461988870c86 0xa8c1248cab18ee))) (q (q (w 0x7bc27d8675020e 0x2242083c4a7014e 0x32dc51441ef8122 0x23d413344a78546) (w 0x99e01882a30b0a 0x99a2d9c24d1931 0x13e425380010542 0x1ef2133c0a7020e)) (q (w 0x2da43dd8a4d065a 0x1f1c398870f0d8e 0x45a68cb28543 0x1c8408a86d8865b) (w 0x29ba08ac7ff0e86 0xfe41fa811f0662 0x29343de83a5083e 0x1c3c37686c70f76)))) (q (q (q (w 0xf52312c7c70e62 0xfd4252806315de 0xe9420f827107f2 0x79c2ed867084e3) (w 0x8fc012884f0972 0x7dc1998b550a16 0x29bc2d288e30cfe 0x2e340c98c76804b)) (q (w 0x276c0ca88a1049a 0x13e400082a30216 0x10d41504193820e 0x79e5b48467049a) (w 0x452150c43508cd 0x113412685c9065a 0x64c0f382a1054a 0x129c00082a304ce))) (q (q (w 0x456053810709f2 0xb41d484a90201 0x105c31241018216 0xa8c27c82a50542) (w 0xe0419a88c28327 0x2d3439b86bd0e72 0x79c64185ce83cf 0x17320f3cb4d03fe)) (q (w 0x320c1c08caf004a 0x1bf436c880f1ab2 0x79c42187ff0e86 0xa3c15282710b92) (w 0x2d340c9848f0ad6 0x13e425380010202 0x29c08a8267020e 0x11a434e857e804b))))))) (q (q (q (q (q (q (w 0x9b464241e7886a 0x31d45b88091033a 0x93463b8c7f0d82 0x79c1528271004a) (w 0x408a81010326 0x13e413382a3094e 0x41c27e80a7020e 0x4060d38440804b)) (q (w 0x41e257896f0979 0x72c0368149078d 0x4160828908822b 0x275c33a82651829) (w 0x56446d419384de 0x99e0e18c3c84cb 0x1882136c13f166d 0x1fd2138c14d027e))) (q (q (w 0x2eaa196c7bb1a76 0xe8429443d5829e 0x113621583f88883 0xfaa253c3230625) (w 0x12a64438643153a 0x306a25ecce90c95 0x176e1e783ad05f2 0xf520c9c19304cd)) (q (w 0x1014254426782a6 0x1d0c224873687ab 0x18962378c368953 0x327c39c84510fe9) (w 0x1cfc22887fa8cd7 0xf4c1cf8ade8ce3 0x1ff233fc00b0066 0x19fa34ac74108a2)))) (q (q (q (w 0x434065867113a2 0x2c5c0aa88968d47 0x43400381e9013a 0x2a5c62b86a309fe) (w 0x290449b867e83d3 0x2902351c0cb074a 0x32c338867f0eee 0x1db608681e90d46)) (q (w 0x18ba33fc6710cfd 0xa6a278c20d09e2 0x1a8c19f84f105fe 0x1db433f81e9021a) (w 0x168c0f484fb021a 0x168c33581e909f2 0xa6e2d1866a83d3 0xcfe30b84510eb9))) (q (q (w 0x13c63a484511009 0xfd420f85390195 0x26840a480cb074a 0xd141fa841b0606) (w 0x29040f4853d0386 0x32c27982ed0cea 0x1102279c3a5126e 0x15144db44418a92)) (q (w 0x1a8e1d083ce8cff 0xcfa14dc4f30535 0x416335810503d2 0x251c51a8aa90a29) (w 0x13ce23786a10cc2 0x15fc27a81cf008d 0x119453480cb083e 0xa6c15380cb083e))))) (q (q (q (q (w 0x13ce2798ada808f 0x20023b6c34107e9 0x24d4237877788a2 0x141c33b866913fa) (w 0x1ffa334c58309be 0x1d123ccc74308a2 0xe5428a47778eee 0xcc433b83f5128e)) (q (w 0x12bc29886690a0e 0x1ddc3cc84df0b06 0x1aac54784be8a2b 0x11941ba8515125e) (w 0x13c434a86710196 0xa6c02381050022 0x13ce29884f2897f 0xffc27982a7125d))) (q (q (w 0x1e6414d8777097e 0x11e34a804709e2 0x217a25fc8ab0195 0x1aac49784af0a62) (w 0x119451983750606 0xe7c030862f09ba 0x32c2c183f507f6 0x1a5433883450022)) (q (w 0x12fc278829b0eee 0x32a28ac105008e 0x171c0c3466988d6 0x2d34249845116be) (w 0x19a41ba83890b92 0x160c49784af0a62 0x1ddc34a86710022 0x32c210841b09e2)))) (q (q (q (w 0x21fc07f80e11256 0x145427d800d04ca 0x11c14d84bf020a 0x32a023c2a703d2) (w 0x11c33540ff88ce 0x42c1338194808f 0x61e023810583d2 0x176a132c6ab071d)) (q (w 0x61c08583cf1362 0x11e0f4829b008e 0x61e1a0815907f5 0x1c543dd840b1569) (w 0x5419f42678fea 0x1db44fb429b8022 0x99e6a88266867f 0x664067805b1381))) (q (q (w 0x13e43cc4341832a 0x1aac3bb892f0b2a 0x106c2788303196a 0x3fc1ff841f083a) (w 0x32c338866b0536 0x19a41ba804703d2 0xd02082c105008f 0x4141e7804703d2)) (q (w 0x1e8a023c0470216 0x11e023872f08a2 0x12aa082c00b0535 0x31b20f4c4ad03ae) (w 0x7a42af429b81c2 0x1a9c2fe885d052e 0xf4c56d80e10d52 0x3fc1ff8583061a)))))) (q (q (q (q (q (w 0x13c42988799008e 0x54087890e83d3 0x11f40f443418016 0x24aa0f4c4f90eee) (w 0x1a6c27d85fd12c6 0x13cc25787990abe 0x24bc29881e90d2a 0x160c44f86ab01c2)) (q (w 0x13c4023877707fe 0x10740828303083e 0x19c406580ff0836 0x24dc18140478cd2) (w 0x11c1d28cb5137a 0x3fc20d841d0cd2 0x314c4db40478196 0x11e023866a8197))) (q (q (w 0x2cda07fc083194d 0x424546410582aa 0x11e2d1804683d3 0x309a0cdc19b0599) (w 0x40c34742cd81f6 0x6060a9818088a3 0x124e42689bd0f11 0xf2a25fcaed08cd)) (q (w 0x5459f44f18646 0x269a279c2ed05d6 0x29c433c4515996a 0x47414580de8b07) (w 0x168e66388328b2b 0x20522e3c04710d1 0x19a642288050892 0x1122335cc2b1029)))) (q (q (q (w 0x267c40746718ed6 0xbc01583d28d2b 0x1a942c48266805f 0x1b3a133c0470b12) (w 0x11c69d86b50102 0x1cdc3b787428d37 0x1a6c19646a58e72 0x4cc1f5432d808e)) (q (w 0x20436f469b808e 0x1aa61ca876e8d4f 0xc4a3b6c76b0d35 0x42c44b83d3005e) (w 0x1bd4652873a8eef 0x24447947899b32 0x11c09986708f33 0x403a8994909f))) (q (q (w 0x33a42ec8b411a4e 0x1fdc3ff875d027a 0x217e22889cf008e 0x1124436c0470ed5) (w 0x4a416b860490f7 0x267a302c335008e 0x1a842678449056e 0x221c434866d0c86)) (q (w 0x11c26f85891972 0x2194329487f866a 0x222e0848b3a90cb 0x31aa449c0470049) (w 0x181244bc0471a7a 0xbe421d460583fe 0xbc04f48a185ee 0x3ec0ca8199027a))))) (q (q (q (q (w 0x11c0f08b5691b7 0x1fdc338881c91f7 0x3241e84671808e 0x14a41538899000e) (w 0x1c82003c3bf078a 0x21fc41543d190fe 0x21fc3a149098712 0x148e49b85229217)) (q (w 0xc4a488c4fd0001 0xf4c5e787770b7a 0x273418945bd8216 0xe5415a83ea8627) (w 0xc8c07083cb0bf2 0x1e8c576846b113e 0xffc3fd857704ce 0x285c47b891d004a))) (q (q (w 0x99e02382b10b12 0x1dde16b8129112d 0x403a82b90479 0x47c2ec8b410bf2) (w 0x1dbc1f587af0cae 0x38408483cb072a 0x24241c7889f0646 0x9422889d108d6)) (q (w 0x285c48e858511ea 0x1a9244bc0470b12 0xc8c1e583950d36 0x10cc2358909071e) (w 0x1ddc1e8842f112e 0xffc50b891d04ce 0x2442133c0470b12 0x1494236867517ce)))) (q (q (q (w 0x217c39b869b072a 0x35443ff86af0a5e 0x162450b898d123a 0x3ec51343d1808e) (w 0xdf465486fd1166 0x18c443f881d1086 0x11c2c488871176 0x63c0488206912f)) (q (w 0x2fc05c85e51442 0xccc16a839d0c36 0x1a6c22383d7066e 0x21ac09b81331486) (w 0x207441488430e86 0xf44209889710fe 0x17442d4891d1176 0x143c2c28a17110e))) (q (q (w 0x99c21f80470b12 0x339c40740bf87fe 0x156c5184267808e 0x11c1be886b0ada) (w 0x204c4078267100e 0xffc05f87f504cf 0xe2c23540bf8b12 0x78e0f1892c8667)) (q (w 0xf4651183bf1781 0x104e05f8bcf09f2 0x111e0e984871829 0xe244e388db055d) (w 0x114444c84fb088e 0x11ac2178589004a 0xea413a45e5808e 0x288c0e9844710ff)))))))) (q (q (q (q (q (q (q (w 0x2aec3a0489795da 0xc8c1e583950d36 0x247433b85e5112e 0xdd427c8a1710d2) (w 0xac41ff841308d6 0x11c2c48025017e 0x13ec47980008bcb 0x1d1c08f819700ea)) (q (w 0xf2c1ca869b07d6 0x20f43d9846b0646 0x104c2f2891d112e 0xffc01284f9142e) (w 0x11c05f85890562 0x7760ee82968827 0x7342f2cce9138d 0xac07d83c716f6))) (q (q (w 0xfac08f8197032a 0x285c48e8a23072a 0x78a44bc0470b12 0x4dc1eb89f5060e) (w 0x1cdc394872f037a 0x225c39d873d0e82 0xfa421d813506ce 0xea41df869b07d6)) (q (w 0xffc0128a23072a 0x285c48e88a1087e 0x1ac44d288871176 0x162405f841309f2) (w 0xc1c4fa4137808e 0xdc41ec83df037b 0x65c07d80750e02 0x1d1c08f8135147a)))) (q (q (q (w 0xe5434d83eb07d2 0x200c41887791446 0xdf44358047107a 0x18c409b88211006) (w 0xffc50b8887123a 0x104c27c88a10b12 0xf4209bc047017e 0x337c40641e3979e)) (q (w 0x21a433b881309f2 0xdf42864413808e 0x21a433b8413100e 0x13e440684af0fea) (w 0x4dc4098589017e 0x2fac2b440bf808e 0x4de2178433198e 0x104e4db879308d5))) (q (q (w 0x16f41e9874b15d9 0x3243ab45bd8216 0x1e4e1e7852d0eaf 0x32745118a7b136d) (w 0x11c66383ff179e 0x137c46884489063 0x38444f846a912f 0xf4a484c18f11a3)) (q (w 0x26da189c10b0626 0x127c2b44923998e 0xa7a495c3c513c2 0x4dc25d830d0a3a) (w 0x110c09bc3030a46 0xa7e66384fd1256 0x24be5e780071785 0x13fc12484df17f9))))) (q (q (q (q (w 0x301c2f381ca926b 0x1a842b8893509f6 0xab408480dd0b8e 0x2bb4209889f0a5e) (w 0xa7c497842f0556 0xac41ff89d108d6 0xa7e05f8451198e 0x15a444c849f0a4d)) (q (w 0x225c32b449f854e 0xf1c08f813d160a 0xd9c24f852f055a 0x13e4495885f0876) (w 0xaac22882b107fe 0x355426d45e7887e 0x171c3508571126a 0x10ec28e89af06ca))) (q (q (w 0x248c0038a230a5e 0xa7c45082ab0bce 0x2fc66382b107fe 0x2fc4958bc2853f) (w 0x10bc21981368ae3 0x331c27e8571026f 0x128c5324571817e 0x149224fc569093e)) (q (w 0x83a251c5690942 0x1ffc37887a301d2 0x11c3fb87f90e6e 0x3a4596420f855a) (w 0xab437e45e7834a 0x213c40e87af0bce 0x4153820f1216 0x11c28783ff09fa)))) (q (q (q (w 0xa7c05f857109f2 0x149c155887e841f 0x217e153884f8a4a 0xb5c38a88970e41) (w 0x20c61ff8c9d1062 0x2eb244bc0910001 0x43c06e8d4719f6 0x227c15382ad0752)) (q (w 0x20c4576846b0f26 0x278442f852f0a8e 0x2fc66382b10cea 0x104a3c9c20f053e) (w 0xac44974831998e 0x24be05f820f1217 0x351c5d6822d078d 0xea428e810f000a))) (q (q (w 0x227c15382ad0796 0x24bc576846b0646 0xac43c988310a8e 0x83c14f80bf198e) (w 0x349c4da8a10845b 0x1e4e3fb8d510d9a 0x24be023876d0d49 0x11c49ac76d0e6d)) (q (w 0x16140f0894e927b 0x1d0439d80310e5e 0x2ce43224947808e 0x24f44a3869b0122) (w 0x136c0fa84fb0002 0x288c1ca851d125e 0xd941ad80471246 0x8b445080070606)))))) (q (q (q (q (q (w 0xac41ff829f041e 0x4da107c0bf198e 0x83a09bc4fd198e 0x7842ae420f8b12) (w 0x15b42fe880f052e 0xa9c07087a50b0a 0x242c576846b113e 0x15c440688310a5e)) (q (w 0x83c2c4880b07fe 0xf1a116c047017e 0x35e411882ad027a 0x114458282ab0ec2) (w 0x1ce40488994853f 0xdf427e8001053e 0x2fc27c880f008e 0x1fd41168807087e))) (q (q (w 0x8ac5cc429f841e 0x288c28e8d790492 0xd944918547041e 0xa7c003843b06b6) (w 0x8b415880bf1142 0x1dbc27c8844800f 0x83e0238aaa817f 0x134423689e11785)) (q (w 0x1d3419a86410cda 0x13e433588450cd2 0x440a880507fe 0x8b602382b109fa) (w 0x212c1ca858d017d 0x10bc21981370a46 0x201440a83ff045a 0x6bc38140bf800e)))) (q (q (q (w 0x33a42ec86df11b6 0x114458288d3027a 0x1da40488910845b 0x1d245218641117a) (w 0x83c3268b13045a 0x208c27c8845066a 0x20541ff80bf087e 0x2fe0238007100a)) (q (w 0x104c107c58d1095 0x17c26d851d11e6 0x17400084ff00ea 0x234c09e85d91682) (w 0x16f408489410f6a 0xf2c1d4889f107e 0x20dc576846b0646 0x287434d422d808e))) (q (q (w 0x8b43a481330102 0x1b7c1e580e1072a 0x11ac1c48323113e 0xffc0f1842f15da) (w 0x205440288370562 0x78e02380bf000e 0x38447d81e1117d 0x65403a802f116e)) (q (w 0x17f41f5811f032e 0x1ed450b8585123a 0x11c41f83ff0626 0x8b43b68748845b) (w 0x288c2c883950752 0x2fc0f188a11046 0x11c003881507fe 0x2fe0238928800f))))) (q (q (q (q (w 0x1dba0f1c02504e9 0x266c3a1422d95c2 0xc4e1248c98853f 0x1b34209c24d18fd) (w 0x15c604180168abb 0x23ca2dec37d0fe9 0xcd44fe466b8106 0x201c11d873a8e9b)) (q (w 0x1dbc54987208edb 0x11c50b891d008e 0x22fe1918ad4916f 0x3842b248db88d6) (w 0x11241ca8743079e 0x285c48e8c9d116e 0x23ee02388870b4e 0x1ce43678c8314a5))) (q (q (w 0x11c44388fb0b4e 0x242e187888c91f7 0x11c4038b9713dd 0xc1442887189223) (w 0xe5422483cb0252 0x221c45b891d0c62 0x24be0238335142e 0x1fdc3fa8aaf0e29)) (q (w 0x2cfc064852c928f 0x1a6c14f495b879e 0x257e3b5829f808e 0x25c24b7c0d714f1) (w 0xdf439b497185ee 0x262e0868ad2930b 0x263e0238a450e31 0x1c7a4c8cc9d13e1)))) (q (q (q (w 0x2a4c4a38725157a 0x21a444386770c86 0x22224cac04708a6 0xac44098d5b0b1e) (w 0xea40f14889808e 0x24dc419858d0a4e 0x11c46f81d3090e 0x207449787f683c7)) (q (w 0x16344014999924e 0x26a62c688429337 0x14924d7c58d1025 0x13f433a8b9310fe) (w 0x2646023899090ff 0x1a4d8c5230ce9 0x1d445949b788f2 0x11c3b589469377))) (q (q (w 0x19ec07d82ae8ed7 0x114433d810b128f 0x1c4db854b0562 0x1cdc0d08daa9383) (w 0x1c824e6c0470e2a 0x24bc2d387430896 0x26644e68047110e 0x201a497c9270562)) (q (w 0x13f4000892f1112 0x11c1e78a2301c2 0x22de49388b69113 0x1c5c39c81a11625) (w 0x171c32688b7100e 0x249c44483950ed6 0x123400383ff11be 0x256a3b5c9c1136e))))))) (q (q (q (q (q (q (w 0x67c36748899362 0x1c5c39c833311f6 0x1d1a45bc9910fea 0x234464748fb8b1a) (w 0x24be0cf801691a3 0x924446800f0d82 0xc8c1b78897055e 0x234423583750712)) (q (w 0xcd432088bd11f6 0x266c4d489af053e 0x22241ca83a9116e 0xa7e02382f70562) (w 0x11ac15283890b91 0x26a44d788fb11a2 0x25c414f80251336 0x12341ff89c10ed6))) (q (q (w 0x1c4db854b0a92 0x5bc08e429f808e 0x3ec56a8195064e 0x1fd2193cab9055e) (w 0x257a3b5c047126a 0x2446c047124e 0x69c367824b03de 0xdf42c2892911ea)) (q (w 0x2234403880f0e72 0xe5419389270ed6 0x152415883ff1112 0xa7c21c84350a96) (w 0x11c4db848d000e 0x152449380248a93 0x11c003829f086a 0x78c2468302853f)))) (q (q (q (w 0x251a0f1c42d0862 0x13ec2358389138e 0x78c17d842d08a2 0x15261588007053e) (w 0x35a23b5c74b0795 0x24438b86cf033e 0x264439c80470fea 0x1dae199876b072a)) (q (w 0x125a446c58d1079 0x269445e83710a0a 0x11b40c785cb0b9a 0xf2c4ad80e1060a) (w 0x141602382b1079e 0x1a6c32285d11211 0x32744468505072a 0x1dac4cd89af11f6))) (q (q (w 0x152427c8333169a 0x13ec00083ff03c6 0x11c003829f0562 0x249c4ca898e8a0b) (w 0x2e8c4428d9c8a93 0x3ec4e48b4e8b97 0x684464476b8cf6 0x172c3b587391ab6)) (q (w 0x1e94406837d03c2 0x15243fa88070e2e 0xefc21e835f06ce 0x249c51183950752) (w 0xffc282897109f2 0xac414f84fb0002 0x12342454505808e 0x17940e1454983a6))))) (q (q (q (q (w 0x1d022f2c451064e 0x1ff238bc747146a 0x63c0488803146a 0x169c4d287170266) (w 0x1c5e02388870d62 0x2441be86631469 0x204c4038739101a 0x11b42f287170fea)) (q (w 0xcc4ad80e1060a 0xac400083cf0796 0x152427c8435124e 0xa7c00384fb0a0a) (w 0x134c53e45e5808e 0x152419388990f0e 0xf5c0de849a8cc7 0x4d443584af03c2))) (q (q (w 0x1ca43a0872f0e76 0xfa41f587470e7a 0x1ac432189a50d36 0x11c493893d110e) (w 0x137433b8a0c826b 0x147424c857b0cc2 0x9346bc41bd88da 0x172c0de889914fa)) (q (w 0x1e9440681e1095e 0x4d43fa8813100e 0x17941ca83a90cc6 0x1524181831509f2) (w 0x141421a8439086e 0xa7c27d800107fe 0x4d602382b1000e 0x6f62c683810db9)))) (q (q (q (w 0x63c2e688bd06e2 0xc1447d8c9d169a 0xf3c1e580e10216 0x1722085c0471336) (w 0x19142e8888f054a 0xb447d8b4d0d36 0x78c199810b072a 0x14f449389af086a)) (q (w 0x13ec0008135004a 0x1c15883ff053e 0x924360402d808e 0x92c3c4410b8552) (w 0x12844df8302826b 0x28e433a83650976 0x217c1558c490f1e 0xb42a18cc70ad2))) (q (q (w 0x20aa003c0070562 0xb63fd89370d52 0x6541d485df1101 0x11e20f1c0fb0cf6) (w 0x126e157829f8a96 0x1e1c14284d30a4d 0x21fa282c2af0a96 0x15262a18d63054e)) (q (w 0x243a2efc9011571 0xbac279852d053a 0x1e158800705da 0x285a14ec6b30d01) (w 0x11b43a645e59946 0x26342978a468cc3 0xcd450b856d0ede 0x19ee08f89f08cc7)))))) (q (q (q (q (q (w 0x19861ca86610a49 0x76a331c0470cc5 0x76e1df83cb094a 0x2f0a107c589041d) (w 0x2f3c1e8843f03b6 0xe041e441db887e 0x1fd46ce86cf10c2 0x331c495867e8793)) (q (w 0x10fc0ed8bcf1786 0x1b5c0f086c483b7 0x9ac10480a287a3 0x1a063ac8bd6887f) (w 0x17b238bcaf114e9 0x1f405e45ed808e 0xdbc1f484490092 0x118432689190c76))) (q (q (w 0x1af4023833506fe 0x1f63a187330e52 0x2f6165843f0591 0x1f1c4788a3f0edd) (w 0x11c31e443f8f76 0x1d661ca89648c7b 0x1be035806f0431 0x4360f5810d0d09)) (q (w 0x27740308143037d 0x1e6439d41eb98b6 0x1a16023881b0f4e 0x70a3b5c13f1161) (w 0x354426647998286 0x311242fc8050ffe 0x1c5c430c8950286 0x51c44a471795e2)))) (q (q (q (w 0x1e6243fc2c70596 0x179c37e4799828e 0x12a622484a90f5e 0x2182086c10d03d5) (w 0x218653a81eb828e 0x1eec3e386630f99 0xb40074885841e 0x29d4165894d0416)) (q (w 0x221410783ff03d6 0x82e0ed83ff000e 0xe541ff820f0cf5 0xb2a33dc0470066) (w 0x1433d888d98be 0x13f41ff8007110a 0x99c40a420b8416 0x83c10582678fea))) (q (q (w 0x246459e420b87fe 0x268c5b48677049a 0x11c3dd837d0556 0x1efc19a84fd181a) (w 0x19ee3dd87c70f9a 0xf1a3c9c7931009 0x2c84164805904d6 0xab40f588610596)) (q (w 0x1e4c1268bac80b3 0x1fec39b86f1034a 0x18f20f5c2ad0fee 0x9341658789023e) (w 0x1cec0488bad0456 0xab41ff8819103a 0x1e240c5807c8c7b 0x1dfa03ec047169a))))) (q (q (q (q (w 0x9341be8bfd1346 0x19042e885a500fa 0xaac2c884a90c8a 0x1f408f888c80fb) (w 0x16400281eb0c7a 0x3034156816707fe 0x19ec27e810d04da 0x9b439c4059826e)) (q (w 0x1bcc3c587a50bce 0x201c15684fd021a 0x4dc02c87f50f7a 0x76c00383ff0416) (w 0x141c52e87be80b3 0xfa432085a51532 0x1f1419a84df095e 0x1eec3e387cd0f96))) (q (q (w 0x1f6023820f07fe 0x2ddc0168bcd16cd 0xea410783ff09fe 0x2784524839500fa) (w 0x99c00380590cea 0x198a016c3ff041e 0x1eec3e387cd0b12 0x8440df407d87fe)) (q (w 0x7ae5b28716821b 0x1f45918cc709fe 0x19d4016800703b6 0x1484491407d80b2) (w 0x7ac0ed420b9446 0x1f43de8b231016 0x16433a802d000e 0x13ec016c05909fe)))) (q (q (q (w 0x1b1c33587c480b3 0x9419984f90f3a 0x1f0c01681db15da 0x1f343e585870f76) (w 0x1f60238001000e 0x1efc3e2837d1545 0x161c02c807d09f2 0x1c3dd87cd0f96)) (q (w 0x30ba03ec047005a 0xabc44f890b1986 0xccc10a846b138e 0x16403e802d15da) (w 0x231414941eb83b6 0x111c0f082510d62 0x7ac41387ab0f22 0x83c02c802d09f2))) (q (q (w 0x1e640c941eb808e 0xa74576853d1316 0x7ac13784f9088e 0x1f401681db085e) (w 0xe5435985288327 0xffc164811f07d6 0x20fa0f5c04714ee 0x32040f0868507aa)) (q (w 0x11c35888c50526 0x1e9c1a587ac84cf 0x47c13386c50f66 0x3f40048af7049a) (w 0x9441358895055e 0x21a448e867703d6 0x410a8925142e 0x13e4450804704da))))))))) (q (q (q (q (q (q (q (q (w 0x76c03e802d0326 0xc0421d407d80b2 0x9403e41eb85fe 0x11c0c9892503d6) (w 0x924335800080fb 0x20c42c4854716d2 0x1f143ce83330d8e 0x4dc00387bb0f9a)) (q (w 0x11c0ed8cc715da 0x136c5ed82c68327 0x301c1a382330456 0x16410a846b1062) (w 0x10cc217802d0326 0x1f466381db026e 0xf1a0c9c07d054e 0x151c1f5811f055a))) (q (q (w 0x288c49183950752 0x1efc2c58a17123a 0x76c00383ff0f9a 0x13e453b843b06ce) (w 0xb403e81931142 0x8340044267808e 0xea42a382c7037e 0x85451189230416)) (q (w 0x16442c488228417 0x76c105826684df 0xb427c88a100fa 0xf2203ec19303d6) (w 0x1e2c40681e1095e 0x2bb402c84f90666 0x161c405802d03b6 0x35e20c9c07d102a)))) (q (q (q (w 0x172c379824d0552 0x13ec3c581e10bce 0x13e4403880d0fea 0xffc13687390326) (w 0x1c3de802d03b6 0x64e03e88130f4a 0x366c63881e11271 0x16440683330f16)) (q (w 0x3a4405813715da 0x1e940c982ad0de6 0x1c3de826d0e72 0x166023807d03b6) (w 0x201c27d85e70f15 0xab439c86f300b2 0xffc3d2819304da 0x1ef43fa802d03b6))) (q (q (w 0x1d8202cc00700fa 0x14f44c588cb13ae 0x4de3de880b15da 0x13ec3c5858b0061) (w 0x205402c8137100e 0x1c0ed802d00fa 0x163461f402d808e 0xdba018c4fd0f8a)) (q (w 0x1b1c000808314ba 0xc43e54059808e 0xccc36380590a92 0xfa432085a5117a) (w 0x22243e38395066a 0x10b421887bd07fe 0xc602387c311be 0x1634257896d16a9))))) (q (q (q (q (w 0x1eec36380830f96 0x11c27d8001000e 0x2d0c3c78c6e80b3 0x78402c807d8a86) (w 0xccc00084f90f8a 0xb446f803109f6 0x1c3ce87bb0f86 0x19d41164031808e)) (q (w 0x34e450140598f8e 0x1bb209bc7bb0e62 0x4dc21f81ab03c6 0x1f1c3de84fd0002) (w 0x1c3c3df87cb0b1e 0x1aa45114137808e 0x1ef43e383ff026e 0x1efc3e5858f0f76))) (q (q (w 0x4de0188971000e 0x1f1c3b783951111 0x10e421b87cb0b1e 0xc43df83ff026e) (w 0xb400387bb0f7a 0xffc24f8058826f 0x16442a187bb0f7a 0x1efc09b8007005a)) (q (w 0x22ca02cc0070062 0x1a0c37688f51a26 0xdf451b850d0356 0x1cc469c8ad0826f) (w 0x7841be84af026e 0x1ef41ff84fb0002 0x1efc3e5858f0f76 0x1c27c87c50e1e)))) (q (q (q (w 0xc43ce8059008e 0xaa41934137800e 0x34e42f841938a0a 0x1f140f084af0326) (w 0x13ec000837d09f2 0x163c02c879d0f76 0x1f0c01887bf0f96 0x11c0168137000e)) (q (w 0xc6016805900fa 0x33e202cc0470d61 0xc641eb891d01da 0x27bc50b88dd1a86) (w 0x1cdc0938047192a 0x1fe43fa88030e2a 0x179439d407d8fee 0x4de0238719103a))) (q (q (w 0x19ba0c9c047160d 0x11c43841db8ba2 0xabc12388b283c7 0x6fa0f5c6911976) (w 0xb1c164821102ba 0x2d9a105c3a90a42 0x7ac105852d04e6 0x1a4453b8cbb11ca)) (q (w 0xc448088df09fa 0x248416341eb805a 0x8ac26083111822 0x2ef412288af0396) (w 0xc424d88b3120a 0x4dc3fb420b805a 0x1f43d14137900e 0x249c09b850f0326)))))) (q (q (q (q (q (w 0x4de12688ae80fb 0x82c24d807d19a6 0xffc46f81eb09fe 0x1f601680311202) (w 0xb220c9c8db0ea9 0x11e4087852102ba 0xca428e84aa83d7 0x242c23581ed08f2)) (q (w 0xf4c1d4819303d6 0xbe418684fd0a46 0xaba0f5c2f70666 0x1dec163420b91b6) (w 0x92469680bc845b 0x19d465d820b09fe 0x240403e897103d6 0x15ea03ec02d0062))) (q (q (w 0x136426982c70a3e 0x7ae02389f0817b 0x82e05e8cbb055d 0x4441068c5109b5) (w 0x237c1998193049e 0x1f405e84fb1202 0xaba0c9c02d0062 0x136c106856b11fe)) (q (w 0x2b6421e836506b6 0x1f405e8cbb0326 0x21fa03ec02d0062 0x126c48588af0456) (w 0xb403e89011572 0x8ac61740bd8062 0x2f20c9c90b115e 0x1f455c81930416)))) (q (q (q (w 0xc601680311202 0x36a203ecbe10e85 0x122c23c40bd9892 0xb401885430556) (w 0x1f2c2c680248063 0x1e0188007008e 0xb40038cb70061 0x1e4de8031054e)) (q (w 0x1c5118a7717c9 0xb65dc8802804b 0xc60e285ff0e55 0x24c20c9cac915d9) (w 0x6220e2c2bd0bfe 0x11c0c64189808e 0x82e0238462831b 0x62a122c04708bd))) (q (q (w 0x11c0c7418b808e 0x99e02383ec831f 0x118214ec04707d5 0x11c22e4327808e) (w 0xf2602383ee86cf 0xdc21b7c04706dd 0x11c1b64371808e 0xdce023837286db)) (q (w 0x24e21eac0470d69 0x11c4f743e9808e 0xfb602389ec87d7 0x19421f7c0471409) (w 0x11c2fc4433808e 0x10fe02389ea8877 0x285a223c0470b09 0x11c443445d808e))))) (q (q (q (q (w 0x11860238a2e88bf 0x2882231c0471561 0x11c46e448b808e 0x97e023825e8937) (w 0x28f224fc04714bd 0x11c00044a9808e 0x134e02388728003 0x2a4a26cc04714d9)) (q (w 0x11c5184505808e 0x147e02388788a3b 0x28b2291c0470d85 0x11c566453d808e) (w 0x152602388c28a8f 0x31a22c2c0470d5d 0x11c50f45cb808e 0x179e0238c6a8bcb))) (q (q (w 0x33422f8c0471951 0x11c64a45f9808e 0x18f60238cb88bff 0x131a322c04719d9) (w 0x11c43744c7808e 0x94e02382528ca3 0x341a0f2c04703c9 0x11c6584663808e)) (q (w 0x19be02388f28cd7 0x2b7233dc0471a85 0x11c6ca4683808e 0x1aa602389f88d0b) (w 0x252a357c0471a9d 0x11c2e746b1808e 0x1ad60238cbc8b9f 0x333a2b6c0470ad9)))) (q (q (q (w 0x11c19746c3808e 0x1c5e0238d68865f 0x8d22b2c0470ac9 0x11c6d54235808e) (w 0x1dee0238c308edf 0x228a3c5c0471431 0x11c0534791808e 0x1e4e0238d84814f)) (q (w 0x34ea3ccc0471545 0x11c6954831808e 0x11e023810090c3 0x2d8a012c9a70049) (w 0xbb45d841018556 0x1c7c16b87c490d3 0x21c60b0899690df 0x21ce0c489fb1941))) (q (q (w 0x1dfa43ccd2d1a69 0x2216155887f8b12 0xdc2443c0810319 0x107c57d48899512) (w 0x64e2108192911b 0x186a44bc7eb105e 0xdc21ecc3d907be 0x40c30e43df860a)) (q (w 0x22865a081990212 0x228e19a81ff0a91 0xe7245bc4fd0001 0x2441b848c38762) (w 0xddc20183269193 0x2346092818a9197 0x167a46dc0e30b3d 0xc9c1b78cd900a2))))))) (q (q (q (q (q (q (w 0xeec059861091bb 0x23c648d83268777 0x38c08b80b30311 0x25c04a861c8167) (w 0x23ce07d86fe812f 0x242667486db035e 0x3ce07b80f30c39 0x6bc36d80971141)) (q (w 0x40c48480f30dfe 0x1c8c0d588f281e7 0xaa45b140f381e6 0x1bfc479c24d01ef) (w 0x1d140d281a70db6 0x23cc36d40f381e6 0x1d1448dc1a71213 0x2102490c0f3032a))) (q (q (w 0x19bc448883b09f2 0x211c2c7844711ea 0x1e5c15282ad0f62 0x4fc30e87c9013a) (w 0x66402d80750276 0x1c8c0d68908854b 0x248448d8745054a 0x25c0cc42a581e6)) (q (w 0x1c8c04bc1950276 0x6bc0d587450db6 0x3cc15286ff034a 0xa962e8844681e7) (w 0x20bc677418f831e 0x2426079881f0fd6 0x20ea48dc2490201 0x2d541b8849509f2)))) (q (q (q (w 0x200436d8a55047e 0x2d5444b8c2c892b 0x246c21a88490b12 0x268c42084950002) (w 0x171c31888f50cee 0x162436d845f088e 0x3cc40f84351092 0xa9c44948979002)) (q (w 0x11ac1ba88969243 0x3cc40f890908ce 0x210427c8922912f 0xdd42e386771346) (w 0xe2423383c50716 0x1c8c0d486db0fd6 0x207c41786ff112e 0x7744ba438b81e6))) (q (q (w 0x157c283811307c6 0x1fa441d8c2d0d6a 0x17f4423856b0eea 0x171c3498677088e) (w 0x19dc4d1884109f2 0xe2c44987b10b8e 0x207c23586ff06ea 0x11ac40f41dd81e6)) (q (w 0x20bc4d680f30717 0x1b6c079881f0fd6 0x1bfc44b87230352 0x21220eec1dd1092) (w 0x20bc2c486b59a46 0x774079881f0fd6 0x225c39181a90db6 0x30408e41dd8dfe))))) (q (q (q (q (w 0x73c013883b88ce 0x207c0cc81dd032a 0x3cc40f846b01e6 0x77407b81dd01f6) (w 0x23d433b8494912f 0x111c2e388410c62 0xa84424865108be 0x1e5c36d819f0e46)) (q (w 0x11ac1ba8249049a 0xab407b88470b1a 0x1d140ee80f3103e 0xd8431740f3912e) (w 0xd861be880083bb 0x122a24ac4fb0001 0xf7c1e6489783fe 0x1c26384836e87bf))) (q (q (w 0x2322314c62906dd 0xd6c1a34909860a 0x18cc2e8818a868f 0x24a65c4860e924b) (w 0xafa495c6430891 0x472114c229044a 0x1945df40df81be 0x24941b74065801a)) (q (w 0x24c603f818a924b 0x15962b288730f79 0x1182439c3ff064d 0x102c3bb49358b4a) (w 0x24de2c488048eef 0xe6247cc8f908b9 0x26e4230439987c6 0x4fc65f8b0e9273)))) (q (q (q (w 0x251e2028244927b 0x37a4a5c0751a89 0x19b423040df85f2 0x16242e38a1a92b7) (w 0x1014589495f89be 0x25c6068827892db 0x15424c5c387064d 0x24a2117c929045e)) (q (w 0x263e11582331472 0x2e024c8c37d0415 0x117a4cac1cf0a9e 0xcd449c49998c62) (w 0x63407781209273 0x1dcc16341218316 0xcd41e447738592 0x26c64d38466935b))) (q (q (w 0x2e41d8804d0c21 0x190c33d85051486 0x117c2d3818b003a 0xfac18c81250936) (w 0xd3419d4505817e 0x740fd89528677 0x126c0c582bf0096 0x1174467845f0b4e)) (q (w 0x162c20a80be8c23 0x26e62988584936f 0x1342053c20f014d 0xaa443c495b92b6) (w 0x27065158446937f 0x96c24549c783c2 0x275e2c4845e939b 0xb8417284cb0fc9)))))) (q (q (q (q (q (w 0x18a6314850a93b3 0x340ab87dd0691 0xf3c06387948fbb 0x276e1468b628f2b) (w 0x4fc165894d1aa9 0x173e03f85ce93bb 0xb2a4f5c42d180d 0xa146aa49ed827e)) (q (w 0x27c601483d293df 0xdca219c37d0865 0xdf432849f58122 0x280e2c8873a93f3) (w 0x1d0c39b8a990e91 0x7761ac81dc940b 0xe321acc06d02f1 0x2fa439d41dd83ba))) (q (q (w 0x281e6938c24871b 0x223a385c70b0f19 0x181438c488f854a 0x201c40e88230fee) (w 0xdc2302c93f0f7e 0x150c23c4a098702 0x28562c68c329427 0x248250bc2a3049a)) (q (w 0x2122490c2a71336 0x4942e74a198b12 0x286e003857e8b9f 0x6fc0e182eb13cd) (w 0x66e0aa819a93cf 0x13d450ec1cf0c1d 0x5441384a1f970a 0x28862a1852484e3)))) (q (q (q (w 0x251a4c5c5911315 0x16444c849478b16 0x108e18084229323 0xc92511c9bd1445) (w 0x5f43bd4325937a 0x19fe17c867e8ef7 0x192513c2f914ed 0xcac06f406580c6)) (q (w 0x15de49b857681bf 0x1e2a2b6c5890ad9 0x16343cc478b8b16 0x4560e781148f33) (w 0x92065ccc70195 0x163c0834025937a 0x28a62c38aba820f 0x83a46ec58b11b9))) (q (q (w 0x16343584885910a 0x19fe180867e8d63 0x26e2513c2f5144d 0x16443c945878b0e) (w 0x8be0e7822e8f27 0x35524dcc2a90011 0xb542724a2b8552 0x1396094871885ab)) (q (w 0x83a516c9271125 0x119c5168893083e 0x163436e4a2d945a 0x41248a14945f) (w 0x285c51780830546 0x99a518c8931242 0x240462347098e12 0x28f602a83c6946f))))) (q (q (q (q (w 0x29a520ca151125 0x355462d82330aa2 0xa8c52082a303a2 0x15462c68724814f) (w 0x303a520c58d0f95 0x44445189a91436 0x290450a82490002 0x26bc10781bd0546)) (q (w 0x28c40538893142e 0x29e1538921145a 0x1b42151c6a70e91 0x9240ea42a792ce) (w 0x201c3bb87188d4f 0x14a2449c8230f7e 0x151425149218eae 0x360468786f48947))) (q (q (w 0x1bcc07487a4942f 0x1bd4074843a9437 0x5ea516c7a70e76 0x57e0b2815f00ae) (w 0x1cdc3fa81330f75 0x26b609989ac82cb 0x28c61d482730a59 0x2fa152c2a50315)) (q (w 0x2fd440a4a45871a 0x20743118938948f 0x294613788070fee 0x1fd436681a70d6d) (w 0x3a41ea46b78e6e 0x1d0462a874694bf 0x1416203850494cb 0x299e1b787691849)))) (q (q (q (w 0x1cea522ca450e75 0x10144024a69998a 0x57e0af817694db 0x367a536ca6d0fe9) (w 0x1426286850906fa 0x14b2537c2a90f11 0xfe459d80c70386 0xe940198345079e)) (q (w 0x31841e74a7190fa 0xe242354a758066 0x1cdc33086a494ef 0x15b422e852f131a) (w 0xffc5ec84f90b12 0x237c3a489a70e72 0x1d32330c73f0e6a 0x1ce439b86a50a22))) (q (q (w 0x11744c687430b12 0x269c1ff87430ada 0x1d242c486610e8a 0x144639f873511be) (w 0x1442018c25b0061 0x7d43cd451189f2 0x1cfc28880248cc3 0x1cd449786208a23)) (q (w 0x1a960058011002a 0x1b023cdc71314ed 0xaa45b88d8d033e 0x10d412585c90492) (w 0x107c0038afc925f 0x93c53bc1d111be 0x24be49784350d4a 0x1c343628a4d0f5d)))))))) (q (q (q (q (q (q (w 0x2b1c3a588de949b 0x8cc0e88a39137a 0x1d2e233841f085a 0x107c0e889bd15cd) (w 0x119c20f800708d6 0x29ee19a836e94f3 0x29fe0938c9d0e1d 0x10d438e871311bd)) (q (w 0x1f0c3dc88de950b 0x2a361268a2e9513 0x29fe6418a7f0f79 0x29c0e7874b055d) (w 0x2a4e25d88de951f 0x228a54bc1ff0d05 0x26bc52089a9037a 0x26be05382ae837b))) (q (q (w 0x125a54ccd490f49 0xa342be45ad8b5a 0x2a964d080069547 0xb24165826b1aa9) (w 0x2ab621b8aac9557 0x2ac63e3846f0f89 0x19ca55acbc70f5d 0xc741dd4abb83fe)) (q (w 0x2b2e19989a6957b 0x17962f28b1d0d05 0x134a566c63114f5 0x282a568c37f035e) (w 0x1432569c141197e 0x255c5324ad5926a 0xf0e1e1811c92af 0x18824d8c3331361)))) (q (q (q (w 0x25d421f4ad990ce 0x2b761ca88f892eb 0x19341b385010b0d 0xfb43924adf8b8e) (w 0x2b8c328847095c3 0x1a4c62a80590d12 0x23f432e86350b8e 0x2b841ee845519ae)) (q (w 0x1c6c4ac840d0822 0x14c42b5858d0e22 0x345a206c7190e4a 0x315425c887704fe) (w 0x13a4298858d0abe 0x161c34484e70c2a 0x1c1c38d80590b96 0x14c42b6858d0e22))) (q (q (w 0xf742e386930823 0x1c64392858d07ae 0x2b7c5124959881a 0x1c6420689590b8e) (w 0x103639285310b1a 0x157a2b0c58d0ac1 0x2b0a4acc58d096e 0xdd4560859b0baa)) (q (w 0x1634383871b08d6 0xec447c852304fe 0x1a4c27489590822 0x171c2e585870cee) (w 0x14c42c6856d15c2 0x1034356840d0e4a 0x19cc68c8cda8763 0x103666581ff1122))))) (q (q (q (q (w 0x1d22208c00715f1 0x40c32544e98a3a 0xb2c59f49598212 0x20c53d4a25874a) (w 0x11945034ac18702 0x6bc00b4ac386ea 0x2b7e08181090156 0xe842a28921079d)) (q (w 0x13c62788a228743 0x15163ff80830db1 0x42408181530385 0x24861d289df13ca) (w 0x128e18184a30795 0x65c2ec809d11ad 0x6ec61b877095c3 0x101405f4ae7836e))) (q (q (w 0x6ec2664aef8b16 0xaa46a04af1836e 0x187257cc0a701ee 0x6640cb810902a2) (w 0x2c1e017861c95fb 0x2ea457e819502a2 0xac550861c962f 0x2ea457e8b170322)) (q (w 0x64649a830a8057 0xc2e52a85ed0479 0x7a4674831f0c39 0x29c5d482788bdb) (w 0xa1413c461d850a 0x29c35487b0926b 0x117c566881095fb 0x21043ee858d189a)))) (q (q (q (w 0x3dc1568af7108e 0x20040798afd0dfe 0x9443cb86db00fe 0x1876066861d0e8a) (w 0x111a566c24d16c5 0x2b3430e4af78bfa 0x9a6053893504d2 0x1744423858d088d)) (q (w 0x1b6c07989308c3b 0x18763cb861d11e6 0xb22162ca2b0589 0x1876134861d023e) (w 0x2be41348c5f058d 0x18743a288b102a2 0x297c3d8461d855a 0x1d12479c6ff014e))) (q (q (w 0x187630e88f30056 0xb1c479c2ab1aa9 0x20bc30e858d108e 0x5d2134c0f304d2) (w 0x244400461d8516 0x1e5c134802b0e8a 0x9a64ed857c8057 0x15ec2a7874b16c5)) (q (w 0x24d42778100926b 0x295462688a2926b 0xaac5b1824d1002 0x163442389351082) (w 0x1e5c2c8881f1432 0x228e408802b0f92 0x1d1403f80f3111d 0x10ea49ac6db1022)))))) (q (q (q (q (q (w 0x23d411e823f163a 0x4f45834a5f888e 0x3840ca81990276 0x1ec441687e914be) (w 0x228209dc935014e 0x1f2449a813b00ea 0x4ee3cb802b1146 0x295452f80e114d5)) (q (w 0x20b43f489350276 0x228c3e480a70f62 0x254a09dc7970056 0x7dc0ef81d904fa) (w 0x8f411f8b6303fa 0x20b43f48775049a 0x1d405880a70f62 0x6540cc805b02c6))) (q (q (w 0x1f2422388f501c2 0x17f42f282968163 0x20b405387b1088e 0xb5c35a41df8fd2) (w 0x1fac41780b103be 0x20443e487230252 0x77e079823a8163 0x20443e480b10e8a)) (q (w 0x1d12058c45f0b4e 0x25e07081df012e 0x297c04885ed0e89 0x29c3d8882d0fd2) (w 0x2c422f85a7012e 0x4ec40088110f92 0x25e451802b0f2e 0x2abc1f5837b1185)))) (q (q (q (w 0x190c41684070cc6 0x2c622f88bb1196 0x2104424849104d1 0x2fc53d83ff080a) (w 0x18c42f68c7d14aa 0x297a09dc0f308be 0x2abc05883690172 0x1c8c20384d90cc6)) (q (w 0x20b43f480f30276 0x117c32180a70f62 0xac0ef87c88163 0x200422f85a71022) (w 0x1d1209dc8a30f2e 0x207c400813b0162 0x1e5c40888a3012e 0x3da04bc02b0f92))) (q (q (w 0x50445840b191c2 0x2c442484150e46 0x2d8a058c3ff012e 0x1fac56982ab022a) (w 0x2124470810081ef 0x245c07b8723136e 0x2c437f83e1108e 0x3cc05f84d307fe)) (q (w 0x2c61be8591012e 0xed41a7831711f9 0x1e4c3b48b131192 0x62c675809106fa) (w 0x169c31888bb01de 0x244079845f07aa 0x1dd42c880b10e8a 0x29c3d8882d0fd2))))) (q (q (q (q (w 0x2c63cb802b0f92 0x2104185866106dd 0x18f407f8941117a 0x11ac36d8a55189a) (w 0x107c19988491432 0x20bc3f58467134e 0x25c058881f0f92 0xae40087970056)) (q (w 0x2cda04bc0e910c1 0x10ac09140b18296 0x10041bd861a81e7 0x232c1ec83eb09a6) (w 0x1da207bc45f1176 0xf22080c3ff1606 0x190c096849b0172 0x23c41b7411588be))) (q (q (w 0xff41fc833107fe 0x193443983f48277 0x62c49288550662 0xaa09dc13b023e) (w 0xdf44db41df89f6 0xc2e616850c84d3 0x136610480a71439 0xc2a1ecc8db07b1)) (q (w 0x171c33b802b09fa 0x246c015430b8b22 0xaa185c3610616 0x276c2c0436189fa) (w 0x924328884911be 0xac3f5882f0d3a 0xdd4420830b103e 0x92c62689a28bdb)))) (q (q (q (w 0x212450c85c70cee 0xac3f5882f11be 0x11a4420830b103e 0xae185881f0bda) (w 0x30b21c5c30b0715 0xe2c1ba851d0d56 0xac42083611092 0xbe44558ac686c3)) (q (w 0x207c015832306c2 0xae0ef838b0616 0x77e44380811111 0x172a185ca3d032d) (w 0x14c44af436185ae 0x17b600384668717 0x247a330c99914b5 0x1bea331ccff1526))) (q (q (w 0x15b437e84f90f32 0x15b6381802b0a62 0x15b428ac515000d 0x119c1ff86ef0df2) (w 0x15b6380846b06ea 0x2a3c1578b7f13d5 0x1be4233846b0ada 0x28da2b6c0a70dde)) (q (w 0x1a764798a8f1712 0x35ea35ac56d0df2 0x145413286db8556 0x1bbc37c846b13a2) (w 0x15b623386b50ada 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1425454),(1,14794586003383372562438),(3,16309264602),(4,125356406571143),(7,125356406571147),(9,125356406571155),(11,657604719695413264),(17,10847144907794660253719),(18,1035953273722085576),(19,14026924169),(21,1982578),(22,1135043461780512846),(23,1171591),(24,37783396492986988307603485),(25,1720455),(26,8265123232005697019962),(28,1117027414004105366),(31,905307647808536711),(32,905307647808536721),(34,128103306305670),(35,1585320401054195729),(41,129660024460957366941220875),(44,3440768),(50,8929138465216331677835),(55,8633859946850014077069),(56,6346369091270420471839),(57,8117486221324723585168),(62,8634058098081557733406),(75,86441110935733452277014553),(80,95668115996815),(81,125356406628524),(83,183),(85,87421308977176),(88,986394983572693149),(89,86448526675461624815624211),(94,9335174031210213441708),(95,576514084792041504),(96,121508115734677),(101,9298280542513173078216),(105,10183021592041931055122),(111,63173790476715710720688274),(120,14462490561363849658374),(121,1139531115805499549),(123,8275540061166663158907882950623257),(124,716156463526002742),(127,4612167947022185652241),(128,100953386305333496042348558),(130,120409543893151),(131,111230473617480519449895009),(133,96217737666588),(134,7158178969948368552070),(136,15906226320),(138,4722776351119813894163),(144,8296213649545309759541139105619982),(145,990912328102273181),(154,1008902534402867233),(155,139100771524753),(156,1825580289944514897476308764278790),(157,4442367676705420938909741954097166),(162,986374640459890766),(174,981871590655615111),(175,66498963696977144620155026),(176,878304192523108507),(178,981886983951990811),(192,1058466873409265803),(195,990912328303599755),(196,1288047087694594070),(197,1288047087694594062),(198,1288047087694561294),(199,576477796478664718),(200,316950433453410719727190704162),(201,73148535509391543813816477),(205,986391134678147231),(217,80273610948643),(220,2028404386284037923462673126735878),(222,5030617003537319829489551227084814),(223,873792345753075846),(224,873796743799586950),(225,124804368777350),(226,309521584070553912365539541018),(228,14905419600110310195234),(229,873793445264703622),(230,873797843311214726),(234,13087703212),(237,2973983),(238,8929282600747184750762),(239,100955857835763100998164497),(241,9150269678078552408096),(242,7708187196958688130282974519984208),(243,139103926231197),(244,10671497351),(245,576511335945879578),(246,100067236438150),(247,11142315349115366924319),(248,126455918223462),(256,2170465435547780508135207559380998),(258,163425616307353245215308726278),(259,10994736874783114616842),(261,12987084341976047943712),(263,16913465473),(266,129205166907531),(267,837765199746654367),(268,1053937981860438154),(269,1053944578930204810),(270,1053944579064422538),(276,1414190210337841178),(278,8043622687134822138002),(279,9335169527058078810285),(282,7140032177226632102037444595818528),(285,86441553765684210439553055),(290,12987084341976316444704),(297,174245343079359018887799839951105105870879),(303,7708172398800220013494626989596701),(304,11289920813158069854226),(305,11289920815357093109778),(306,9298280542511763652752),(307,1558296054712582170),(308,563003285037121565),(310,106665178554525),(311,16913268865),(312,842260551895662620),(314,837769598330101906),(315,1089973376620331187),(316,1089971177462849682),(317,98966650888222),(333,1396198905330753591),(334,1558296054712647706),(335,139104530284725),(336,16980385949),(337,9297870661063897899023),(338,576478346570055694),(339,91282164170820652770910246),(349,11585037196439035723823),(354,1026923531324309657),(358,96217938993297),(362,114852675792886373519155245),(375,14794739153262386675778),(388,1468216364308684806),(389,54407528654423566593441931),(393,123157383340128),(399,10671595667),(402,15638249682),(403,12987084341976316379168),(406,539798077492276666531037044758),(407,70375724146705),(409,15101141137),(412,12765628834200420605963),(413,12175256457150223441930),(414,12175328519691929477130),(415,1053963273782313099),(416,107214598815896),(417,91282533294896197566447630),(419,121510666264714),(420,1053962723422060682),(421,1657391190238830609),(428,990887036314665099),(432,4612231017210392829981),(433,123708816728212),(435,12987084341976316444752),(438,1504246261309063238),(439,1504246261309063182),(440,1504246261309030414),(441,1504245711217672206),(444,9150566911255912357917),(452,8412728724089973784721),(453,563016481593188412),(454,9298167939323516395550),(456,15034097808),(457,123708749971600),(460,3858193635121068445878999949295236312476098566),(461,1522266157712302098),(462,34458075586179676921987090),(464,136905506857146),(465,14295441555),(469,1094495670428213395),(470,1089990970819895442),(472,1116978477884399644),(475,4237315833064303522959802078134545244209348674),(477,16617236399593237087901235419493253126),(480,1094503916765421707),(481,959382729375531144),(483,6641535016349532831884),(484,1558295504352788506),(488,8486322008206566809616),(490,576478346570022926),(492,136129065463146919049809389030130734678022),(495,12323370879628469723150),(500,1734165097308804530190),(501,576514084792107040),(502,68727597850712),(503,10551803340134145040406),(505,133055739748507),(518,4036845962804783176055073428483991039941795858),(519,123314123386407213708361757),(520,995415378645098697),(521,12080783438),(523,102266662166586),(529,1139531116543754394),(531,9335079443522806939842),(537,4464575989930946461721),(541,70372435574806),(543,70376865300568),(544,139104530112690),(547,3539072),(548,12765628834750780792858),(549,10551974491763392094230),(550,1139531116342124698),(551,12987052816778052313120),(552,16308756627),(558,3408000),(559,3506304),(560,3473536),(561,100957333674368742474727496),(568,194620672491619),(569,194621209362531),(570,194621209395299),(572,16980541674),(573,16242229475),(574,16242262243),(581,576493191252230170),(584,139103993299117),(585,8966158076695788814540),(586,1925166),(589,576478346570055702),(590,13208332681418425950255),(591,38690238400125353480118301),(593,616567590331083663853393346754),(595,126457864577158),(596,12323141198251194712143),(600,1657384043413250121),(602,13208413748962376736809),(606,74959267587867864047075448),(607,1026944423521960093),(608,16644907208),(610,139104932823221),(611,63145347830456800377835441619514777626),(612,1228871),(617,576514084523606048),(620,133053457752237),(626,8264843959346414444571),(628,9297870640721590616094),(629,307042076882487431396084695084),(630,98967791796248),(632,15436759249),(633,133603750527158),(634,130307833036972),(635,138554371571884),(642,21269676413706892252499262635289862173),(644,13577938674007778590817),(648,1013431425616298014),(650,8966144564247773454530),(654,68726658236496),(655,4722884455657577693222),(657,576524531696156754),(665,13872528070710057959509),(668,1135040711861280924),(670,66528238952536),(671,2515308503280075497729613917339700),(672,921139219441970303187357696050),(674,1053921484755820559),(675,10551785325185745502233),(676,2951834876849175216142),(680,136349911883804),(681,1117027414004367540),(682,1103514961828012178),(683,1135043461982617780),(686,12080234512),(688,206716307144792),(690,86446239720617418101612566),(691,139104932905173),(694,123707608727576),(696,44131105699797614385815567),(698,1094501167986704578),(699,14020660531774391697468),(700,1139547611231781084),(705,916142128071627735384957280306),(706,576529479565672540),(707,563016481593196636),(713,14351864145614343323654),(714,7822122132917426733192),(715,14499438098204019736582),(716,14647012050793696149510),(717,14315123789751604543522),(718,14942159955973048975366),(719,15089733908562725388294),(720,15089887040847405711394),(721,1876088),(722,3481969),(723,3514655),(724,3547451),(725,779209057533853835),(726,7261360160768999016160686343028808),(727,3350797),(729,123157383094368),(732,8264983604474263158880),(734,119853277724753),(735,3514649),(736,3547417),(737,995412625906122888),(739,3383424),(740,711654513233231905),(741,563016481593065532),(743,17833390022427487640985617),(744,3547423),(746,3187043),(747,3187015),(748,96217939001483),(749,8929260079446553149574),(751,1139532215182966941),(752,247605539200129040543652315146),(754,2596396037224760788993072257359898),(755,601692661014597148005957599258),(757,166579703005206),(758,16309297370),(760,12987052816778924785689),(761,3186995),(763,4243016879570600280086),(764,68726658031633),(766,3547447),(767,544988887400448032),(768,104576031414278396255363101),(770,623992510225402346361575964719),(771,14020088509751603503133),(774,80273610948709),(775,1089973926376145066),(776,11693206324639258850398830625206598190873434079250),(777,3318087),(778,14942313105852063088706),(779,711649014735487006),(780,1035908187906162790),(781,15052993570294320398402),(782,99516339667084),(784,702641815480746012),(785,1135035763991093344),(786,109412029908202684592807978),(788,4722852915615168544782),(791,1090000867967975594),(792,3514703),(794,3187027),(797,3383643),(798,3473533),(799,3039579),(801,3514715),(802,68726658187306),(803,2515266406971510306941989988876316),(805,1116972981198831736),(808,8389484624),(810,3023201),(811,1053922586415644778),(813,125903880405126),(816,4722848418062922276934),(817,76473745663675721003573442),(818,3481959),(820,104581381609640741120475162),(821,70371898638374),(822,3481963),(823,576517380843626510),(824,70730425165314363635752986),(825,1360143716006092842),(826,15705358563),(828,13651153631026661179442),(829,4722803382066446860314),(830,15101132944),(831,136905506996437),(832,945855989319712920),(833,576493741612023834),(834,106394622395765445926551584),(835,3416435),(836,3449203),(839,16308682899),(840,1859759),(842,114856586921469712085499964),(843,136355885244595),(845,12765561280206010277919),(846,9335174022963674964120),(847,9298140900131283918875),(849,16309198998),(850,878288799226003489),(851,13087703215),(852,2029367045683685826574),(853,1135044011537080521),(854,1843293),(855,4722884429816101527578),(856,8121016408),(857,138555110105300),(859,65892286988711654568099918),(864,98967590502428),(865,708167595791306957863470358560),(877,136899399393304),(883,684627416971264024),(900,27808651518889292021841934),(901,8264925057129149480993),(907,65892213129641477445771278),(917,11585118278274758623261),(933,139104932864173),(934,13356005718149586182223),(936,819735405792378934),(938,1116992774824198288),(939,12483715223),(940,10067009607),(942,80273610948686),(944,981864992377716826),(946,123157382692910),(948,1504255607157899278),(949,102815008792729),(950,5801323809674264364125649811922976),(951,460561452939996877705229623318),(953,1053945129088696492),(955,8965694149300729634845),(957,86446239720557494717898774),(959,138550546104444),(961,921139219441970303187357958226),(963,16980476085),(964,1008893188151312417),(965,563003285641101341),(967,139104597401773),(968,5756068768515994910808),(969,53332220174368),(970,14094393491),(972,8121016400),(973,8412728724086416613404),(1006,128657558823059),(1014,15100723344),(1048,4722776342873476685846),(1053,8301845566324644954248),(1062,16309248198),(1063,9187577560622266007734),(1064,1504255607157899334),(1065,196819561537571),(1066,3383583),(1067,2548015),(1068,1117019166458323040),(1069,9150621011629736509529),(1070,3449209),(1071,13356577745121250492458),(1072,10551893420373096783894),(1073,8486484160886587252763),(1074,194072191787088),(1075,120407194738827),(1076,16376553667),(1077,53332488683599),(1078,2842752),(1079,8486340029207381065789),(1080,986395533261389980),(1082,111611101716619),(1083,309521583849251543470790049826),(1084,68916815340722098231558300),(1085,4722848418613416288282),(1086,133605428519114),(1087,138550546104449),(1088,133605830647955),(1089,1026944424125579409),(1090,16912842881),(1091,10551893412126692392977),(1092,1504246261308645390),(1093,873796744672108682),(1094,9335142496116747673801),(1095,4722776342873476685838),(1096,1360145915297783822),(1097,623995230308496479277219315808),(1098,8965991420966902775942),(1099,4722848400468722704410),(1100,102266796662930),(1101,14020088512500382261301),(1102,202318260568105),(1103,14027399318),(1106,10551974489564368805902),(1107,1720343),(1108,139104596893867),(1109,16980386011),(1110,1139547611231568050),(1111,139100771680409),(1112,10671571097),(1113,10671562894),(1114,8412701696994047139994),(1115,1892398),(1116,226507516346456),(1117,3514721),(1118,3481935),(1119,114912455286937),(1120,15369183352),(1122,3449143),(1123,231450888945686),(1124,12322785372643577421855),(1125,106390194929469433955590176),(1126,316941969902793790644325449754),(1127,3416379),(1128,10551803340134145040398),(1129,1134987379708313724),(1130,1008886590141939808),(1131,837749804301860922),(1132,6862904954082770862138),(1134,2158003661430264906565246617357488003359393888857611157510),(1135,9335079445721964413122),(1136,16980345005),(1137,3481903),(1138,9335151502766045298844),(1139,64080595611984007657504902),(1140,14765744323),(1141,37783396502000237560561704),(1142,16980418780),(1143,2547999),(1145,16711975083),(1146,3547439),(1147,3416445),(1148,576524531696025650),(1149,136350046101534),(1150,14315123807345938333762),(1151,102815881175164),(1152,2072805),(1153,87421510426771),(1154,102815008759955),(1155,16309330098),(1156,12323321301549594304543),(1157,13490135175),(1158,842260551895662682),(1159,1597590),(1160,614085967374912069239392911392),(1161,1139547611231699122),(1162,8301953677456122576942),(1163,14698143891),(1164,3383631),(1166,3416411),(1167,139104933011688),(1168,1094499518719303839),(1169,136905574105288),(1171,16644833409),(1172,133053457809578),(1173,15827788350986566361114),(1174,1612355193964904486),(1175,9335065932719830728737),(1176,10551749296938616569873),(1177,8633787858466026315806),(1179,16912490574),(1180,4722852930459380867114),(1181,8486340030308973068315),(1182,102815008792711),(1183,1135030266030686301),(1184,16913375441),(1185,94905289007684416478355482),(1186,136351657074840),(1187,12987070831177367224352),(1188,8486484158686758821927),(1189,653098920910135311),(1190,12550840474),(1191,238047421874214),(1192,282270278373146871828672757766),(1194,1693419988130209817),(1195,931007081019862663706390192158),(1196,1116980128896860280),(1197,576519582752784426),(1198,1396179110363324454),(1199,68727262240828),(1200,13060772240176380764199),(1201,1396172513025056790),(1202,14094090311),(1203,1360130521329614865),(1204,10671571091),(1205,8264857500385557954656),(1206,12987070831177367150624),(1207,86321931640968),(1208,1089987120515678387),(1209,1666466560019808306),(1210,2596457950851262989240928219496482),(1211,8264979077780931534899),(1212,16980344949),(1213,13651108582383788974135),(1214,133605360787591),(1215,128657558593683),(1216,115462009725075),(1217,139102986346675),(1218,86867928817694),(1219,16979501149),(1220,32644945066126123295170586),(1221,1585320401322639377),(1222,3416427),(1223,1139547607473242285),(1224,1585320401054588960),(1225,16980344941),(1226,139104932937909),(1227,14698438810),(1229,16644055118),(1230,1134973634403524686),(1231,1711436585058926652),(1232,133605361270938),(1233,202318528995408),(1234,3449191),(1235,8412728729038447247554),(1236,136355146375274),(1237,120407194755214),(1238,104576031409769848825667615),(1239,16644472984),(1240,1026944424797028497),(1241,10671538323),(1242,13024522781072883941456),(1243,563003285104230429),(1244,125355869544583),(1245,10671562767),(1246,195),(1247,68916815340717699245506713),(1248,576490992228941846),(1249,87421510361227),(1250,1135044011537268948),(1251,4722830383871189966870),(1252,62871522033746114272919691),(1253,4722722293080878473238),(1254,4722884429266077171738),(1255,1302663),(1256,1843405),(1257,8486511180284925698087),(1258,10671513742),(1259,3506301),(1260,199027308986435),(1262,125356876226717),(1263,16309248150),(1264,133605831188693),(1265,6715398548333900587023),(1266,120410617782426),(1267,73449143448125039587704966),(1268,133605764063437),(1270,102815747006621),(1271,15302287531),(1272,10067452039),(1273,100615985537169),(1274,12322780866295170981919),(1275,1053963273782313164),(1276,68726658179151),(1277,10551947470165694996502),(1278,1630371791766306890),(1279,7674741834561635860620),(1280,15101239453),(1281,123155906568222),(1282,111230473617488214890389534),(1283,15033565265),(1284,1504245710948802574),(1285,120407194837134),(1286,1657384043480358991),(1287,10670530583),(1288,12987070831177366765585),(1289,139104933011690),(1290,136351522848897),(1291,8264852999535111446559),(1293,8043600154838469697559),(1294,1089973926376087722),(1295,8929291613443661979830),(1296,1139547611231699154),(1297,15436759240),(1298,73450582456298424442765458),(1299,15436849365),(1300,1657393390470094928),(1301,15302221977),(1302,67706561224914376659304498),(1303,136349106577424),(1304,133605830910099),(1305,15906644173),(1306,1612355193965133894),(1307,139100771745964),(1308,139104933011692),(1309,94904624852840169098043423),(1311,10671562835),(1312,136351925149754),(1313,12765561280205473407007),(1314,623989487689222133035544346654),(1315,9298212975317508284491),(1316,9298276039463033012434),(1317,986403780672577675),(1318,579410950266383153657041829919),(1319,10671538315),(1320,9298212978622351540266),(1321,10551893412126692425745),(1323,10671472667),(1324,10670530575),(1325,12322906976431257542726),(1326,1843281),(1327,316942875637783676450943189006),(1328,309517351944682983435171766286),(1329,9150625516332097519782),(1330,113648177664750486664675358),(1331,12323433926724650876942),(1332,1008893184392421391),(1334,1135026959375114318),(1335,1008905832937685025),(1336,1094503916833038530),(1337,1612371136950886498),(1338,945842793569402910),(1339,1139534415615508653),(1340,16980385965),(1341,12322906976431257542670),(1342,1139544311555596466),(1343,8043618172539943247899),(1344,202326045360208),(1345,13651113095330943262770),(1346,1139534415615557660),(1347,1630361895557636173),(1348,9335065932722649645114),(1349,1666466560019808338),(1350,136351052734480),(1351,139103321825432),(1352,139103322202320),(1354,139104530170037),(1355,4722848401019082498074),(1356,8043618185727237677083),(1357,1062978719843696715),(1358,1228883),(1359,601707171482019217629267410998),(1360,102814673133707),(1361,16980345013),(1362,133605495488666),(1363,1765467133854670854),(1364,680007),(1365,133605965127834),(1366,139104530112669),(1367,12765583798204147130397),(1368,8634112156672665083962),(1369,6715331001493094449206),(1370,8634112154473641828406),(1371,14094164121),(1372,9335079443521531822237),(1373,11142315362309506523183),(1374,136128400686889749762659555718424179056646),(1375,15503376519),(1376,12322906976431190171665),(1377,14765129809),(1378,14020102025498824892508),(1379,133055538430150),(1380,133056410894537),(1381,8412728729038447198353),(1383,120957890175124),(1384,4722803380417313579025),(1385,120407194837127),(1386,8590786640),(1387,15503401095),(1388,66194555391158202903085084),(1389,14020088512500852416604),(1390,950329897904922674),(1391,5866744738157469376545),(1392,6862977012776253407290),(1393,111838108835827811588194388),(1394,10671472775),(1395,1630431714076123171),(1396,127007687123079),(1397,123615100291544634567647238),(1398,8412728729037172129949),(1399,563003285842821152),(1400,199018853261347),(1401,986403780672577695),(1402,1053945129088696491),(1403,2547840),(1405,133055538405577),(1407,679959),(1408,8412710713539151020189),(1409,120960977158219),(1410,15503450247),(1412,100067639132214),(1413,120407194837142),(1414,120409073991837),(1415,102815008792718),(1416,133603213615274),(1417,1585320401323024416),(1418,10671570959),(1421,139094731194447),(1422,247607957310063223079140941863),(1423,539779337260333621221463228444),(1425,1121529913046163637),(1426,13208413748962376736815),(1427,12550750355),(1429,11543978038),(1430,29319845682374531277381654),(1431,711654512695975969),(1433,76472970792326687394119834),(1434,166037463359502),(1435,106665178554522),(1436,238047421874190),(1439,8966135548799832473746),(1440,87421711663243),(1442,711647911263723535),(1443,133605831172274),(1444,133605831172277),(1445,8966135553747634798738),(1446,86871082655759),(1448,8634085135073625366571),(1449,1360143716006092814),(1450,1657395038596489233),(1452,4722722284834474115089),(1453,134156727894235),(1454,102815008792726),(1455,837756402579128347),(1456,202318260527184),(1458,125356406595719),(1459,8412589094907325833362),(1460,102266662387770),(1461,986391134678106271),(1462,96217938968711),(1463,7158178967197911695494),(1464,98967590518814),(1468,120409812025491),(1470,134704335896755),(1471,139100771754159),(1472,139104597393580),(1473,139104597393579),(1474,130307833036971),(1475,139103926132907),(1476,12550840490),(1477,8264857502583775559738),(1481,1099011912761753775),(1482,9150287705671201398812),(1486,15906685155),(1487,1302675),(1489,111230326025554214737682522),(1490,120409074057373),(1491,102266325909520),(1492,12550660243),(1497,120409073991839),(1498,67705712670180088998838368),(1499,1135026963334570077),(1501,9298248963432396005392),(1506,102816485294234),(1508,6715263404610951700495),(1509,11745353863),(1511,1135028616763613340),(1512,1135030815786868892),(1513,1053929182612791326),(1514,819737604614045750),(1515,945855987910377618),(1516,127004197077022),(1518,7490215850328657715346),(1519,1896078671618916402),(1523,13355929156955920621615),(1526,98967791845406),(1528,5829855740962542395422),(1529,14295900304),(1532,13490110601),(1533,136900741677086),(1534,136904902541418),(1535,109411071762566),(1536,100062068351030),(1537,100067638911030),(1538,15101288605),(1539,68917073707745065244672172),(1540,819741997224288271),(1541,87421443252359),(1543,1139547061408850093),(1544,14094033031),(1545,9298167906338033598497),(1546,9298276039463032750258),(1547,13208386729564038815782),(1549,126457260195974),(1550,98416962224275),(1552,96217939026059),(1553,123709354041488),(1555,96217938968721),(1561,136351522848888),(1563,13355924648408021327914),(1565,6715326496793754263686),(1568,1135043461781430389),(1572,15235186860),(1579,16309248135),(1580,1058466323049701515),(1583,128654538793098),(1585,111227005224261898356776990),(1586,9335169528711037665452),(1587,120410617364555),(1590,1396179110363324438),(1593,133605361016971),(1594,98967590469656),(1595,128654941454442),(1597,125356406571179),(1599,12081004622),(1600,1035927975088218151),(1603,1950117466483318798),(1605,8486484121854260568154),(1606,1008926170479853643),(1608,9297870667660967288857),(1609,8633913996085943459883),(1612,123157383315552),(1613,702645114417979425),(1621,126455918198886),(1622,1630433370859986986),(1632,10671571079),(1633,873792346222944394),(1635,2040037),(1636,8634112112688173015079),(1638,138555110088899),(1641,1008893188419747873),(1643,122408351372412926619615298),(1644,123315045737123898500644930),(1645,222109000056931),(1648,102816485163155),(1649,96217939001489),(1650,1914089222441812010),(1652,87421711687819),(1655,1026944423119003793),(1656,1396207703839662130),(1658,117570471175457090184601610),(1661,95118293155988),(1663,139104933011676),(1665,206716307144807),(1668,1396146124410445865),(1669,6288294709540321106910483858055195),(1672,133603213615258),(1674,262474119626695491017844785186),(1675,549957784193497929607120731413282958934050),(1676,122406174417886809864421391),(1677,950361788171845811),(1678,1089998668676251814),(1681,1139536065151385745),(1682,9298276025712023183453),(1683,9664471121),(1687,13651730146204790177842),(1688,15369650290),(1689,9298140877039728304144),(1692,837756396002205711),(1695,8633724794875492786192),(1699,981886983952621703),(1701,990891434361176217),(1706,15302295723),(1707,108203104088588605979025455),(1712,623978000680096795241748873230),(1713,139104597393589),(1719,711647912471937057),(1721,6862891436128740794384),(1724,119858848432218),(1726,810731502320230431),(1727,702645111263338527),(1728,711654513232846881),(1731,9150422813660022513722),(1734,98967590404112),(1735,6641602571443454615585),(1737,9298275991627162722397),(1741,981863889644150799),(1743,138554169466958),(1745,76170370100764090078830625),(1747,11610628177)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574694 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1be435ac51508cd 0x22341c746ff8dde 0x1aba391c35f04ca 0x1c0c2c482d70252) (w 0x269c46f86e10de6 0x119c391833319de 0x1bbc37c86ff0056 0x15b437680a70dd6)) (q (w 0x1e3c33a474588d6 0x198c2a180bd109e 0x1c0a331c2ab014e 0x269c46f86f30062) (w 0xbe450086e108ce 0x29c37586ef0df2 0x1d14380856d0dda 0x227c6788d1c8063))) (q (q (w 0xe3a3bac3230652 0xc41c4877513a2 0xac12d84470bfa 0x15b437686ef0df2) (w 0x1bac3a287010b1a 0x1bbc37c86b5014e 0x107c33c87028063 0x942788afb072a)) (q (w 0x1bb4015825b0df2 0x15b437f80590d12 0x1c042c680a70dd6 0x11ac23380310e8a) (w 0x100420188fc8063 0x7a418f86e689e3 0x10ac0bc456d99d2 0x1bfe0ff82528d6b)))) (q (q (q (w 0x19b412d82590819 0x111c23086ff11ea 0x10365a3802a84b3 0x15f43a2c28d1af9) (w 0x1d1437147758856 0x22623cbc6f50ada 0xf3c29480c904d6 0x10ea3d8c0a7074a)) (q (w 0x1f261d383cf01c2 0x96c3e48add17ad 0x1f26375802b0dda 0xb241288add0d01) (w 0xac29887c90296 0x1c0c2c5856d0f62 0x1ec605387010dea 0x115c1eb887703c9))) (q (q (w 0x14c41f6855f08b6 0x171c35086930c9a 0x1dd43d841e58b16 0x1e5c37a856d0dc6) (w 0x15b43718d7d0556 0x19e438047758dea 0xff445a83950976 0x78418286fb1a3a)) (q (w 0x1a2414c837103ae 0x16412d85fd0c62 0x162c376844708be 0xdfc381802b0596) (w 0x38437486b51342 0x176402a805f0de2 0x1b9c03a805d032a 0x2b4c48b8a0b0282))))) (q (q (q (q (w 0x1be43ba87890d72 0x162e05386eb0dea 0x219c0f489170dcd 0x1bd42c58d811936) (w 0xdd42c88ad48b17 0x1162568045015e 0x77437e85910cc1 0xc1418689ff06ea)) (q (w 0x2be37886f51a3a 0x190c22484f90df9 0x2bc0eb82990bf6 0x96c37a84070de2) (w 0x2be05386eb0056 0x13ec3748591138d 0x11720eec0a70dd6 0x1bf4224891d0b22))) (q (q (w 0x1bac12d840703ba 0x2bc37d86f1014e 0x6640708061023e 0xac02281510dda) (w 0x7a404a819700ae 0x2c9438040458dea 0x11b434888ad0dd2 0x1c0c1ca8b3f1132)) (q (w 0x1643bb81eb134a 0x29c37d86ed0dd6 0x1b9c0cb8151023e 0x1bc443d86fc815f) (w 0x164402280af09f2 0x47c37a86f3080e 0x7a43738095032e 0x117c31883de808b)))) (q (q (q (w 0x1d406786f106fa 0x1140818199032a 0x1bd42c886e11b02 0x259446440458b16) (w 0x63c1ca863101c2 0x2441be81eb08be 0x31d2057c6e30b22 0x2bc37841dd8556)) (q (w 0x162c37981330dea 0x1142b680af8dc6 0x1142b6813487bf 0x2a042c046b58dd2) (w 0x101422c87030e8a 0x19dc35a83df07fe 0x1bcc37a85910b8e 0x1142b686e30b16))) (q (q (w 0x142c01e894a87bf 0x2ae40b8823d0dce 0x8540fa814309ba 0x2e244a687870afa) (w 0x26bc3a286e91702 0x1e2409a824d0db6 0x164437786f91afe 0x1bd201ec17d0dea)) (q (w 0x31945c041438062 0x1b1404087a282e3 0x1ae62c887a68d6b 0xaba36dc5910de9) (w 0x1b860e780a7131e 0x1d1c36e81a71041 0x1bbe2c888068dd3 0x82a3a2c0a70ea9)))))) (q (q (q (q (q (w 0x16445a8458f8b1e 0x26a45478bfc8eab 0x164440e8589108a 0x29023bac9a9055a) (w 0x2b1a3cbc77503fe 0x237c1948323123e 0x1f0c3dc841f085a 0x7fc3cb846b08ce)) (q (w 0x29e451b47758eea 0xb1c494826b0f2f 0x1dd60fa80a70eea 0x1454132824d1109) (w 0x11ac4e88467198e 0x1b7a132c20f137a 0x1dd413247b18b12 0x2654509860e8eeb))) (q (q (w 0x1dd43aa826f124e 0x1bd23aac1f5014e 0x164440e4775855a 0x1fa607480308f93) (w 0x2262132c26504dd 0x1d5e0538757183a 0x284c13bc2ab04ed 0x67c2e747eb814e)) (q (w 0x285467d8a8d0aa2 0x226414280cd0186 0x29c3f58a4111f6 0x22ba066c2650eaa) (w 0x154605382af14f2 0x284c15689710d01 0x33423c82890aa2 0x1d5a066c265014e)))) (q (q (q (w 0x99406682850f2e 0x15540068c5e819b 0x29c23c89950c1e 0x249c50982771426) (w 0x99411b80a7019a 0x1e2407483e8819b 0x17b401542658db6 0xfa6296802a84ef)) (q (w 0xb1a296c41f11d1 0x16443df455195ea 0x1b6e2c887188b9f 0x8f405385eb0d71) (w 0x113436d45eb8eaa 0x280c51d81250dde 0x47c1ca85eb141e 0x173c12d82c10a32))) (q (q (w 0x249c35c8a130056 0x11e429780a70f92 0x8f42f48687119e 0x8dc06685510eaa) (w 0x1466509802a8583 0x238420f81bd1335 0x301a0deca15049a 0x1534235874b03aa)) (q (w 0x1544160828d037a 0x33411b890108f2 0xb062c48844837b 0x11ac233884d0e45) (w 0x291c182826f041e 0x16263d885891412 0x16241b78503099d 0x93449b82c10eaa))))) (q (q (q (q (w 0x17bc4c68631110a 0x6f43aa823d0bd2 0xb062c88c98837b 0x93451780831335) (w 0xa3450a4503837a 0x140e10785031702 0x26545b8809118fd 0x16264428503037a)) (q (w 0x312448985f70055 0x265451b8b691612 0x66408f80e1110a 0x1d540538589032e) (w 0x140c0de8075019a 0x20c12687b0819b 0x140c0de874b126e 0x93416040cd819a))) (q (q (w 0x1b4404187f68b13 0x26542c481bd0b22 0x33628180cd04de 0x93a0dec5911035) (w 0x16443ec45038e96 0x74c0e88a148b23 0x74c0e8887e8b9f 0x27540b181968bd3)) (q (w 0xbac1788a228bd7 0x145419489c48bdf 0x119c2358a27004a 0x26f406685e909f2) (w 0x348c11b85028653 0xca44808329137a 0xb3c12b82bc8653 0x17a6194820e8a07)))) (q (q (q (w 0x10b42fbcc0708d5 0x17a411b81d3039e 0x16343f745e988ce 0xabc19485e90b1b) (w 0x15fa194c329014e 0x8dc127811114ee 0x16342e7820f1a46 0xb02107c329055a)) (q (w 0x2d3413242c18556 0xca6003857884cb 0x9bc06684ef0581 0x83c1604579841e) (w 0xab406e8cfa8b1b 0xd6c0068063087a 0x15fc2a6862f068e 0x16340e7878f0456))) (q (q (w 0x33413785790652 0x99450140dd841e 0x27c0e582ad1356 0x18bc1f883450066) (w 0x153c2c482c10456 0x15e42bd857f1472 0x37427c81bd03c2 0x164405386b9046e)) (q (w 0x249c066820f04de 0xa3423c40cd841e 0x41248a1509f6 0x92400040dd819a) (w 0x37416081bd819a 0x2bec66388de841f 0x754233846b083e 0x83c0de8a130556))))))) (q (q (q (q (q (q (w 0x33424a40dd81ba 0x305401540dd81ba 0x756293802a837b 0x406e82491109) (w 0x54c2ec40cd819a 0x1e8c6018bc881bb 0x1a3c015420f814e 0x9964d885ec8457)) (q (w 0x26f4132426f8056 0x33404882a484cb 0xb060d786e6854b 0x1612194c0cd15a9) (w 0xd16066840909ce 0xd1e6bc824d1b35 0x1d405388b3055d 0x20c20b86c686b7))) (q (q (w 0xd6c5a643f18f76 0xfc451b824d131e 0x15c43ae435b814e 0x2aac0a6815115ca) (w 0xfc6053860f00ea 0x47c205886d04cd 0x31dc19a82cb04e2 0x93463f80090efe)) (q (w 0x35545d9834707e2 0x11a440c43f1819a 0x16944d1837506fa 0x110c20582670c82) (w 0x74408f813f0d82 0xcd441b830105fe 0x20ac0828347032e 0x1d41f887df0ff6)))) (q (q (q (w 0x2da40ff893887e3 0x137c63f834707e2 0x334126877f18ee 0x16941b489a2868f) (w 0x250c16b86031312 0x65c08f815516d2 0x137c1a38a0b0d82 0x1dfc63f807518ee)) (q (w 0x7844634347849a 0x38427c8cab00b2 0x93410780750332 0x27021a3c0cd068e) (w 0x3344e6825b0472 0x36341a38b7086d3 0xd6c63f80830122 0xd6c1f843478562))) (q (q (w 0xd1c1268b4d0562 0xf440418c80868f 0xfc60e7834686b7 0x7640dc8a57112d) (w 0x1b1c0dcc1ff0cd6 0x1b4c36486d907e2 0x1d40418089011e 0x83c1268b4d043e)) (q (w 0x1eea044c0cd039e 0x1f3c5a680750372 0x1dc03d87ff0ff2 0x2241a380cd0d9a) (w 0x73c107824d043e 0x38457b829680ef 0x1d427c835b0332 0x73c1078077169a))))) (q (q (q (q (w 0x1de06680a7049a 0x66408f80e106d1 0xfaa03dc075032e 0x3341f0843f130e) (w 0x6e65f887468113 0xaa107c3a50055 0x152c015426b84d6 0xe96292802a868f)) (q (w 0xaa1f8c5290055 0x11dc01544098a56 0x11de2878552887b 0x11f2273c8950055) (w 0x143c13c447d8a1e 0xeb628783ac84f3 0x912105c0cd0415 0x150c0154245819a))) (q (q (w 0x149e06685628a4b 0xaa294c0cd0abd 0x148401543a98752 0x142e066850a8a43) (w 0x15ca283c0cd0a0d 0x334193452b819a 0xd9e0668366864f 0x1432139c2730055)) (q (w 0x3341ea450d819a 0x150e4d0802a87ab 0x14ca23dc50f08f5 0x3341f54533819a) (w 0x152e524802a87d7 0x233221dc0cd0875 0x27a4015454d819a 0x154e2878ac68a9f)))) (q (q (q (w 0x171a2afc0cd1229 0x33421f4563819a 0x111e0668446887f 0x117202cc0cd00b1) (w 0x33422f445d819a 0x1186066846088bf 0xaa245c0cd0915 0x33424d457193c2)) (q (w 0x97e066825e8937 0x2b2224fc0cd093d 0x3341db45738a1e 0x15e6426802a876f) (w 0x2bea2c4c50f0d55 0xeac015458d8a1e 0x16465a5802a8757 0x134a2e3cb490055))) (q (q (w 0x2c8c01544d3819a 0x176654f802a8b9f 0x147a1f9c50f07e5 0x334291451f819a) (w 0x17a60668b548a47 0xaa2f6c9130055 0x143c5dd46039726 0x190662b802a8c5f)) (q (w 0x2fa347cb5b0055 0x143c62040bf819a 0x1ae651c802a8d57 0xaa36dca7d0055) (w 0x3342c246ef999a 0x1d2e59f802a8b0b 0xaa3aacc730055 0xaa2f3c0cd0bce)))))) (q (q (q (q (q (w 0x334263475793be 0x1e3e67f802a898f 0x2d62129c0cd04a5 0x3343354797819a) (w 0x19be066866e8cd7 0x19ea3d8c0cd1395 0x334341467b819a 0x1a1606686848d07)) (q (w 0xe2357c0cd0d5d 0x33419740398a1e 0x1c5e0668716865f 0xaa3e4c50f181d) (w 0x14e401545758aea 0x8d606682348a73 0x1e423b7c0cd0edd 0x19fc0154791819a))) (q (q (w 0x1106220802a8cff 0x176a3f5c0cd1061 0x220401545db8a1e 0x1e003802a9003) (w 0xaa408c0cd1221 0x124c015481f90fa 0x7ae06681ea8927 0xaa279c4f30055)) (q (w 0x3343bb445188a2 0x33419647778056 0x32e28780ca865b 0x232a016c50f0059) (w 0x143c68e482d819a 0x20c62878928905f 0xaa307c50f0c1d 0x21a401548379442)))) (q (q (q (w 0x211e48f802a9083 0x1552032c50f00c9 0x3344e645558a1e 0x184606686109093) (w 0x18a2117c50f045d 0x3344ad4629819a 0x213e0668938909b 0x287a282c0cd0a09)) (q (w 0x3340c748698a1e 0x21b64f3802a831f 0xaa439c0cd18c5 0x23e243dc0cd1126) (w 0x241c015487d819a 0xb5606682d490ff 0x78a440c50f1439 0x2f401541e3819a))) (q (q (w 0x2216538802a817b 0xaa446caa50055 0x2aac0154893952a 0x225e0668896912b) (w 0x299244fc0cd1589 0x33451648a1819a 0x223e066888e9147 0xaa456c0cd1489)) (q (w 0x28c401543c18782 0x14260668508916b 0xaa461caad0055 0x2c4401548c79a22) (w 0x23360668a969197 0x19c22f2c0cd0bc9 0x128c0154671819a 0x64606681908947))))) (q (q (q (q (w 0x255a07bc0cd01ed 0xe8401548db819a 0x1a8e351802a8743 0x297a478c0cd12e9) (w 0x33456848f9819a 0x241e490802a91f7 0xaa488ca250055 0x33409d491392fa)) (q (w 0x45606681148277 0x64a26cc50f09b1 0x33433041938a1e 0x145628a802a8cc3) (w 0xaa391c50f0e45 0x33437f46638cc6 0x33606682588dff 0xaa0b8c50f02e1))) (q (q (w 0x9940154259853e 0x99661183ac8057 0x208214fc39503d5 0x66c3b0437986f2) (w 0xe04318825114f6 0x195c3ae845f0876 0x2ea40708751002e 0x338c0ca80750136)) (q (w 0x13ec0538bcb032e 0x143e2b186a08337 0x2456205892b08bd 0x196c0538d550c1d) (w 0x47c48a88d316fe 0x13ec32b890d04e2 0x5345e581510eba 0x1bbc0e6491b8336)))) (q (q (q (w 0x1a9c0e182590b9e 0x66c0a681511236 0x2dba353cbcb09f6 0x5340a886a7021a) (w 0x11720cdcbcb0336 0x83c1a446a7923a 0xb5c26382be8693 0x10ea15fc1290816)) (q (w 0x11bc67244c784b6 0x1ff43ff891b88c2 0x213c64584cc923f 0x111a266c4610cda) (w 0x213c3de492191ea 0x169428549258f76 0x24a62578c16924f 0x1f1c3e28d570f39))) (q (q (w 0x24d60f48bb49257 0x1eea49bc5010b59 0x225a49cc7bf0f26 0x7a43a8494384b6) (w 0x1b144a5c31f19d2 0x254e0d281af0e5e 0x2caa4abc3f3079d 0x2596362895b849a)) (q (w 0x10ac21b84111571 0x1e843d381a10e1a 0x24ba208c72f0f56 0x1eac3d084111a46) (w 0x170c01388b28823 0x104407d88bf0606 0xd7e1af87ab0f42 0x237c38681ab0f4d)))))))) (q (q (q (q (q (q (q (w 0x10463d087ab1572 0x1cbc362894b0e19 0x170e0d281af0356 0x1c340d483330d89) (w 0x10442e187a7086a 0x11ac3d344118dd6 0x256c362835f035a 0x2afc559435f8822)) (q (w 0x1e6445887ad01f6 0x1cbc15687b3070e 0x10d43d38411034e 0x300a1afc35f0e1a) (w 0xd7c4b245c38552 0x2a8c601435f8822 0x2384595441186be 0x119c3d348bf8dd6))) (q (q (w 0xd7c45f81af12b7 0x256a1afc4110d8a 0x2cac3754411835a 0x1b1245fc7a70356) (w 0x2cac38681ad049a 0x1c343d381ab0dd6 0x22fa4b8c9d112b7 0x22fe233870d049a)) (q (w 0x1c3445f84110d89 0x11ac1ba81908823 0x1e7c3a78443075e 0x256c208835f0f6a) (w 0x1ecc601827d12e2 0x10443d087ab1596 0x64660182ab12b6 0x1b140d488b30dd5)))) (q (q (q (w 0x256a1d7c70d0322 0x20ec458441188d6 0x104401382a901f6 0x1b140d486eb075e) (w 0x9e4ad870d0322 0x674375819f12c9 0x9e013872f0e1a 0x6460138acf1655)) (q (w 0xebe26f83350c51 0xebc3d684f90f5d 0x9243c080830f32 0x1e941568b2b0f66) (w 0xd7c3da83910842 0xdd42e186c5004e 0x22c21c8c7a30322 0x69c3978411827a))) (q (q (w 0x9c1c8846b0f4e 0x1a314c5c30d8a 0x3e40ca8b0b12ae 0x1e9c0d3872f0c52) (w 0x9c0c8839108d6 0x2f520c8c5c30d8a 0x1ecc2338a070f32 0x35c3a885c3055a)) (q (w 0x3e40ca819102de 0x3e60138411004e 0x19c09983310e11 0x92416580a10f3a) (w 0x10845848a2b0f4a 0x119c1ff817302de 0xe0435a819101b2 0x3e439781a70f4e))))) (q (q (q (q (w 0x1b143d187ab004e 0x248411f40678b86 0x1e04050803703ae 0xcac595811b0492) (w 0x119c2358aed0646 0x1cbc0d387a70d6a 0x1b143d587a101f2 0x35c03387510b86)) (q (w 0x33ba01bc0270322 0x12fa033c7a10f56 0x1a050c46b0b12 0x3e623380d98842) (w 0x9c3d587a10142 0x28601b82af06be 0x2840b7c9530f4d 0x28601b86eb004e))) (q (q (w 0x11ac57684210b19 0x9c3d087ab08ce 0x6461f083ec82e7 0xaac3d981730f4e) (w 0xdc375835f0f6a 0x5bc01341738142 0x9a0b7c0370dd6 0x1e8430143919296)) (q (w 0x284146828502e6 0xe44039842f0bee 0x1e843d5828b06c6 0x5bc05081cf004e) (w 0x1b14033816e8143 0x1bac050872f0346 0x1a013c027006e 0x119c57684210b1a)))) (q (q (q (w 0xde23587ab0f42 0x19e3df8035017d 0x19ba050c0830cdd 0x1394403416f80fe) (w 0xa54011829282e7 0x1e94447872e8047 0xaa400742938f3a 0x23540d086208723)) (q (w 0x23540d380168823 0x139607e88d4897f 0x14bc21d8aff10f9 0x29c1af825b08f2) (w 0xd0c03b8b708b87 0x111c47a8bed0002 0xd0e39885c304b2 0x22040a3852114e9))) (q (q (w 0x2fb46aa82cb0aa2 0xd0c23c828d16e2 0x1a1a1c901014e 0x29bc5f645518856) (w 0x25722e1c72d0496 0x111c2fe85f783c2 0x1d0418685528c53 0x1cc439a83030c52)) (q (w 0x355426a87868dd7 0x15442e186eb1062 0x2404053835f0686 0xd0e21c842b086e) (w 0x63a21cc28b001d 0x4d4000855186d2 0x10ac40387bf0266 0x1c722e1c17d086a)))))) (q (q (q (q (q (w 0x1e6a375c6f9033a 0x10b43758031033a 0x1bae0be85c9142e 0x1e1c14684d508f1) (w 0x170c37088311932 0x29c1af80e9034a 0x1bb22e1c6eb086a 0x23d433b803d015e)) (q (w 0xffc2e184470ac6 0x1bac21a81350002 0x27fc1e540af82fa 0x96c453843a826b) (w 0x196c4ee88d70b87 0xc7c1d68ce903d2 0x235232dc42b086e 0x2b940cc86e195be))) (q (q (w 0xf3c60886e08dd7 0xc7c1d684350dd6 0xd7c32d842b086e 0x6bc36a4437814e) (w 0xc2a32dc8190df2 0x4f45a080550c3a 0x2bc1a1831f086e 0x40c4b54437886a)) (q (w 0x1c26070843a8dc3 0x19cc30c472d921e 0x157c27c81f511ea 0x66c3b982c7088e) (w 0x1cb4128825b1512 0xbc4005824d0862 0x240469180150022 0x11aa218c0a706be)))) (q (q (q (w 0x1b2c46f855f8b1a 0x1cb620f81a90daa 0x1cb4542841f0abd 0x1722218c0310862) (w 0x2bc21885110666 0x360439d4431886e 0x29c21d835e8abf 0x7a448b86208e5b)) (q (w 0x44c3c8478790ce 0x1d404c870b11f2 0x2ea4081870f0332 0x1e6e0d587110e36) (w 0x384387825b0e59 0x2540cb819902a2 0xd7c0f4879b0c42 0x157c1ff81ab014e))) (q (q (w 0x1cb605784370862 0x7a4433891711a9 0x1b844d988d48f37 0x23e241dc1e91063) (w 0x29c1af870b06d2 0x92c1b4c7d7102e 0x66408f8b8b01c2 0x7a441d8095032e)) (q (w 0x10dc218855f0e5a 0x10dc2188045015e 0x1bd40d48718815f 0x10c40578c9b0da2) (w 0x30445c540af886e 0x10c607d81951166 0x1d943e489431039 0x10c415682a91932))))) (q (q (q (q (w 0x3ec0ca811f07e6 0x10c6053835f015e 0x10de6c681ad0d81 0x1c2e38781ad0d8d) (w 0x225c39081ad0db1 0x22c408f870b04b6 0x9243e4822f0002 0x10c415682a9086e)) (q (w 0x2bc66980a706be 0x8be3e48478835b 0x2da40948a3f03d5 0x8bc1ff8d790d82) (w 0xab421682a908ee 0x23fc05781ad083e 0xab41548477045e 0x6b421680af0ad6))) (q (q (w 0x8be23e84aa8253 0x4a60d68129125d 0x26f40d6c9011a45 0x76411f442d8252) (w 0x60e0c18cf50b36 0xb4c16781fd0aa2 0x111c357884911ea 0x1efc092824b0f1a)) (q (w 0x6843b188170fae 0x76609b80a706be 0xa0c4ae89610a2d 0x7f42ce81830cba) (w 0x225c357884903ee 0x131c07780ed02fe 0x16447a85fd0d12 0x20bfc25b088e)))) (q (q (q (w 0x1c44387817f0216 0xd7c0ec87070e36 0x2ba085c137014e 0x10b4085827b0552) (w 0x1182085c129015e 0x3243ab4183917a 0x1762064c591081a 0x76606481590c82)) (q (w 0x19043a887551221 0x764064840d04e6 0x1d44063875683b3 0x207c1fc80630c82) (w 0x28243624063841e 0x17343d388bd1362 0x1cbc60483ef165a 0xf040a9879d0e1a))) (q (q (w 0x2234063875118b2 0x12943c0867509ae 0xc1407087a30d22 0xffc32085790eae) (w 0x9c10781d900c6 0x9e2031c7ab0f42 0xb240bb82870186 0x76634480588187)) (q (w 0x235a139cd251041 0x267a0a7c14f02a6 0x107c476427b8a1e 0xb3e26f891a850f) (w 0x74c43f8d1b1a61 0x74c1368d8e86bf 0x270a1e0c7df03a2 0x302c48288e702a2))))))) (q (q (q (q (q (q (w 0x1f7c18082ff05f6 0xfac1f085a28603 0x101418086f90782 0x74c0e889010efe) (w 0x193458987fa8783 0x13e441343ef8ac6 0x268c3cc882b0863 0x744480877f08b6)) (q (w 0x1fea22dc83303a6 0xab422dc45b10d6 0xf045b881a50df2 0x10141f785630cee) (w 0x74c0e889010efe 0x69c3b5873e8783 0xf0436a865b086e 0x1dfc229840507de))) (q (q (w 0xf060e981d11202 0x10de2b1867708b5 0x363c0d280b10e7d 0x1f7c0e881d30df2) (w 0x12dc478850a8163 0x115c22c88b90972 0x2c41568833086e 0x24043bf87db0ece)) (q (w 0x158c33b81d303a2 0x1a3a058c3c11016 0x29c24684870186 0xffc20a871d0296) (w 0xf0440580b107de 0x74c0e889010efe 0xf0656d868e8163 0x24043bf89f90ff5)))) (q (q (q (w 0x10c21f7c1d303a2 0x1aac2b186931a06 0xfbc4158cc71066 0x240405380b106be) (w 0x74c66382ae8163 0x132449643ef814e 0xa5c46080e10863 0x1642fe89a507de)) (q (w 0x43d581e1088e 0x17e436a43ef814e 0x74c51b83010efe 0x2242180c7fb03a2) (w 0x1eac3e1835f00f6 0xd7e053844711ea 0x15641af8301055d 0x20ac00081d30b46))) (q (q (w 0x29c1f7882709f2 0x13e43378caa8603 0x7441808b710122 0x1eac00087fb03a6) (w 0x24459a435f814e 0x74c0e8830116e2 0x1fec000844711ea 0x1dfc1ff83c0886f)) (q (w 0xcd4405828708d2 0xc1446489f506ea 0x209c2d184370956 0x22f41af882b07de) (w 0x121c2b184610d42 0xc045b88489091a 0x43fd81d303a2 0xe4a0e8c0b11032))))) (q (q (q (q (w 0x2c440c82ff05f6 0x23a2058c1d10496 0x22520b0c1610842 0x12fc30b41d18162) (w 0x1cc40d286ec83a7 0xbee1ff80be850f 0x2f7a17fc5fd12c5 0x235c237805904b6)) (q (w 0x2842180c6570c32 0x262a1afc9a30caa 0x1b143d2870d080e 0x26d419343938f4e) (w 0xfbe4c9850a8783 0xe421afc38706bd 0xb2a1c3c0b1049a 0x1a21bc0b11456))) (q (q (w 0x16ac1c84459875a 0x2c40538005021e 0xdc4640823e88b7 0x117c223863111ea) (w 0x43c08d845a88f3 0xf5222dc0a7000a 0x1cc223ec72f004e 0x1c0c7843b04b6)) (q (w 0x47c070811b02be 0x43c22d8149028e 0x38423e80a7000a 0x9241c8411b814e) (w 0x2d3408d41478162 0x1408781470002 0x2c4677411b814e 0x43c1c3811a828f)))) (q (q (q (w 0x116208dc0a7000a 0x2ce20a4c2fd0852 0x57e335844706b6 0x237a17ec0b10605) (w 0x2c421343038162 0x4e058801286b7 0x22007c0b1001d 0x2c458040098162)) (q (w 0x28e05880a2870f 0x2d9a213c0b11665 0x2c45b244298162 0xe26058838888b7) (w 0x220a23ec0b118f5 0x2c424944878162 0x123605889a68913 0x21e2249c0b115d9))) (q (q (w 0x2c401244a58162 0x12ae05889dc804b 0x3552287c0b1137d 0x2c451545798162) (w 0x168e05889b88b23 0x128a05ec0b10179 0x2c416244a38162 0x16ae05889ee858b)) (q (w 0x198a2ecc0b111e5 0x2c44d846558162 0x198e058869c8cb7 0xaa137c0b104dd) (w 0x2c40c9402b8162 0x145605885148327 0x10e21c8c0b10721 0x245c64640b18162)))))) (q (q (q (q (q (w 0x27404c8a6711aa 0x117c31880750136 0x208a04dc7f7103a 0x17e463688990db6) (w 0x6643fb80e1018e 0x1efc05387a70d22 0x92446286d11932 0x26c40e80590496)) (q (w 0x26c0cb409d8336 0xaac189409b813a 0x9645bf8976813b 0x216a063c0a70f4e) (w 0x14c41f68d0309fa 0x217406388230c06 0xa3414280591146 0x29c04d87d90552))) (q (q (w 0x26e189809d1042 0xd4c08b8abd0231 0x9241548b70813b 0xc4e1248bfa818f) (w 0xb8400081ff1099 0x25ea21cc7b705ca 0x27d2301c2e305ca 0x60e17082df0306)) (q (w 0x12720ecc1d90c05 0x1d5a24ec2e505be 0x2a443eb460381c2 0x12743f0469d86ea) (w 0x26944fe87e509f2 0xb84315862d131a 0x7ac3e9462b85ca 0x11a408f815507fe)))) (q (q (q (w 0x1d43eb8375032e 0xdcc428836d0e66 0xb7c31587cf13ea 0x1b22234c2e305c2) (w 0x214404187d7035a 0xb7c23088bd06e6 0x1fc43e782dd05c2 0xf2216ec78508d2)) (q (w 0x190c399837314b2 0x118422f8183117a 0xb8c17082df0fa6 0xdb434e87f08307) (w 0x1994318863d10a2 0x10f43f0849d0cce 0xb8416f81830192 0x10e43f28785051e))) (q (q (w 0xb743db81d905ba 0x13ec4ec41838f9e 0x19b424b836d0a02 0x16423089a5117a) (w 0x60c17282e105be 0x60a0ecc7e10f9e 0x1e7a0c1c1d909fa 0xeba0c1c183014e)) (q (w 0xc3417e41d99586 0xb7622289f6851f 0xb7e04381310315 0x1e3a170c38908c9) (w 0x1d6428d42e3800e 0x260c13c42e5892e 0x10fc435899c8873 0xb440f2444587c2))))) (q (q (q (q (w 0x1bb438186e50b96 0x12f2222c183088a 0x1b74234c31f03d2 0x111438081af092f) (w 0x100c200853e888b 0x51c36f449d8306 0x32440d281a31046 0xf0225ec7f30e92)) (q (w 0x33d427843c189be 0xfac2d3837b05be 0x14060c1845f09a6 0x115427883170cc1) (w 0xdec55344558306 0x3bc1b783730b2e 0x60c22f83d50c62 0xa54477818886f7))) (q (q (w 0x836106860e8a7f 0x2ada315c24b0001 0x11aa316c903019e 0x1fa424d463d890e) (w 0x1a7607a83ce8ccf 0x60c10046ab8752 0x16660c185988403 0x1672001c1830005)) (q (w 0x60c2cf459d8306 0x191e0c186468b3f 0x1852177c18305dd 0x60c47e46158306) (w 0x186e0c1861a8d93 0x165a2c9c1830b25 0x60c1db45978306 0x1b560c18876876f)))) (q (q (q (w 0x81236dc18315d5 0x60c66b42058306 0x1c2e0c18cd88df3 0x3462129c18304a5) (w 0x60c67a47118306 0x13ae0c184ea8e3b 0x103a396c1831639 0x60c09c440f8306)) (q (w 0x1cce0c189508273 0xeea39fc18311b9 0x60c30843bb8306 0x4860c181208c23) (w 0x1792282c1830a09 0x60c07b45e58306 0x1d660c188f881ef 0x13c2066c1830199))) (q (q (w 0x60c1ec44f18306 0x7960c181e487b3 0x5fa37fc1830dfd 0x60c04e417f8306) (w 0x111c2fe8296813b 0x1d9e128843a8307 0x22ca3c0c05f032d 0x5f450b4785805e)) (q (w 0x1e7e0be8a7e8f1b 0x157a08dc00d0235 0x29c44c455f8f1a 0x8360e7820c8f1b) (w 0x14123d5c0a71289 0x5f43b741a18342 0xcb6158832c8a0b 0x1d1a185c00d0615))))))))) (q (q (q (q (q (q (q (q (w 0x1dbe35e87410696 0x1cec38289b70e91 0x1b644a186c68f6f 0x169c0c5893113c6) (w 0xfe23e1c00108be 0x164c36447c9841e 0xa54299825d0f9f 0x1f5e45a80c88fa7)) (q (w 0x69c36f824d0b45 0xbf44e887491046 0x1a8c3f988d31216 0x1f6611584bd0e06) (w 0x1dfa264c4c906e1 0x694381824d0552 0x274441181a70dbe 0xc3c469477f8e92))) (q (q (w 0x1fcc06d80c505fa 0xa41d188d2818b 0x314020811d05fa 0x1dfc60983d3079e) (w 0x12f4381863d0fe6 0x25bc1d683cc8053 0x124c217832b0646 0x208c233846b0842)) (q (w 0x1b7c0cf81a70e4e 0x1f6425e87030052 0x812014c7490fe6 0x30dc2658041844a) (w 0x6409c40c5866a 0x2ce02481190166 0xc7400c84030775 0x46408b82450416)))) (q (q (q (w 0x1242fd85bf1176 0x69435482950a7e 0x4c404e404981d2 0x2294122820b0032) (w 0x169c45d81190312 0x6607481a50b7e 0x4c420185130a99 0x17cc2c982ef04c6)) (q (w 0xef406a85b50b6e 0x45c190801b016a 0x6e14081a50232 0x100c18d87d30e65) (w 0x9141058131003e 0x215432c8189114a 0xa0400d85bb0b82 0x17ec4aa8527052e))) (q (q (w 0x3a402480190d32 0x2f200dc3e1034a 0xaac35c851909de 0x27616080168093) (w 0x243a05ac5930b35 0x89614c80bd81c2 0x872131c85d00b1 0x1e8210ec4fd09f2)) (q (w 0x13f410c4281814e 0x298a14ac1cf09f2 0xbc40e184fd03da 0x7b605381bf05ce) (w 0x47c2bf83ff04cd 0x1d741648643066a 0x13e432b8b8508be 0x1d840f6883704f2))))) (q (q (q (q (w 0x6fc17982eb0386 0x7b614a821d014e 0x24409dc37d0275 0x1d74000841104cf) (w 0x2bcc30b84fd01e6 0xbac0f6852d11aa 0x3ce10e81bf05d2 0x7b627c84fd18bd)) (q (w 0x16446281e10449 0x1d7426f884e843b 0x87400084fb0cae 0x15fa112c9970ec2) (w 0xbcc27d8b85000e 0xb0c11287f3132e 0x21b43a883e904a2 0xbac0fa81ed0c32))) (q (q (w 0x2112c1bf0386 0x1d441288225043a 0xbac0e1886d07d2 0x8960f68619037e) (w 0x9e60fa81e10cd5 0xa0400081ed0c32 0x2c4c46a4295837e 0x52c296810b07fe)) (q (w 0x1f54579899711d2 0x213445d87f3066a 0x1d74237845f059e 0x89414a84fb0cae) (w 0x6fc17482eb03ea 0xa02085c1ed0c32 0x22a4297851704b6 0xb3c02c87f30d12)))) (q (q (q (w 0x7b430c81f508de 0x86c0df865711ae 0x13ca10dc10b09f6 0x6fc10d8225814e) (w 0x96c10e421b8216 0x411280a70ea2 0x6fc08588d70436 0x2832085c1ed0c32)) (q (w 0x5844cb41ed895e 0x23a4215887082c3 0xffc33b83ee8437 0x8764c280bf0ac6) (w 0x113c112c71d09e1 0x20d42d388bb05be 0x1f3a140c4050efa 0xd34026839707ba))) (q (q (w 0x290c5578245064e 0x169c32188bb0316 0x47c0f54295880e 0x1ea42cf80f68583) (w 0x25c07380e30e9e 0x117c2d382df0f62 0xdbc1a780be81c7 0x39e22f863106ee)) (q (w 0x13c2173c4eb0a15 0xdbc01083170b26 0xb7c09683e706da 0x3c62cb80f085e3) (w 0xc3e36483d707d5 0x1c7428083d70d91 0xc6e22f85a705be 0x13921a6c0e90f61)))))) (q (q (q (q (q (w 0x15e4307434f81ea 0x92403880c686db 0x6943a340718496 0x25e421f40c78e02) (w 0xdde1f684bd015e 0xd0c1cbc893135d 0x31c0dc83771b02 0xfc21d1c453034a)) (q (w 0x17c21ddc20f0d02 0x14bc1dd838d130a 0xe8c2b1843f0c9a 0x31c0dc837708a6) (w 0x1e42063c0a7034a 0xdde2298b95127e 0x33a40f4886b0eb9 0xd9e18f83671a4e))) (q (q (w 0x7a446984050ec1 0xe8e18f8d3319d2 0xe8c1b383e1092d 0x31c0d581af06ee) (w 0x70a1bbc5630c9a 0x9b41fe80c900be 0x29c0a08a0b15a6 0x2b6202fc917041e)) (q (w 0x1bbc02f8c9b03d2 0x31c0d58377122e 0x1c4498d8e86ef 0x6ac64d824d0f0e) (w 0x11621ddc0c706ee 0xd1c55183f100be 0x26bc3c684f31186 0xddc1dd831f0956)))) (q (q (q (w 0x26ba1bbc0c7014e 0x10fa1ddc0af1546 0xef636e862f07c2 0x33a4234819111a5) (w 0xc7c1dd83bd03d2 0x31e1bb80c7035e 0x1c9c29780af0af9 0x2e5439283ed087e)) (q (w 0x31e0d58377018e 0x1e240c8c24d17f5 0x9341558d8e86ef 0x11f44f68b68877b) (w 0x31c1de82ab049a 0x2a605483c6877b 0xf1e18f82ab032e 0xfa4263811306cd))) (q (q (w 0x29c01381eb072a 0xe8a089c5630c9a 0x1d8408984571636 0x31241e3811f0282) (w 0x93467480a318fe 0x7a40d782ab063e 0x1b02089c0c7077a 0x6ac06382ab049a)) (q (w 0x2d0456f41138226 0x16c18541ab8332 0x6be155802f013a 0x44c64d81ab063e) (w 0x6940638377018e 0x5fc01340c788a6 0x31c0ee4113814e 0x7762298789049a))))) (q (q (q (q (w 0x29c15780071545 0x114c063858b06cf 0xa141f8437783ba 0xf7c376428d851a) (w 0xef606384530f12 0xa344a683950581 0x29c0ee83bd055e 0x1bcc1bb8703080a)) (q (w 0xa3622980c70b16 0x31c0ee87ab18e9 0x1bdc089862a8583 0x114c14687890dca) (w 0x1c0a1bbc0c70dc6 0x79433b88f5007a 0xddc1438563088e 0x1c0414682c104fa))) (q (q (w 0x31c37286e303ba 0x11464d403d88a6 0x12ac222404588a6 0x162c0d783bb1b46) (w 0x15b40d5831f08a6 0x6be01e80c7008a 0x27402a805b02f1 0x6ac0d78007005e)) (q (w 0xf4022831f0ada 0xf622980c70b16 0xc2a022c31f1269 0x65c37080550c3a) (w 0x3fc40e4055832a 0xbc375409d8f7e 0x11418f813d11aa 0x15601e8055007a)))) (q (q (q (w 0x2ea45c589c311a9 0x179a063c1e90562 0x1c6416b840b0d5e 0x6ae3df8173100e) (w 0xda4220834711c9 0x29c01381ab1046 0x1e3401e87bf02e6 0x1c640d486d10496)) (q (w 0x26a0b9c03d0286 0x5cc2d941ab89f6 0x38400680c70f36 0x6a436880950332) (w 0xf40a180550e32 0x6a436881e91062 0xf40a180550e32 0x1f2c1f687cc801b))) (q (q (w 0x17ac056846a80ab 0x13e43148618815b 0x70c06489430cae 0x47c0138917029e) (w 0x3ac072859282e7 0x3e442484c703fa 0x23640d881b30ba6 0x5cc0568167063e)) (q (w 0x50c0538027023e 0x294006817d007a 0x131c13b40ad83d2 0x40c0f488d701c2) (w 0x3e426380c881f3 0x38408181c311ae 0x29c01380ad032a 0x222a056c1e9001a))))))) (q (q (q (q (q (q (w 0x2dac0ca80f9932e 0x42c163410382aa 0x28a0b9c1e91752 0x2b41268173050a) (w 0x1f2c0478398815b 0xc142b4837100aa 0x136c1e58a270942 0x18c432189a30f8e)) (q (w 0x1eec3e087530cee 0x158c22f87cd0f7a 0x1c1f983c5098e 0x25041c4846707fe) (w 0x2f4407089c906ea 0x47c0a8806100ae 0x219c4e181ad0332 0x4443a809519d2))) (q (q (w 0x50c0538027015a 0x1c3a02ac00d007a 0x253a047c6c70352 0x2b622381e103fe) (w 0x5ce210858d0925 0x3fc38f84f90e41 0x4a404187270cde 0x1c5423584670a2a)) (q (w 0x3405380270d76 0xf40a18055011e 0x1b7c1b086dc835f 0xffc28a81290e46) (w 0x6bc0d4846708d6 0x50c02a808f001a 0x6a43894129807a 0xf40a181290d96)))) (q (q (q (w 0x1c8c3a2412980aa 0x4a4233846b01b2 0x4a602a8237001a 0x6be36f81a90e4d) (w 0x15411b85590e89 0x330408581028363 0x5540cb8aa102aa 0x6a436e41039752)) (q (w 0x2f3c1c741a98e4a 0x119c4e8846b0cc6 0x15401e81430352 0x6c400681290206) (w 0x1745e2830a8207 0x2c3c09f893d013e 0x4a402a82370206 0x1760e682ae80ab))) (q (q (w 0x40e235817301b1 0xd841d8412988ce 0x2bc0d787230352 0x26f4094808f0a2a) (w 0x50c02a80010336 0x119c1ff846b007a 0x154000824b001a 0x1561818466801b)) (q (w 0x23e39a81a30d95 0x3640c987990dad 0xd8c235807306ea 0x3634155828b0dba) (w 0x50c04782490346 0x3412585c9007a 0x5ce13188da815f 0x1cc06c8193086a))))) (q (q (q (q (w 0x2fec5b8828b06c6 0x172404780af0492 0x3401e81430496 0x60a039c03d0356) (w 0xd040a340af93a6 0x2c40ba4183814e 0x338446a406b80d6 0x93464c85b900d6)) (q (w 0x20bc2b984c080d7 0xa5c0eb89d30622 0x228a058c4470bfa 0x29c0588ba504a2) (w 0x2c60a1873b01d2 0x274c3398857052d 0x7d410c84f91036 0x1ac00280b11196))) (q (q (w 0x1cec07480a70556 0x50c00081831932 0x29c057406b849a 0x33441140af8002) (w 0x205c3b1881d04b2 0x131c05784f90f7e 0x3264074806b0f7e 0x9c12681830e76)) (q (w 0x3401e8143014e 0x92035c0730002 0x92057c4670666 0x157c233833309f2) (w 0x1442058c00d00d6 0x1dca0c1c4670666 0x10ec3878251049a 0x3a418184bd019a)))) (q (q (q (w 0x1c4c38d8707004e 0x1c8405380730002 0x342af8183033a 0x1ac058803d0286) (w 0x1ac2af833308ce 0x23c081406b801a 0x1e242e4803d0286 0x187a01ec00d00d6)) (q (w 0xf423340738b2e 0x36006806b0f12 0xf6249858d01b1 0x1c9a035c9bd0251) (w 0xaa41b6408f8762 0x1b7c1b086c70163 0x336053819f0dba 0x1d241b080b10e61))) (q (q (w 0x1c8c04780cd0e8e 0x119c21683ff08d6 0x2c6053800d00d6 0x336235851508cd) (w 0x2c603586a50162 0x36632d824d0a1d 0x22dc2a88d39031d 0xac0c180d90f3e)) (q (w 0x121c07080250cb6 0xae199846b08ce 0x9c00680b1137a 0x26f40a340d9814e) (w 0xb1a058c0b101b2 0xaa412685790146 0x5fc06440d9801a 0x31245b480a7004e)))))) (q (q (q (q (q (w 0x4c00781b30c1a 0xab40de41038012 0x31fa051c0a31892 0xe540f584571636) (w 0x4cc08980a30e96 0x18340d981031af2 0x3c00480131932 0xaa45b48b711892)) (q (w 0x29c00680b101b2 0x28e1258001049a 0x31b206cc39507d1 0xb642e54103914e) (w 0x63e07082968227 0x320c9c1e10862 0x12fc39a419d8552 0x67e0058011002a))) (q (q (w 0x74a0d1c1a70db1 0x334c00680f50236 0x4720d4c0b10146 0x26020d5c0fd13e2) (w 0x74c067896f17fe 0x5dc0bd80570356 0x2c40518cd3001a 0xfe07e803e82ef)) (q (w 0xfc0d48bf90239 0x67c669800d070e 0x5ee0bb80b10146 0x6a40518bf90085) (w 0x10e00681a9023a 0x83432881a317a5 0xffc0038a070b0e 0x161c1068622823b)))) (q (q (q (w 0xab43748007023a 0x29c11881751a8e 0xa42d1817b07fe 0x67c0bb803f0bbe) (w 0x1405880a319a6 0x16006804301fa 0x3e004800f03a5 0x208c36f81a70e91)) (q (w 0xfe156800c8053 0x10e00680fd0351 0x1dba08ec6f90391 0x11e20bac6d7034e) (w 0x2c455f8a07169a 0xf4c18280a3014e 0x51435b41778086 0x2d340a4837102f2))) (q (q (w 0xbf422f8631140e 0x516182819f19a6 0x246433b8a2902e9 0x281c5a68d6f06e2) (w 0x74c0368145061a 0xf3c1e98177060a 0x10c01f86e901b6 0x35c00782490002)) (q (w 0x334c0ce800d000a 0x11e201fc0b10146 0x1fc328881d09f2 0x1cec05382490002) (w 0xfc1e983050da2 0x334c0ce80d7001e 0x3400280b10146 0x28c503400f8086))))) (q (q (q (q (w 0x111a007c00f0162 0xfe40e87bf190e 0x28dc21b80c111c1 0x403f803e80db) (w 0x1b4203fc6d10136 0x1fc27c881b02de 0x3c014806d0e76 0x9c006819d000a)) (q (w 0x1d9405880a3014e 0x7aa03fc0b1033a 0x238436783ff0266 0x1afc363817f0eae) (w 0x29c01381a70da6 0xe54127800100da 0x67403f8071079e 0x28c00780290086))) (q (q (w 0x1600680050162 0x44400283430afd 0xa4669807f00e2 0x3405880a3001e) (w 0x27c4898006800b 0xa634880c8801f 0x29c003800f02aa 0x3445888b300b6)) (q (w 0x19bc30c400f800a 0x91c2d1809e8087 0x22cc02d800f11c2 0x3e00680051162) (w 0xab401c81110b01 0x3ec458895701f6 0x3c00680050552 0x3400288b3048e)))) (q (q (q (w 0x195c27c8042801f 0x158201cc25b112e 0x158c0f5869308ae 0xe542978c331932) (w 0x7542f681ad1af2 0xe4279840d07d2 0x4c0e188d704ea 0x7a409b824d0002)) (q (w 0x9c154800f184e 0x16c03a80fb014e 0x14458811f1166 0x3640f5400f801a) (w 0x7040de40398386 0xa7c20440438386 0x35e420282ad0d66 0x234c0e088d5081a))) (q (q (w 0x22cc02d80130386 0x33435188b1023e 0x3c3c280fb121e 0x72a036c00d000a) (w 0x16c3c2806d08a2 0x3ec48788b11166 0x1b60ce800d000a 0x1c6006862d0009)) (q (w 0x1fe085860f02c5 0xffc20a846711a9 0x53c12d82d7038a 0x47c310807f02aa) (w 0x51c1328ab680ff 0x27e07d8b0b121e 0x2a7414e863f0cf1 0x96c04f88d5080a)))))))) (q (q (q (q (q (q (w 0x2c2c3b5876111ae 0x192c469811f00fe 0x3c036819d055a 0x16c03880a7004e) (w 0x1407d88b11166 0x14459802f001a 0xf42334005801a 0x3e06783ac801b)) (q (w 0x9e5048d3f06e5 0x2daa006c00d08d5 0x2f14054403d81f2 0x42467481970216) (w 0x2d745d4876b027e 0x47c3c6803880db 0x33a418f81410ec2 0x734021403983d2))) (q (q (w 0x1c279839700e3 0x235c3a884c70192 0xe8c01c407f8386 0xf1c0a084c70092) (w 0x3ec07080a500fe 0xc7c46b89f30ea2 0x1a201ccce903d2 0xcdc0298683044e)) (q (w 0x3942d7859f03fa 0x117c07380f701d6 0xf5c57782e68093 0xdf458985e50442) (w 0x8fc448823d0f26 0x111c47a85630cee 0x192c22f88bb089e 0x1d64024856d055a)))) (q (q (q (w 0x1d440528167000a 0x33a40d9860d13e6 0x1d8400081e9063e 0x50403a80990eba) (w 0xe40ca8199023e 0x7a418f8ce911ae 0x12603680450073 0x2fa029c53b0239)) (q (w 0x1a64078407000a 0xbc02d80cf0cad 0x1b64598ab71162 0x1fe24d8aff03d5) (w 0xcc07a811b0cad 0x34241034099879e 0x1c742ce859b0bc6 0x1abc281804b05a6))) (q (q (w 0x49407780ed1092 0x27e12d844b11a2 0x468481931a29 0x31dc29a821f0492) (w 0xe54154887d0a36 0x96c04f87210132 0x1441487710f8e 0x1b43a180a70f5e)) (q (w 0x111c2d485fd0ba2 0x117434382ad1086 0xb2a04fc059134a 0x14bc2be859107e6) (w 0x1a1c33c887d108a 0xb1a051c39508ba 0x26405182510b22 0x27c156884300da))))) (q (q (q (q (w 0xf5c36a85288147 0x1dc4298878b0c0e 0x158c3508693000a 0x2e1c15484768153) (w 0x2a442282c71706 0x29c3d7825104aa 0x1c8404f82ad1086 0xe5443e40b18146)) (q (w 0x2e0c661852f079e 0x18616382c900c2 0x30634b87950aa9 0x15ec2be836510d1) (w 0x18605380610182 0x211420a81130151 0x28c39080b100c2 0xab442187e7013e))) (q (q (w 0x27e3c987fe80c3 0xc6a051c37d16c1 0x158c32687eb105a 0x26407a815a8153) (w 0x83c3ab87c9067e 0x2c4c1ff80a9101e 0x20a43b883dd0ffe 0x1d0c05387af000a)) (q (w 0x184156884300da 0x27c2b1864d0f8e 0x5641654099800a 0x3f407a86570eaa) (w 0x1843ab80610132 0xbc418d849a80c3 0x17fc2d386310806 0x1e4c1be845f07ba)))) (q (q (q (w 0x1441487710ffe 0x210c0308099901e 0x1d0c05387af055a 0x23436d406180da) (w 0x27e002809e80db 0x210c155824918ed 0x27c03086fd07c2 0x2a617c8488813f)) (q (w 0x265403240b18946 0xffc42283fb0f92 0x2c1432b8b1304d2 0x1c840aa85630c9a) (w 0x169c04b874304da 0x29c3d787dd08be 0x18437e80050ffe 0x13fc3f3809f0002))) (q (q (w 0x17dc0644065813e 0x29c3d786751072 0x111c2fe80650f8e 0x1f22060c09f0002) (w 0x195c0a984a90536 0x2c4c1ff8917160a 0x25c3a180c106fa 0x19342d386310bfa)) (q (w 0x142b1845f088e 0x18437e80a70f5e 0x1f1c04f80010ffe 0x4f4185406580ca) (w 0x1c846d38068812f 0x203c0718743012e 0x18437e80a700ca 0x27c00080050ffe)))))) (q (q (q (q (q (w 0x101c589406997fa 0x19440785630c9a 0x1322060c0050ffe 0x195c041837f0212) (w 0x1c84024831f0db2 0x1d0c15580690182 0x203c22f80e30c62 0x1422987ff00ca)) (q (w 0x403086fd014e 0x1844d78065813e 0x10ec05d868280d3 0x15bc2db81f701aa) (w 0x7cc32382ef00a6 0x149c18e83530772 0x4642c7824512aa 0x16ec3268693022e))) (q (q (w 0x1dc41f2856307c2 0x27c00080051052 0x18437e80651086 0x1a413e80a70f5e) (w 0xc84263849c80a7 0x251c12289550a4e 0x16ec32686930232 0x20a4029880f0ac6)) (q (w 0xf8405387af000a 0x18437e80651086 0x1d0a029c06904fa 0x1dc4407801b0956) (w 0x210c05387af1052 0x1c8403086fd00ca 0x1d9c5d2401b8f8e 0x1ebc02987c70036)))) (q (q (q (w 0x1ffa00dc721014e 0x1d0c02486d911f6 0x114c390801b01d2 0x210c1f080a70f5e) (w 0x6e03086fd00ca 0x143c580891089 0x6c032884307c2 0x126a00dc0610dfa)) (q (w 0x8428f4049825a 0x144426401f803e 0x8240004021809e 0x211c25d835a809f) (w 0x10ac38c40538f1e 0x1a61b589fc80c3 0x1ff2032c0651039 0xe14269409f8f26))) (q (q (w 0x6dc0da82408177 0x33e2cf865e8183 0x6843d240d588ea 0x1ea43a7879d0e1a) (w 0x113c18d40d78f4e 0x20b43e087cb0f3a 0x3663df845f1176 0x2dc13087110be9)) (q (w 0x51c5a640db84fe 0x3965548a5a81c7 0x117c2e8863103bd 0x2832075c37f088e) (w 0x103207ac4810906 0xeac19f81c10386 0x63207bc20f0856 0x1b424d40f981de))))) (q (q (q (q (w 0x3b42cf406d87aa 0x1412036c06d01de 0x169c0be818d01c6 0x107424440e388be) (w 0x19c440340fd8836 0xffc15a85828223 0x47c29885870a56 0xdf41788b128227)) (q (w 0x18620f8060822f 0x221208cc41f1109 0x1fa08dcb1307fe 0xce438e407f880a) (w 0x4b61a98b60823b 0x51627083530a0d 0x31dc6bc866118fd 0x192407384188293))) (q (q (w 0x1ef457787cc82a7 0x58e1be87ba82b7 0x164a046c08d01f1 0x1154183811505be) (w 0x198405f83350b4e 0x58c3e3845f09a6 0x1f043a987c50f76 0x1744444818c81f3)) (q (w 0x5d632689190cb2 0xb8c0bbc07f1009 0x5fe1ff83f682f7 0x2a20c6c21b00a5) (w 0xc942b440a985ee 0x66610785250327 0x288c49183951515 0x54e1da8152833b)))) (q (q (q (w 0x6ec3b886450ef9 0x26f402a419f836e 0xefc22140558ae6 0xf3c23389d1001a) (w 0x15920d1c9bd01c2 0x169c4de81a3001a 0xc0a006c05508be 0x1ad423387b50666)) (q (w 0x36006827680ab 0xf4c233830d0919 0x31b40d3c9bd01c2 0x6a60068059118a) (w 0x69c3dc80e3116d 0x1ad2071c1a9001a 0x169c0d3c8d10cb6 0x1e843ce845f0e1a))) (q (q (w 0x3405380e3006e 0x38c07e846681c7 0x3014282400d801a 0xf2c1d4810e81c7) (w 0xafc38a40fd87a6 0x153c058410f8ffe 0x251c2de40b1841e 0x92c36741a98416)) (q (w 0x58c1e041ab93f6 0x1f343de840500ca 0x343df80070f1e 0x6ac00041af89f2) (w 0x169c196877b014a 0xa588be 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1425454),(1,1805962143481282566),(2,33),(3,14832844914),(4,12081004679),(6,1040455221463220255),(7,981901281160552563),(9,12081004691),(11,657604719695413264),(12,8701401337294232517351529311887385),(13,15704342625),(15,517972787932028935),(16,58830448975883),(17,93702598165046504173453352),(18,126458938499272),(19,100953939662616411580710926),(20,986390585190768754),(21,68009235401678003683598391),(22,1135043453391888462),(23,1171591),(24,15100739608),(25,1720455),(26,8265123232005697019962),(27,123707273224246),(28,837756952402600033),(30,66195588471883872850862218),(31,8634085135073625366542),(32,32945368614000418885812230),(33,623996740358795194363834056818),(34,1008893738242678880),(35,1585320401054195729),(36,409845160357314579),(39,102815948431406),(41,9335174024612539809906),(42,68009235509746795909734415),(44,420),(46,74960558972546313001975942),(47,986394981693628530),(48,1139532216457232412),(49,120408737988662),(50,136904902967402),(51,67707889516590669115113504),(52,109412398843081409199398927),(53,1843357),(54,1012658830597341971164761939978),(55,8633859946850014077069),(56,76171477094560799264915570),(57,1472695771055865862),(59,11610218511),(61,5866582561836069412879),(62,8634058098081557733406),(63,4612122917621169643546),(68,1139477232688037913),(70,10551893424771143294983),(71,1135043456009134108),(75,810735354638434443),(76,70730203772865779622928415),(77,128657894269024),(78,579423645094208186041808314385),(79,1035883995898511392),(80,463914196019830801),(81,1657391190238830671),(82,8043618118105796173846),(83,183),(84,127008291496050),(85,87421308977176),(86,481941788937347119),(87,15436882065),(88,9187519003931035844722),(89,26127463994133958726086108913797201912932027514895),(90,247603725516224686323537100806),(93,53332220125216),(94,1597463),(95,53332488618016),(96,166029410197518),(97,8117409665628616474739),(98,60149737269758787654810196241998233606),(99,1008909131539685472),(100,1017933924792713330),(101,9298280535915499159667),(102,15101083762),(103,1598796560622239750),(105,10183021592041931055122),(106,34458297014635613919461382),(107,67707889516604967866515487),(108,337597330142431757359596737468186002448407),(109,2312345739823463589104412837208079),(110,120408268595339),(111,63173790476715710720688274),(113,68010157864922547222732822),(114,12322906976431458877519),(115,436892599731879950),(117,436892596711972881),(120,16321753051493542756696070),(121,9335092926828998901894),(122,202316918300751),(123,76473192153246772929544306),(124,579425458482811504445815521311),(126,7305730395192784109682),(127,4612167947022185652241),(128,100953386305333496042348558),(129,1396231340923772983),(130,120409543893151),(131,111230473617480519449895009),(133,94018043199622),(134,7158178969948368552070),(135,7708172398804130862855339421319227),(136,8634085152665811779610),(137,7708231791210006797421539622346779),(138,409868250168680467),(139,3925385819705525377156455075451391926396510235),(140,9335110970919221739634),(141,871580820129357738284163915808),(142,7890714022669808629503864802107415),(144,1012721392360838498943123038222),(145,990912328102273181),(148,15101083805),(150,1657391190238797901),(154,7748569343253120401548),(155,139100771524753),(156,222846737750257574251306500102),(157,66196436693304502038814734),(161,10201333784),(162,1657383493724512333),(163,123708078530705),(164,8634058110182426804294),(167,8080511661237051899962),(169,67793143044010040792711340059611332622),(173,76170370253860637745037344),(174,981871590655615111),(175,1035927979517403178),(176,1013430325769355422),(177,102261091606586),(178,981886983951990811),(183,463901001343295505),(184,1139547060871463027),(185,9298276032311643234334),(186,13023761647441990115342),(187,76165905713942386851438618),(189,5050859767624359298600401912455194),(191,986403780672307293),(192,1058466873409265803),(193,123705662513182),(195,990912328303599755),(196,1288047087694594070),(197,1288047087694594062),(198,76473745609625925586239602),(199,170434436194342),(200,136899802046494),(201,136905574105298),(204,1139547610359226482),(205,12550791327),(206,13651712137309543358562),(207,16913350691),(208,30226724568576032986357789),(209,138553566380055),(211,47524464933747940906284945354604666909),(212,12987489681336278122528),(213,708167595385032670302945067024),(214,139103321997457),(215,616563963073820270078713921567),(220,9150296712870456139806),(223,873792345753075846),(224,873796743799586950),(225,124804368777350),(228,14905419600110310195234),(230,873797843311214726),(232,12550619250),(234,134155586650226),(236,66496233304106616360656910),(237,2973983),(241,1116976276981907488),(243,139103926231197),(244,10671497351),(246,13577348633185682726991),(247,11142315349115366924319),(248,126455918223462),(256,264949393471234821048244518918),(258,17531121683048928624328710),(263,14698569842),(266,129205166907531),(267,837765199746654367),(269,1139531115335729310),(270,1139497573653151774),(274,16617317571327355649384538369299767306),(276,1414190210337841178),(277,10067533938),(278,8043622687134822138002),(279,8634121188616502034547),(282,871585959134110364018242494496),(285,86441553765684210439553055),(297,2535548806298001085418097323819039),(300,139103925870706),(303,940939013525403965817992208413),(307,66196436693304503045455903),(308,563003285037121565),(309,102816485367922),(310,106665178554525),(311,123708078432370),(312,842260551895662620),(313,9298276029017134923869),(315,15101280370),(316,94015156838447),(317,68726658138172),(320,583966414772609378673503750622413647503383),(327,1040448075846967490),(329,65893320177534707198853134),(330,321026965525019457111936381779941646952060755439140870),(333,1396198905330753591),(336,16980385949),(337,9297870661063897899023),(338,355810211233259546),(339,91282164170820652770910246),(349,11585037196439035723823),(354,102816283836569),(358,96217938993297),(359,563013182521401386),(362,14020088509751536082989),(366,623992510225406864258479259804),(367,10551947481160811274251),(368,1013430876666085521),(369,139104932806770),(370,916183833466578105988018880562),(375,1805998431794724936),(376,30512035821975053840924863109280808301809214152731),(381,121502545084448),(383,1950115267191627798),(384,4746653355892999837050313785360439),(385,1139534415615557826),(388,1468216364308684806),(391,960678044181284150342656262176),(393,136900943003678),(399,10671595667),(403,1585320401323032608),(404,852048),(407,6979969041),(409,15101141137),(413,12175256457150223441930),(414,12175328519691929477130),(415,1053963273782313099),(418,68727262109773),(419,139104664068210),(420,1053962719663833202),(421,1657391190238830609),(422,2914833287466285522969),(423,1008890439305085024),(428,990887036314665099),(429,1139532216458084546),(431,4612167956919937662993),(432,4612231017210392829981),(435,1139547059797557362),(439,1504246261309063182),(440,1504246261309030414),(444,9150593986731289845789),(445,138851324195685375636296540695680367312906),(453,563016481593188412),(454,9298167939323516395550),(456,11543978123),(457,871577495546406289803884019744),(461,1522266157712302098),(462,34458075586179676921987090),(464,136903493369970),(465,76170370132296434296004624),(466,134155586912370),(469,990912325082046578),(471,4612167953620664967182),(475,63140865398124028221031242144504447048),(481,959382729375531144),(484,1558295504352788506),(488,8486322008206566809616),(490,17594266599438),(492,16617317561419300461217300369379508230),(500,124258908258418),(501,53332488683552),(504,134154512908402),(505,121510196109427),(518,124259512238194),(519,15052993577442286829597),(521,12080783438),(523,102266662166586),(529,1139531116543754394),(531,9335038905077571535002),(532,873797295770296466),(537,4464575989930946461721),(539,12550619289),(540,9335043393282626437235),(541,3691397142),(542,129208120270962),(543,8121122904),(547,432),(548,12765628834750780792858),(550,1139531116342124698),(551,12987052816778052313120),(554,960673812940915499691307376719),(557,12081029255),(558,416),(559,428),(560,424),(561,100957333674368742474727496),(568,194620672491619),(569,194621209362531),(570,194621209395299),(571,1117027411990839411),(573,15436898419),(574,12081004715),(580,1040451924674576498),(581,32438948806682),(584,139103993299117),(586,1925166),(589,17594266632214),(591,4612172457219889520669),(593,75264155612640805295505522),(594,8043622688235273306268),(595,126457864577158),(600,1657384043413250121),(602,13208413748962376736809),(610,139104932823221),(611,63225878470678),(614,69521277926230652866912298),(620,102816082665587),(627,7158178972145177116786),(628,9297870640721590616094),(630,98967791796248),(632,14315123814493904920648),(633,107214867447922),(634,130307833036972),(635,138554371571884),(644,1657463217041768545),(645,24696946768),(646,24696914000),(652,139104932937842),(654,68726658236496),(655,517972787932479526),(656,134704335839346),(657,63779392733266),(660,206716307144808),(661,1711436585663037500),(665,1693419988063027285),(668,1135030814645649522),(670,66528238952536),(672,921139219441970303187357696050),(673,120410080493682),(674,1053921484755820559),(675,10551785325185745502233),(676,2951834876849175216142),(677,9298276030116244635762),(681,119860996128883),(682,1103481976277581939),(683,1135043461982617780),(686,12080234512),(689,413),(691,139104932905173),(696,124259646742642),(698,1035948324241817714),(699,14020660531774391697468),(700,1474731),(706,68727262249052),(707,563016481593196636),(708,1135044009322422387),(710,119860794826867),(713,1751918947952836614),(714,7822122132917426733192),(715,1769933346462318598),(716,1787947744971800582),(717,14315123789751604543522),(718,1823976541990764550),(719,1841990940500246534),(720,15089887040847405711394),(721,11543978119),(722,3481969),(723,3514655),(724,3547451),(725,1466539),(726,7261360160768999016160686343028808),(729,123157383094368),(734,119853277724753),(737,115456438919223),(739,124259512262770),(743,1121520564580032626),(744,3547423),(746,3187043),(747,3187015),(748,2039979),(749,8486484141098331586675),(752,247605539200129040543652315146),(754,30225359365397192252907546),(756,202317119479825),(758,1139547610090455154),(759,1884355),(763,11437499296285878313007),(764,68726658031633),(766,3547447),(768,104576031414278396255363101),(769,14697775127),(770,623992510225402346361575964719),(775,842273197957398643),(776,145657469609199642671983077534381105168402),(777,3318087),(778,1824012830304206920),(779,711649014735487006),(780,1035908187906162790),(781,1837523629186318408),(785,1135035763991093344),(786,109412029908202684592807978),(789,1187886),(790,10671562899),(792,3514703),(794,3187027),(797,3383643),(800,14697947250),(801,3514715),(802,68726658187306),(803,307039356319764441765379637276),(805,1116972981198831736),(810,9335174021312327139442),(811,1053922586415644778),(813,123709756555409),(818,3481959),(819,8301719410551376044058),(820,104581381609640741120475162),(821,3154460710),(822,3481963),(823,56628540203022),(825,1360143716006092842),(826,15705358563),(828,13651153631026661179442),(829,436899196801646618),(830,15101132944),(831,136904634441842),(832,945855989319712920),(834,12987624804168506245152),(836,3449203),(839,134155586986098),(840,1859759),(842,114856586921469712085499964),(845,12765561280206010277919),(846,14094114963),(847,9298140900131283918875),(851,347),(853,10268860530),(854,1843293),(855,517946946456313882),(856,8121016408),(858,819734300642762767),(860,139104932954226),(865,708167595791306957863470358560),(868,1747451636638908488),(877,15089702383366206349318),(883,684627416971264024),(892,14942425704640249831496),(895,2535566149850188328264132368547871),(900,10133889074),(901,15053106169082507141192),(904,14942074387581001416719),(907,8043483010116975058958),(910,14351814606019314769930),(913,9187491980133576867955),(917,11585118278274758623261),(918,30225322453892447301099559),(921,34456525915544701768908806),(927,263428181326936634102202956220395304184451595774312454),(930,136351120031888),(933,8338874179505261527154),(934,13356005718149586182223),(936,819735405792378934),(938,120407999996018),(939,14698070130),(942,80273610948686),(944,981864992377716826),(948,1504255607157899278),(950,5801323809674264364125649811922976),(953,1053945129088696492),(954,136904230830104),(955,563012631691485213),(960,111611101790347),(961,921139219441970303187357958226),(965,563003285641101341),(966,12483715218),(967,139104932823154),(969,53332220174368),(971,355801964828901393),(972,8121016400),(973,1008926723725729888),(975,981886983817388059),(984,355810211233259542),(987,76170591488721168286089246),(993,4746544415961649948650768055918618),(996,120960977158258),(1003,1017933924523991154),(1006,128657558823059),(1012,1013393482733314071),(1013,409860003831472150),(1014,15100723344),(1024,124255217016946),(1032,74961665939320318536138784),(1039,120960977551474),(1046,12986944727088460570656),(1047,1044962120431878259),(1051,1139547610090717298),(1056,16376160370),(1060,517946396431958042),(1062,58830449360938),(1065,196819561537571),(1068,1117019166458323040),(1071,13356577745121250492458),(1072,10551893420373096783894),(1073,8486484160886587252763),(1074,194072191787088),(1075,120407194738827),(1076,8744810645413869043827),(1079,8486340029207381065789),(1081,13577515286163171696670),(1082,111611101716619),(1085,76170591758953643703681120),(1086,63779392602162),(1088,842273197487636595),(1090,1058466873409552498),(1091,10551893412126692392977),(1094,121509592121458),(1095,409860003831472142),(1096,1360145915297783822),(1097,139102986346610),(1099,481917599077490714),(1101,14020088512500382261301),(1102,202318260568105),(1103,1711436585663029340),(1104,13873068562591612043294),(1109,16980386011),(1110,76170591758938245439946782),(1111,139100771680409),(1112,10671571097),(1113,10671562894),(1114,124257364500594),(1115,1892398),(1117,3514721),(1118,3481935),(1122,3449143),(1123,102816485163122),(1124,12322785372643577421855),(1126,481918149437284378),(1127,3416379),(1128,10551803340134145040398),(1129,1134987379708313724),(1130,1008886590141939808),(1131,837749804301860922),(1132,6862904954082770862138),(1133,113648325319807454065614878),(1136,16980345005),(1137,3481903),(1141,37783396502000237560561704),(1146,3547439),(1147,3416445),(1155,1022437525694963826),(1156,12323321301549594304543),(1158,842260551895662682),(1159,1597590),(1162,4612167953620597448730),(1163,14698143891),(1165,517973337956999210),(1166,3416411),(1167,8634112117639532363818),(1170,8043618145048864440362),(1171,28522152016),(1172,13208413755560050876454),(1173,7261682063565781206096727329161263),(1174,1612355193964904486),(1176,10551749296938616569873),(1177,8633787858466026315806),(1179,59485163849067658198740463907750117448),(1180,1008908577018429472),(1181,8486340030308973068315),(1183,1135030266030686301),(1184,16913375441),(1185,4243233054552609906714),(1187,12987070831177367224352),(1188,8486484158686758821927),(1190,12550840474),(1196,1116980128896860280),(1198,1396179110363324454),(1199,68727262240828),(1203,1360130521329614865),(1204,10671571091),(1206,12987070831177367150624),(1209,1666466560019808306),(1215,128657558593683),(1218,86867928817694),(1221,1585320401322639377),(1222,3416427),(1224,1585320401054588960),(1230,1134973634403524686),(1231,1711436585058926652),(1233,202318528995408),(1234,3449191),(1238,104576031409769848825667615),(1239,16644472984),(1243,563003285104230429),(1245,10671562767),(1246,195),(1249,87421510361227),(1255,1302663),(1256,1843405),(1257,8486511180284925698087),(1259,3506301),(1266,120410617782426),(1274,12322780866295170981919),(1275,1053963273782313164),(1276,68726658179151),(1278,1630371791766306890),(1282,111230473617488214890389534),(1283,15033565265),(1284,1504245710948802574),(1286,1657384043480358991),(1288,12987070831177366765585),(1293,8043600154838469697559),(1305,15906644173),(1306,1612355193965133894),(1307,139100771745964),(1309,94904624852840169098043423),(1315,9298212975317508284491),(1317,986403780672577675),(1318,579410950266383153657041829919),(1319,10671538315),(1320,9298212978622351540266),(1321,10551893412126692425745),(1325,12322906976431257542726),(1326,1843281),(1328,309517351944682983435171766286),(1332,1008893184392421391),(1334,1135026959375114318),(1337,1612371136950886498),(1341,12322906976431257542670),(1345,13651113095330943262770),(1347,1630361895557636173),(1351,139103321825432),(1356,8043618185727237677083),(1357,1062978719843696715),(1358,1228883),(1361,16980345013),(1368,8634112156672665083962),(1370,8634112154473641828406),(1371,14094164121),(1373,11142315362309506523183),(1375,15503376519),(1376,12322906976431190171665),(1385,120407194837127),(1387,15503401095),(1389,14020088512500852416604),(1392,6862977012776253407290),(1393,111838108835827811588194388),(1395,1630431714076123171),(1396,127007687123079),(1399,563003285842821152),(1400,199018853261347),(1409,120960977158219),(1410,15503450247),(1412,100067639132214),(1414,120409073991837),(1417,1585320401323024416),(1418,10671570959),(1423,539779337260333621221463228444),(1427,12550750355),(1430,29319845682374531277381654),(1431,711654512695975969),(1435,106665178554522),(1442,711647911263723535),(1446,86871082655759),(1449,1360143716006092814),(1455,837756402579128347),(1462,96217938968711),(1464,98967590518814),(1468,120409812025491),(1470,134704335896755),(1472,139104597393580),(1486,15906685155),(1487,1302675),(1489,111230326025554214737682522),(1490,120409074057373),(1491,102266325909520),(1499,1135026963334570077),(1509,11745353863),(1512,1135030815786868892),(1513,1053929182612791326),(1515,945855987910377618),(1516,127004197077022),(1518,7490215850328657715346),(1523,13355929156955920621615),(1529,14295900304),(1533,136900741677086),(1536,100062068351030),(1538,15101288605),(1540,819741997224288271),(1541,87421443252359),(1549,126457260195974),(1552,96217939026059),(1561,136351522848888),(1565,6715326496793754263686),(1572,15235186860),(1580,1058466323049701515),(1587,120410617364555),(1590,1396179110363324438),(1599,12081004622),(1600,1035927975088218151),(1609,8633913996085943459883),(1612,123157383315552),(1621,126455918198886),(1622,1630433370859986986),(1636,8634112112688173015079),(1645,222109000056931),(1665,206716307144807),(1668,1396146124410445865),(1669,6288294709540321106910483858055195),(1675,549957784193497929607120731413282958934050),(1682,9298276025712023183453),(1683,9664471121),(1687,13651730146204790177842),(1689,9298140877039728304144),(1692,837756396002205711),(1701,990891434361176217),(1712,623978000680096795241748873230),(1713,139104597393589),(1721,6862891436128740794384),(1731,9150422813660022513722),(1737,9298275991627162722397),(1743,138554169466958)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574694 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe544d682ad1435 0x117c32180a7079e 0x101434d41b181c2 0xe543fa87f7100a) (w 0x13e403283cf0362 0x117c32180a501c2 0x34003878f035e 0x6c63d888b6835f)) (q (w 0x1eea0d9c7eb0fea 0x20d9c1b30362 0x7163b681bd8136 0x6c27e81ef0001) (w 0x169c27c817d038a 0x71622388f508be 0x45f3871119b5 0x20142bf84fd09ba))) (q (q (w 0x5943ff888f00fe 0x7143fa87f70eb6 0x1c006848f02fa 0x11744c680ed09f2) (w 0x3643dd41658366 0x6cc0b287530f7a 0x5960d7800d014e 0x1e8c54c82a5116d)) (q (w 0x22da0b2c0a702ca 0x6be22f85a70476 0x13f41e989090001 0x18c40d788070b7a) (w 0x1bc20d9c0e108be 0x3a40d981c5855a 0x20d9c00d014a 0x169c3d88887174e)))) (q (q (q (w 0xab437641cb88be 0x72c0eec0e903a7 0x8a0d9c1b30f76 0xb6c0e38d171286) (w 0x1fe43fb81a100fe 0x18242ee81af1006 0x12c38e85970b3a 0x212435781b70442)) (q (w 0x23142478133111e 0x3b412d80590d12 0xf5c299402381de 0xa9407386db0c36) (w 0x113c27e80010122 0x1d7c40488070fea 0x131c07780231026 0x158c349864d001a))) (q (q (w 0xc3a011c1b302ca 0x364024859309e2 0x113c416808d05be 0x1f2c3df87bd0f76) (w 0x6cc01187c10ea6 0x158c22f864d0b4e 0x1ad2011c00d014e 0x223c15280498c56)) (q (w 0x1e7454c87a30f4a 0x19e2011c023014e 0x34ba06cc25b153a 0x1c64030844d072a) (w 0x24415288d1023e 0x36441184fd0002 0x131c3df825b01c2 0x117c02c85a70d12))))) (q (q (q (q (w 0x8c00688210f7e 0xdec448833c80c3 0x39c36d812f0c4e 0x22dc04880c1054a) (w 0xf94247844711ea 0x39e07780ed01b3 0x1d4c3e081630e7d 0xd6c5814165889e)) (q (w 0xf4c182830d13ea 0xa9408f81650f9a 0x18c427e80011a72 0x5f42b1845f0c9a) (w 0x38448780ef01da 0x8c03080e70f96 0xf4c1cf828e80c3 0x1840d840e7879e))) (q (q (w 0x11c40fe80ce80c3 0xb437f82530a2e 0x96c3ad87f9100a 0x345a067c0590d12) (w 0x62c4a181f70e22 0x1a2422f85a71092 0x96c02c88c51a12 0x15f46a5847682cb)) (q (w 0x47c5af84230856 0x13f400080cf02ca 0x3b407780e90de2 0x200c011848f02fa) (w 0x1d6c3dd87d10ff2 0x1eec12d843b00c2 0x8c301806180c2 0x12220b2c1b1019f)))) (q (q (q (w 0x83c3e489e5084a 0x5f424d811f16be 0x8c03080cf02ca 0x169c04680d880c3) (w 0x3a43ba81d308be 0x184011800d01da 0x3a40e240cf8362 0x231406787bb18da)) (q (w 0x217a06cc06100b2 0x47c0ff818903b6 0x11b421e89e500ca 0x3240c680a90946) (w 0x29c279817d041e 0x180c3dd84fd0002 0x3403080d9019e 0x300446440238046))) (q (q (w 0xf4c18284fd0002 0x29c22f86310f46 0x29c00687a701c2 0x92c35a400d8046) (w 0x1ec402483d480c3 0x29c01187a3001a 0x2474467810e801b 0xc14417402391ee)) (q (w 0x17a450481d7095a 0x32024c6c7047e 0x19143da400d800a 0x19655a87af1926) (w 0x20fa00dc01b1039 0x6d40f088250dfe 0x19412d89431a16 0x23d402c88c503fe)))))) (q (q (q (q (q (w 0x10ac2bf4065888e 0x234426e870d019f 0x29c3d68c091236 0x54a06cc1ff02fa) (w 0x1b404f8b130122 0x6d44e981e11902 0x250c6858125025e 0x19340ff80d904b6)) (q (w 0x231422f85a70ac6 0x15ac22388f500b2 0x29c006801b00ca 0x1674305406d87ca) (w 0x21405b825705b6 0x28ec46682290116 0xa4c48d81670fd6 0x1d3c06b87a51532))) (q (q (w 0x16a40ff817d0f5a 0x340538005088e 0x28ec4a48d0a813f 0x1b404f825b1286) (w 0x16a4032856b000a 0x16422388c511ea 0x6c0ff800d014e 0x33c65683fa80cb)) (q (w 0x29c064406d8856 0x194006809f8cea 0x36c46640d78002 0x5f414987eb112e) (w 0x29c54c87a50e9e 0x35c00080650036 0x3660ff866a80cb 0x111c47a8abb10c5)))) (q (q (q (w 0x225c148866a81b7 0x3403280db0936 0x35c000801b03fe 0xe540bf4065800a) (w 0xadc198851b133e 0x2ad416789fd0572 0x6c064811f0f5a 0x16434485630d42)) (q (w 0x3433a845d131a 0x19206bc0a70f6a 0x35c0c580a700c2 0x103206bc45f0b4e) (w 0xae42978b7d10fa 0x1134036857d072a 0x47c092870d0856 0x36e053845d131a))) (q (q (w 0x3c41ff83d907d5 0xd4405b804d0afe 0x246c24584d109ba 0x2634053874f0f52) (w 0x169c0c5801d08ba 0x2d2078c49b08be 0xb9405c82830966 0x269415e851b0a2e)) (q (w 0x111c2d480590d12 0x12cc53940b581c2 0x2dc12b82b30c22 0x3c410181fb016a) (w 0x1ea400687ad156a 0x1644d280a70e9e 0x169c0c5801d01c2 0x36c064849b08be))))) (q (q (q (q (w 0x26c00d867501ae 0x35e053800d00ca 0x1940be80610525 0x20f2030c0a701ae) (w 0x137c08980d7855a 0x1a84006883f0df6 0x36e02c86890ac6 0x146c28b83b30735)) (q (w 0x18e406d846f01e3 0x1a2407780e90db6 0x96c095813300b2 0x1644628c6d033e) (w 0x6c33a80a70192 0x133a06dc00d00c2 0x2fc58982b70676 0x1934313870b0d2a))) (q (q (w 0x11744c685630d42 0x6aa087c4df1012 0x1b6c07783d500f2 0x1d7c26f84b1021e) (w 0x4bc06d88630d3e 0x19404d801b0266 0x117c2d385630cee 0x14a203cc00d00c2)) (q (w 0x166c06b85310972 0x209441f86fb05a2 0xc31b80f108de 0x8840db82030b26) (w 0x324357825b1092 0x158c34980a707ca 0x20fa06bc0590d12 0x2d206dc80d00fe)))) (q (q (q (w 0x8841018517090a 0x1abc12d884908de 0x126c07780590d12 0x2c4c4c58092816b) (w 0x16642cf85b10e16 0x13402584ce8127 0x1fc25888090126 0x158c33b864d09be)) (q (w 0x169c0c5845d131a 0x474364404d88be 0x1ac41ee83d7073a 0x1c0c33d82ad1096) (w 0x2d40268815106a 0x26c11b801b033e 0x3bc076845f0c86 0x35c06d849b01d2))) (q (q (w 0x126c07680ef01d2 0x26c00d867500f2 0x1e6006806100ca 0xfec1ae824909e9) (w 0x5f449d842b019e 0x24da05ac11f001a 0x132c05f8b1306aa 0xfe418a833107fe)) (q (w 0x12141d9842707fa 0x11bc28d8517072a 0x26942b1864d04b6 0x11744c680590d12) (w 0x5f410d80a70192 0x3433a80b5023e 0x2a1c237878e816b 0x12c46818b1f1026))))))) (q (q (q (q (q (q (w 0x15f42bf852f09ba 0x262c02383ff076a 0x2d4431824b0d9e 0x19dc32681250266) (w 0x11744c685630d26 0x7c2023c56b001a 0x11bc05ac6fb0552 0x80c001863701e2)) (q (w 0x32412d8849036e 0x16434480a707ca 0xb6c14a80f0819f 0x182434586370a82) (w 0x1c7400184850506 0x8840db82030a2e 0x1abc12d884908de 0x3b422f80590d12))) (q (q (w 0x2c7a001c49b01de 0xf5c0a2859f081e 0x2c4c043844f095e 0x20243fa88130f26) (w 0x158c33b864d0ebe 0x26b41248c7e81af 0xe5422f864301ae 0x1c115878f0e96)) (q (w 0x33c05a800304b2 0x38407680ef01d2 0x15ac023849b0316 0x18422f85a700f2) (w 0x6c0068675014e 0x13b2001c0650136 0xa023c2ad0556 0x18627d8003800a)))) (q (q (q (w 0x1961c1812d017d 0x1e63d88c810531 0x18e4078866f08e1 0x61406086db0cbe) (w 0x23d434484c30256 0x1e407783e5088e 0x164462825b0006 0x29c00680610002)) (q (w 0xa94640895c816b 0x231400080a7016a 0x2d6006806100b2 0x29c099894912b9) (w 0x3402c88c50002 0x212411c895c8183 0x405a80c10316 0x164462845f0b4e))) (q (q (w 0xae433940b580c2 0x1ec403c87fd019f 0x23d402c88c50c06 0x180c24d4079888e) (w 0x61433740d780f2 0x43e006886301e3 0x252408780cf0531 0x2314053813310c6)) (q (w 0x3422388f500b2 0x43e0bd87f4819f 0x200a06ac1bb01a9 0x32040878499095e) (w 0xa9402c89a50ffa 0x3b4077808501aa 0x35c067849b0316 0xc26180a7016a))))) (q (q (q (q (w 0x18422f85a70002 0x1e40674003801a 0x1fda03cc00d014e 0xc05a8079054a) (w 0x2c4a001c0610002 0x2a643d18c090202 0x1e6000817d023e 0x1e8a05ac3dd0175)) (q (w 0x18c403c80bb854a 0x42b1845f0c9a 0x29c0314079814e 0x18403c87a6819f) (w 0xe00280a70006 0x4e41b88317081d 0x3e40b189391626 0x19343df87c10f76))) (q (q (w 0x61422f86310ac6 0x1e7407680ef0b3e 0x1d4c3e38ab10042 0x132c12e804080c3) (w 0xe54198851b109a 0x1ef41ff83f907f6 0x1e743dd80f91626 0x1a242b1864d0f7e)) (q (w 0x2ac422e898d00b2 0x1f1c05383d5003e 0x18400680030f8a 0x29c3e38ab10042) (w 0x47c11b8003001a 0xffc3e487bc803f 0x1eec3c98b13022e 0x158c32687530f82)))) (q (q (q (w 0x47c22f86310b4e 0x7e00187bf003e 0x7c3dd8797174d 0x1cc184401f8006) (w 0x802010c0ef01da 0xa64045825d04aa 0x77402c88c507aa 0x24a425987cb0cd6)) (q (w 0x26943e387c11256 0x29c3ce81e100b2 0x1f12020c00d0f8a 0x34053879d01e2) (w 0x96420b40618006 0x1ef4030807f0f9a 0x1b1c33a87bf0192 0x1e7400687c502de))) (q (q (w 0x7c0008041014e 0x40f082970006 0x23143ce87c5003e 0xc00680a700b2) (w 0x34e40c5401f800a 0x169c3e2817d01e2 0x29c3ce800d08be 0x19dc03240418006)) (q (w 0x1443b440618ac6 0x1252028c0870316 0x1252020c01f0082 0x5f402083d51a72) (w 0xe0028003003e 0x13ec00080f10549 0x29c3ce800d0f8a 0x7c3d88494803f)))))) (q (q (q (q (q (w 0x2de42ca401f8f76 0x2fcc1c7832b0646 0x196c035846b13a2 0x10607080030fd2) (w 0xdc032c1a70e19 0x5f405381610082 0x37a039c01f0006 0xaa421a83030026)) (q (w 0x1b0c0a3802a8027 0x13ec00080c1054a 0xc0be87e9121e 0x169c03980e1003e) (w 0x97c02a407988be 0xdc3d2870d0e2e 0x16a403980790f42 0x111c35085a70c86))) (q (q (w 0xc053856308be 0x9dc0014055803e 0x15602a860300e7 0x29400180e30929) (w 0x7e002801f00aa 0x35ca02acc050005 0xf545af80810496 0x7c27f817d0936)) (q (w 0x1e72006c055001a 0x154006804100ca 0x29c001845f0b4e 0x1ac001400d800a) (w 0x126c01587e88083 0x1043cf800302fa 0x1ab4224402b801a 0x1e943d1845f0c86)))) (q (q (q (w 0xc053802b0f5e 0x34020879f003e 0x110c12480128057 0x119c23589d117e6) (w 0x38403987e90f86 0x7c00180a70936 0xac00680410f3e 0x1e9452687a28027)) (q (w 0x7c053802b0026 0x2012006c041001a 0x32009c7f50046 0x10841fb400d800a) (w 0x4cc09287d50e26 0x7e17482eb023e 0x1ee400f80bd0935 0xe001800d000a))) (q (q (w 0x250c08f829b0329 0xf44508883e801b 0x3443c6401f83c2 0x1d1a011c5ed106e) (w 0xffc470879917f6 0x17dc000402b817e 0x111c2fe873109f6 0x10600187410006)) (q (w 0x78c05f82cd140d 0x25645b6864a80ab 0x18642fb88d680cb 0x60450382fa80d7) (w 0x273c035407390ce 0x1cc22385fd122e 0x10627d80010082 0x29c4ae89d30929))))) (q (q (q (q (w 0x1e63df84470bfa 0xac45640418082 0xc39d8741130a 0x273c5cf806a8057) (w 0x85a035c4470bfa 0x24e2040c579039e 0x17f463680879b0e 0x131404b40a5888e)) (q (w 0x1eec58983ff006a 0x38407d80a5098e 0x13ec000806b149e 0xd6015845f1176) (w 0xdfc4698aef0ec1 0x29b45db83a3063e 0x1ae0358000814b 0x2f6020802b09f6))) (q (q (w 0x131a060c16302b5 0x293c06080d181c2 0x1040158035017a 0x2db40a7402b80f2) (w 0xe3405f4035832a 0xe540814041930a 0x111c2fe825b0cf2 0xaa03cc0590d12)) (q (w 0xe9c34e402b89f2 0x14d427185a0817b 0x145c1da8a0d0c36 0x12bc05a84b5150e) (w 0x96c49987931626 0x1cc439b87410e8e 0x117c45d873d0e52 0x1a244d285630cee)))) (q (q (q (w 0x30622e898d00b2 0x3ec0f080350001 0x1f143e580871252 0x10cc55b86e6806b) (w 0xc0430c875d072a 0x406e80651796 0x111c2fe8035001a 0x6c0608059134a)) (q (w 0x3044bf80030056 0xd6001802b0036 0x58c04389bb14f5 0x16b206ac7bd0f76) (w 0x12bc2018401016a 0x1fe43fa880308de 0x35e02c89a50ffa 0x186432584330155))) (q (q (w 0x3045e58b9f0bb6 0x34452740ab8006 0x402a80d70156 0x117c31880d5001a) (w 0x6c06084470bfa 0xd601580350006 0x1ff4401899d1505 0x2ae006800080ab)) (q (w 0x146c29783950325 0x1d0412d89330a2e 0x30602c86890e62 0x11bc28d83950b85) (w 0x1a243dd87fd04b6 0x14743c140d180b2 0x64c2b48395095a 0x39457140d78ab2)))))))) (q (q (q (q (q (q (q (w 0x1a3406b852f0a46 0xc5436482ef0c6a 0x2c4c1da8a87033a 0x1f04558893902c6) (w 0x1a2422f88bb0c62 0x35e22e898d00b2 0xe5423789730325 0x245c06e83010c32)) (q (w 0xc140a440df9796 0xaac124855301c7 0x308405240e58ace 0x2c4c06f80e5176e) (w 0x1a2422f88bb06fa 0xc0608bcb00b2 0x35c12d800d0002 0x30422385fd01a2))) (q (q (w 0xc015801b006a 0x44e980d8806b 0x6c05387bf0136 0x53a01ac02b006a) (w 0x21c06a88b115ae 0xe42043c0030e62 0x5a408f870506b2 0x13f400082bb1286)) (q (w 0x111c2d480bd0c2e 0x30656b83ff04b6 0x1f422a85d708c5 0x1cf422f86310e72) (w 0x2d40dc80c101a3 0x26143a387931626 0x123c22f88bb0e6e 0x35600688b68183)))) (q (q (q (w 0xc06084470bfa 0x117c3188035010e 0x2043c02b0036 0x2b8443380750092) (w 0x245c0a788d7032e 0x29ec46c8b148093 0x2c1402487bd00ce 0x111c47a845f0c62)) (q (w 0x58c3dd85630cee 0x12600d80030e62 0x2fec03680771ac1 0x250c0b4811f0e0a) (w 0x13f400082bb03fe 0x263422385a90036 0x2614024825b08ba 0x1cdc22f88bb1626))) (q (q (w 0xc5c52d40678006 0x2c4c033873901a2 0xc39b89850f26 0x117c45d86310036) (w 0x35400d4067891e 0x12403384470bfa 0xd601a802b010e 0x1cec3df809b0155)) (q (w 0xc22385fd006a 0x1d02015c02b0036 0x26142618bd90f32 0x46c02040358006) (w 0x2fc45d83ff0f1e 0x261401a874708be 0xc01587370e76 0xf5c03086c8806b))))) (q (q (q (q (w 0x11d42ea80b50d62 0x13ec00081e10932 0x1ff43fc8803095e 0x1644d284c30056) (w 0x117c45d811a8093 0x23840518caa80c3 0x19dc03080071126 0xe8c49f40678ac6)) (q (w 0x20fa036cb130696 0xdf4036880d15de 0xd4015806100ce 0x158c33b845f1176) (w 0x46c1bc40678092 0x1b622f88bb1626 0x1d644988e11865 0x1cc1d58ad30c95))) (q (q (w 0x1b4392807504e6 0x1240338b1307fe 0x117c45d80350056 0x1e6c50383288093) (w 0x224c4708c9880cf 0x1b42036c067000e 0x19c43d8045065e 0x1243fb885900da)) (q (w 0x26ba024c0350056 0xfc41e7834701f6 0x19e10789170f1a 0x8e0118b9d0d71) (w 0x32448b89cf0385 0x104a036c0a700e6 0x2bbc50380758556 0x1b6402806d0fea)))) (q (q (q (w 0xd4024802300c2 0x7c40640618056 0xe4041866f047e 0x29c589893f0746) (w 0x111c47a845f1176 0x401a806d00c2 0xac024802309f6 0x1143cd887a80c3)) (q (w 0x1843fb89d3054e 0x13ec47a80010046 0xac0538049088e 0x2f7201ac4f9006a) (w 0x1f2440f80f7017a 0x2fc0dc864107fe 0x63401140498f26 0xc39b89850092))) (q (q (w 0x27dc1ff86848047 0x83c3ab890701f6 0x12622f88bb0192 0xd40118519014e) (w 0xc10e40238056 0x1b64708c7e80c3 0x26bc07d80e307a5 0x1c470806d06fa)) (q (w 0x1464011806104b2 0xfa011c02b006a 0x16cc00086d10106 0x964011809b0fee) (w 0x722011c0350056 0x156c37c889b05aa 0x113c58984df0972 0x1d1c3a48a050f26)))))) (q (q (q (q (q (w 0x1cf439487310e6e 0x1a8433b845f1176 0x29c024803f8ac6 0xd4011801b0006) (w 0xa400040498056 0x1d240c886bd01fe 0xc05387310e6e 0x83c48382dc8053)) (q (w 0x29c1d0805f0192 0x6c01580490052 0x281a014c0350046 0x1fd40098aef0072) (w 0x4e22e87bb100a 0x22cc09e802f0149 0x24fc01c82351162 0x4c22f88bb1626))) (q (q (w 0xae00d8003007e 0x1d240c8835f0d79 0xbe00d80030e72 0xab404b89cf0149) (w 0xaac01c8a07017e 0x22ec5db8b128073 0xbc009803908be 0x8c01a80290056)) (q (w 0x1e6c02286048027 0x208c000809d0da2 0x4c39d809b0fee 0x4e01a80030046) (w 0xffc4708aa31611 0x4c3d38c01017e 0x25a43a84023814e 0x1cc3868ad30282)))) (q (q (q (w 0x29c3d187a704d2 0xae57787a48053 0x1cbc01187b50052 0x29c3d38c010006) (w 0x27e43d140298026 0xa400d80a70f4e 0x29c00980230f6a 0x10144328b128027)) (q (w 0x4e4de80128047 0xa622385fd0019 0x1aec38f808316a5 0x319c426402f8e2a) (w 0x164344851b072a 0x19dc0c18872806b 0x1d0425787370ac6 0x9201cc0030e8e))) (q (q (w 0x22ac23584670b1a 0xe40338276804b 0x2572012c013004a 0x111c2fe800d1992) (w 0x1f2c257892a8073 0x269405380390f8a 0x151411f403980b2 0xfe22388f501b2)) (q (w 0x1952022cb4d0cdd 0x11ac0d684670e46 0x4c01280498bde 0x17e0018172804b) (w 0x22142ba84210a71 0xc39a805f00c3 0x1c140a3804480cf 0x1cd427d87770002))))) (q (q (q (q (w 0x19c39c805f00db 0xc39887410e92 0x19e07d87ec80bf 0x15c09a894109b5) (w 0x270c04a887507e6 0x1d1452780fb08ce 0x1ac0408a4f01f6 0x33423d805f09f6)) (q (w 0x13da02bc0250026 0xbcc08584db0466 0x2c008801505d2 0x9402b800b85da) (w 0x15e0c186bc8023 0x1cdc25784e90702 0x17e3a087470e86 0x195c035c3810a39))) (q (q (w 0x12bc00b88d30eba 0x37412580651796 0x32448b80390002 0xc053805f0cea) (w 0xe2c602886e802f 0x20f441c883f0192 0x5e0538675002e 0x119c13783f3156d)) (q (w 0x1b1a032c0671162 0x19e3e687bb00d6 0x92c0948bd10cf9 0xc02f80390002) (w 0x5e00b8277002e 0x1f9c2578a5d0a39 0x5c3f787e30fe6 0x4601280130022)))) (q (q (q (w 0x196c00bc0450929 0x51c00b40398e82 0x1d243a0825f0e0a 0x1ce403680390e72) (w 0x275c32187310072 0x1a8422385a90e92 0x5e00187410ac6 0x25743dd80a10d8d)) (q (w 0x17f427d800103c2 0xe6030865b088e 0x142c1b784dd1535 0x13ec000808100f6) (w 0x19dc22f863108f6 0x1ff41c087c50ac6 0xe400b865b0dae 0x1c8c233401780c2))) (q (q (w 0x9dc057803988d6 0x2e005801700d7 0x27a00bc3811345 0x1b6005865b0072) (w 0x2114390872b101d 0x1ae036806a80e7 0x92c3e880170d95 0x1fcc3f380ad0002)) (q (w 0x19dc03587b90fc6 0x94008800b0ac6 0x3fc45b400b8026 0x1cdc455874900ae) (w 0x4600187430e62 0xdd453d8b45116d 0x18c43a1846b0306 0x4439b873908be))))))) (q (q (q (q (q (q (w 0x84c00040118006 0x961088000802f 0x202bc23709fd 0x8dc127406d8486) (w 0x21e34880008103 0x204ac4290001 0x8dc037409788b6 0x26e11b877280df)) (q (w 0x204ec2370e89 0x434000409f89b2 0x28e0cd80008143 0x2052c3130001) (w 0x1dc0404001808e 0x1400940479122 0x2e002800a8027 0xaac20b407789f2))) (q (q (w 0x4a040c0130072 0x22ac00940118022 0x2b645b800a8157 0x22dc56081ad0d8d) (w 0x1f1c3dd80ab0f7a 0x1dc005845f0c62 0x12b411740af8026 0x1b6401385e9060a)) (q (w 0x1ffc40781ad004f 0x75c056807b001a 0x18c42b1867712ba 0x4422385fd08be) (w 0x2bc00980770016 0x19400840ab8156 0x26bc00980770016 0x2ae03b80ab04b2)))) (q (q (q (w 0x1f9c3a5800d0159 0xbac00a87b90e6a 0x111c2fe80ab05da 0x5605380770006) (w 0x1b1a055c6ad0b0d 0x1f1c3dd865b0bf2 0x4c03b80150f9a 0x2be0328012815b)) (q (w 0x19c1c084b708c5 0x117c318862b0d8e 0x1dc3e387bb091e 0x19e00580150f96) (w 0xd141ed83e30c29 0x22740fc88eb087e 0x184c05786ed00ce 0xcd43a684730cba))) (q (q (w 0x2ac05687bd124a 0x1f1c3e587bb09be 0x158c33b87c10f9a 0x54247845d131a) (w 0x4c03b800b0022 0x210c03c884480cf 0x111c2fe88b7001a 0x1dc0058011002a)) (q (w 0x1cb4384400d80ce 0x20c08f823d032a 0x23d401f86d90bca 0xb5c41487ff088e) (w 0x1dc3908015108a 0x4460280670cb6 0x4c00588b700ee 0x23d432d80468023))))) (q (q (q (q (w 0x22dc0338011088e 0x4a005c0130016 0x2e005800d04ee 0xbb426f80ab0a95) (w 0x1fcc3f782f505d6 0x1dc00a800b0fce 0xe428c400b8026 0x2c0098077035a)) (q (w 0x462fc86bc801b 0x3fc05240158cb6 0x127c38281470d7a 0x1d0c00a873900fa) (w 0x1cc439b874917a6 0x4c00680770006 0xe400540038016 0x1ac32d80b10026))) (q (q (w 0x5600680130016 0x5413b80810015 0x51c013403f8026 0x1ec4ae807303ae) (w 0x19dc31885fd0b52 0x96c22f8447116e 0x2c006806b0ac6 0x1ffc01f80130006)) (q (w 0x9dc00a8077101e 0x9da013c0150026 0x3403588b70052 0xfc00980030016) (w 0xe4de8027002a 0x11ac33b83750a19 0x1e84030400b8ac6 0x12bc0058012801b)))) (q (q (q (w 0x29c00187ad0f66 0x1e9430087a28017 0xffc1b087b51156 0x1ebc01b870d08ce) (w 0x1240094015814e 0x196c39140278016 0x190c2d4825f0f4a 0x11ac22f84470d42)) (q (w 0x1e843ce856308ce 0x2c00980370e1a 0x29c00180270f6a 0x9dc053800c8017) (w 0x4c00180270016 0x119c1ff827a8017 0x1c343ce82d7001b 0x1ebc01387b5006e))) (q (q (w 0x4c05380030016 0x52013c4f90017 0x20c2a440158d4e 0x6b423586c506ea) (w 0x1e8c06787a5066a 0x2c3d088b71926 0x1ecc01380150f5e 0x4c00180a70f3a)) (q (w 0xb5c00687ae8017 0x1ed405380370e1a 0x9c009879d0016 0x2c22005c0a70006) (w 0x29c15682ab151e 0x1ed416b827a801b 0x1c3423383ff001a 0x9c05387af006e)))))) (q (q (q (q (q (w 0x4c001879d0016 0x6640034003814e 0x11fc28b400b8f1e 0x1624065400d890a) (w 0x1cea009c46b08ce 0x7040ea40158082 0x4ea013c8410386 0xac3da4029841e)) (q (w 0x19fc00382e08057 0x11e1588002807f 0x126001804f02e1 0x2c9c030c5551701) (w 0xc0248881058e 0xdac090840e8093 0x125402440679626 0xffc198812280d7))) (q (q (w 0x20fc26f8587099e 0x94401a846f107a 0x1184336814b174a 0xb3c42540358006) (w 0x1df40334073907a 0x28d424187b50e92 0x246c167885f109a 0x17442b1864d08de)) (q (w 0x11843368665088e 0x9a43fe4067816a 0x19e0338077907e 0x19c03cc62b165d) (w 0x6f401a808f00e6 0x246a01ac1f50036 0xa03dc81b0c46 0x12bc2844081961a)))) (q (q (q (w 0x1de03b85630cee 0x1dc4018d931625 0x6f4040808f00f2 0x1ac01a85630c9a) (w 0x6940004035892a 0xc1558a368003 0x1ff4134871e80ef 0x176401a4079859e)) (q (w 0xc44080768157 0x1e0c38e868a815b 0xfd408f83950936 0xed4426833107f6) (w 0x2c4c028846f07fe 0x1df4402883f0f26 0x17442b1864d0f6a 0x1a2423088bd088e))) (q (q (w 0xa03cc07900b2 0x18ac15140af8596 0x3b404940bd900a 0x74386871b0127) (w 0x1e8c3fc80928183 0x24e00e80c104d2 0x12c41c289b70e3d 0x6dc02584df0126)) (q (w 0x158c33b864d00f2 0x47c0c5849b017a 0x2ac04080ad015e 0x29400d81bd0002) (w 0x156424a84470ba2 0xb3c3a44001806a 0x1e603d881c806b 0xa03dc26b0005))))) (q (q (q (q (w 0x139c0014017802e 0x24e0ac80028103 0xa055c1570005 0x55400140bd8296) (w 0x3260a880028183 0xa065c2c30005 0x53400140cf827e 0x356163800281a3)) (q (w 0xa06bc2c90005 0x94001404f809e 0x3664578002804b 0xa06ec90d0005) (w 0x2c9c00140df842a 0x396525800281c7 0x81207bc5cf0005 0x2cdc00140f9808e))) (q (q (w 0x3fe4a6800281f7 0x1782080cc590005 0x11c3994103808e 0x43e0c38002821b) (w 0xa089c2710005 0x9b40014117845a 0x47609180028237 0xa090c4a50005)) (q (w 0x41400141238c1e 0x26e04d8002820b 0xa092c7dd0005 0x744001412990d2) (w 0x4b645a80028257 0xa097c8c70005 0x27c0014133858a 0x2860508002813f)))) (q (q (q (w 0xa09ac4370005 0x4dc00140c38186 0x28e0518002826f 0x2ca062c0470189) (w 0xf40014047808e 0xe0638002807b 0x2dc05c8ab50a35 0x32c1a440b381da)) (q (w 0x125433a8025081a 0xcc02140258002 0x10e10787d70b8e 0x10c2ab8571067d) (w 0x10e2e3868f041e 0x2bc04986410101 0x424a8675081a 0x1b7a000c0a7004a))) (q (q (w 0x20fa012cd3315b6 0x41c012880d06be 0x1eb416787b4804b 0x191c312883e816f) (w 0x13341eb835709be 0x1543c98b13016a 0x19b42b1864d001a 0x1cc02c868908c2)) (q (w 0x4cc3158234801b 0x1934033800d04a2 0x1403984950ac6 0x7d424a80790036) (w 0x36057800100d6 0x1fe202ac12f012d 0x3004015406781ea 0x4b402a80a08057))))))))) (q (q (q (q (q (q (q (w 0x2bc00b8675001a 0x15624a81bc801b 0x1a8433b862b0049 0x349458940258ac6) (w 0x6c02480251006 0x424a85630c9a 0x38c03080d4804b 0x18629083ce8093)) (q (w 0x126c070857901aa 0x125412c800d023e 0x9400080070afa 0x1cdc0f6874080d7) (w 0x13742b1867700d6 0x9400080070afe 0x2c4c028822480d7 0x200c409849b0962))) (q (q (w 0x1ac3a3883d0f66 0x15fc03384dd15e2 0x193433b86310cda 0x117c23080070ba2) (w 0x400d84470ac6 0x1254012800d023e 0x20141408668804b 0x12bc429804d102a)) (q (w 0x1184332845f0c86 0x1ae24d80ef01da 0x1ac3bc804d1095 0x13624d80ef01da) (w 0x36c02680991085 0x125401280410056 0x14006811f0002 0x13c03b400d80aa)))) (q (q (q (w 0x2b9c1784025815e 0x17441be87931626 0x18c42b1864d088e 0x19c230866d08be) (w 0x32026c5630cee 0x159c0074025804a 0x47c0c480e1079e 0xb8c05284470ba2)) (q (w 0x3e0068001004a 0x14404681150189 0x21144028a4708de 0x174424a8815107e) (w 0x19b422f8631088e 0x27e4407402588c2 0x367c48f40518fea 0x16b2039c37d00d7))) (q (q (w 0xa0c29b81030966 0x15dc2c2846f0442 0xe0c3fe8d9f0ffe 0x19dc24a8067009a) (w 0x118433285630d42 0x1fc098840515de 0x144577831900e6 0xac32680250352)) (q (w 0x9602084950ac6 0x1fd4075862b0d9d 0x4542c98454809b 0x1e4c16f808d1626) (w 0x1df44228805148e 0x19c32684470ba2 0xeda028c5630cee 0xc641be83831b3e))))) (q (q (q (q (w 0x1444a38aef080a 0x19342ac8067009a 0xac2b186a10cee 0x3c0128041092a) (w 0x154002800d0002 0x24543ae4001814e 0x32408f811301ba 0x28c000400d81a2)) (q (w 0x3e03680ae8003 0x963a080350e85 0x1d0c39b86250e71 0x2dc3d740358e82) (w 0x15fc51981288083 0xb3c36b404d883e 0xca028c2a30db2 0x14401d85950786))) (q (q (w 0x126c52980e10fd2 0x9422f85a70316 0xce026804100d6 0x405e80ab0142) (w 0x5c00781f5023e 0xccc0ae8c1a8077 0x1ac5298051028e 0x117c2d3818b02e2)) (q (w 0xd408f849b01c2 0x13c01d84610cda 0x3c00081f5002e 0x107c21c80d4806b) (w 0x3c01a80ab0002 0x1ebc1c587b48077 0x151c069404d8f66 0x88c026816d02d6)))) (q (q (q (w 0x164c07c85b50442 0x73401981b70096 0x2cc00e812304fa 0x47c000818b0936) (w 0x158c2e280ab0126 0x164344845f0b4e 0xec0478035092a 0x402f800f017a)) (q (w 0x12200ec4950076 0xce24a8035013e 0x47c00081a30935 0x17c019801d001e) (w 0x7624a80010066 0x15fc40f835d13ed 0x19d41078043083e 0xce000801d092a))) (q (q (w 0x79c08b80610af9 0x126c070812d000e 0x424d81a3023e 0x19d4019800f023e) (w 0x228201ac01d092a 0xf241ca83a50a5e 0xd439b873900fa 0x117c3218675003a)) (q (w 0x47c01985630d26 0x3e0028495001e 0x3c02782ab08f9 0x199c020401d815e) (w 0x13c03b82ad004a 0x3c00081f5002e 0x200bc01d023e 0x5c00780ad0026)))))) (q (q (q (q (q (w 0x62c3f486b4802f 0x9622f85a70936 0xce24d87e900c5 0xab401986410c2d) (w 0x21c0498801023e 0x40078017003a 0x9601f80248067 0xf241ca809507d1)) (q (w 0x9439b873900fa 0xab408f845f0c86 0x404380f71002 0x5c24a8033003a) (w 0x29c0518005001e 0xdbc3fb4001916e 0x3e22f80bf0c62 0x5e4a4801f13a5))) (q (q (w 0x7609185ab01ad 0x1d2441f816f0dbd 0x3c40c5401f8f6a 0x9622f85a707aa) (w 0x358a00ec0ff0039 0xce0e7809b0512 0xd623088e30479 0x14f449683170041)) (q (w 0xaac01688030eb6 0x118433287fd03c2 0x62c042849b054a 0x7408f845f0b4e) (w 0x47c15287a30002 0x236a010c001003a 0x158c34980210556 0x24c4152855d0043)))) (q (q (q (w 0x7408f845f0b4e 0x9e43a0403b8002 0x8401d872f0246 0x4dc37840218002) (w 0x169c07489310d9a 0x4152845f0936 0xee010801d023e 0x2dc201fc1830e75)) (q (w 0x1d1c1ff82ab0922 0x1b8c01f80891626 0x2d4c5a68737026e 0x117c23088bb11c6) (w 0x84000803b0e82 0x1cbc08f80ba8043 0x86010801d0002 0x401d866f0e81))) (q (q (w 0x1184336873700d2 0x1d0c28f87491266 0xec3a081e10042 0x4dc37d403b8002) (w 0x7d433540418dae 0x1260f080330246 0x126c49880e90082 0x422385d1023e)) (q (w 0x10402487408083 0x84000801d0076 0x8405d872e8043 0x76000801d023e) (w 0x401985790245 0x72010c01d09f2 0x7d401a403b89f2 0x62c08f8035815e))))) (q (q (q (q (w 0x106000845f0b4e 0x1045a6809100e9 0x30c38a40498002 0x12e1ff811f02d2) (w 0x119c53480b50e15 0x12c24d80ed0b3e 0x1d6c3fc808b010a 0x158c350802d0a56)) (q (w 0x200c6cf858707fe 0x1240208091100a 0xb6000803b0042 0x2b043b4803f0d79) (w 0x1d0c000873900fa 0x261405e87b68083 0x10401f803508a6 0x1cdc008845f0c62))) (q (q (w 0x8400087430e92 0x30a01ac02d0076 0x543db83ff017a 0x1cdc22989851626) (w 0x8422f88bb007e 0x40168035169a 0xffc08e870c805b 0x1da458984150662)) (q (w 0x43a01ac6590c66 0x5d43a8832707fe 0x3841d38abf01ce 0x4ec01a85d110c2) (w 0xd600087a31802 0x1e9c32d85f90d89 0xd63d787a3006a 0x300401dc17512d9)))) (q (q (q (w 0x298438680370f4e 0x1e8c3da80350f4a 0x460484f90f5e 0x84016872f003a) (w 0x235200ec005014e 0x1d84469875d12da 0x5c15387f68043 0x22ec49f8393017e)) (q (w 0x281c22388f508be 0xb607d801c802f 0x3240e081bf01a9 0xd600e802d01a2) (w 0xaac09181f502bd 0x2c1400080a703d2 0x2fa020c01d006a 0x158c33b8ba3080e))) (q (q (w 0x1b444e989668093 0xbc02080490fee 0x22ec0678a070726 0x422388f508be) (w 0x29c0168b050182 0x1400e803503d2 0x195c00688d2805f 0x272006c0d10192)) (q (w 0xbc00081ad0072 0x13e4009802e806b 0x9340044013806a 0x4c00680390556) (w 0x74017802d006a 0x344064805c8013 0x2400e80a7005a 0xba004c01d139e))))))) (q (q (q (q (q (q (w 0x26004801d00ca 0x3623284a701f9 0x3a4009c7b10001 0xb60048052803b) (w 0xf2009c7e90025 0x1d5c08081090216 0xbe060820f173e 0xd22015c02b0f4d)) (q (w 0xd606085430f02 0x1d043fe82671035 0x57400640398002 0x1c2bf84d5015e) (w 0x13e405382a10232 0x63c1e7400d8012 0x83c031803903c2 0x3422385fd0002))) (q (q (w 0x3600480a709f2 0x135406a85210d01 0x34003857f0afa 0x1a006c009014e) (w 0xb6004878f005a 0x4019c033135d 0x402b800d005a 0x135c096400d801a)) (q (w 0x22145eb8c3b111a 0x83c05387570c82 0xbfc3fe40398012 0xf600084470f62) (w 0xe400a80e909f2 0x2440124041801a 0x10437886fb0093 0x13e40068039002a)))) (q (q (q (w 0x18c01540418002 0x2400680a70082 0xf6074803c8083 0xf43a0803f0089) (w 0x49c152403d8002 0x1e8c01b87a50e1a 0xc401c803d0e5e 0x114c27c80a70002)) (q (w 0x83c5eb40318082 0xc40538009024a 0xd7c03a86cc8073 0x1fdc01c88050fea) (w 0xf6018800d0ffe 0xf400480b104ed 0xa4379401d803a 0x244004817512da))) (q (q (w 0x50c014c37d0002 0x3400e86f10e06 0xe40118738803b 0xc400687490e86) (w 0x762011c73706fa 0xfc0038739169a 0x2439b80010162 0x1d0c3a480230e76)) (q (w 0x1e92011c031001a 0x241be80630076 0x17341c089268073 0x180c32d88610d8a) (w 0xdc3868a610f4a 0x1ebc26f80390f4e 0xde60487a30f6a 0x340538023003a))))) (q (q (q (q (w 0x15c00480010062 0x1bd200ec0010062 0x41a687030052 0x169c0234023801a) (w 0xf5424d878b0b76 0x158c22f83e10032 0x200c40287f701d2 0x8c3fc875b0de2)) (q (w 0x257a00cc01d001a 0x214086853b04fe 0x10ec1ea849b0116 0x4c40187ff100a) (w 0xc400680190fd2 0xdc004801d0002 0x4018800d014e 0x6e44c840138012))) (q (q (w 0x158c008864d007e 0x4c39b87430e92 0x3600e8031001a 0x2a410789e50945) (w 0xd9a008c0c10012 0x9da009c009005e 0xa00cc009005e 0x5c32680751626)) (q (w 0xbc49f80a70ac6 0x3408d80010016 0x5a005c00909f2 0x24fc05386850006) (w 0x4c27c85630c9a 0x2408d8001005e 0x4aa005c00d0016 0x7a469340138012)))) (q (q (q (w 0x268a00ec3270042 0x14bc01381e9140e 0x169447b8669113e 0x1934329864f0c76) (w 0x47c06480d1003a 0x4449f801b0026 0x4e01680090236 0x281c3688083075d)) (q (w 0x208c3fb88070006 0x401680110026 0x46005800d0036 0x15a009c0090069) (w 0x4600580010022 0x1fdc0018ac10da1 0x24fa001c8110d0a 0x46c01a80030066))) (q (q (w 0x22f42b1864d001a 0x24000801b08c2 0x9da001c00b0022 0xc00c80090026) (w 0x1ec04d4003801a 0xe00280028017 0xffc30b8b2d0eb9 0x190444280e1069e)) (q (w 0x40400180010eae 0x363558009041e 0x2032008c0030012 0x1fd2009c7f50092) (w 0x20406a401982ee 0x2ba00dc00901e6 0x7600480930eaa 0x83c00e8ae90035)))))) (q (q (q (q (w 0x2427c8003024a 0xc47080d88037 0x2400d801d800e 0x1c24880d88037) (w 0xc00280090022 0x46000801b00ae 0x2400881050039 0x6e15680028023)) (q (w 0x4126800b1891 0x29c00d80430012 0x2e27c80090022 0x3941ff8331001d) (w 0x10c57481c3067e 0x29c0018005041e 0x2d3427c81250022 0x240058a070002))) (q (q (w 0x14006400b8036 0xa006c0030012 0x6c021400f8b46 0x34004800b0cea) (w 0x482005c0a70022 0x2c001824d0552 0x1c4126800e801b 0x24355800d01be)) (q (w 0x3e008801b0006 0x400880a7002d 0x94577881a802f 0x281c5a6801f0026) (w 0x13e4007802b002a 0x29c008800b0002 0x1bc0bc400f800a 0x62009c001015e)))) (q (q (q (w 0x1c009811f054a 0x3c00a80090002 0x1e00680110016 0xa940fa811f015d) (w 0x400387f714a2 0x44005800f002a 0x47c09a4007800a 0x169c0038b4d0316)) (q (w 0x6001800108be 0x1af439b837f1159 0x4400580010e76 0x414000c005000e) (w 0x16c1568070800f 0x18b400488b31162 0x400880031816 0x13e405f81108017))) (q (w 0x46c0088007127e 0x2c458811f140e 0x46c00b80010006 0x1400580070002) (w 0x4de8009019a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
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
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  intro h31 h55 h56 h59 h61 h80 h94 h95 h96 h103 h107 h108 h111 h123 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u92 := (R (R u96 (R (R (R Z1655 u80 80) u94 94) u95 95) 96) u128 128)
  have u88 := (R (R u96 (R (R (R Z1656 u80 80) u94 94) u95 95) 96) u128 128)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u84 := (R u92 (R u88 (R u82 Z1007 82) 88) 92)
  have u24 := (R u88 Z1182 88)
  have u28 := (R u92 Z1394 92)
  have good : Claims4 f s2574694 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4111 u103 103),(R u1 Z8 1),(R u1 Z8 1)⟩,Z1039,Z2330,Z3591⟩,⟨Z309,(R u18 Z1297 18),(R u34 (R u18 Z2557 18) 34),Z3831⟩,⟨Z550,(R u98 Z1742 98),(R u56 Z2871 56),Z3938⟩,⟨Z726,(R u56 Z2021 56),(R (R Z3229 u94 94) u128 128),Z4017⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4139,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1081 18),Z2359,Z3649⟩,⟨(R Z350 u103 103),(R (R Z1393 u95 95) u123 123),Z2623,Z3873⟩,⟨Z619,(R u34 Z1815 34),Z2948,Z3956⟩,⟨Z781,(R u107 Z2093 107),Z3328,Z4037⟩⟩,⟨⟨⟨Z185,Z4159,Z185,Z185⟩,(R (R Z1155 u31 31) u55 55),Z2379,Z3738⟩,⟨(R u65 Z437 65),(R (R Z1473 u31 31) u61 61),(R (R Z2699 u84 84) u120 120),Z3899⟩,⟨Z648,Z1887,Z2991,Z3975⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z2151 98),Z3439,Z4057⟩⟩,⟨⟨(R u65 Z237 65),Z1259,Z2459,Z3784⟩,⟨Z512,(R u34 (R u1 Z1666 1) 34),(R u56 Z2756 56),Z3918⟩,⟨Z668,(R u98 Z1943 98),(R (R Z3094 u28 28) u59 59),Z3998⟩,⟨Z935,Z2242,Z3517,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4125,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1051,Z2337,Z3598⟩,⟨Z316,(R u82 Z1323 82),(R u98 (R u82 Z2583 82) 98),Z3837⟩,⟨(R u107 Z556 107),(R Z1768 u43 43),(R u56 (R (R Z2881 u24 24) u55 55) 56),Z3942⟩,⟨(R Z747 u31 31),Z2052,(R u63 (R u56 Z3266 56) 63),(R Z4022 u103 103)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4143,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1094 18),Z2364,Z3680⟩,⟨(R u88 Z382 88),(R u96 (R u92 Z1432 92) 96),(R u119 Z2639 119),Z3879⟩,⟨Z628,(R u98 Z1837 98),(R (R Z2961 u123 123) u125 125),Z3961⟩,⟨Z788,(R u107 Z2106 107),Z3339,Z4042⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4166,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u96 (R u88 Z1210 88) 96),(R u63 Z2390 63),Z3749⟩,⟨(R u65 Z446 65),(R (R (R Z1496 u94 94) u95 95) u125 125),Z2719,Z3904⟩,⟨Z653,(R Z1901 u103 103),Z2997,Z3980⟩,⟨(R u18 (R Z900 u2 2) 18),(R u107 Z2211 107),Z3462,Z4062⟩⟩,⟨⟨(R Z273 u2 2),Z1267,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3801⟩,⟨Z518,(R u98 (R u65 Z1692 65) 98),(R u56 Z2768 56),Z3922⟩,⟨Z681,Z1962,(R (R (R Z3118 u108 108) u123 123) u128 128),Z4003⟩,⟨Z960,(R Z2297 u61 61),Z3538,Z4097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4130,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1063,Z2343,Z3632⟩,⟨Z320,Z1355,Z2597,Z3854⟩,⟨Z565,(R u107 Z1792 107),Z2920,Z3947⟩,⟨Z761,(R (R Z2061 u103 103) u120 120),(R u63 (R u56 Z3272 56) 63),Z4027⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4149,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u88 (R u82 Z1114 82) 88),Z2369,Z3686⟩,⟨Z406,Z1447,(R u56 Z2653 56),Z3883⟩,⟨Z633,Z1852,Z2966,Z3965⟩,⟨(R Z801 u32 32),(R u34 Z2119 34),Z3385,Z4047⟩⟩,⟨⟨(R u1 Z212 1),Z1235,(R u63 Z2402 63),Z3760⟩,⟨(R u65 Z452 65),Z1507,(R (R Z2726 u55 55) u61 61),Z3909⟩,⟨Z658,(R u34 Z1911 34),Z3013,Z3984⟩,⟨(R u82 Z912 82),(R (R (R u107 Z2220 107) u108 108) u123 123),Z3467,(R Z4080 u103 103)⟩⟩,⟨⟨Z293,Z1277,Z2511,Z3810⟩,⟨(R Z536 u43 43),(R u98 Z1730 98),Z2789,(R Z3928 u103 103)⟩,⟨Z706,(R Z1983 u55 55),(R Z3198 u61 61),Z4007⟩,⟨(R u18 Z974 18),Z2307,Z3543,Z4101⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4134,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1072,Z2354,Z3639⟩,⟨Z334,(R (R Z1367 u31 31) u59 59),(R (R Z2616 u55 55) u59 59),Z3863⟩,⟨(R Z590 u28 28),(R u34 Z1810 34),(R (R Z2935 u59 59) u61 61),Z3952⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),Z2083,Z3321,Z4032⟩⟩,⟨⟨⟨Z141,Z4153,Z141,Z141⟩,Z1141,Z2375,Z3706⟩,⟨(R u1 Z421 1),Z1464,(R u56 Z2665 56),Z3895⟩,⟨Z643,Z1872,Z2977,Z3971⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z2134 34),Z3424,Z4052⟩⟩,⟨⟨(R u65 Z226 65),Z1247,Z2450,Z3764⟩,⟨Z497,Z1519,(R u119 Z2739 119),Z3913⟩,⟨Z664,(R u98 Z1932 98),Z3071,Z3992⟩,⟨Z922,Z2236,Z3496,Z4086⟩⟩,⟨⟨Z305,Z1285,Z2537,Z3827⟩,⟨Z544,(R u98 Z1736 98),(R u127 (R u119 Z2843 119) 127),Z3933⟩,⟨(R (R Z721 u80 80) u94 94),(R u56 Z2014 56),(R (R Z3224 u125 125) u128 128),Z4013⟩,⟨Z1027,(R (R Z2325 u111 111) u125 125),Z3575,(R Z4106 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4112 u103 103),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1043,Z2331,Z3594⟩,⟨Z310,(R u18 Z1306 18),(R u34 (R u18 Z2560 18) 34),Z3832⟩,⟨(R u107 Z551 107),(R u98 (R Z1745 u66 66) 98),(R u56 Z2873 56),Z3939⟩,⟨Z729,(R u56 Z2025 56),(R u63 Z3235 63),Z4018⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4140,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1082 18),Z2361,Z3651⟩,⟨(R Z351 u103 103),(R u96 (R u92 Z1421 92) 96),(R u119 Z2626 119),Z3874⟩,⟨Z620,(R u98 Z1826 98),Z2958,Z3958⟩,⟨Z782,(R u107 Z2094 107),Z3333,(R Z4038 u103 103)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z4160,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,(R u119 (R u88 Z1159 88) 119),Z2380,Z3739⟩,⟨(R u65 Z440 65),Z1490,Z2700,Z3900⟩,⟨Z650,Z1888,Z2992,Z3976⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z2152 98),Z3445,Z4058⟩⟩,⟨⟨(R u65 Z238 65),Z1260,Z2460,Z3787⟩,⟨Z513,(R u34 (R u1 Z1668 1) 34),(R u56 Z2757 56),Z3919⟩,⟨Z669,(R u98 Z1944 98),(R (R Z3096 u28 28) u59 59),Z3999⟩,⟨Z937,Z2243,Z3524,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4126,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1057,Z2339,Z3603⟩,⟨Z317,(R u92 (R u82 Z1328 82) 92),(R u98 (R u82 Z2586 82) 98),Z3842⟩,⟨(R u107 Z557 107),(R Z1770 u43 43),(R u56 (R (R Z2883 u24 24) u55 55) 56),Z3943⟩,⟨(R Z748 u31 31),Z2055,(R u63 Z3267 63),Z4024⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4144,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u88 (R u82 Z1103 82) 88),Z2365,Z3682⟩,⟨Z386,(R u96 (R u92 Z1433 92) 96),(R Z2644 u123 123),Z3880⟩,⟨Z630,(R u98 Z1838 98),(R Z2963 u125 125),Z3962⟩,⟨Z790,Z2109,Z3341,Z4043⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4167,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u96 (R u88 Z1216 88) 96),(R u63 Z2392 63),Z3756⟩,⟨(R u65 Z447 65),(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R Z2721 u55 55) u61 61),Z3905⟩,⟨Z654,Z1905,Z2998,Z3981⟩,⟨(R u82 Z902 82),(R (R (R (R u107 Z2217 107) u108 108) u111 111) u123 123),Z3463,Z4063⟩⟩,⟨⟨Z275,Z1268,(R (R (R (R Z2486 u80 80) u108 108) u111 111) u128 128),Z3803⟩,⟨Z520,(R u98 (R u65 Z1694 65) 98),Z2778,Z3923⟩,⟨Z692,Z1971,Z3177,Z4004⟩,⟨Z963,(R Z2299 u61 61),Z3539,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4131,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1064,Z2344,Z3633⟩,⟨Z323,(R (R (R Z1363 u28 28) u31 31) u59 59),Z2598,Z3858⟩,⟨Z572,(R Z1795 u103 103),Z2922,Z3948⟩,⟨(R (R Z771 u80 80) u95 95),(R (R Z2062 u103 103) u120 120),Z3317,Z4028⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4150,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u88 (R u82 Z1115 82) 88),Z2370,Z3688⟩,⟨(R u1 Z411 1),Z1452,(R u56 Z2654 56),Z3884⟩,⟨Z634,Z1854,Z2968,Z3967⟩,⟨Z830,(R u34 Z2125 34),Z3399,Z4048⟩⟩,⟨⟨Z218,Z1236,Z2435,Z3761⟩,⟨(R Z483 u2 2),Z1508,(R u119 Z2727 119),Z3910⟩,⟨Z659,(R u34 Z1916 34),Z3015,Z3985⟩,⟨(R u82 Z914 82),(R (R (R (R u107 Z2221 107) u108 108) u111 111) u123 123),Z3469,Z4083⟩⟩,⟨⟨(R Z296 u66 66),Z1280,Z2512,Z3813⟩,⟨Z539,(R u98 Z1731 98),Z2799,Z3930⟩,⟨Z715,(R Z1984 u55 55),(R Z3199 u61 61),Z4008⟩,⟨(R u18 Z986 18),Z2309,Z3553,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4135,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1074,Z2356,Z3641⟩,⟨Z340,(R u92 Z1369 92),(R (R Z2619 u55 55) u59 59),Z3864⟩,⟨(R u92 Z594 92),(R u34 Z1811 34),(R (R Z2938 u59 59) u61 61),Z3953⟩,⟨(R (R Z776 u95 95) u111 111),(R Z2086 u43 43),Z3323,Z4033⟩⟩,⟨⟨⟨Z172,Z4155,Z172,Z172⟩,(R (R (R Z1151 u24 24) u31 31) u55 55),Z2376,Z3733⟩,⟨(R u1 Z423 1),(R (R Z1469 u31 31) u61 61),Z2681,Z3896⟩,⟨Z645,Z1874,Z2978,Z3972⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z2135 34),Z3432,(R Z4053 u103 103)⟩⟩,⟨⟨(R u65 Z231 65),Z1248,Z2453,Z3765⟩,⟨Z498,(R Z1526 u32 32),(R Z2751 u125 125),Z3915⟩,⟨Z665,(R u98 Z1936 98),Z3085,(R Z3993 u103 103)⟩,⟨Z924,Z2239,Z3498,Z4088⟩⟩,⟨⟨Z306,Z1286,Z2538,Z3828⟩,⟨(R u107 Z545 107),(R u98 Z1737 98),(R u127 (R u119 Z2847 119) 127),Z3934⟩,⟨(R (R Z723 u80 80) u94 94),Z2016,(R (R (R Z3225 u94 94) u125 125) u128 128),Z4014⟩,⟨Z1032,(R (R Z2326 u111 111) u125 125),Z3578,(R Z4107 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4113 u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1044,Z2332,Z3595⟩,⟨Z314,(R u92 (R u82 Z1316 82) 92),(R u34 (R u18 Z2561 18) 34),Z3833⟩,⟨(R u107 Z554 107),Z1746,(R u56 Z2876 56),Z3940⟩,⟨Z735,(R u56 Z2028 56),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4020⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4141,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1083 18),Z2362,Z3665⟩,⟨Z353,(R u96 (R u92 Z1426 92) 96),(R u119 Z2632 119),Z3875⟩,⟨Z621,(R u98 Z1828 98),(R (R Z2959 u123 123) u125 125),Z3959⟩,⟨Z784,(R u107 Z2102 107),Z3335,Z4040⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),Z4161,(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,(R u88 Z1161 88),Z2381,Z3741⟩,⟨(R u65 Z441 65),(R (R Z1494 u94 94) u95 95),Z2706,Z3901⟩,⟨Z651,Z1898,Z2994,Z3978⟩,⟨(R u18 Z890 18),(R u98 Z2160 98),Z3451,Z4059⟩⟩,⟨⟨(R u65 Z239 65),Z1262,(R (R (R Z2482 u108 108) u111 111) u128 128),Z3789⟩,⟨Z515,(R u34 (R u1 Z1669 1) 34),Z2762,Z3920⟩,⟨Z670,(R u98 Z1948 98),(R Z3097 u28 28),Z4000⟩,⟨Z940,Z2276,Z3525,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4127,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1058,Z2341,Z3613⟩,⟨Z318,(R u92 (R u82 Z1329 82) 92),(R u98 (R u82 Z2587 82) 98),Z3847⟩,⟨(R u107 Z558 107),(R u107 Z1780 107),(R u56 (R (R Z2884 u24 24) u55 55) 56),Z3944⟩,⟨(R Z749 u31 31),(R (R Z2058 u103 103) u120 120),(R u63 (R u56 Z3269 56) 63),Z4025⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4147,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1108 82),Z2367,Z3683⟩,⟨(R u88 Z389 88),(R u96 (R u92 Z1439 92) 96),Z2647,Z3881⟩,⟨Z631,(R u98 Z1841 98),(R (R Z2964 u123 123) u125 125),Z3963⟩,⟨Z792,Z2115,Z3368,Z4044⟩⟩,⟨⟨(R u1 Z207 1),(R u96 (R u88 Z1222 88) 96),(R u63 Z2396 63),Z3758⟩,⟨(R u65 Z449 65),(R (R Z1499 u95 95) u125 125),(R (R Z2722 u55 55) u61 61),(R Z3906 u103 103)⟩,⟨Z656,(R u34 Z1906 34),Z3003,Z3982⟩,⟨(R u82 Z903 82),(R (R (R u107 Z2218 107) u108 108) u111 111),Z3464,Z4064⟩⟩,⟨⟨Z281,Z1273,Z2488,Z3806⟩,⟨Z524,(R u98 (R u65 Z1695 65) 98),Z2787,Z3924⟩,⟨Z695,(R Z1979 u55 55),Z3194,Z4005⟩,⟨(R Z964 u84 84),(R Z2300 u61 61),Z3540,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4132,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1069,Z2345,Z3635⟩,⟨Z328,(R (R (R Z1364 u28 28) u31 31) u59 59),Z2604,Z3860⟩,⟨Z574,Z1799,(R (R Z2933 u59 59) u61 61),(R Z3949 u103 103)⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),Z2064,Z3318,Z4029⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4151,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1121 82),Z2371,Z3697⟩,⟨(R u1 Z414 1),Z1453,Z2656,Z3885⟩,⟨Z637,Z1866,Z2969,Z3968⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z2128 34),Z3412,Z4049⟩⟩,⟨⟨(R u65 Z221 65),Z1239,Z2446,Z3762⟩,⟨(R Z484 u2 2),Z1509,(R u119 Z2730 119),Z3911⟩,⟨Z660,(R u34 Z1917 34),Z3016,Z3986⟩,⟨(R (R u82 (R Z916 u66 66) 82) u84 84),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3488,Z4084⟩⟩,⟨⟨Z300,Z1282,Z2513,Z3823⟩,⟨(R u107 Z542 107),(R u98 Z1732 98),(R Z2802 u120 120),Z3931⟩,⟨(R (R Z718 u80 80) u94 94),Z2011,(R Z3200 u61 61),Z4011⟩,⟨Z1023,(R (R Z2323 u111 111) u125 125),Z3560,(R Z4104 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4136,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1075,Z2357,Z3642⟩,⟨Z343,(R u92 Z1370 92),(R (R Z2620 u55 55) u59 59),Z3866⟩,⟨(R (R Z613 u80 80) u108 108),(R u34 Z1812 34),Z2946,Z3954⟩,⟨Z778,(R Z2088 u43 43),Z3325,Z4034⟩⟩,⟨⟨⟨Z174,Z4156,Z174,Z174⟩,(R (R (R Z1153 u24 24) u31 31) u55 55),Z2377,Z3735⟩,⟨(R u1 Z424 1),(R (R Z1470 u31 31) u61 61),(R (R Z2695 u84 84) u120 120),Z3897⟩,⟨Z646,Z1877,Z2989,Z3973⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z2137 34),Z3434,Z4055⟩⟩,⟨⟨(R u65 Z232 65),Z1251,Z2456,Z3773⟩,⟨(R Z509 u66 66),Z1659,Z2753,Z3916⟩,⟨Z666,(R u98 Z1937 98),(R Z3092 u59 59),(R Z3994 u103 103)⟩,⟨Z926,Z2240,Z3500,Z4089⟩⟩,⟨⟨Z307,Z1288,Z2539,Z3829⟩,⟨(R u107 Z547 107),(R u98 Z1739 98),(R u127 (R u119 Z2850 119) 127),Z3935⟩,⟨Z724,(R u56 Z2019 56),(R (R (R Z3226 u94 94) u125 125) u128 128),Z4015⟩,⟨Z1037,(R (R Z2328 u111 111) u125 125),Z3579,(R Z4108 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4124,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1046,Z2333,Z3596⟩,⟨Z315,(R u82 Z1322 82),(R u98 (R u82 Z2577 82) 98),Z3835⟩,⟨Z555,Z1765,(R u56 (R Z2880 u55 55) 56),Z3941⟩,⟨(R Z745 u31 31),(R u56 Z2031 56),(R u63 Z3265 63),Z4021⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4142,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z1093 18),Z2363,Z3670⟩,⟨(R Z378 u24 24),(R u96 (R u92 Z1427 92) 96),(R u119 Z2633 119),Z3876⟩,⟨Z622,(R u98 Z1829 98),(R (R Z2960 u123 123) u125 125),Z3960⟩,⟨Z786,(R u107 Z2103 107),Z3337,Z4041⟩⟩,⟨⟨⟨Z194,Z4165,Z194,Z194⟩,(R u119 (R u88 Z1165 88) 119),(R u63 Z2385 63),Z3745⟩,⟨(R u65 Z443 65),(R (R (R Z1495 u94 94) u95 95) u125 125),Z2710,Z3902⟩,⟨Z652,(R Z1900 u103 103),Z2995,Z3979⟩,⟨(R u18 Z891 18),(R u98 Z2161 98),Z3460,Z4060⟩⟩,⟨⟨Z244,Z1265,(R (R (R (R Z2484 u80 80) u108 108) u111 111) u128 128),Z3791⟩,⟨Z517,(R u98 (R u65 Z1689 65) 98),(R u56 Z2767 56),Z3921⟩,⟨Z671,(R u98 Z1949 98),(R u92 Z3112 92),Z4002⟩,⟨Z941,Z2285,Z3536,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4128,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1059,Z2342,Z3620⟩,⟨Z319,Z1341,Z2594,Z3848⟩,⟨Z559,(R u107 Z1781 107),Z2912,Z3945⟩,⟨(R Z750 u31 31),(R (R Z2060 u103 103) u120 120),(R u63 Z3270 63),Z4026⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4148,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1109 82),Z2368,Z3684⟩,⟨(R Z401 u80 80),(R u92 (R Z1444 u84 84) 92),(R u56 Z2652 56),Z3882⟩,⟨Z632,(R Z1850 u108 108),Z2965,Z3964⟩,⟨Z795,Z2117,Z3380,Z4045⟩⟩,⟨⟨(R u1 Z211 1),(R (R u88 (R Z1231 u84 84) 88) u120 120),(R u63 Z2398 63),Z3759⟩,⟨(R u65 Z450 65),Z1506,(R (R Z2724 u55 55) u61 61),Z3908⟩,⟨Z657,(R u34 Z1910 34),Z3004,Z3983⟩,⟨(R u82 Z910 82),(R (R (R (R u107 Z2219 107) u108 108) u111 111) u123 123),Z3465,(R Z4079 u103 103)⟩⟩,⟨⟨Z287,Z1274,Z2499,Z3809⟩,⟨Z529,(R u34 (R Z1729 u2 2) 34),Z2788,Z3927⟩,⟨Z704,(R Z1982 u55 55),Z3196,Z4006⟩,⟨(R Z966 u84 84),(R Z2302 u61 61),Z3542,Z4100⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4133,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1070,Z2349,Z3637⟩,⟨Z331,(R (R (R Z1366 u28 28) u31 31) u59 59),(R (R Z2615 u55 55) u59 59),Z3861⟩,⟨(R Z588 u28 28),(R u34 Z1801 34),(R (R Z2934 u59 59) u61 61),Z3951⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),Z2070,Z3319,Z4031⟩⟩,⟨⟨⟨Z139,Z4152,Z139,Z139⟩,Z1129,Z2374,Z3703⟩,⟨(R u1 Z420 1),Z1455,(R u56 Z2664 56),Z3886⟩,⟨Z639,Z1867,Z2971,(R Z3969 u103 103)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z2131 34),Z3417,Z4051⟩⟩,⟨⟨(R u65 Z225 65),Z1242,Z2448,Z3763⟩,⟨Z486,Z1510,(R u119 Z2738 119),Z3912⟩,⟨Z663,(R u34 Z1922 34),Z3017,Z3990⟩,⟨Z917,Z2235,Z3495,Z4085⟩⟩,⟨⟨Z303,Z1283,Z2525,Z3826⟩,⟨Z543,(R u98 Z1735 98),(R Z2805 u120 120),Z3932⟩,⟨(R (R Z720 u80 80) u94 94),Z2013,(R Z3201 u61 61),Z4012⟩,⟨Z1025,(R Z2324 u111 111),Z3574,(R Z4105 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4138,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1076,Z2358,Z3644⟩,⟨(R Z349 u103 103),(R u92 Z1375 92),(R u119 Z2621 119),Z3868⟩,⟨Z618,(R u34 Z1813 34),Z2947,Z3955⟩,⟨Z779,(R u107 Z2091 107),Z3327,Z4036⟩⟩,⟨⟨⟨Z176,Z4157,Z176,Z176⟩,(R (R (R Z1154 u24 24) u31 31) u55 55),Z2378,Z3737⟩,⟨(R u1 Z426 1),(R (R Z1471 u31 31) u61 61),(R (R Z2696 u84 84) u120 120),Z3898⟩,⟨Z647,Z1886,Z2990,Z3974⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z2148 98),Z3437,Z4056⟩⟩,⟨⟨(R u65 Z233 65),Z1254,Z2458,Z3774⟩,⟨(R Z510 u66 66),(R u34 (R u1 Z1663 1) 34),(R u56 Z2755 56),Z3917⟩,⟨Z667,(R u98 Z1942 98),(R (R Z3093 u28 28) u59 59),Z3997⟩,⟨Z934,Z2241,Z3506,Z4090⟩⟩,⟨⟨Z308,(R u18 Z1293 18),(R u34 (R u18 Z2551 18) 34),Z3830⟩,⟨(R u107 Z548 107),(R u98 Z1740 98),(R (R u119 (R Z2855 u103 103) 119) u120 120),Z3937⟩,⟨Z725,Z2020,(R (R (R Z3227 u94 94) u125 125) u128 128),Z4016⟩,⟨Z1038,Z2329,Z3589,(R Z4109 u103 103)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
