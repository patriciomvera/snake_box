import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2574694 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 11677491246) (lf 90119) (lf 90119)) (lf 1384611) (lf 13758980237) (lf 13872528070710125068344)) (node (node (lf 1171471) (lf 138552290541646) (lf 1171471) (lf 1171471)) (lf 1450157) (lf 16443416787) (lf 3309863)) (node (lf 954862087250813074) (lf 1396146124410372118) (lf 9298167940976811344028) (lf 3482023)) (node (lf 120407060603027) (lf 11953940565911115726914) (lf 1049465172316979368) (lf 86871887822876))) (node (node (node (lf 4764852231) (lf 119858981978166) (lf 4764852231) (lf 4764852231)) (lf 56628540137479) (lf 13893198023) (lf 1056863)) (node (node (lf 113809185431687) (lf 15435874405) (lf 113809185431687) (lf 113809185431687)) (lf 3288719405) (lf 53332287234073) (lf 3391803)) (node (lf 10268893319) (lf 101717107974297) (lf 106390194929471084095471648) (lf 3391869)) (node (lf 8043618172539877081226) (lf 12027736542807803314182) (lf 1892527) (lf 136349911810076))) (node (node (node (lf 84122371432583) (lf 126456320278586) (lf 84122371432583) (lf 84122371432583)) (lf 3825606697) (lf 123709085573321) (lf 3350935)) (node (node (lf 97316511015049) (lf 16913350780) (lf 97316511015049) (lf 97316511015049)) (lf 63225878437907) (lf 120960977551514) (lf 3342667)) (node (lf 48932092846089) (lf 172627285393434) (lf 958565) (lf 100065222246416)) (node (lf 10551681742394114621454) (lf 14027399367) (lf 134706483716307) (lf 133051511095326))) (node (node (node (lf 9597722763) (lf 1916995) (lf 9597722763) (lf 9597722763)) (lf 102815948431499) (lf 14295916691) (lf 3490073)) (node (lf 3422773267) (lf 7852204085) (lf 139103322218715) (lf 3490145)) (node (lf 50029859676187) (lf 1417373) (lf 15638257831) (lf 10939990040)) (node (lf 53328528793617) (lf 129207314800843) (lf 112434676543674628493180980) (lf 15033720928)))) (node (node (node (node (lf 1335431) (lf 123156980039726) (lf 1335431) (lf 1335431)) (lf 1482921) (lf 15906611405) (lf 16712106168)) (node (node (lf 43432789811215) (lf 126458467762266) (lf 43432789811215) (lf 43432789811215)) (lf 26941189349415) (lf 16443416725) (lf 3457327)) (node (lf 30238247673875) (lf 101167352135846) (lf 6510338139) (lf 3391859)) (node (lf 102815008776339) (lf 1679561) (lf 1941613) (lf 100066027552796))) (node (node (node (lf 10134560903) (lf 126456051843126) (lf 10134560903) (lf 10134560903)) (lf 100617059377319) (lf 1712209) (lf 8658067553)) (node (node (lf 113810124955787) (lf 16241279077) (lf 113810124955787) (lf 113810124955787)) (lf 3288670225) (lf 1794139) (lf 3522875)) (node (lf 12282159251) (lf 16711622839) (lf 15101296848) (lf 3383707)) (node (lf 10478164982626875818004) (lf 15503843527) (lf 8657903665) (lf 95668115193886))) (node (node (node (lf 110511187435657) (lf 138550948364346) (lf 110511187435657) (lf 110511187435657)) (lf 11342766217) (lf 123709085524113) (lf 3514795)) (node (lf 114910844559497) (lf 102816485367955) (lf 53332555817037) (lf 3490127)) (node (lf 101715094462613) (lf 12550824091) (lf 2007269) (lf 113259361976336)) (node (lf 10551960965571011592206) (lf 14027399305) (lf 134156727894226) (lf 11678277678))) (node (node (node (lf 11476787339) (lf 16643981379) (lf 11476787339) (lf 11476787339)) (lf 129205167055019) (lf 16309182611) (lf 3408159)) (node (lf 12013707411) (lf 12148170901) (lf 139103053766861) (lf 3309923)) (node (lf 50029859659795) (lf 1135009372759752860) (lf 15503777959) (lf 10201096216)) (node (lf 53328528744465) (lf 8634004080183119200394) (lf 136905641320629) (lf 15435874339)))) (node (node (node (node (lf 1597579) (lf 15704899630) (lf 1597579) (lf 1597579)) (lf 1876149) (lf 44535523106831) (lf 68727329366109)) (node (node (lf 43433863536651) (lf 138553095848026) (lf 43433863536651) (lf 43433863536651)) (lf 1360113478899384334) (lf 1720470) (lf 3309875)) (node (lf 30238650327059) (lf 1515577) (lf 6376087583) (lf 3252619)) (node (lf 120409073901723) (lf 1876173) (lf 139104127639757) (lf 113260167282716))) (node (node (node (lf 13355835527) (lf 138550679928886) (lf 13355835527) (lf 13355835527)) (lf 127005875298439) (lf 6510223439) (lf 3162371)) (node (node (lf 7600770206283894702214) (lf 16912449637) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 11879686289) (lf 12765570287955625000986) (lf 3195205)) (node (lf 12282159239) (lf 12416524441) (lf 13060808269526108487714) (lf 3506559)) (node (lf 10537361549) (lf 1646665) (lf 1657395038864932912) (lf 13087522846))) (node (node (node (lf 900812294652502150) (lf 14631329882) (lf 900812294652502150) (lf 900812294652502150)) (lf 15637815465) (lf 1008921229187940496) (lf 3178761)) (node (lf 936845489248256140) (lf 133603213598867) (lf 68725987057749) (lf 3211609)) (node (lf 101165338640532) (lf 1532085) (lf 56631493189671) (lf 126453501706256)) (node (lf 10671571086) (lf 50033081294923) (lf 1099011914909499570) (lf 12483584058))) (node (node (node (lf 13624500363) (lf 119860592590926) (lf 13624500363) (lf 13624500363)) (lf 8633859947400709554314) (lf 5973385299) (lf 3522847)) (node (lf 12013756563) (lf 16443187381) (lf 123709890928797) (lf 3457383)) (node (lf 50031738707987) (lf 614467) (lf 7047274569) (lf 123155503644696)) (node (lf 417827) (lf 6241755211) (lf 136905641074869) (lf 16241279011)))) (node (node (node (node (lf 1105927) (lf 102266795671606) (lf 1105927) (lf 1105927)) (lf 56628003282983) (lf 12322848423038629232654) (lf 1711438235534458972)) (node (node (lf 43433863667727) (lf 15705309280) (lf 43433863667727) (lf 43433863667727)) (lf 11745452175) (lf 66526963769429) (lf 3473719)) (node (lf 87421443301511) (lf 66524279136297) (lf 53332555800609) (lf 3539321)) (node (lf 8043492070650799079562) (lf 56630151028807) (lf 1925351) (lf 15369207836))) (node (node (node (lf 1122313) (lf 119859250413626) (lf 1122313) (lf 1122313)) (lf 1384489) (lf 6510223433) (lf 3227907)) (node (node (lf 7600842271574514024582) (lf 136354877866086) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 32439284441139) (lf 120410684874907) (lf 3211591)) (node (lf 48930482233367) (lf 9150418326558640242840) (lf 8929278099347788546210) (lf 86871082516496)) (node (lf 990878240020267148) (lf 5436416009) (lf 1666395641519816786) (lf 10604027934))) (node (node (node (lf 1812062219) (lf 1597541) (lf 1812062219) (lf 1812062219)) (lf 32438747504683) (lf 12470404363979179180050) (lf 3522833)) (node (lf 1543675923) (lf 8929061900174174208146) (lf 68725987057693) (lf 3539291)) (node (lf 1269787) (lf 12550774941) (lf 1612345298024710182) (lf 138548129792016)) (node (lf 18144022470673) (lf 120410416455883) (lf 66528306159701) (lf 13825761358))) (node (node (node (lf 86321394720907) (lf 126457662455886) (lf 86321394720907) (lf 86321394720907)) (lf 7315234859) (lf 7852499029) (lf 3309861)) (node (lf 29139004497941) (lf 30239992635415) (lf 139103053717661) (lf 3309933)) (node (lf 87421711769739) (lf 1663171) (lf 136904835915945) (lf 15704719384)) (node (lf 1466531) (lf 5436448781) (lf 2039929) (lf 16912449571))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 13087653934) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1417379) (lf 14832771277) (lf 13872528070709319761976)) (node (node (lf 25839664226311) (lf 123159932829786) (lf 25839664226311) (lf 25839664226311)) (lf 1417357) (lf 14295916693) (lf 3309867)) (node (lf 954862087519248530) (lf 101717107957911) (lf 9298167940976811278492) (lf 3506545)) (node (lf 102814874558603) (lf 1646787) (lf 15772442827) (lf 10469269532))) (node (node (node (lf 4765048839) (lf 123157516910646) (lf 4765048839) (lf 4765048839)) (lf 88858040197222780681601030) (lf 13893197967) (lf 25636634718)) (node (node (lf 96217938927759) (lf 15436914790) (lf 96217938927759) (lf 96217938927759)) (lf 26941189333009) (lf 66526963769369) (lf 3440955)) (node (lf 12282175639) (lf 136901614297269) (lf 106390194929471083827036192) (lf 3416479)) (node (lf 1286173) (lf 13893181639) (lf 1695919) (lf 138548935098396))) (node (node (node (lf 92918464454791) (lf 15704997946) (lf 92918464454791) (lf 92918464454791)) (lf 7046897705) (lf 114912858284177) (lf 3416479)) (node (node (lf 114908697059465) (lf 136355683172466) (lf 114908697059465) (lf 114908697059465)) (lf 92487031319405306755432466) (lf 120410617757850) (lf 3359055)) (node (lf 84628054252200188107210772) (lf 172627285327898) (lf 1876195) (lf 102264245534736)) (node (lf 10551960966121102983190) (lf 15638012103) (lf 134706483716275) (lf 136350046027806))) (node (node (node (lf 10403029131) (lf 1917123) (lf 10403029131) (lf 10403029131)) (lf 129205167038635) (lf 133605361361107) (lf 3244315)) (node (lf 5570453523) (lf 11363716797751741530132) (lf 123709890977949) (lf 3514795)) (node (lf 32437539397643) (lf 2072749) (lf 128108608413863) (lf 95667712540696)) (node (lf 18143888220177) (lf 120410416439435) (lf 112434676557187076642734132) (lf 1876003)))) (node (node (node (node (lf 1597575) (lf 11677769774) (lf 1597575) (lf 1597575)) (lf 1876137) (lf 14832738445) (lf 16712007864)) (node (node (lf 43433863553039) (lf 15705260122) (lf 43433863553039) (lf 43433863553039)) (lf 25841409253391) (lf 14161600663) (lf 3506479)) (node (lf 17044108140551) (lf 101167352135830) (lf 6510338127) (lf 3424627)) (node (lf 120407194820755) (lf 1745097) (lf 8389501005) (lf 102265050841116))) (node (node (node (lf 13355786375) (lf 15704965174) (lf 13355786375) (lf 13355786375)) (lf 100616656707719) (lf 53331750412365) (lf 1056889)) (node (node (lf 96217938911367) (lf 16242221170) (lf 96217938911367) (lf 96217938911367)) (lf 11879702701) (lf 51133398278171) (lf 3350935)) (node (lf 100615985488007) (lf 12416622745) (lf 1843408) (lf 3408255)) (node (lf 10478164982626875817996) (lf 13893165191) (lf 7047094321) (lf 100066161770526))) (node (node (node (lf 110512261177481) (lf 13825065027) (lf 110512261177481) (lf 110512261177481)) (lf 15637749927) (lf 941365585509941392) (lf 3547567)) (node (lf 792713258540826760) (lf 102816619585683) (lf 68725987057755) (lf 3539279)) (node (lf 101715094462601) (lf 12550758555) (lf 1892455) (lf 119856431841296)) (node (lf 87421577519247) (lf 15638012041) (lf 134156727894194) (lf 12214255651))) (node (node (node (lf 13624270987) (lf 16644595832) (lf 13624270987) (lf 13624270987)) (lf 129205167022219) (lf 133605361344659) (lf 3440927)) (node (lf 10403111059) (lf 16443154611) (lf 121510733389981) (lf 3342691)) (node (lf 32437673615371) (lf 1515697) (lf 1044962122311188646) (lf 13087473688)) (node (lf 1335331) (lf 8634058123378647646346) (lf 139104664576213) (lf 15436374118)))) (node (node (node (node (lf 1335443) (lf 133052584837166) (lf 1335443) (lf 1335443)) (lf 1026919682631073954) (lf 12322848423588720623686) (lf 14020102025498824900700)) (node (node (lf 25840603750407) (lf 15033213024) (lf 25840603750407) (lf 25840603750407)) (lf 1360112928808026126) (lf 14094483606) (lf 3391797)) (node (lf 30238650327047) (lf 31339772813337) (lf 6375989279) (lf 3375481)) (node (lf 120409073868947) (lf 1876181) (lf 130307900154029) (lf 119857237147676))) (node (node (node (lf 11208417415) (lf 12482797626) (lf 11208417415) (lf 11208417415)) (lf 6715398561535624495238) (lf 53331750412305) (lf 3187075)) (node (node (lf 7600842263877932630150) (lf 16913309820) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 11879653521) (lf 12765570287955624935450) (lf 3227973)) (node (lf 6715326495144419672198) (lf 16711622825) (lf 133606435250403) (lf 3539327)) (node (lf 14832345243) (lf 5973286983) (lf 1657395038596497456) (lf 113260301500446))) (node (node (node (lf 1138699) (lf 15033172035) (lf 1138699) (lf 1138699)) (lf 12416524425) (lf 1728595) (lf 3178765)) (node (lf 936845489248256136) (lf 6863008549520194945170) (lf 53332555767837) (lf 3359067)) (node (lf 828746454143238280) (lf 1532077) (lf 1612345848116297798) (lf 15704653840)) (node (lf 10671538318) (lf 50033081278475) (lf 133605831098546) (lf 1597475))) (node (node (node (lf 7453250302387237781643) (lf 123159127523406) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 8633913990596238000266) (lf 6241820755) (lf 3178789)) (node (lf 14161240211) (lf 1482901) (lf 139103322218701) (lf 3506535)) (node (lf 50031738707979) (lf 680003) (lf 8121032777) (lf 10201374744)) (node (lf 811043) (lf 7315497035) (lf 9298276040563618513076) (lf 16241680498)))) (node (node (node (node (lf 2617319431) (lf 12214362166) (lf 2617319431) (lf 2617319431)) (lf 56628540153895) (lf 14027448523) (lf 16980549853)) (node (node (lf 87420906365067) (lf 133055940280416) (lf 87420906365067) (lf 87420906365067)) (lf 792729753094504590) (lf 53332287332377) (lf 3506487)) (node (lf 100615985504407) (lf 66524279136281) (lf 53332287299617) (lf 3187075)) (node (lf 8043618172539944263826) (lf 56629748359175) (lf 1925327) (lf 126454307012636))) (node (node (node (lf 13745036271623) (lf 123157785346106) (lf 13745036271623) (lf 13745036271623)) (lf 3288670247) (lf 6510223377) (lf 3285391)) (node (node (lf 1187857) (lf 138553901154406) (lf 1187857) (lf 1187857)) (lf 32439284424723) (lf 120960977617098) (lf 3342663)) (node (lf 31337759301641) (lf 1531963) (lf 827491) (lf 9663963152)) (node (lf 1302559) (lf 7047159881) (lf 1666395641519816754) (lf 15369224222))) (node (node (node (lf 5033287691) (lf 1876163) (lf 5033287691) (lf 5033287691)) (lf 32438747488267) (lf 12470512450370236071954) (lf 3178773)) (node (lf 1812111379) (lf 1482805) (lf 68725718491165) (lf 3318163)) (node (lf 17044376608787) (lf 16980074669) (lf 15638257891) (lf 85772107743256)) (node (lf 53328528793629) (lf 113813212455051) (lf 66528306159669) (lf 14630469667))) (node (node (node (lf 95117487743115) (lf 15705161806) (lf 95117487743115) (lf 95117487743115)) (lf 7315267629) (lf 6241820693) (lf 3326245)) (node (lf 10182981059645553156114) (lf 1396146674501828646) (lf 139103053652125) (lf 3375473)) (node (lf 102815008792731) (lf 1728707) (lf 128108608430249) (lf 133051108442136)) (node (lf 1859747) (lf 7315628109) (lf 66528306077753) (lf 16912769148))))) (node (node (node (node (node (lf 1138823) (lf 113261375242286) (lf 1138823) (lf 1138823)) (lf 1482915) (lf 15906513101) (lf 16712106216)) (node (node (lf 43431850270727) (lf 14630559834) (lf 43431850270727) (lf 43431850270727)) (lf 1941677) (lf 16443482325) (lf 3359023)) (node (lf 1237015) (lf 101717107859607) (lf 9298154428528259072156) (lf 3539313)) (node (lf 120407060603019) (lf 1679555) (lf 15772442795) (lf 10940022812))) (node (node (node (lf 79187223900077411688054791) (lf 12214640694) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 88859811084653856798556166) (lf 13893165199) (lf 8658067577)) (node (node (lf 113810124972175) (lf 1917029) (lf 113810124972175) (lf 113810124972175)) (lf 3288719401) (lf 66526426767385) (lf 3473723)) (node (lf 100615985488019) (lf 12416639145) (lf 15101296848) (lf 3539325)) (node (lf 51129237069845) (lf 15503794375) (lf 128658297176238) (lf 10603487262))) (node (node (node (lf 92919001325703) (lf 133053390143546) (lf 92919001325703) (lf 92919001325703)) (lf 11879653543) (lf 123709085573265) (lf 3449251)) (node (node (lf 114910844559503) (lf 138554706460786) (lf 114910844559503) (lf 114910844559503)) (lf 102816619602099) (lf 1810525) (lf 3440975)) (node (lf 84628054252200188107210760) (lf 1414162721943142426) (lf 1908965) (lf 9664225296)) (node (lf 10551960966121102983182) (lf 13490512009) (lf 134706483585203) (lf 138549069316126))) (node (node (node (lf 13624254603) (lf 16241279043) (lf 13624254603) (lf 13624254603)) (lf 129204227498123) (lf 16309248211) (lf 3490077)) (node (lf 10134659219) (lf 12416622771) (lf 139103053766869) (lf 3539297)) (node (lf 50031738724379) (lf 2072733) (lf 15504007367) (lf 100065759117336)) (node (lf 53328528777241) (lf 129207314768011) (lf 139104933028083) (lf 1335397)))) (node (node (node (node (lf 1204363) (lf 15369355310) (lf 1204363) (lf 1204363)) (lf 1482925) (lf 1695823) (lf 136905574121656)) (node (node (lf 25840603750411) (lf 133055537627226) (lf 25840603750411) (lf 25840603750411)) (lf 1360113478899417126) (lf 1720518) (lf 3522863)) (node (lf 30238650343447) (lf 101167352037526) (lf 6510338079) (lf 3309941)) (node (lf 102815008776331) (lf 1876169) (lf 8389500973) (lf 10469531676))) (node (node (node (lf 10134610055) (lf 133053121708086) (lf 10134610055) (lf 10134610055)) (lf 127005875314855) (lf 5436465229) (lf 8658034785)) (node (node (lf 113810124955783) (lf 16643981413) (lf 113810124955783) (lf 113810124955783)) (lf 11879702697) (lf 51133398212635) (lf 3547567)) (node (lf 10671546503) (lf 16711622837) (lf 1859683) (lf 3441023)) (node (lf 10537361557) (lf 15503777927) (lf 1657395038865129552) (lf 102265185058846))) (node (node (node (lf 110512261243017) (lf 13826023502) (lf 110512261243017) (lf 110512261243017)) (lf 12416589993) (lf 1008921229322190992) (lf 3383707)) (node (lf 936828446616682632) (lf 133603213631667) (lf 53332555816989) (lf 3162451)) (node (lf 828746454143238280) (lf 102816351084699) (lf 57731273482311) (lf 123154966773776)) (node (lf 87421510402190) (lf 1044949476249747592) (lf 134156727763122) (lf 12215148598))) (node (node (node (lf 11476885643) (lf 16912449603) (lf 11476885643) (lf 11476885643)) (lf 6862972516324592599178) (lf 8929206032956583854226) (lf 3473695)) (node (lf 12013723795) (lf 1515701) (lf 139103053766813) (lf 3359079)) (node (lf 50029859659787) (lf 1507504) (lf 1908841) (lf 113259898847256)) (node (lf 319523) (lf 1679437) (lf 139104933028053) (lf 1916963)))) (node (node (node (node (lf 1597587) (lf 136351119769646) (lf 1597587) (lf 1597587)) (lf 1368103) (lf 12322848423588720623630) (lf 1711438235534524524)) (node (node (lf 43432789794823) (lf 15369764960) (lf 43432789794823) (lf 43432789794823)) (lf 11879702699) (lf 1622166) (lf 3408183)) (node (lf 87421443301523) (lf 66524279136309) (lf 1843297) (lf 3424633)) (node (lf 120409073868939) (lf 1026937276964864194) (lf 1067481769849749676) (lf 123155772080156))) (node (node (node (lf 13355901063) (lf 13087752250) (lf 13355901063) (lf 13355901063)) (lf 8486285992611741450374) (lf 5436465169) (lf 3195139)) (node (node (lf 7600842271574581174410) (lf 15705358438) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 797232803100295312) (lf 12765570287405265141786) (lf 3293509)) (node (lf 1253401) (lf 16711622809) (lf 8634112179769926238370) (lf 83572547584016)) (node (lf 10537312397) (lf 5973352521) (lf 1990771) (lf 119857371365406))) (node (node (node (lf 1006739467) (lf 15033983072) (lf 1006739467) (lf 1006739467)) (lf 15637881001) (lf 63228026200147) (lf 3457297)) (node (lf 936845489248239752) (lf 8929061901273753084066) (lf 68725987057741) (lf 3391835)) (node (lf 101165338640520) (lf 1532061) (lf 1612345848116297766) (lf 133050571571216)) (node (lf 87421510402190) (lf 12175202411205714526218) (lf 2007157) (lf 1597603))) (node (node (node (lf 1155085) (lf 13825253454) (lf 1155085) (lf 1155085)) (lf 1417261) (lf 7852433491) (lf 3227941)) (node (lf 14161436819) (lf 2007221) (lf 123709890863261) (lf 3178861)) (node (lf 85232590957988797898440714) (lf 811075) (lf 8121032745) (lf 15369175064)) (node (lf 1368227) (lf 6241787981) (lf 9298262528114529304756) (lf 16643981347)))) (node (node (node (node (lf 1543626759) (lf 13087719478) (lf 1543626759) (lf 1543626759)) (lf 30239724199943) (lf 14027448519) (lf 16980484317)) (node (node (lf 113809185431691) (lf 136354475212896) (lf 113809185431691) (lf 113809185431691)) (lf 1450033) (lf 66526426865689) (lf 3522871)) (node (lf 10671562903) (lf 66524279021593) (lf 106390194929471084095537232) (lf 3219847)) (node (lf 8043618172539944263818) (lf 56630151012359) (lf 1925295) (lf 15704752156))) (node (node (node (lf 40134926082057) (lf 12483076154) (lf 40134926082057) (lf 40134926082057)) (lf 3825541159) (lf 123709085573325) (lf 3293443)) (node (node (lf 82209907429036952849072140) (lf 16242262130) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 63225878470707) (lf 990912328639266970) (lf 3162443)) (node (lf 48929945346057) (lf 32439015923739) (lf 860261) (lf 10939924496)) (node (lf 18144022454295) (lf 5973286921) (lf 1666395641519685682) (lf 126454441230366))) (node (node (node (lf 2885902347) (lf 15435874371) (lf 2885902347) (lf 2885902347)) (lf 10994520700901422022666) (lf 14698586323) (lf 3375385)) (node (lf 3422740499) (lf 3825639475) (lf 123709890978005) (lf 3375457)) (node (lf 17044376608779) (lf 1482909) (lf 128108608643271) (lf 86871619387416)) (node (lf 18144022437905) (lf 129207314784459) (lf 68727597867093) (lf 14631067738))) (node (node (node (lf 918828891648401546) (lf 133054732320846) (lf 918828891648401546) (lf 918828891648401546)) (lf 11879686315) (lf 7852433429) (lf 3162407)) (node (lf 99516339658901) (lf 1396146674501828630) (lf 9298167940976811344076) (lf 3441009)) (node (lf 120407194837147) (lf 1859779) (lf 136904835670185) (lf 136349643374616)) (node (lf 335907) (lf 14027432139) (lf 13872528070710125199448) (lf 100067235512366))))) (node (node (node (node (node (lf 1204359) (lf 119858445107246) (lf 1204359) (lf 1204359)) (lf 1417385) (lf 14027432077) (lf 136905574121656)) (node (node (lf 25840603766799) (lf 15369715802) (lf 25840603766799) (lf 25840603766799)) (lf 1433647) (lf 14832803989) (lf 3440943)) (node (lf 17044108140563) (lf 100617327796375) (lf 9298167940976408625308) (lf 3359091)) (node (lf 120409073885339) (lf 1745091) (lf 1062978719843958954) (lf 95667980976156))) (node (node (node (lf 9597689991) (lf 15369420854) (lf 9597689991) (lf 9597689991)) (lf 88859811120682653817520134) (lf 936862535504150670) (lf 1056893)) (node (node (lf 96217938911371) (lf 1917157) (lf 96217938911371) (lf 96217938911371)) (lf 3288719377) (lf 12691900403601361141784) (lf 3506491)) (node (lf 10671546515) (lf 12416639129) (lf 1843420) (lf 3359103)) (node (lf 51129237069837) (lf 13490512007) (lf 8657903697) (lf 10940039198))) (node (node (node (lf 92919001391241) (lf 136351925076026) (lf 92919001391241) (lf 92919001391241)) (lf 12416524455) (lf 123709085556881) (lf 3482023)) (node (node (lf 114910844559501) (lf 138555109113976) (lf 114910844559501) (lf 114910844559501)) (lf 133602945179827) (lf 53332555817045) (lf 3457359)) (node (lf 84122774184073) (lf 12550824107) (lf 1941733) (lf 13087408144)) (node (lf 10551960966121102950414) (lf 15638077641) (lf 133605898215603) (lf 11677319203))) (node (node (node (lf 10403045515) (lf 16241942642) (lf 10403045515) (lf 10403045515)) (lf 102816082649227) (lf 14698569875) (lf 3359007)) (node (lf 10403094675) (lf 1482931) (lf 121510733455517) (lf 3162467)) (node (lf 32437673615379) (lf 16979959965) (lf 15504007335) (lf 102264782405656)) (node (lf 53328528777233) (lf 8043708269824413548682) (lf 136905641320661) (lf 1876131)))) (node (node (node (node (lf 1335435) (lf 126455514972206) (lf 1335435) (lf 1335435)) (lf 1876141) (lf 44535523139599) (lf 2072701)) (node (node (lf 43432789794827) (lf 136354072559706) (lf 43432789794827) (lf 43432789794827)) (lf 1360113478899417102) (lf 14094483606) (lf 3277107)) (node (lf 30238247673863) (lf 100617260679318) (lf 6376087631) (lf 3342709)) (node (lf 120407194820747) (lf 1745101) (lf 13429788191944442740780) (lf 13087506460))) (node (node (node (lf 11208351879) (lf 136351656640566) (lf 11208351879) (lf 11208351879)) (lf 100617059360903) (lf 53331750412361) (lf 1056865)) (node (node (lf 113811198828687) (lf 16644874360) (lf 113811198828687) (lf 113811198828687)) (lf 11879702673) (lf 12765570287955625001034) (lf 3178821)) (node (lf 12282224791) (lf 136901614280857) (lf 13060754226330580041762) (lf 3473791)) (node (lf 121506572230805) (lf 8486430125394151096454) (lf 1657395038865129520) (lf 10603749406))) (node (node (node (lf 900812294115631238) (lf 14630469699) (lf 900812294115631238) (lf 900812294115631238)) (lf 11879653513) (lf 1008921229322158224) (lf 3490055)) (node (lf 7674638247921714299016) (lf 133602945163411) (lf 68725718605853) (lf 3342675)) (node (lf 84122707067016) (lf 102816283967642) (lf 57731273252903) (lf 15369109520)) (node (lf 10671571094) (lf 1663051) (lf 1099011914909499570) (lf 12482723875))) (node (node (node (lf 13624369291) (lf 16913031292) (lf 13624369291) (lf 13624369291)) (lf 8633913991695816810658) (lf 1744981) (lf 3490079)) (node (lf 14161207443) (lf 12416622741) (lf 139103322218709) (lf 3424615)) (node (lf 50031738740763) (lf 581699) (lf 8121032807) (lf 119856968712216)) (node (lf 352291) (lf 5436448843) (lf 139104933028021) (lf 1917091)))) (node (node (node (node (lf 873787397950750854) (lf 138550143057966) (lf 873787397950750854) (lf 873787397950750854)) (lf 30239724216359) (lf 12322848423588720590862) (lf 1711438235534524508)) (node (node (lf 43433863536647) (lf 126458870415456) (lf 43433863536647) (lf 43433863536647)) (lf 11879702695) (lf 14094483606) (lf 3424567)) (node (lf 10268893331) (lf 31339772715033) (lf 53332555800657) (lf 3449251)) (node (lf 6862900449933387776138) (lf 1630279) (lf 1135037413527748780) (lf 10469810204))) (node (node (node (lf 13356032135) (lf 113262180548666) (lf 13356032135) (lf 13356032135)) (lf 8486322021408760414342) (lf 6510223437) (lf 3219847)) (node (node (lf 7600842271574581174406) (lf 133056342933606) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 1466419) (lf 121510733439131) (lf 3342661)) (node (lf 31338296188951) (lf 136901614182553) (lf 8929260084949279064226) (lf 85771570872336)) (node (lf 14832345237) (lf 7047094345) (lf 64329148424243) (lf 123155906297886))) (node (node (node (lf 1812045835) (lf 1876035) (lf 1812045835) (lf 1812045835)) (lf 1400875) (lf 63228026183699) (lf 3490065)) (node (lf 1204243) (lf 8929043885775664726162) (lf 53332555702301) (lf 3490139)) (node (lf 101165338624136) (lf 2072763) (lf 1612345848116068390) (lf 136349106503696)) (node (lf 18144022470681) (lf 12175256454401242972170) (lf 68727597867123) (lf 13825064995))) (node (node (node (lf 9887797121270329483274) (lf 15369617486) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 3288703019) (lf 6241853525) (lf 3260709)) (node (lf 7748434236364146507923) (lf 1499191) (lf 139103322218653) (lf 3244397)) (node (lf 87421711769747) (lf 1630403) (lf 136904835915977) (lf 126454038577176)) (node (lf 1400995) (lf 7315529805) (lf 9298276040562678857908) (lf 16644333688)))) (node (node (node (node (lf 2617368583) (lf 113261912113206) (lf 2617368583) (lf 2617368583)) (lf 56628540203047) (lf 14027448463) (lf 139104597410012)) (node (node (lf 87420906365063) (lf 138553498501216) (lf 87420906365063) (lf 87420906365063)) (lf 26941189365777) (lf 66526963769417) (lf 3359035)) (node (lf 100615582834823) (lf 12416639157) (lf 106390194929471084095537184) (lf 3375485)) (node (lf 8043618171440365453450) (lf 12027628456416746422278) (lf 1892559) (lf 133051376877596))) (node (node (node (lf 9740205152083657170950) (lf 15369453626) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 2751782921) (lf 114912858316945) (lf 3326211)) (node (node (lf 82209907429036952849072136) (lf 16644915320) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 63225610002451) (lf 120960977617050) (lf 3244363)) (node (lf 48932092846103) (lf 172627285393450) (lf 893029) (lf 95667175669776)) (node (lf 17044242358287) (lf 7047028745) (lf 1666395090623021106) (lf 15704768542))) (node (node (node (lf 5033385995) (lf 15436636262) (lf 5033385995) (lf 5033385995)) (lf 102816082665643) (lf 16309199059) (lf 3424537)) (node (lf 5570224147) (lf 7852171315) (lf 123709890977997) (lf 3440993)) (node (lf 32437673631771) (lf 2072757) (lf 15638257863) (lf 10200834072)) (node (lf 53328528793625) (lf 120410282221707) (lf 68727597867061) (lf 15033172003))) (node (node (node (lf 918828892453707914) (lf 136353267253326) (lf 918828892453707914) (lf 918828892453707914)) (lf 1417387) (lf 14832804051) (lf 3211559)) (node (lf 117108525703317) (lf 1396146674501730326) (lf 8265136760400524181660) (lf 3457393)) (node (lf 102814874558611) (lf 630857) (lf 1117020816129425576) (lf 138548666662936)) (node (lf 10773348927599370633250) (lf 14832738507) (lf 13872528070710125199416) (lf 102266258800686))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2022464c4650919 0x163a465c74d054e 0x9ec2c748cd8a7e 0x104a467c5ad0b66) (w 0x233a468c4310a16 0xdd42a948cf8a7e 0x7cc2aa48d386de 0xe5c24648d583da)) (q (w 0x2366043828e91af 0x1a1a46dc7290ccd 0x237e37788dd8e2e 0x238644b856f1139) (w 0x22e444b84a30eed 0x239638b871491c7 0x1b7a342c7290d09 0x1c5629187150e2e))) (q (q (w 0x2102473c56f0bf9 0x1b72474c88902de 0x23b60e388eb91b6 0x23be32687270c45) (w 0x1c9a478c7290db9 0x23d636e88f38e52 0x23e629188f78c46 0x1d4234fc7290d3d)) (q (w 0x1b6c33c48fb8876 0x23f61c081ff0d6a 0xc2a47fc6470de1 0x23cc3894901848e) (w 0x12ea481c62311e7 0x1ca437d490588ca 0xe52484c727120f 0x174a485c43f0886)))) (q (q (q (w 0x192c338490d81e2 0x1acc38886f68ce3 0x195a2c7c3810b1e 0x87c14646578dc6) (w 0x243e34286fa8def 0x1924488c7310c45 0x1c0433649138cde 0x7a429149158d12)) (q (w 0x48424a49178876 0x246e0b781c49233 0x5a48ec0670981 0x75248fc1f905a2) (w 0xbc42fb4921825e 0x24961e084949247 0x1252376c9070dd9 0x4340e349278ad2))) (q (q (w 0xb94169492983be 0x24b62f285cc9257 0x129e31b86d1094d 0x74a31bc11d039d) (w 0x18dc3d446d1823a 0x24c61988156925f 0x205c499c0a7002d 0x1c7a49ac7fb10de)) (q (w 0xd943e2464d8c9a 0x24e637186e0926f 0xc02363c7010d8d 0xcd4306493b867a) (w 0x18362a28549115e 0x1a5a364c6e30d91 0x23ac290493d8c8a 0x6040c28016927f))))) (q (q (q (q (w 0x1b4e39486d29283 0x1c8c35049438dba 0x1f444a08838928b 0x1f7400b4941906a) (w 0x5fc0c187dd90a2 0x5a0bfc941030e 0x5a437c7fb10de 0x5a42ac7e110aa)) (q (w 0x5e44a0c8350fa2 0xa041b4494782ee 0x11041ca494986da 0x14ac27984ef1297) (w 0x137c4a5494d8a4e 0x1cb639686229297 0x13bc1ca46458c8a 0xf64260494f89e6))) (q (q (w 0x191c344495189d2 0x66a4aac29112a7 0xe520cdc19d001a 0x540cb419d887a) (w 0x1f9c00b49578022 0xdec25d4959872a 0xadc1a0495b86f2 0xbfc324869a92bb)) (q (w 0x152430f495f8cde 0x241c33349618a8e 0x19aa483c5b30ccf 0x1f3400b4963927a) (w 0x1c043974965903a 0x1a26311868912cf 0x192c34649698522 0xe524b5c2910d1b)))) (q (q (q (w 0x1c8c390496d89d2 0x1926324866e92df 0x84a4b8c5e50c11 0x2a40e849738496) (w 0x84a4bbc18d12eb 0x18ec34749798556 0xe0231dc6770586 0x1fec10946778d5e)) (q (w 0xd8c109468f9166 0x7fc320867a8ff7 0x19ee1f184c08c83 0x73a4bdc0a703a1) (w 0x25fe0c4897d822a 0x25ca4bcc2ad12f1 0x182430585490bd2 0x119c248497383ea))) (q (q (w 0x7d40fc830e9303 0x6340c487dc9307 0x29c0ea49858322 0xddc1bd8496930f) (w 0x6340c480169313 0x26364a286949317 0x172a4c7c3010682 0x49c49949918bca)) (q (w 0x73a499c1cf03a2 0x1ca436149938316 0x1b524cac6dd0d87 0x1b1c33649978e46) (w 0x22724cdc4171333 0x22724cec6290c4a 0x227a4cfc62b0c5e 0x1f863f088950ff6)))))) (q (q (q (q (q (w 0x1fee14888dd0d2d 0x182c17a82510425 0x1ac246ec2810c12 0xc22253c381094e) (w 0x40a4d0c1f503f2 0x268e1798487036e 0x25e414b82e70611 0x3944d142979342)) (q (w 0x26860d6810292f3 0x269640285130f51 0x155a4d3c3e30975 0x144c43f49a98ade) (w 0x1bb42d949ab8f86 0x1f2440180168ddb 0x26244c18016935b 0x121c0d781029307))) (q (q (w 0x1f6400b41af81ce 0x143444c47d9909a 0xba408149af8f7e 0x1e540b0888285d3) (w 0x150c2a485c89363 0xa4448a81c69367 0x11862308490936b 0x1cc211ac1f50469)) (q (w 0x71a337c66f0dc6 0x152430347319226 0x191c37f49b78a8a 0x227c26788828dff) (w 0x10142cb49b98f2a 0xe3c22844058a8e 0x83419c49bb8716 0x1c5c38549bd840e)))) (q (q (q (w 0x26fe05680168e17 0x2706410821f1111 0x270e1e6845d0729 0x193630b864d0e0d) (w 0x180a383c2ed06d1 0x49c00b49c58e26 0x143c44149c7825a 0x1c6c31849c990e6)) (q (w 0x7fc00186731397 0x273e2518600939b 0x1c224e8c5d70f85 0x27443e247098e46) (w 0x18cc318800293a3 0x18ce2eb85bc8c63 0x141a4e9c18b10a9 0x8241b449d588fe))) (q (q (w 0x142c43e49d7840e 0x142c40f49d99136 0x142c43849db9046 0xbfa4e4c9c90a12) (w 0x192c35449dd843e 0x1aa618d89ce8c97 0x14da4e7c21f0ab1 0x1c7a29bc1fb0a86)) (q (w 0x2b40e949df8d3e 0x191e323869893c3 0x63c4f1c12d10a9 0x243c14849e58316) (w 0x10ec15385b293cf 0x142c28687b293d3 0x21cc28987b693d7 0x93c0aa49eb93d6))))) (q (q (q (q (w 0x26364c682fa93db 0x27be411850d0f55 0x7424f8c2bd0b7d 0x27d603689f380d2) (w 0x1bc2272c4e512d9 0xaf41a046478c8e 0x215428587d892db 0x190c350834293ef)) (q (w 0x1a86325833e8c87 0x1f344ed80a9137d 0xdec26147cd903a 0x142c43c49bf86f2) (w 0x1c6c36649f9912e 0x1af24fdc6af0d9b 0x175c44046bd8e36 0x252e26e894a93fb))) (q (q (w 0x130a4ffc3a30929 0x1c5c3774a0188ca 0x240648082348ddf 0x1252501c4df0729) (w 0xf641ca4a05806e 0x28260c581d4940f 0xe52505c3ab092d 0xbc42fa4a0d88fe)) (q (w 0x280a178c6050c16 0x3cc0e74a0389ba 0x16f2508c491141f 0x193631082bd0c9a) (w 0x181430482550b01 0x2856128860a9427 0x10120cec4410339 0xddc2464a17850a)))) (q (q (q (w 0x286e12382349433 0x5a480c901061d 0xdb23b0c76b0ec2 0xdec50c4a1d853a) (w 0x67423f848c943f 0x14ac2938a21883a 0x1f6450f80170fce 0x1f9e09387dd0a1e)) (q (w 0x150c2a482d30b95 0x11fc1ca846d0422 0x109c2938441087a 0x10742464a238916) (w 0x262c5118a258a56 0x4bc05481d100de 0x288e008800f024e 0x289e43b850f110d))) (q (q (w 0xad4514c2ed06d9 0x332515c209041a 0x3441598a2d80a2 0x272c3574a2f8136) (w 0x222a357c3810006 0xebc2cc887b0a1e 0x44295848d0782 0xb4a4e5c7e71446)) (q (w 0x167429a4a3185ce 0xaec4e64a338b42 0x1bb42aa42bb8572 0x2224376c56f043e) (w 0x201c153888b0b32 0x28c42e5852d1466 0x28d628788210c42 0x28de30d82f50bed))))))) (q (q (q (q (q (q (w 0x84a51ac5f9146a 0x17a4199850506c2 0x3c302860b0bca 0x21fc287888e9473) (w 0x262c51885ca9477 0x1412499c9331466 0x1bb24c5c35706aa 0x166443d46ed8c42)) (q (w 0x201415386ed10f2 0x1d2a376c81f0e92 0x14b4376850f146a 0x24cc4c58a310b96) (w 0xf1c51c8a3b146e 0x100c23683950892 0x14ac293842908fe 0x445118a271396))) (q (q (w 0x4bc09387e7001e 0x124423f85268ddb 0x24ce4c483950fcf 0x149a100c201002d) (w 0x289c49989cb8806 0x1f62499c41f124a 0x14aa511c7dd0a1e 0x1bb637681d31266)) (q (w 0x1f42499c4b70a4d 0x1fdc2eb834f0c9a 0x21bc0fb81f90fe6 0xdb2326c01712ca) (w 0xda44de87d18502 0x1a451582d7069e 0x193400780a70136 0x1524178464d83a2)))) (q (q (q (w 0xf1c1ca4a278c0a 0x137c3268a270a8a 0x149c26284e309c2 0x73c097811d0a56) (w 0x119422e84671266 0x1936376837b08a6 0x112c499c09b03a1 0x49c1e08959031e)) (q (w 0x1244295848d144a 0x193450c84df09ba 0x1252326c5270dda 0x25660e986ed8062) (w 0x19363268a19825a 0x74a4e5c9cb0a55 0xd3a51ac1d101d6 0xf1c2954a39859a))) (q (q (w 0x14d62a185349477 0x12e105804b0729 0x28f643d850b1131 0x1406280838f0a05) (w 0x74a281c43b0a45 0x1b8c3814a3f8152 0x290623284908e07 0x13a627483dd0981)) (q (w 0x12fc521c4850b91 0x15f43024a4588c6 0x181412a8608948f 0x1ff4043874084ab) (w 0x18ee31d81fe9493 0x292e0e188eb0a3d 0x293626183ff097d 0x19a2527c2cd0ba5))))) (q (q (q (q (w 0x23cc3004a518e46 0x23ce2eb86018c46 0x1caa529c8f70a3d 0x188c2578a55932e) (w 0x295e28486290996 0xf4e1e883d30d5d 0x12fc25d806f07d1 0xbf44b181c694b3)) (q (w 0xac1e2805094b7 0x70a52fc25314bb 0x294436a4a6182de 0x5bc2598a610dab) (w 0x298e0af81c294a3 0x15bc25187150c05 0xe5422e83e68e2b 0x7643ad4a6586f2))) (q (q (w 0xea424b4a678e6a 0x12c44a1851e94d3 0x188c33781c49287 0x18fc35586c08cdf) (w 0x1b82535c00307aa 0x10e42d646e18e06 0x5f40e845718ae2 0xbf432286968e07)) (q (w 0x1a5e48981c28c8b 0x1e1a536c4310b59 0x77c0f287a902f2 0x28e61358a3894df) (w 0x147a538c42f0a45 0xacc1b64a738946 0x29de0ef876294eb 0x294a53cc72b0c45)))) (q (q (q (w 0x132c5294a7b89b2 0x1c84391872a94fb 0xe02309c6130c46 0x94c1b646b78d6e) (w 0x188c4b386f08e43 0x752378c56f0aa6 0x23c428e472b8152 0x192c39948f18e4e)) (q (w 0xd16311834512cf 0x166c53fc3af0919 0x1ab434e4a819006 0x123401a84908d3b) (w 0x2a0e04f873e806b 0xdb2540c0351501 0x16645404a858622 0x2a1e34e83009503))) (q (q (w 0x239a53fc03514fd 0xcc11a4a899206 0xe52545c3090616 0x24243114a8d88be) (w 0x2a3e19283089213 0x185a359c6b30701 0x179430f4a918baa 0x29de53b87a89527)) (q (w 0x1f2400b89c7022e 0x23741b649c79006 0x14840ef8763066a 0x188c39387290dba) (w 0x1c9e40687c90996 0x1ca61ee84df0975 0x12ca3e4c24b0b01 0x1ad41c048dd82de)))))) (q (q (q (q (q (w 0x2a5628886228d6b 0x17242e982eb0bed 0x2a6613d858e952f 0xe02478c8f10c45) (w 0x1b8c36b49fb93f6 0x2a6e0ca84c28daf 0x203a4b3c9670c45 0x259c1a046f18de2)) (q (w 0x2a76277861e92cf 0x148254fc61f102d 0x23d62658a9511ea 0x12c254ac8f70a41) (w 0x59452ac62314aa 0x2a8e1d4848c9543 0x14aa552c45f1501 0x200c55283950806))) (q (q (w 0x19c0e94aa5901a 0x2a942934aa7839e 0x117c4e58394954b 0x2aae04481c49553) (w 0x712556c397082d 0x1822557c0891336 0xdf429b4ab18652 0xba607482e88a6f)) (q (w 0xb6229ac1fb0a69 0x7d411942d983f2 0x17d62a485f48467 0xb5a29cc1fb0a71) (w 0xdec23642d783f2 0x9b60fb826c88db 0x9ca137c1f704dd 0x7dc138427383ee)))) (q (q (q (w 0xf9e1bc83e684e3 0xeba11bc1f5046d 0x15242f943af86ee 0xb560fc82d48be7) (w 0x248a169c1f905a5 0x15242fb49238a92 0xfae1bc83ea8bef 0xfa22cac5470b29)) (q (w 0x15142bf43e986f2 0x16062a285808aff 0x24aa2cbc5470b2d 0x7ec519492b83f2) (w 0x28de2428a369467 0x1782473c62b11cd 0xdbc1d045e18a82 0xf5e1b883d68743))) (q (q (w 0x9721eac37107a9 0x15042f1425d83de 0xb0e0f882c28bc7 0x1162111c1ed0445) (w 0xdcc22d445986e6 0x89e0f6822688b7 0xe7a112c1ed0449 0x7cc297439f86de)) (q (w 0x14c60f985308a5f 0x1182494c50d1251 0x18b43544ab3822e 0x1f363e689ee8d53) (w 0x245a4f7c51114c1 0x7e451849178c5e 0x140e31785029463 0x29aa530c4f10a4d))))) (q (q (q (q (w 0xdc41e94a6b86e2 0x29f62848a7c87a7 0x2aba4a1c5091285 0x143447a4aaf8a26) (w 0x1c56316871491eb 0xa55ac1dd13dd 0x18fc001463d8c7a 0x18d631a80028c7f)) (q (w 0x92001c6390005 0x19cc0ff40258c9e 0x193e33a81fe8c73 0xb8a0ffc67903fd) (w 0x1ac41c042e38d26 0x19ce39986228703 0xb8a311c72f0c45 0x1c5c32f42e38e46))) (q (q (w 0x195638086548cbf 0x1992330c6e30cc1 0x1b8c01246658dc6 0x19663568658804b) (w 0x19f233ac71b0dcd 0x1c7431a46798e36 0xe0638e83808c6b 0x193a001c7110005)) (q (w 0x1c44359464f8e22 0x18f636d863c8cfb 0x18fa349c6db0d69 0x7d400b463f8d56) (w 0x816102801683eb 0x5a0fdc1fb002d 0x7dc00b41eb83d6 0x7e60fc801683ef)))) (q (q (q (w 0x5a101c203002d 0x1e9c00b46ab8fca 0x1ac63f580168d5b 0x5a359c7f3002d) (w 0x1fdc00b46b58f0a 0x1b8e3f780168db7 0x84a00bc73d002d 0x3c10940098012)) (q (w 0x4e0098212801f 0x14ba109c7d50425 0xdd4298452f86ea 0x14be29d852e8a63) (w 0x14d2298c53b0a61 0x150c29c46e786fa 0x1c062a18a328a73 0x7ea388c549146d))) (q (q (w 0x1f4c0f541fb86fa 0x1aae42c86aa83d7 0x1ab2109c85b0425 0x217c35846ad8f62) (w 0x1ace43386b28d63 0x1b6a35ac78f0d69 0x218c37146db90d6 0x5e3a380168dc7)) (q (w 0x294214bc36b052d 0x18a453e47178a22 0x1c7631488f48e37 0x1242391c1650681) (w 0x14d42e4472f81da 0x149a29acaa51006 0x20341ca8535090a 0x20341ca845f1006)))))))) (q (q (q (q (q (q (q (w 0x7e229ac9cb1006 0x29e2399c00f0012 0x131430b473d932e 0x1c07789008f0b) (w 0x1f4e13f82708f4f 0x3407987d5869e 0x1a4631e86908fcb 0x174a3f5c47f1485)) (q (w 0x7123f7c5cb0902 0x5640e847f39332 0x159424647f78102 0x149c23f87eb10b3) (w 0x200c40683950a6a 0x165614285948a6b 0x10a4295485b953a 0x74403081b890bf))) (q (q (w 0x272c29a48f582f2 0x39417981008a6b 0x26b2080c1cf0372 0x266600780130012) (w 0x71a519c4530b99 0x1fcc20a4a378ce2 0x2cc003819e8fe7 0x290e0e981cf154e)) (q (w 0x1fce04484350fe5 0x1fca528c73d0965 0x61c3ff47f383ba 0x2a76122830894fb) (w 0x185a552c3ad092d 0xe7420b4ab792de 0x115c1e94085810a 0x2aee2cd88109573)))) (q (q (q (w 0x20341ca847f14fe 0x16644084abd9006 0x123255ecabd157f 0xccc4cc4ac18abe) (w 0x2a12561c80d065a 0x2adc53c4ac5853a 0x1c8c2db84b0956f 0x2af429345b78c2e)) (q (w 0x2b1e0828494957b 0x1be2564c5d50b71 0x27c0e946f98d26 0xdb414e80be9597) (w 0x26b2566c3110276 0x2b3e248803501d6 0x2b4625d84bf00de 0x4140e94ad388ba))) (q (q (w 0x16342c588fc95ab 0xdb414e85b291fb 0xad22fdc3110bf6 0x180a56bc36d0502) (w 0x17f437d87130bf6 0x62c4d645fb8e26 0x5640e14ad9831e 0x16562ca861e95b7)) (q (w 0x124256ec1590981 0x5942db4adf88a6 0xca430545b7899e 0x58426784b095c3) (w 0x17542eb8a9e95c7 0x2b964e58abc953f 0x185a3d3c0f50f4d 0xd4416b4ae78e3e))))) (q (q (q (q (w 0x2bae018849695d3 0xe82576c5d7156d 0xd943c34aef8d72 0x1474579c4cd15e3) (w 0x201421889111272 0x20344cc4af5900e 0x27ee4fd845a9333 0xe8257acaf5102d)) (q (w 0x2bcc4044af78042 0x23c621888f095f3 0x124257acaf51011 0x13ec1ca4afb823a) (w 0x76c57844fb89f2 0x56404081cc95fb 0x114c1cb84b1082e 0x1ea408e8afb092a))) (q (q (w 0x26620e6c51b15fa 0xd8c1af836d0662 0x10c42b785b3053a 0x24e40e685208a37) (w 0x29e448889970d92 0x1d8c4038431039b 0x205c40a88050946 0x201c4048af515e6)) (q (w 0x1ae457b4af5902e 0x145c1c084150826 0x9042ff4af7893e 0x2bb257fc5750b66) (w 0x103457a4b018996 0x205458084a90a2a 0x1234077846c95eb 0x2c0e1d28b01892a)))) (q (q (q (w 0x2c02582c5d70c2d 0x16644074b078786 0x1bfc40885ad0ade 0x203a584c4310c46) (w 0x204428dc5990a36 0x128c3b186230dfe 0x17fa585c815102e 0x7fc2ef8b0d862a)) (q (w 0x15542d9823b0446 0x203c378856f073a 0x239437787c71016 0x166431186ff0e5a) (w 0x1a4c33f86e90a62 0x2c242c6858b0702 0x127c400880b1022 0x10c440a8af50932))) (q (q (w 0xcac4cc42239616 0x47424a46f18662 0x88e11188f095eb 0x88c2658af3102d) (w 0x180c17085e08447 0x17ac22f85c895e7 0x2bce57985fc9613 0x2c2e1fa83f10825)) (q (w 0xb740ff858d0c29 0x1a4c374852f0b76 0x23cc57f85fd0ae6 0x1cb4472870b0bae) (w 0x188c37f8a7912de 0xd7c159899895ff 0x79c39f836306da 0x16e40718458961f)))))) (q (q (q (q (q (w 0xf9456740e38b76 0x26b22dcc4bb097e 0x12ec2608467030a 0x2c4e1ae800e9623) (w 0x2c561d68121092d 0x105c209805b07ad 0x2c6620080cc962f 0x1314568c46515a1)) (q (w 0x10c44738afe9637 0x134458d88130bae 0x1f1c400880b09aa 0x23941118807102a) (w 0x2c3c5784aff8e5a 0x148c40b86010622 0x1d8a58ec9111272 0x2bc40f28b0f0de2))) (q (q (w 0x2c7454f82850de3 0x10c42918817098a 0x2bfc40a89111272 0x4b40908a76953f) (w 0xe5c24b89c7938e 0x1bc21885230826 0x119425d84bf079e 0x1b2449c8a9f1026)) (q (w 0x88c40384c51222 0x2a7e0988aa494ef 0xe544d683a51231 0x203440183dd07ca) (w 0x246423389ac954b 0x2c42578c3e50b72 0xe5c24a8af10242 0x1afc28b8811162e)))) (q (q (q (w 0x1264400880b0cfa 0x13142518763093e 0x13643c384d5100e 0xe8257fc9110d92) (w 0x1afc1eb8b170002 0xe0433e8af70d72 0x628b8499093e 0x1e1c1cb89191621)) (q (w 0x2a9400084d71616 0x200440585b908ce 0x203c56984a30ec6 0x1b2440884c5100e) (w 0x88c40a8a771222 0x16cc1fd8a988003 0x24662b785b98b5a 0x2a9640a88011016))) (q (q (w 0x257bc3970929 0x2bfc31186ff154a 0x145c24c849f0446 0x141a000c81514ee) (w 0x123253bca01030a 0x44784aa5874a 0xe241c58a7695ff 0x29de2328a8107ca)) (q (w 0x1d8c576851b102d 0x1bfc40a8aff0946 0x204440980010c46 0x2c3e0c28a008a37) (w 0x23440ed83cf0f0e 0x2bec4e383970f52 0x146c2328491091a 0x244436489390a42))))) (q (q (q (q (w 0x88c40380010862 0x205457f84a30ec6 0x88e1f284c08003 0x105228dc2e902a5) (w 0xbd42fb4aff879e 0xeb61d684949623 0xd3a58ec2e705ad 0xe9c1ca4ae995d2)) (q (w 0x2c8649f81c2963f 0x2c8e09081171359 0x2572592c0f10615 0x2c9e25f85cd02b2) (w 0x55a3f2c0f50fc9 0x16b24bcc15512f2 0x10b62168b298b16 0xe2c595c3c11601))) (q (q (w 0x2c0e1c58b02965b 0x2b7a597cb2d0a55 0x114c2de4b31820a 0x429388089667) (w 0x2cde1e784c0966b 0x29e44b787851669 0x205c40988150bae 0x17ec24e87628f0b)) (q (w 0x5bc0b8892f07a6 0x17ee0ac87c71016 0x2142fd898b0ffd 0x265c36484b1095e) (w 0x15bc53c891111de 0x203a2fdc807098a 0x114c23285fb157e 0x11241e0873f091a)))) (q (q (q (w 0x2054293852b0852 0x14d41d8838b0712 0x440487850bf7 0x253c2708b2e8f0b) (w 0x1e1440688030a4e 0x20242fd80011012 0xb3418440018002 0x55c07281028bf7)) (q (w 0x139c1ca40e582aa 0x4b41d644eb89d6 0x262e09684948f0b 0xf9453289ad074e) (w 0x130423383dd14cb 0x13643c3817d097e 0x10c448889390a42 0x205c3d4840d101a))) (q (q (w 0x73c1f289c6957f 0x79c5414b358982 0x5f4096878703a6 0x1ea455f8b3515b2) (w 0x2afe2188a949507 0x20245418b35898a 0x26c0f4873e9673 0x24bc0e889c70ec6)) (q (w 0x2b62497c7a9039e 0x2ce449784b7006a 0x2a0e3d488091506 0x2ce658b86bd0ced) (w 0x1304274846714c9 0x16f2532c80d097e 0x1afc2ea80030582 0x105c58b8a1300b6))))))) (q (q (q (q (q (q (w 0x114c1cb83a711a2 0xd426b87ff092a 0x643c38191025a 0x14845328ad902fa) (w 0x1c2c36389390862 0x166439686231222 0x10343e38801101a 0x440387a91026)) (q (w 0xb041b186f08583 0x12419a89788583 0x79439f8763074f 0x24e4218852103ce) (w 0x139427687871222 0x200c54182c1098a 0x201c4048001101a 0x1bc60be81ce8583))) (q (q (w 0x402532c4310a41 0xb0440841018906 0xc3417282d88583 0x4ac1188a83861e) (w 0x182c19a87628463 0x244449c852103ca 0x2ab256cc4310002 0x75459dc4950102)) (q (w 0x16f415f8630967b 0x126c30887fd0cee 0x26b429185210262 0x1d8c2298467138e) (w 0x23c578848d092a 0xafe1cb839d0732 0xeb259fc06d04d9 0xafc2094b418262)))) (q (q (q (w 0x202c1e783e5082a 0x29f215fc7c71002 0x56426c87870686 0x2d0e19a836c94fb) (w 0x29f429081df0ec6 0xafc260858704ae 0x16cc2168589053a 0x2034178856d0b5a)) (q (w 0x2514396870b102e 0x188c37f86c714f2 0x10c440989111272 0xb04404800115a6) (w 0x16644078537100e 0x29f624282f0857f 0x13aa569c5f50c11 0x1e1c39f8763074e))) (q (q (w 0x14840ed81e103be 0x200c21889111272 0x13144048001101a 0xafe40382c1057e) (w 0x15b42a68ac90c09 0x148c290849b0b72 0x12543b18453138e 0xe5c1cc8af1091a)) (q (w 0x202c1e783e50826 0x15c21d3c4311002 0x19f437a83bb119e 0x2c2c58b86bf0d7a) (w 0x41423b8495072e 0x10c429181c30a42 0xe9c260815915fa 0x1c2c30788011016))))) (q (q (q (q (w 0x188c37f86c70e5a 0x201c48889390c92 0xcd430543a78002 0x16641d3880e8a9b) (w 0xafc16088091026 0x1e1c0ed8b34874f 0x201c15f83a709da 0x153215fc2c11012)) (q (w 0x4f40e342c18ada 0x158c186413d817e 0xe9e091860b092a 0x18c20c0c181097d) (w 0x1cc434b80e1011e 0xafe15f88108ae3 0xcc12383050465 0x161a119c4950ad6))) (q (q (w 0xf7427485910696 0x16e62cc8536860b 0x19f61c583c705e1 0x14aa39fc527057d) (w 0x137c55e880d0cfa 0x415f88070e7e 0x233e29b85868e7f 0x1cfc55ec4e10a4d)) (q (w 0x2bea15fc2bf100e 0x29bc3b1473f88a6 0x12c42298afb159e 0x10c4290892f02b2) (w 0x23bc48886dd0dae 0x20243d482bf0996 0x10c43934a6f902e 0xafc404881714de)))) (q (q (q (w 0x15b42ab4a6f8002 0xc8e19186089593 0x552567c2f50be9 0x2be45374af1808e) (w 0x2b0c3054af9857e 0x126c25086f89587 0x9ec3b183ed119a 0x16cc2d681cd072a)) (q (w 0x2034401856d0afa 0x1bec30788011016 0x23bc21888f10002 0x17b44cc8ac3057e) (w 0x16020e6c0010bde 0xd9c3c346f9960e 0x73410386f915b2 0xafc57c84a90bda))) (q (q (w 0x44048a6f0b32 0x284c1c586f8839b 0x16640e6860504aa 0xafc2548001101a) (w 0x160410485f4839b 0x1be61e7858686cf 0xafc2548b2f15c9 0x2ae20e6c811039a)) (q (w 0xf0c24942bf88aa 0xf0c24644559502 0x17a419144939502 0x29be23284928647) (w 0x266255cc46b0ba5 0x70a4ccc2ed06c6 0x100c1ca4ac3821a 0xc0c32287fc95b3)))))) (q (q (q (q (q (w 0x173422a82b7020a 0x24ba22ac1cd0622 0x114c25881590e4e 0x10c4290881108aa) (w 0x23bc36e88090996 0x182440b89110dae 0x20242658a910002 0x115640b88ef0e3e)) (q (w 0x422a8a910c09 0x23bc38f88090996 0x29bc4084455902e 0x8842b886768e4f) (w 0xbfc21587a90936 0x1484093876305fa 0xec440787fd0a3e 0xca44e389ad1646))) (q (q (w 0x202c53b8a810b32 0x1cb449e87c71002 0x1244082803515a2 0x1c9c305831108ca) (w 0x23bc36e8455100e 0x204400081cd1012 0x73422a88071636 0x182412a899888ab)) (q (w 0x422a81cd0bca 0x115451d853488ab 0x24242d94571839a 0x1ea61668a8a8e4f) (w 0x14aa3e3c5d5156d 0x1f1c302480b8782 0x15c640b80010ae2 0x149a3e3c1bf0961)))) (q (q (q (w 0x11542b8880f898a 0x24be2f28ab08ae3 0x266600081cd0ae2 0x5943ff8585069d) (w 0xadc25885cb02b2 0x1ff448886450dae 0x125422981051332 0x182418883c30926)) (q (w 0x138440384f70f0e 0x179430283c70a4a 0x115400081cd0a6a 0x15dc20685a50ae2) (w 0x14d42b885e50c0a 0x131400081cd08aa 0x179430283c70a4a 0x73422a85350ae2))) (q (q (w 0x2940e840018002 0x11560938460839b 0x11860938177039d 0x60008abb1009) (w 0x284a249c5f10c11 0xf522b8c38b0bda 0x18122c2c6770d7a 0x13ac26045ed878e)) (q (w 0xe2c1d18b008be3 0x1ffe1c086b88d7b 0x12fa403c38b09fd 0x4a4248499981e2) (w 0x179c2e449ad88d2 0x124251dc45f138f 0x1bc0e84a6f88d2 0x2a06168834e94ef))))) (q (q (q (q (w 0x283236ac6d50391 0x1a4c3864a0d87fe 0x60623581809577 0x11ae07980eb14d1) (w 0x73a370c6e10b65 0x6742954a69824a 0x2b961d1848c95a3 0xadc1844af988ca)) (q (w 0x2c1e270852895fb 0x2022585c5ef0c11 0x11fc53f4b178c5e 0x296e0868a5a9637) (w 0x2c8e000852b162d 0xd0a59ac6270001 0x17942f64b458c96 0x149c58b45358a6a))) (q (q (w 0x1a7417f4b478002 0x2d1c596894e9693 0x205c40688030a6a 0x458b8b23166a) (w 0x14d431588148a6b 0x189c40b45358002 0x18bc00048038002 0x2af440140019012)) (q (w 0x2b3a000c0010a6a 0x233a29ac609090a 0x181a401c599079e 0x14b42aa480d85ea) (w 0x205e05281d2902b 0x233e2ef85dd11f9 0x7d258bc1650961 0x2592591c03301de)))) (q (q (q (w 0x4743b24b3582ee 0x2d2e134834e968f 0x2d1a556caad0929 0x23f25a3c82f0946) (w 0x74a5a6c5730aea 0x5e459a4b4f825a 0x59c0b5863e966b 0x13d4278839496a3)) (q (w 0x4c007896496a7 0x2bca5aac009104e 0x209c5aa4abb9576 0x2d56198836c95e7) (w 0xd745794b578566 0x2bec3b24b5986c2 0x2d6e0ed81e50f56 0x20744b2891f1571))) (q (q (w 0xd4c1a88af296bb 0x6e4141807c96bf 0x2d86153828e80fb 0x2d8e195833115e5) (w 0x2d960b085110389 0x1e025b3c24f06d9 0xeac24a4b6983ce 0xeac050842696d7)) (q (w 0x2db610a82908143 0x284a53eca7d0c09 0x2db2178c2f106ce 0x166c4d743678d1a) (w 0x193c35f49af93d6 0x1afe2c485b08c9f 0x27ae2468b230929 0x2c8e17683330011))))))))) (q (q (q (q (q (q (q (q (w 0x22625b7c68d051d 0x49c4c94b718b36 0x28260938a089327 0x2b625b9c0ed03f1) (w 0x2b6626184c108fe 0xb4a5bac18f03a1 0x2dde2e985c905d6 0x742486c4691219)) (q (w 0x63c4fb4b7982f2 0x28240e981d1025a 0x27da5bdc9c9135e 0x2dec05380ab1326) (w 0x174a5bec9c9135e 0xbac2e94b7f88ca 0x174a5c0c4650b92 0x2e0e2328b8105a6))) (q (q (w 0x2ba25bec5a316f9 0x62c4fb4b8584ce 0x2e1e4e489af031e 0x2e2609681270fb9) (w 0x2e2e4e4859b1115 0x2e2c2848b711391 0x274e0c789d29393 0x225a4c6c98d0681)) (q (w 0xa4410f8b718b32 0x1a165be88090d0a 0x14dc2c384350d7d 0x1a1437d86210b32) (w 0x1a1651e8a0110e6 0x27dc04d8b7d1195 0x73c0938b7b025a 0x26c3a68685135e)))) (q (q (q (w 0x49c4fb806b00d2 0x73c09789db025a 0x27244d78b7b0102 0x232c10f82908d0b) (w 0x2df4404859913f2 0xaf41a086a512a6 0x276444c8a8313b6 0xbc018849708ca)) (q (w 0x2e1c0e5883b013e 0x1a140ac81910316 0x26bc4e48b7b0102 0x27244f281d08d0b) (w 0x73a35fc9af03a6 0x27244e989db824e 0x1afc05680a910aa 0x1b8a342c9af0d0a))) (q (q (w 0xb405486bf8b36 0xc025c5c1cf13cb 0x27e4153821f0ff6 0x20dc15e8a3d0b32) (w 0x26c034874915d2 0x2e2c40287d913b2 0x3bc500812f0f9a 0x1a142858b7d0986)) (q (w 0xb408289c90102 0x27da3fdc9af039e 0x1fec211806b024e 0x1fee4d781cf005a) (w 0xa9c10f89550d49 0x20142cc89f90682 0x1a14285874916fa 0x27643e682bd147a))))) (q (q (q (q (w 0xc424b84651506 0x2e1c41b809f005e 0x56404086850a16 0x72c4e4818b0322) (w 0x1afa342c9af0ff6 0x63c0c58685015a 0x1a164e489af0ff6 0x74a3e6c1270ec1)) (q (w 0x1afa3fdc9af0d0a 0xe52402c12d16ea 0x20145bd4955874a 0x1a144e489af0ff6) (w 0x27244d786851412 0x91c16c830a8d0b 0x1fee54182350412 0x22ba402c2a70e85))) (q (q (w 0x1ffc1cf49af936e 0x1c242de47ff86de 0x2766346828c9393 0x27324fbc2bd05f5) (w 0xa4229dc3750a76 0x186c56749f98116 0x130420485869413 0xa142cb440987ba)) (q (w 0x1fec0178a828b2f 0xcfc10a8afc947b 0xa36346864b051a 0xda257ec21f112d) (w 0x13c40ce4b7b840e 0x1cca5c3c52b16fb 0x24ac172854506b6 0x3d430482550c0a)))) (q (q (q (w 0x17942e585c906f6 0x22c04c873885cb 0x1ecc043874886b7 0x10d42d9435b86b6) (w 0x2e2e34482929257 0x25a25c6c0990e61 0x2bf44114969843e 0xf7426f84c095fb)) (q (w 0x2e4623285c8971f 0x20dc3d9815f0f21 0x2e5621884149727 0x19ca536c62f14d9) (w 0xabc3aa46a18d42 0x3c00486b2972f 0xaac3994b999156 0x9fc1394b9b855a))) (q (q (w 0x3c004894084e7 0x6441a74b9d907e 0x46405581d2973f 0xa6c2d082369743) (w 0x2e760098b9c846f 0x12de25b847f08d9 0x1eec004800f0d59 0x248a5d1c7bb0026)) (q (w 0x123a5d2c5cb0fde 0x3c45344ba788ce 0xa1430f40f1861e 0x934123829a9753) (w 0x132c26687a2848f 0x6340c488549757 0x11940cf4bad9076 0x2ec609781d2975f)))))) (q (q (q (q (q (w 0x1e1e3c381e50ec5 0x172a5d9c0f30921 0x128c3ad4bb58e02 0x128c3b74bb78f42) (w 0x13343c54bb9911e 0x49c5084bbb9076 0x8de1238236977b 0xfa2123c18913b5)) (q (w 0x7525dfc4c3149a 0x260a0eac12d0156 0xd2c0e84bc1825e 0x26c04f89829787) (w 0x1bb44c14bc5825e 0x136444846ed831a 0x21f25e3cbab0f26 0x175c45e49fd93fa))) (q (q (w 0x1d642eb87549793 0x2f3616b834e9797 0x149c5e7c9cb0a09 0x12342b28a7e97a3) (w 0x2f441c5847f0fd6 0x34c203807e97a7 0x1a457444078196 0x464022815497ab)) (q (w 0x2f660558b4e97af 0x28ca5edc24f0299 0xe2c2824a338baa 0x2f1c4dc4bdd8712) (w 0x2f1e5ee85269373 0x4ca5efc33306d9 0x1efa5f0c491006a 0x11241ca4be38b32)))) (q (q (q (w 0x1f243054447888e 0x1f2630485f50716 0x13025f2c6270c29 0xfa5f3c3e5030a) (w 0x113a01fc3bd0036 0x16ba1dec44d0712 0x170c29b444d8ade 0x16be0378196889f)) (q (w 0x17bc2e1c32d0c11 0x61e0c384be97d3 0x11b45808007075d 0x2fb626587b497d7) (w 0xe525f7cba50615 0x18b44634bf18aee 0xc224cec99d113e 0x167c2c04bf38652))) (q (q (w 0x29460b28a5097eb 0xdb25fbc4a30eb9 0x2fee1568bf9864a 0x3c25fec12f0619) (w 0x3d416c40f1824a 0x112a2e2c2eb0b8a 0x12425ffc38b071e 0xca4558830b0b8a)) (q (w 0x300e37d85ac9803 0x301624683c314fd 0xb621eac64f07a9 0x193e186830901da) (w 0x914603c1230619 0xd841ae8ba29813 0xccc1968ba29817 0x2b0e0eb8ac2981b))))) (q (q (q (q (w 0x2c8c00780130dc5 0x303e199832d114e 0x304624683c30c15 0x304e26284bf1371) (w 0x55401b83c5009d 0x10c440f4c15892a 0xac41598af2982f 0x306e27185269833)) (q (w 0x18fa60ec099103d 0x259260fc6b7011a 0x14e2610c1150232 0xdf4380453986fa) (w 0x193632686848e03 0x12da504c4851411 0xc9c5b144b781e6 0xfe11f803e96c7))) (q (q (w 0x308211fc37b1419 0x144446e411b8236 0x1cce009873291bb 0x2b2a506c6251609) (w 0x14445714b058232 0x2aae2898aaa95c7 0x14ea48dc5111235 0x18bc532453b83e6)) (q (w 0x29664ad8a5894cb 0x27ea54bc9b3152d 0xe4c2b849fb86e6 0x8c600382308ae3) (w 0x2b622c2c3710b09 0x18ac5444ad9937e 0x28be0028a2e9513 0x23c2479c62511e5)))) (q (q (q (w 0x14fc47e48f18c5e 0x2d3629e8b4c91fb 0x2b32467c53f119d 0x1405b4acd826e) (w 0x84c39940b5816a 0x10b6313842c816f 0x2992399c50b1729 0x345c24a658a16)) (q (w 0x23c628588f0970b 0x24623f9c5130fe5 0x76c3d149198c56 0x20fc5ce4b95913e) (w 0x1fbc2fb85ca973b 0x2bae0168aea9843 0x308e0028007032d 0x12fa406c32d1019))) (q (q (w 0x10cc3ac4c25898a 0x10cc3c84c279102 0xb9c1854c298e6e 0xb6400382349857) (w 0x30be1d78494985b 0x29a2618c02d0619 0x84c0fa4c3382ee 0x15bc4634c35801e)) (q (w 0x2c945344c379176 0x29c5bc4125824a 0x2c961af8ba294d3 0x21ca61cc5670b95) (w 0x74a61dc74d086a 0x15bc4614c3d8146 0x15bc45f4c3f916e 0x4c36d4c41916a))))))) (q (q (q (q (q (q (w 0x22bc621c009001e 0x30ae18f8c2a988b 0x311e30b88cf0c31 0xc2a624c0eb0265) (w 0x8b43734c4b8246 0xb342fd8c4d9842 0x31462b7892a989f 0x314e3d482450bf5)) (q (w 0x22bc45585d71165 0x21bc2eb8b9898ab 0x2400780130db6 0x4c0fd4c5598aa) (w 0x315e2a18009001e 0x7d262cc2c5016d 0x84c0078c5b8026 0x1d5421a887c98bb))) (q (q (w 0x1e84267888e98bf 0x1e7c267888c98c3 0x3196156836c98c7 0x17fa178c48505e1) (w 0x119401a4c678ade 0x5740ad863e98d3 0xd441598ba282b7 0x1ce40aec36d06a6)) (q (w 0xf9454d4c6b83ce 0x16e62dc858698db 0xb342fd80330615 0x8ac62c830a98df) (w 0x19c3564c718066 0xbe0178c3098e7 0x31ca618c3c70c15 0x9141b64c73805a)))) (q (q (q (w 0x31de153873898eb 0x3162612c4531849 0x31e6185830d045a 0x185a576c62515d9) (w 0x1c7c519c4b11466 0x31ee48888ef0dae 0x79463583310eb9 0xd445d183550f02)) (q (w 0x166c3df4c6b86a6 0x10c463fc7b318fb 0x1a146358629152a 0xd5c3e287b709b2) (w 0x182a635c3550f02 0x25e22bcc3330af2 0x32061b68527049e 0x315a641c2bd05f9))) (q (q (w 0x19343ae4c85865a 0x32262958684990f 0x1a143b587751442 0x1db42898c869443) (w 0x4b43e64a219442 0x3c00987608f9b 0x321e3ba80090eea 0x4c00780090dc5)) (q (w 0x240fb4c8b914e 0x315c6104c8d8026 0x1f62647c329064a 0x21dc009800f0012) (w 0x21e410f881e9923 0x237e46f85549927 0x246c64ac15f0f25 0x57c3ce4c97838a))))) (q (q (q (q (w 0x325c33489450682 0x326e2f286069933 0x21f264ac16f1929 0x18b454a4c9d8116) (w 0x215426687dc993f 0x3c00980090d6a 0x4c00488549943 0x79c00b4ca3801e)) (q (w 0x79439a4ca58d6a 0x18b447c4ca783ce 0x5940b787809953 0x143c28887b29957) (w 0x32be0b0878a995b 0x32c610f810d0eed 0x32ce0ee81df0e99 0x245614789151235))) (q (q (w 0x147265ac00f002d 0x328a65bc4a30c5a 0x243584895912a 0x328e451800f0026) (w 0x24525ccc0131731 0x27643394915810e 0x20bc10f88b893b3 0xf0e1e188c89973)) (q (w 0x301265dc3c11191 0x157407681f907c6 0x1fac63488c90b9a 0x28041e18395090a) (w 0x12fc52689bf1482 0x26447643c388ca 0x189c3114cbd94ca 0x33060af8ac2997f)))) (q (q (q (w 0x744661c02d039d 0x8f417081fe998b 0x30c0274cc78a82 0x151430240c38792) (w 0x87c45a4cc98a92 0x3336148882b1997 0xdf41bd8387152d 0xc142ce8b3e999f)) (q (w 0x197c36f43058b0e 0x5bc04381c48dbf 0x240e48185fe967f 0x2ca2668c4d10d25) (w 0x134435b4b29886e 0x127c5384cd389aa 0x334626a8cd094e3 0x335618c83150c81))) (q (q (w 0x23720e6c17b0399 0x5dc4be4cd7879e 0x15bc10f855499b3 0x337605181d099b7) (w 0x14821fdc3fb0b1d 0x18fc669458f8996 0x338666a86b699bf 0x18c2671c1791265)) (q (w 0x2d143394ce582d6 0x339e222852a968b 0x14ac29384f1088d 0x41410a830099d3) (w 0x25bc4cb8a3299d7 0x170e2f485c29467 0x163e313843b0b1d 0x14aa676c4d91529)))))) (q (q (q (q (q (w 0x44c3184cef888e 0x741da86ae99e3 0xfe402a847d01b2 0x70c28f85210c2e) (w 0x1c7c0d581a9038a 0x1a7c33286491272 0x57c26c83410d4e 0x2c8202ac6290a1a)) (q (w 0x18a4286816f0996 0x6a6179815081b3 0x2c5a179c19d0a49 0x11d42f143f9899a) (w 0x14362ea8b3288fb 0x2a522f1c4310e29 0x85c17d469f899a 0x59c67246a78632))) (q (q (w 0x2c860888cf08e2b 0xaea599c5310aa9 0x96412d821d042e 0x33c624f851c99cb) (w 0xa42679c4cb0c2d 0xa944674cf58102 0x16ec23e85be99ef 0x190433a870f0a5e)) (q (w 0x14cc172447d8c72 0x14bc2ed85ba8e1f 0xa4267cc6e903fe 0x23431e4cfb853a) (w 0xcd43044cfd8126 0x166429c856a99ff 0x340e1af82d29a03 0x2574265816f1465)))) (q (q (q (w 0xb1c545495d82de 0x182417587c89a0b 0xb9c17683089a0f 0x342e04c891a9a13) (w 0x34362938449129d 0x175c3d14d0f8a56 0x1a441614d118f3e 0x231c265888e8587)) (q (w 0x344e47685228d23 0xe001866302e9 0x3860f880e10585 0x5d61ca857d0c15) (w 0x1d22161c99715c5 0x292a331c43b0862 0x28243044a4b82c2 0x132c21988709413))) (q (q (w 0x2ada68ac51f0a46 0x30743d54ab78996 0x345e04c81c6983b 0x3236109800f1919) (w 0x666009800f0331 0x11c41f78093183d 0x12c42598b6508ae 0x294c4cb83b50ce2)) (q (w 0x133453c8a950ce6 0x1334525445782c2 0x2e664558b989497 0x258260fc1f50611) (w 0x1b845324d1989fe 0x132c3a546e18862 0x12241744d1b8eb2 0x2fb65f687c48913))))) (q (q (q (q (w 0x347605b8c8d069d 0x347e26b84d30d6d 0x1a5a1b3c3670619 0x4141b34d2182de) (w 0x259a1b3c7310ce6 0x8b43274d23856e 0x150429e85fc9a4b 0x349e3248b648a83)) (q (w 0x2a544cb83ef0965 0x32d2694c4c914f2 0x206265ac0090026 0x7e460f4d2b82de) (w 0xc841638c4a983f 0x34b65a685b28643 0x259a697c0790199 0x11c0a64d31857a))) (q (q (w 0x33c62178cf09a67 0xafe25982bf0961 0xcbe19785e90c11 0x1ad269ac487029d) (w 0x34de00780090026 0x34e646084cb1115 0x34ee0b881730c79 0x1e2a0bac57102e9)) (q (w 0x26443d457183b6 0x33ee67d836c9a7b 0x71269fc4cd14a1 0x1d4a6a0c1db02be) (w 0x350e42187bf167e 0x2cfe3d98b3f0e91 0x1efc3ce80991a81 0x325a6a0c84310f6)))) (q (q (q (w 0x1ed43c9809903b6 0x315a6a2c83910e2 0x2d926a3c36306be 0x1cda6a4c4cd127e) (w 0x31126a5c1db03c2 0x172a6a6c36306be 0x2d946a24d4f85ea 0x354e5ca87c49aa3)) (q (w 0x146e091851b1895 0x2da66a58b690e71 0x355641b80990f59 0x355e1b68c0915ad) (w 0x325a6acc2a70e91 0x10c46a44d5b9226 0x357e0ed8a629abb 0x325c6a8cd510f15))) (q (q (w 0x116e366845a9ac3 0x1e526b1c4d914c9 0x57c39b4d6583b2 0xf941004d678e86) (w 0x350c4454d6986f2 0x35ae0f080d89a87 0x1dbc3b38d0b0eb9 0x243ee4d6d8eda)) (q (w 0x1e826b7c013001e 0x1d6a6b8c88f1496 0x1e026b9c1df03b6 0x35d66b9875d03ca) (w 0x35de3b684a310fd 0x148c37286711a81 0x2646ae4d418862 0x35e621888f89abb)))))))) (q (q (q (q (q (q (q (w 0x35ee447816f108d 0x211a6b7c8871add 0x35b46858d7d8946 0x1cd26b6cbb91aee) (w 0x35dc21987570946 0x4f26bfc51f0a42 0x32d209ec6710cb2 0x7a439b4d818e9e)) (q (w 0x34da653cca70eb6 0x231a6c1cc8703ca 0x35426c2c77f0946 0x294a6a8c7ad1aaa) (w 0x35f43b34d879372 0x362626c87a09afb 0x362e3c884d91101 0x148c28f84cb184d))) (q (q (w 0x35fc2658d84984f 0x36266c488c69b1b 0x1d6a613cd8d184d 0xacc5ef4d639ac6) (w 0x363e1288ae09b1b 0x147c29084311aed 0x7840f4875c9b23 0x1ce40ef87349b27)) (q (w 0x22c3a54d959b26 0xa9c1484d9790e2 0x1e426cbc74b1b2e 0x1dfa6ccc76d03ca) (w 0x346c0f4876f0996 0x36764798b989b37 0x360c64381e50f31 0x367e684864e9b07)))) (q (q (q (w 0x234049816719bd 0x21d439886970872 0x2da6d0c84b0fae 0xd745cc4da3935e) (w 0xd841ae8d6e9b4b 0xd6c3318d129b4f 0x351c05b89909a27 0x17945d4835f1b53)) (q (w 0x2e345c986969753 0x36b623c8aba9b57 0x29026d7c7d1016d 0x26cc6d74db18606) (w 0x166454582c708ca 0x23ac6c84db3850e 0x12ec0ac84c50386 0x36d62b385d291d7))) (q (q (w 0x157e570855f1191 0xc342b4c569092d 0x36d66da83089b6f 0x36ba475c8eb0985) (w 0x26cc6da8db9858e 0xa1c2d284651b77 0x70c04c8b929b7b 0xe2c53f4dbf838e)) (q (w 0x36ce6d98dbc9b83 0x160c49184850975 0x12ea6decba50b9a 0x36c46de4dc38b06) (w 0x15944644dbd88ca 0xc0c2484dc5974a 0x37266e089229b8f 0x248c1c7848514b1))))) (q (q (q (q (w 0x36f61948dbc9b97 0x36f46e58db10b99 0x36c66d9832908ca 0x23ac60883af1191) (w 0x41409881291ad2 0x36ce23285990922 0x29d41ad4dcd864a 0x36443728671038e)) (q (w 0x2dcc03784bf098a 0x4142af88eb199e 0x169454f8db71b6a 0x37342328325050e) (w 0x157e0ef81351b62 0x2dfa503c379140d 0x2e0423289b31b5e 0x232421084ba9b5f))) (q (q (w 0x36ba210c4650fd6 0x1b9c2108a970652 0x36be2cd84650b3e 0x119450081b30975) (w 0x2a5c60889d7140e 0x166c2cf86e70842 0x6ce19284651366 0x36ba210c9a716e5)) (q (w 0x35120d9c55f0366 0x1b943388d5113de 0x281e6dc8a8a8abf 0x16641438329136e) (w 0x99414285869b5f 0x1a3c2658cbc84cb 0x4141328d6f1922 0x2a2c11a81f9061a)))) (q (q (q (w 0x28141864db1850e 0x132c38b4db78262 0x36e66b7868f173a 0x157e4dc855f1b21) (w 0xf3c0828db906c2 0x36dc11a8db1061a 0xa1c54582c70b8e 0x36bc66785990a2a)) (q (w 0x14542af4db188d2 0x35843e38d448abf 0x1b9436e86710da6 0x14544dc855f1b22) (w 0xc7c1b08c8e8f8f 0x31142f188a29b73 0xd842f1c0b71922 0xc4418f87c71b72))) (q (q (w 0x166409a84531b62 0x1f1e0ef81b31b5e 0x1732503c287140d 0x26cc5038dc91b8e) (w 0x16646d78ccf0f8e 0x281e2e28ab08f8f 0x2fcc2b0c56115c1 0x36c62d28a071b5f)) (q (w 0x1694560cac115c1 0xb0c41c4db19b62 0x326433488490f16 0xf3c38b42c39ac2) (w 0x2646aa807310e2 0x26e40cd82c30102 0x322c1b0828304fe 0x8d40fc830d020a)))))) (q (q (q (q (q (w 0x2a2c15b82c71b6e 0x11a42298515050e 0x22445dc8d148587 0x1c5e6bf8c271a36) (w 0x236c36e8a73117d 0x250a539c5151372 0x35b46a88d4502de 0x4d428a89b914e6)) (q (w 0x353c6104c2783be 0x250a68ac3090ace 0x250e265816f0946 0x35bc3478b9d1b46) (w 0x345416387d103be 0x1f1c1438db108a6 0x250c6224d158366 0x77c6b7868f173a))) (q (q (w 0x345418f83611287 0xa1c6d88453184e 0x322a68ac1b30f8e 0x354618f8d4f86c2) (w 0x114c6138d150586 0x77c3e38db1199e 0x36ec161c2870366 0xc7c05b8c8e984f)) (q (w 0x371c42c8ba49a2b 0xa1c3e38db1184e 0x370454b48598586 0x333c16188590dce) (w 0xb0e14387c71b62 0x1c5e1ad88ed0e2d 0x1c5a3e3c28715ad 0x4142bc871794ea)))) (q (q (q (w 0x2166192822d061a 0xc941038973151d 0x30441d7848c91db 0xc9409888ed140e) (w 0x92c2e2860691db 0x23b4185830d0922 0x1c5a303c859064a 0x181e3038325020a)) (q (w 0x181c38bcc750619 0x77c09a82c3064a 0x10ec68d42c38366 0x2242303c5230a3e) (w 0x2b8242cc84902de 0x2a2c5038c1117ea 0x22fa476c2870b3e 0x357c5db49738946))) (q (q (w 0x26e45398a531afa 0x2a2c1638c8b06c2 0x4d428a82870b3e 0xb0c2cd81b303be) (w 0xd841ae8c34940f 0xb0c4768a0694e7 0x163c3ab48ed820a 0x4d46c284a31772)) (q (w 0x167c6db8234940f 0xb0c14388ed061a 0x309e2cf82c291db 0xc0c61386e71749) (w 0xb0c2cd88ed0652 0x181e5038606984f 0x281e0d981df11ee 0x361a5f7c6e717dd))))) (q (q (q (q (w 0x114c4d94d5f86c2 0x12524a1c0b71286 0x107424a4a5f94be 0x27403d80ce9ac3) (w 0x35845b5898314be 0x2fbc16789430562 0x166c613859f140e 0xc7c16181b3026a)) (q (w 0x2f7a161c8ed0652 0x1d0a476cae104a2 0x70c043874b02de 0x1b943388943838e) (w 0x77c08288ed0c0e 0xb0c1928a750366 0x6ce16183250e2e 0xb0e1048c4d151d))) (q (q (w 0x2b6a303c31f191d 0x7d43728a390ce2 0x26e45708ccf1b22 0x3734125812906aa) (w 0x14542cd85990f52 0xc2c0828c6f0bf6 0x1c5e16683530c0e 0xb341948daf1515)) (q (w 0x281e09881fa8f53 0x28e6610835318ad 0x1ea616683510f52 0x313a503c129140d) (w 0xc94547824b15c2 0xb3438b83510f52 0x77c09a82870366 0xa1c2cc8a8a8367)))) (q (q (q (w 0xa1c2b08a8a8f53 0xb622b0cbf30652 0x15840768adb85ce 0xd6c39845618366) (w 0x36746224bef83be 0x24740674c278d1e 0x256c101807b07ca 0x148c01c84c50852)) (q (w 0x197c36e81451b22 0x36fc09a866b11b6 0x77c61382b106c2 0x31365c68d76923b) (w 0x157a627c1df026a 0x313c613891d06c2 0x77c09a859b17de 0x14546af8c268abf))) (q (q (w 0xc4418f855e923b 0x6cc09481310f52 0x2c4a2afc561020a 0x2e3443b47a986c2) (w 0x2c4c5398daa9627 0xcc08281df0252 0xa1c1848a8b0b3e 0x1d5c479875894e7)) (q (w 0x313e0e380870eaa 0x31be61383611b55 0x77c4b98913189d 0xd846c44c4f820a) (w 0x35dc4578c43197a 0x77c09a8c6f0946 0x109c52e80ce9887 0x27403d88f90852))))))) (q (q (q (q (q (q (w 0x247415886e307c6 0x4c46218973184e 0xc4418f8c4f0252 0x77c09a855f14e6) (w 0x157e2b081050366 0xb622b0c1850979 0x157c07683071a12 0x10cc3aa43078366)) (q (w 0x1c56d455f90fa 0x125c07a8ada923b 0x341c2b183290616 0x26dc185830d15c2) (w 0x2cfc43845638652 0x3d42484a5d906e 0x2b6e541830f14e7 0x2cfe62284a3184d))) (q (q (w 0x2b6a613ca050469 0xb6256dc1b3060e 0x362a539c30b14e6 0x310e28f85230862) (w 0xa1c56d8599184d 0x30ac5394adb860e 0x3622613c1b3060e 0x23dc6c88c430946)) (q (w 0xc4418f8b3f06c2 0x77c1838563184e 0x309e2cf81b3026a 0x180c68884d9186d) (w 0x30ae39688e50c02 0xc2c186891d0469 0x30ac6c4491d850e 0x23dc4b98c2b8a3e)))) (q (q (q (w 0xc4418f8b3f06c2 0x158c56d8c27123a 0xc1e0d981df060e 0x10c441b8da11101) (w 0x158e47b851f0a46 0x1f5c4258cdf1101 0x23de218843910ea 0x2476149805d0389)) (q (w 0x24724b9cd7910fd 0x244433986490d1a 0xc44479491d811a 0x5ac1868849108a) (w 0x23448e81c5042a 0x41c085864911ee 0x158c48888f914a6 0x34922b1c1df12e6))) (q (q (w 0x4145f7491d8412 0x140c3a945638ac6 0x158c2cd89111272 0x82c0ef8a750f92) (w 0x6cc104864f123a 0x1242281c307064a 0x4143fd85638f4e 0x2b843ab80870e62)) (q (w 0xa1c327822b0496 0x29d4192891d0412 0xc1c28184a3064a 0x21fa183c1b303be) (w 0xdc4f54503971a 0x25ce11a8037800a 0xc4418f8353167d 0x2fbe1a98c5895b7))))) (q (q (q (q (w 0x309e19489b71b5e 0x2fbc18483531869 0x4a456d8b1306a2 0x77c61381050262) (w 0x21da589c1b3060e 0x2b6c1858bef1af2 0x6cc1838c271626 0x35e46484adb83be)) (q (w 0x2b6e2cf8ada9627 0x2b842c0838b15a5 0x2b4e1948a8b058a 0x316462a88e71145) (w 0x239a613c2c5188a 0x23ee3ab88fb1796 0x2a2c613820f17dd 0xd846154bef95a6))) (q (q (w 0x2fbc188831f167e 0x23bc38989111272 0x77c56d828715a6 0x294a56dc3070366) (w 0x2cfe1aa8b8d1b16 0x81c63c81050b3e 0x2cfa5f7c3250416 0x42c47b4c27820a)) (q (w 0x2cfc47c8a53020e 0xb2c4c1805303be 0x309c186830b0456 0x77c1838adb064a) (w 0x1fc01480ce91ef 0x1e9c1f183d90402 0x26e44ad84bf0982 0x21c47d82b306aa)))) (q (q (q (w 0x1a5c39881590102 0x10a41038515020a 0x1c4c52984c511f2 0x26e21ecc28711de) (w 0x260c1aa83490cf6 0xc34185822b0596 0x23dc52984c507b2 0xc9428a8bef11da)) (q (w 0x77c0d9830715b6 0xfbc02f86ae8597 0x12541cb8419082e 0x414083810b038a) (w 0x77c6bb85030132 0x21a409a84a10936 0xf6625188ad0fea 0xd442fa84811581))) (q (q (w 0x13021f7c3290c12 0x2ee40bf86c715fe 0x13142658d890cda 0x361419d8cbd038e) (w 0x260a0bfc4310132 0xc5dc805308ce 0x7146c884d90996 0x1b2c36186710dba)) (q (w 0x124424a8397082e 0x5fc08281070216 0x35dc5a080990862 0xfbc6c288690fea) (w 0xcec0d981df026a 0xfbe16584a3060e 0xfba1d4c3a90929 0x166c45f43ef8b3e)))))) (q (q (q (q (q (w 0x192436483d90a07 0xfbc56983d99222 0x128c18381b3050e 0x167c43f43ef8596) (w 0x31e4082813102fe 0xc9410582070af2 0x1c7c30b88c082ff 0x304c602859b11de)) (q (w 0xd541a483870902 0x1f242ea85f517e6 0x82428a8ae10c12 0x5fc1ec83250416) (w 0xc1c16584a307de 0x5fe0ef81350366 0x6ce05b80091201 0x2462d42cb86c6))) (q (q (w 0x2712183c00f0426 0xd7c16c43d991de 0x17d61b28daa87df 0xc2c1af856305b1) (w 0x12fc0378b7291db 0x11946da88f791d6 0x23ee098810512b6 0x10c44388a4b0f21)) (q (w 0x148c26288fb138b 0x36fc46d86dd0a3e 0x25c42cf810506ca 0x249e493830c91f7) (w 0x5bc43848fb91f6 0x71c0e180991aaa 0xd941b18ca09583 0x1b7428f84c512c2)))) (q (q (q (w 0x350256dcac111b6 0xc941b18c9106ca 0x16642cf88fb063e 0x23ee0bf81df026a) (w 0x11944ad88f71515 0x16940828db31752 0x13144e289610262 0x236c36e851f0a46)) (q (w 0x41414383651b7e 0x1c444ad842091ef 0x11945bf8b910bca 0x1e6c52588888843) (w 0x11e44698aba9497 0x10e4544856f0a82 0x23e438986ef086e 0x292c52988ef0e5a))) (q (q (w 0x10844b883651ae2 0x23dc2cd86e70262 0x108608285b50c1e 0x11945bf858311d5) (w 0x145414385a515b6 0x23ae08281df026a 0x3c6228a890d61 0xd843008d7091ef)) (q (w 0x15240988b7f11ee 0x174c2e587a70baa 0xc0c475859b0dce 0xc4418f8329064a) (w 0x4d414381050842 0x108647d817f03be 0x32446d184311951 0x244c56048eb8616))))) (q (q (q (q (w 0x223c6ae87a091ef 0x29ac69f4abb90fe 0x20dc3eb88710f22 0x2aec6548431086e) (w 0xd9447b81070216 0x23ac115898300a6 0x12442e2860906c6 0xc340bf81df1482)) (q (w 0x108418582cf058e 0x141d589ea8217 0x23de63a823491d7 0xc34085898911d6) (w 0x42e21088fb050e 0x262418780371201 0xd8c2f14037850e 0xc9418f8421006e))) (q (q (w 0x42c188832902fe 0xf6201bc1df11f6 0x23ac48045e38ade 0x3462475c989061e) (w 0xd941b180b70722 0x2c24248846511d6 0xc9401b859b0dce 0x23ec210810b063e)) (q (w 0xde0bf8515050e 0x42e08289711899 0x108619483251a99 0x190c334410b8216) (w 0x166c4b888be8c87 0x23ac19488be91d7 0x35b2085c10b0b36 0x10c423283971336)))) (q (q (q (w 0x35dc24884950132 0x23ea480c97111f7 0x108447589010652 0x4d401b84a30216) (w 0x17d201bc17f03be 0x167c0bf81df020a 0x1b744e285228217 0x1086560836511b6)) (q (w 0xdc2fac35f14e5 0x322a085c17f0216 0x23ee19288eb86c6 0x5fc2cc810b063e) (w 0x2ac417582d88217 0x18c06742eb9516 0x7d46b484c100ce 0xc245458249048a))) (q (q (w 0x1314214895b07de 0x236c36e851f0a46 0x344c21083651b7e 0xa1c08281310252) (w 0xa1c2d2828711da 0xc941b18b128843 0xb62210c421063e 0x92c11a8a8b000e)) (q (w 0x2b8430485ef0c9e 0x4143648aac8497 0x2645c684311222 0xca412542d99aee) (w 0x4d4143842105b2 0x42c01b817f03be 0x1086143824a85b3 0xc2426083e303e9)))))))))) (q (q (q (q (q (w 0x4a434b83ef02b2 0x17be4ad81050262 0xc2c1f787a71331 0x56c3c543ef8bde) (w 0x234c23c86b716a2 0x10e42b78a8911aa 0x24c6b88a4b0a82 0x1c4c34b873106ca)) (q (w 0xfd439686ef11de 0x20e20adc8f914a6 0x4142fa44799776 0x294c26283ef02b6) (w 0x56e0ef8421050e 0x56c251824b0a05 0x122c4e1415b850e 0x56401c8951097e))) (q (q (w 0x19840828697028a 0x2584165895b1222 0x35c42f18a4a8073 0x1e62165c1df06ca) (w 0x15043f1885708ae 0x35340d98b991ade 0xb2c082836506c6 0x1c4c21484c50072)) (q (w 0x77c47788f914a6 0x15fc18f8311050e 0xe60ad8329064a 0xca401c84a30a05) (w 0xdc08582d902b6 0xde0bf835702fe 0xe601b8d790f65 0x302a085cd8d1815)))) (q (q (q (w 0x1844601415b94ea 0x15bc54488f111de 0xdc0ad417f8862 0xc941b08ba28597) (w 0xdc16582d9863e 0xe46ba8d930e72 0x1eca01cc037026a 0x1c9a165c037157e)) (q (w 0x13643c0810b18ee 0x10c42b687c50596 0xe425187c315c2 0x1ce2165c0370f66) (w 0xfbe6ba8d930216 0xe425187c30596 0x1c9a01cc037026a 0x15b463b87390876))) (q (q (w 0x3042165c03715c2 0x29d454585810b8a 0x2b84304859f0596 0xb2e01c82870652) (w 0x113466882a103fd 0x184421c86fb063a 0x294c47783d90bbe 0x1ef42b78a891952)) (q (w 0x1ee43d287af0b3e 0x10863e184a30f8a 0x2e8a0adc2d902b5 0x1ce216cca8b058e) (w 0x10846ba8d9302b6 0xdc09a80390596 0x24741b18b248073 0xdc01c8329125e))))) (q (q (w 0x56c497824a82b7 0x56e01c82870652 0x56c3e184a31951 0xdc2cf87b30862) (w 0xb2e1b28d748497 0x92e01c81350496 0x1c4c21b84391b59 0x23bc6548a531512)) (q (w 0x1ee43d784218ade 0xe42da84a30c1e 0x56c3e1824b0f7a 0xe409a82cb006e) (w 0x89b 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,11677712430),(1,1825580289944514897476308764278790),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(18,129659876868988179732037639),(23,101167351849095),(26,1720455),(27,453133811671127342179181387801),(28,5111627789129021103307631685394457),(31,1188999232510689289),(37,7822338328240803946633),(42,20771215915279992755492794126762762269),(62,66498447057536491931697290),(66,100949106390483070995275783),(80,936862535503716487),(90,927837191354318991),(91,1026919683100868776),(97,941344690694856838),(108,309514329630138465305336471574),(112,282270278373146871828672757766),(113,111838108835827811588194388),(114,7822248248550802792584),(120,100616455315603),(128,544757393989323757898312097932),(133,1121483179171127326),(141,716156463526002742),(146,101167351980179),(158,71946372038738822158159953003133673486),(173,5050780560318066092035789931536409),(174,842274295992426526),(186,626472923997202636549723193513),(191,316950433453496297467838922831),(192,1094495670428213395),(195,990912328639144093),(204,564566551012904980684949651611),(205,981886983952629915),(206,8412728724089973891266),(212,101167217713302),(215,121508115734677),(217,569521333595312034896233693334),(230,932347937874485393),(234,96217939001479),(245,80273610948643),(250,873790146729820294),(251,873792345753075846),(252,873796743799586950),(253,124804368777350),(255,14905419600110310195234),(256,873791246241448070),(257,873793445264703622),(258,873797843311214726),(265,107214464712872),(273,1058466873409224843),(274,10847144907794660253702),(275,10847144912192706764806),(280,8929264565456209174663),(281,8560329705973257543854),(282,1035923583082487942),(283,55919534564749182701256838),(287,1026942225236975816),(291,12550660243),(293,4685697187452336024404739408388121),(298,16712106153),(302,1342104577746755594),(306,1058470170803413131),(310,837765199746654346),(311,1053944579064430763),(312,1053937981860438154),(313,128655344099466),(326,130873009199293903900368938),(331,125356607938735),(349,16616688732438838669006218255830958086),(351,470969905499491962500187657180306317983750),(352,16711360617),(353,76171477315285562537951401),(357,1139497577344671777),(361,837769598330101906),(362,1089973376620331187),(363,1089971177462849682),(364,4929195041722767182270459830059038),(369,15385107005820423782420),(370,1139547611231699126),(372,116560246309013),(373,5050919223808377705015462673580178),(376,623997044472097262901927846088),(377,8412728728488221728962),(386,5132034008455146133830219586699419),(387,1026919682631073959),(400,133602945179801),(401,136905506611381),(407,136905506594969),(418,4722789853673566847002),(429,927828394320977935),(435,3732416491815380238939521087168526),(448,14499591248083033849922),(463,1468216364308684806),(464,1468229558448218118),(467,1121523313157791897),(468,15503843478),(470,15503376519),(471,1035941177416278150),(478,123159329751184),(481,1094502817858281626),(489,2028466290842674116885172300431366),(490,2028434101983653380217992707850250),(491,1486237360156401674),(492,4722911475605470642232),(499,981897982156300426),(500,1053955576194228362),(501,1053962173263995018),(503,9187190201017874784286),(508,104575662488404121520398365),(509,307042076661126502511570075692),(514,138554371612844),(515,53199082445646305766228104),(516,8670987648569556943002),(528,174245177351909002993616636807084042108960),(534,1657393389329047629),(547,8412728724089973784721),(550,4929086102696156069492106423820313),(551,134705611301043),(554,14295490707),(556,1522266157712302098),(557,1751962932847730706),(560,10671595667),(565,127007485812883),(566,1089990970819895442),(572,8265123232005697019962),(574,503638508511097501600358499547805483597858),(580,134702188167317),(585,136903493353653),(595,297135835857880420980431011864),(603,133055739748507),(626,9335079443522806939842),(628,1139539913039519898),(629,8412710713539151020189),(637,9335079443521531822237),(640,1135030266232520860),(641,16644694136),(646,1666466566462398514),(653,7822248250200070234248),(663,23757373539),(664,23757471843),(666,1135044011537178808),(667,16242229475),(668,16242262243),(669,29922832695026112912244742),(678,16712007833),(687,8929151952371149709393),(688,8117553796212875042955),(689,1035928531287326867),(692,127007687237782),(696,6862891410292029530143),(700,16711999657),(704,128108541313192),(706,30226244894692669982834698),(711,106390084249006641770659857),(714,1139544861848600780),(715,16913375436),(727,7490215850328657715346),(731,63145348290971402350547985950191345693),(732,1090000867967975594),(737,16712097973),(738,134704335896755),(752,13724936101522781667380),(753,4722911475055714828344),(758,136905573933257),(760,68916852301775236653883546),(761,1135043461982863540),(763,1135043461982617780),(765,1094477526137757862),(768,4722911482202540408888),(771,9298253489576172994732),(774,15369183352),(777,4722929496601989464156),(785,28455207006),(792,14351864145614343323654),(793,13651153631026661179442),(794,14499438098204019736582),(795,10671571097),(796,14315123789751604543522),(797,2312442300355490579888528234397714),(798,14942159955973048975366),(799,15089733908562725388294),(800,15089887040847405711394),(801,157783878352922),(802,4722789852024635015190),(803,2941239),(804,3514655),(805,3547451),(806,1302623),(807,8929061902373466046630),(810,3481873),(811,3514641),(812,3547409),(815,3449113),(816,3514649),(817,113259362132049),(818,3514653),(819,3023135),(823,4722789838828884672526),(824,3547423),(825,28992077918),(826,3187043),(827,14315123807345938333762),(828,3186983),(829,990912328437547147),(830,9298280542513038762185),(834,1835103),(836,20335034462),(838,3547439),(839,1135006073687965820),(840,9298276025712023183453),(841,14942313105852063088706),(843,4722789838828884672534),(846,3547447),(847,38689205319406831364472861),(848,576512433309761578),(851,11437526291494759424041),(852,13872496542762679066649),(853,80273610948709),(854,711649014735487006),(855,2028448957264014187361744988487686),(856,1035908187906162790),(857,1089951383434608754),(858,702641815480746012),(859,15052993570294320398402),(862,133055538389193),(863,113809252499590),(865,3383631),(867,3481935),(868,3514703),(870,3187027),(872,10671562894),(873,3383643),(874,12802463742563576889358),(875,3514715),(877,1116972981198831736),(879,2892057),(880,38689463587335211869143072),(881,128652659474566),(883,15705358563),(886,56524034291472454583992463),(887,3449191),(888,120407194837142),(891,11142297321521979711530),(892,1062978719843696715),(895,3481969),(896,1859759),(897,120407194837134),(899,1135009373095297180),(900,3416435),(901,3449203),(903,9335174031210683621558),(904,16645005533),(906,117570471193471488694116358),(907,2810224688525371307936421791379857234989416479),(909,563003285842886688),(910,4612122917624390877215),(912,11812544649),(913,1414180314733232157),(915,576517933216956464),(916,1058469622188753101),(917,932332544376094859),(918,28186771550),(919,14094327955),(920,4722789838828884639758),(921,1504255607157899278),(926,23287824478),(927,10671562835),(944,684627416971264024),(962,15503450247),(963,6420169582762187407393),(980,125355601141899),(995,101166345224239),(996,623997044361362754161677336743),(998,716155913770188824),(1000,1507501),(1001,128654538793098),(1002,8633918497494601515146),(1004,927821796849270862),(1006,981864992377716826),(1008,1008905283852796000),(1010,1053958323832209555),(1011,15101239446),(1013,133605831188693),(1015,133605831123122),(1017,2914918847062709837841),(1019,10670530575),(1021,599232499111764944048062873734),(1023,30226244894692669781499910),(1025,1090000867967713355),(1026,837748699420827695),(1027,8265136760399987286172),(1029,15101141191),(1030,16712007861),(1031,1843293),(1034,1612413468148555814),(1035,113810125013137),(1066,1008886590141939808),(1068,9298140900131283918875),(1069,9335151508264073208012),(1071,1843281),(1079,1134987379708313724),(1098,1008905284121591904),(1124,16309248198),(1125,1008901983707070513),(1126,1639378441399271468),(1127,309521584144417456451582492706),(1128,1504255607157899334),(1129,196819561537603),(1130,196819561537571),(1131,1720391),(1132,11142049619144025038865),(1133,3383583),(1134,12765561280205473407007),(1135,1364647868610920486),(1136,1117019166458323040),(1137,9150621011629736509529),(1138,3449209),(1139,1693419988130259032),(1140,8486484160886587252763),(1141,139103925862568),(1143,27717009502),(1144,53332488683599),(1145,4612231017210527285304),(1146,990879339733221515),(1147,1035929081043280006),(1148,4722803383716452892704),(1149,1139539361001824436),(1150,309517956149306867213540851746),(1151,3481959),(1153,4722911482203211546680),(1154,133605428519114),(1155,1292603468779487280),(1156,24764219486),(1157,8412670175645416308881),(1158,133605830647955),(1159,3023151),(1160,28723642462),(1161,19261292638),(1162,225322920576877649162462814225),(1163,12986944728738331566097),(1164,61147003124509605997392493151005507650),(1165,10551947470165694996494),(1166,8929264565456276480169),(1167,8965991420966902775942),(1168,100615985512590),(1169,1135043461982617785),(1170,14027399318),(1171,127005942538390),(1172,10551974489564368805902),(1173,13577380156182440050705),(1174,1139547611231568050),(1175,139104933011639),(1176,92919001415816),(1177,87421510361227),(1178,76168193357941247314985006),(1179,86871955701790),(1180,3514721),(1181,93693927983656080322551830),(1182,3449143),(1183,86745150360733360006496288),(1184,837749804301860922),(1185,5801308944721869864786460504481814),(1186,3416379),(1187,6862904954082770862138),(1188,1135009373028253852),(1189,68917073748282960456048834),(1190,1139536065151492290),(1191,9335079445721964413122),(1192,1139531116141191322),(1193,3481903),(1194,8523422699330777702594),(1195,878304192523108507),(1196,10671538311),(1197,14765744323),(1198,69292378558581835830669463462978478111),(1199,1292563883072208918),(1200,16980418780),(1201,2547999),(1202,819735405792378934),(1203,576512433309761562),(1204,38689426680315922522431502),(1205,1950085030084919310),(1206,1414193508872806426),(1207,3416445),(1208,139104933011640),(1209,1035934578601427111),(1210,113810125045899),(1211,113812004135051),(1212,121508384153736),(1213,96217939001483),(1214,87421510426771),(1215,102815008759955),(1216,14698070163),(1217,824241204979908742),(1218,842260551895662682),(1219,788217356300238987),(1220,1597590),(1221,13288857735),(1222,2176968032516785356826),(1223,2176963526167573512214),(1224,1139547611231699122),(1225,14698143891),(1226,2892111),(1227,3416411),(1230,138555109933185),(1231,16644833409),(1232,954862087452139666),(1233,14832279698),(1234,927837191353917486),(1235,990912328639307915),(1236,1612355193964904486),(1237,1117005967889727583),(1238,16308953235),(1239,15369437304),(1240,8265123215508995563547),(1241,16309330130),(1242,232747236229651964539936358414),(1243,16711983288),(1244,1135030266030686301),(1245,123159598211216),(1246,1116994424628682904),(1247,14698438810),(1248,8486484158686758821927),(1251,1121529913046376658),(1252,1878064824006098994),(1253,1843405),(1254,2028404384168011861222355525255174),(1255,13208332681418425950255),(1256,9298275992726473170974),(1257,8265127720761850642528),(1258,9298167940976341516444),(1259,138550948733084),(1260,4722789847626051567654),(1261,10671571091),(1262,11437445227251558113302),(1263,3121467),(1264,113810125013127),(1265,8264857500385557954656),(1266,932332544174735503),(1267,1661854653933207566),(1268,13577380156183648002065),(1270,828759649557880982),(1271,10551947470165694996502),(1272,13651108582383788974135),(1273,94018915745931),(1274,11476918411),(1275,11437499272096421175334),(1276,11142189231282564939793),(1277,34458075586179676921987090),(1278,9298248997517256466510),(1279,13893181590),(1280,133605361270938),(1281,8412728729038447247554),(1282,11208409223),(1283,124806851911818),(1284,136905439813816),(1285,115462613680263),(1286,1711436585998639196),(1287,116009148268691),(1288,10671538323),(1289,1121530463070748872),(1290,136901547139241),(1291,16913375441),(1292,1302663),(1293,1035929630799093894),(1294,1507377),(1295,195),(1296,121506236194840),(1297,8043708237934213775455),(1298,15101214927),(1299,1135044011537268948),(1300,1482928),(1301,12148129936),(1302,515043508832489561450664263814),(1303,62871522033746114272919691),(1304,102266796662930),(1305,8458366497383761163935109322858522),(1306,10671513742),(1307,15975303723791711125518),(1308,76171477315259723813372072),(1309,136905506963669),(1310,599232499111764944048062873743),(1311,113810125013131),(1312,16309248150),(1313,539804123671108462435275817104),(1314,1094498968963555482),(1315,136905573867689),(1316,6715398548333900587023),(1318,120410617782426),(1319,1094498968359362743),(1320,38689094629935189449990173),(1321,4722803383716721393696),(1322,4722789871818260496410),(1323,563003285842837578),(1324,8634067138824709456076),(1325,232749654376493142173167067150),(1326,47524322924691855586471973741706731552),(1327,101715027345545),(1328,15101239453),(1329,86441664356061815668711446),(1330,1585320401323024416),(1331,5756068777307792465944),(1332,96217939026059),(1333,23576857725373137717116934),(1334,1657384043480358991),(1335,16308682899),(1336,871548477747684348346489184288),(1338,12349415569),(1339,111611101692043),(1340,27918336094),(1341,38690238350587407785787421),(1342,9298280542513307353309),(1343,1035943376842195138),(1344,1094477525197996179),(1345,8929061901822569136274),(1346,1441849),(1347,1950088878576943126),(1348,544999333499224152),(1349,8486331036855090659496),(1350,8966144556550051135682),(1351,100617260703910),(1352,1711502557166149724),(1353,1139547611231781084),(1354,4722803383716721328160),(1355,9298276039463033012434),(1356,307042076661085965716877230129),(1357,986403780672577675),(1358,828762948696940713),(1359,127007687368839),(1360,38689094629935189986861085),(1361,15503868111),(1362,15503868105),(1363,10671538315),(1364,8966144564247102292162),(1365,10551893412126692425745),(1367,24181431293125797785845777),(1368,16712106167),(1369,14295441555),(1370,86441553675596823252877329),(1371,4722929496601251266651),(1372,1094498968963268755),(1374,16980386011),(1377,86441664338046867269173273),(1378,466993),(1379,1622039),(1380,1612416766616059942),(1381,87421241925767),(1382,82209907469565501607387150),(1383,138554908754132),(1384,1026944424327372994),(1385,623997044361362731621621809320),(1386,10671472663),(1387,101166748074128),(1388,8412701700842472407194),(1390,120960977551387),(1391,1228883),(1392,16712007863),(1393,12765709898993713274909),(1394,14094557385),(1395,1855553423610380380),(1396,8929066404872709161106),(1397,14094033031),(1398,563016481593081948),(1399,1765467133854670854),(1400,828755250437603473),(1401,819754099772031030),(1402,13288857753),(1403,1228871),(1404,133605361311945),(1405,14094164121),(1406,8486511180284925698087),(1408,133055538430150),(1409,133056410894537),(1410,87421443252359),(1411,139103322202320),(1413,139104932528309),(1414,113643749955257345633607733),(1415,1094495119531548811),(1416,138555110105300),(1418,127007687123079),(1419,104575551798932480008347677),(1420,7674768884196946591880),(1421,8486497686535857045698),(1422,133053122240658),(1423,8412670172896100368519),(1424,117570471175457090184601610),(1425,1121521663957368967),(1427,94909679945352030904270907),(1428,13577380167728990265421),(1429,1089990970819879113),(1430,133055538405577),(1431,133056008241353),(1432,679959),(1433,13209463093723271061542),(1434,6715331001493094449206),(1435,120960977158219),(1436,454633859463090455976202208202782331682882),(1437,12323100659803476328527),(1438,100951172696073788021407823),(1440,15503646855),(1441,16711549081),(1442,576512433309696026),(1443,74960116147105199498666038),(1444,1950089428668301334),(1445,1058448728716075162),(1446,309521583849251543470790049826),(1447,10671472775),(1448,123615100291544634567647238),(1449,8412728729037172129949),(1450,11812544665),(1451,11342651537),(1452,100066833702966),(1453,7748452219420131205149),(1454,601707171482019217629267410998),(1455,102816552386614),(1456,1360112928807854094),(1457,101716369547318),(1458,10551947455322220896270),(1459,12349415561),(1460,711654512695975969),(1461,13892763783),(1462,1360178899908419598),(1463,1950085030084952078),(1464,129207649484896),(1465,873796744135131270),(1466,120407194714251),(1467,8966135548799832473746),(1468,87421711663243),(1469,1135009372759728284),(1470,68917073748277462763585693),(1471,133605831172274),(1472,133605831172277),(1473,8966135553747634798738),(1474,8929066404873044705419),(1475,8412728729037641891997),(1476,981872140075745370),(1477,4722789847075960176654),(1478,38689094571364202219560982),(1479,1058469622188712090),(1480,134156727894235),(1481,7600896314770914394139),(1482,9298167905236373741599),(1483,1089968428347703312),(1484,1089970077414260850),(1485,68915929865480813361356946),(1486,837768498281513018),(1487,986391134678106271),(1488,96217938993287),(1489,810742502202261534),(1490,9298276039463032791218),(1491,120409812025491),(1493,1134992874514653275),(1494,8264857502583775559738),(1495,73450028905343130795131018),(1496,12282224782),(1497,10403102867),(1498,1099011912761753775),(1499,9150287705671201398812),(1500,9150566928848098377817),(1502,1302675),(1503,8634062630277010899082),(1504,824246152782233734),(1505,102815814115470),(1506,824246152782291087),(1507,1135030815786868892),(1508,1089999761073709173),(1509,9298248963432396005392),(1510,73146911988722732079726738),(1511,9298172444576438714524),(1512,1135030815786959004),(1513,623995230345403495819062558876),(1514,73146911988708436817862795),(1515,828755250840281223),(1516,11745353863),(1517,6789199049178161004692),(1518,1135028616763613340),(1519,16711549097),(1520,945855987910377618),(1521,15503441950),(1522,208915598835820),(1523,1058466873409249419),(1524,16980582581),(1525,73148498570860252624437448),(1526,9298140884736309698590),(1528,75264229494205887253414082),(1529,136901480038566),(1530,128106997809320),(1531,5829855740962542395422),(1532,12282364073),(1533,12282355881),(1534,101167352037535),(1535,117112015798416),(1536,136901681406102),(1538,1049465171109068994),(1539,101167352037529),(1540,828762948629766297),(1541,92369581219870),(1542,1121498023584841758),(1543,136904902647980),(1544,136903292166328),(1545,9298167934925336166493),(1546,6789158515682003042448),(1547,927841585306673206),(1548,819754100107386934),(1549,15101288605),(1550,7600878300365559554063),(1551,7158165463545855164550),(1552,9298276039463032750258),(1553,837756402579759239),(1554,120406858768467),(1556,7600761199081552486428),(1558,599232499111751435999570624679),(1559,1035941177415876742),(1560,136903225057464),(1561,100615985537171),(1563,1135043460975263849),(1564,1099011915244781735),(1565,1008919575893114961),(1566,96217938968721),(1567,1117025763930816617),(1568,136355147202665),(1570,1116991675178483832),(1571,7707632599821088207844081651744802),(1572,6715326496793754263686),(1573,101167352135833),(1576,111225898316020938780835857),(1577,73450729886136926427553966),(1578,76171477310752275358351477),(1579,124806650757288),(1582,8412526040113757872262),(1583,1089984369185931345),(1584,9150566931049000927325),(1585,8929206002164486258781),(1586,12349464745),(1587,13872528070710125191224),(1588,16309248135),(1589,123157852962846),(1590,1058466323049701515),(1592,68915671629080378624761991),(1593,5829869268257387700254),(1595,711647909250457630),(1597,601692661014597149105536589850),(1598,13892829214),(1599,10603839518),(1600,123707407540377),(1601,11437499272096421175318),(1602,1121521114201555112),(1603,810742502202212376),(1604,1704031),(1605,128654941454504),(1606,1026919682631098536),(1608,927840490828922958),(1609,8486430115490425069607),(1610,981870484633411611),(1611,708167594684214036332414230542),(1612,4746623636263194523599775981625358),(1613,1139547611231748280),(1614,8929151935873978343439),(1615,4464548966684787605536),(1616,564568365803622983227350941789),(1617,1035926881885814886),(1618,47153494062834282639663137),(1619,702645114417979425),(1620,4464548966684519170080),(1621,711654509138894875),(1622,113260301639771),(1623,6862891406993494630427),(1624,69518842685763405895426071),(1625,1008885483583037465),(1626,8412526040113757683728),(1627,106389936675054052161749017),(1628,9150620988537844391975),(1629,133605361328329),(1630,240188780772681436889826451478),(1631,28455182430),(1632,86441664356074460052430873),(1633,87421510344839),(1634,10671571079),(1635,14905496164052754554914),(1636,2040037),(1637,1053968760333262887),(1638,91282533493058971835424782),(1639,138555110088899),(1640,122408351372412926619615298),(1641,123315045737123898500644930),(1642,123617129618052973334986786),(1643,12766061180315008196639),(1644,87421711753363),(1645,13208413748962376736815),(1646,96217939001489),(1648,20106601885204116591857456178595725346),(1649,87421711687819),(1650,2028404386284037923464322595741730),(1651,15101190289),(1652,1026944423119003793),(1653,1396207703839662130),(1654,38690238350587407248916509),(1655,1026944424327266449),(1656,871548477747684348347361648713),(1657,14020102025498824810587),(1658,1360165705768886310),(1659,2535600817311067803251364384333858),(1660,67133518578307852587661242631723483170),(1661,1360188245690073102),(1662,122406174417886809864421391),(1663,16712106137),(1664,1089998668676251814),(1665,1139512972521398418),(1666,73450729872625577655386280),(1668,12282405030),(1669,86441553765684210439553055),(1670,9335079445721159057553),(1671,1139536065151385745),(1674,76171292780263892996948136),(1675,86441664446142054620454934),(1677,9298140877039728304144),(1678,8412557569709464420506),(1679,123314123386407213708361757),(1680,38689094625413994817773590),(1681,806214708352213018),(1683,15827716260403152658446),(1684,38689205319406831163146266),(1685,6863008500583537827867),(1686,500916914291154791764347745899745070415906),(1687,7674552679528794251400),(1688,4722884448507799199770),(1689,6789163011584847675537),(1690,995412625906122888),(1691,8412526040113757782044),(1692,1135035763588341853),(1693,122407096840672632358789126),(1694,1053955565656727567),(1697,5801348568476083368658188902981664),(1698,47524322924691855586526018587576713263),(1699,16980402344),(1700,2596388618048149606709343794995214),(1701,702640713216827423),(1702,139104865288312),(1703,128654941421725),(1704,1053944029912563869),(1705,9298167906338033598497),(1706,7600896314764337471503),(1707,828762948428308624),(1708,927820693310414895),(1709,539789009958180624066190499854),(1713,871556941372245885759537807384),(1714,8264843959342521901073),(1715,6862891436128740794384),(1717,309514329630138465305269288977),(1719,981883686357368922),(1721,702645111263338527),(1722,711654513232846881),(1724,4722803383716452884512),(1725,9150566947541339070491),(1726,9150422813660022513722),(1728,810742502202146832),(1729,54408008319310178454085665),(1730,9298275989428407902297),(1732,9298275991627162722397),(1734,16711491729),(1735,136901480030377),(1736,7140022261010161634711677545709600),(1738,711652313672720417),(1739,91281943089141334170525734),(1740,7600761203479598972961),(1741,76170370100764090078830625),(1743,1089973376754573478),(1745,6789212565475876470904),(1746,1089965679099224178),(1747,119858043002970),(1748,76473745663674068514472104),(1749,34231393810884068181906870472183898134),(1758,9298253517066379665591),(1759,47524079486250547640262190856686264342),(1761,1058470721767563474),(1762,76171477315283915686486194),(1765,623996742240606324399093170361)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574694,get4 s2574694 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574694 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc7c19283631745 0x964150828c88af 0x176c18e869303fe 0x2a2421c83d90bb2) (w 0x32a452983f50ade 0x128c3dc87a50f5e 0x1eb422687c10ce6 0x56c3e1824b0f7a)) (q (w 0xe409a82cb006e 0xe601b803908ae 0xe40adc51518d5 0xd746434037806e) (w 0x353a01cc75b06c2 0x7d45f9424b86ba 0x2dc00481f58026 0xd741b0800f0426))) (q (q (w 0x321c1ae8d74851b 0xdb4140873514ea 0x1d3c1ae8cb48597 0x11360f08d4b063b) (w 0x115e3c581611071 0x16c22a0c9b70519 0x48c60a457f9a5a 0x54424182e88bb3)) (q (w 0xba60918c4b0922 0x48c186822d0bb1 0x16643bc45d98ef2 0x322a2fac0370bdf) (w 0xd841ae836d0566 0x17642fa82e90f4f 0x24aa2ecc599006e 0x1c9a2fac2a71212)))) (q (q (q (w 0x10ec1538ae10ada 0x2d0a3f1c0370e6a 0x2d0a42bc541142a 0x14822a0c54104a2) (w 0x236c03786dd1826 0x47c5b98dbf04ca 0xe0c1e58153020a 0x16042e2844f0912)) (q (w 0x26dc28a8a8b016e 0x2da419186090cc6 0xa1c2cd8ae10a82 0x15045bd85d90fc6) (w 0x47e3f18ae10646 0x54e4db87c90c9d 0x47c0a9820915ad 0xe208fc5d9050e))) (q (q (w 0x29d454582b700aa 0x1da43b3877f0596 0xe605d87730ebe 0xda40a9c2e71515) (w 0x2d0c15982b1051a 0xa1c4db811f0072 0x27a201cc5d9006e 0x23bc37d811f8ade)) (q (w 0xdc3be87350eee 0xb2e604836c851b 0xe414682871aad 0x48c248428d8bb2) (w 0xf2e1f28b0e8647 0xc3422f82490a35 0x1c9a124c1230922 0x10c4451844f8ade))))) (q (q (q (q (w 0x2a2c6488c45016e 0xd741b6829d0566 0x122614383610b36 0x1f441598d0506d1) (w 0xa1c244851b86da 0xe614680390bb2 0x15065458c2d0c9d 0x15022c0c35d14ea)) (q (w 0x1c9e4eb8a8b05ce 0x176414380390b02 0xdc3bc4039851a 0xb2c125428d8072) (w 0x2a2c1638c8a8b03 0xe42c047e3850e 0x1714304428d851a 0x1f8a191ca8b0646))) (q (q (w 0xa344eb836d0502 0x1c9a01cc0390bb2 0xa3401c85d9050e 0x1e9a146cbe30073) (w 0x1bec08f87390912 0x1d7442b87c311de 0xe414687bd006e 0x92612483228913)) (q (w 0x1bec08f851b0e71 0x122412487c311de 0x1ef401b875d050e 0x2ac2124c039051a) (w 0x2bb430b87c30baa 0x1c7c244878109b2 0x1f1412487c111de 0xd8464340398072)))) (q (q (q (w 0xc9c192831f0493 0x1dba146c0370072 0x2bb43bd8c7b1b7a 0x1540af82b70ef2) (w 0xa346b9875b09b2 0x1d743b3877f0efa 0xca43b9875f0ed2 0xd9401b8039064e)) (q (w 0x1db42cd87788073 0x19240e2809900ab 0x1d6c0af8d731222 0xdc3b3875d0072) (w 0xc8e0af866e851b 0x12261938123124d 0x1e4a2c0c2b31a6d 0xe9a2e2ca6313de))) (q (q (w 0xc9c17443a7864e 0xe601c828d0bb3 0x358c02a428d86aa 0x1dfc47786dd06aa) (w 0x22fa02ac039006e 0xe9e02a8599074e 0xe9c1438c5306d9 0x19be01c8055064e)) (q (w 0x2b4c10487c9180d 0xe41938287136e 0x10c4281887e8e4f 0x19bc3938d89152a) (w 0xe9c02a803906aa 0xe9e1aa8d7280ab 0xd441a98d8f1a6d 0xc9c1aa89b71686)))))) (q (q (q (q (q (w 0x140c1aa87a08a07 0xe402a81db074e 0xe9e043836680ab 0xd441a982c3190d) (w 0x2bb43bd4503859a 0x19bc38b85028cdf 0xa1c146875b09b2 0xdc3bf85f90072)) (q (w 0xa346b9403780aa 0x159c6104037806e 0x15616685fb06a2 0x33b2146c489006d) (w 0x2dc64887990862 0xd542cd87d10d1e 0xa341438a8b058a 0x122601c8037064e))) (q (q (w 0xb1424483531915 0xdc19382871516 0xb2a146c28d0072 0xa361468037064e) (w 0x2da2162c7991a6d 0xb2e01c828d06aa 0xdb41a883530b01 0xb2c1aa84898f32)) (q (w 0xdc193828d03b6 0x56c01c83570072 0x140cf40378072 0x56e09781ce8073) (w 0xa361bc83e3183d 0x25d2165c43b0e6d 0x9145fe450382f2 0xa1c01b836d15ae)))) (q (q (q (w 0x16064fa826c8acf 0x2dd22fdc2b30425 0x26c53b466f8136 0x1c9e5e28bb08e2f) (w 0x1da652988f11b31 0x159c01b81250e4d 0xbe01789828acf 0x1dce01b8c331781)) (q (w 0x25620adc17902b5 0xdc0ad87730256 0x2cc23589828257 0x2ebc54f415b80ce) (w 0x74c033815b000e 0xdc143812f039e 0x8d4078446b8256 0x11945754235800e))) (q (q (w 0x19c0cf89830ee7 0x8d409781cf03a6 0xdc143812b08d6 0x142095c567064a) (w 0x14606580d10792 0xdc09589ad0e4d 0x73c0ad81d28257 0xdc1438231025e)) (q (w 0x28f40e9415b8256 0x56c118c12f046a 0x159c1928037050e 0x30cc393412b8256) (w 0x4bc508872682b7 0x21fa095c0370256 0x1d52235c7570116 0x9c0614567993a))))) (q (q (q (q (w 0x1c9e0e58c728187 0xf0a3d3c11d0f99 0x7b466343c38a8a 0xfe628483f88a8b) (w 0x2ca23e4c3311901 0x142c53847cd8c4e 0x163e284858e8fc7 0x47a42bc62d19e1)) (q (w 0xe3433e411f8c56 0xfee29f83fa8cfb 0x17c2476c1f119c9 0x142c65e45f1937e) (w 0xaee0f882ba9203 0x2e32484c629156d 0x14246a449278a26 0x4f60ee813c9333))) (q (q (w 0x25722bfc6250afd 0x3ac393495d8a12 0x1f8e31687e28e4f 0x33ca285c50b10ad) (w 0x17ac42d48578c52 0x1b8631786e090b7 0x2662284c5091211 0x1644182490983b6)) (q (w 0xafe28782be860b 0x74a287c62912b9 0x4ac12381cf0dda 0x2fe201bc037025e) (w 0x47c447412b8566 0x1e722c8c8890e96 0x492376c96702ca 0x74c1188a3d064a)))) (q (q (q (w 0x494017495d825e 0x4bc0e781d300ce 0x26661b2819e805f 0x19c4c18aeb08ca) (w 0x266e09781cf03a6 0x16ba4e1cb711131 0x174c25f84bb059e 0x31dc4958c7e8b5f)) (q (w 0xa9c3a949c58e72 0x27a6671885493af 0xf9e2dc859b07cd 0x27ae1ec88f3186d) (w 0x1d724fac1dd0e6d 0x75c3d14a3d94ce 0xd446224a4b8f8a 0xd445cc4a6786a6))) (q (q (w 0xd7444a4a7186a6 0x2a7e0eb8a6294e7 0x27d2556c35d1889 0x7d24faca3d03ae) (w 0x84c6d18009001e 0x26dc2fc83511b1e 0x1db20fac2810652 0x84e39a877718a2)) (q (w 0x1a4a02ac05518a5 0x136e30c81ff09b6 0x2222376c6ed1115 0x30fa55bc79b02ca) (w 0x1dfa55dc3d913d6 0x1eda55fc77b141a 0x2b065b4874d1aca 0xdb415682ab1559))))))) (q (q (q (q (q (q (w 0x1d5c1d387c2955b 0x1d441d387bc95a7 0x2b8642f85b295b7 0x1bec14e88b50ade) (w 0x75c5694aff91de 0x299c3d087c30256 0x22640178aff0efa 0xd541b5829d006e)) (q (w 0x8c3ff48119022 0xc9464547ff8aaa 0x2044514836d06a6 0x2bfe04c83669023) (w 0x2712584c8730f6e 0x23bc1b3856f0df6 0xd9e14e8adb15a6 0x71c05f813b0c05))) (q (q (w 0x19c432c813d11ca 0x10d449587050dfa 0x180e0eb87948277 0xdc3b88c6b1612) (w 0x203c57649c586aa 0x1e7c0eb87c095a7 0x84c1b38a4b15a6 0x23bc37d829d06b6)) (q (w 0x75c57f4213805e 0x12240ae8c871922 0x5761aa83510256 0x1df43e181d70f41) (w 0x5741ad821306ce 0xbc4e283550fa2 0xdb4408859b053a 0x175c470890282bb)))) (q (q (q (w 0x84e44d889d113e 0x299c5cc8ad30d1d 0xc7c192821306a6 0x57601b815d0622) (w 0x2fc2ff81410bf9 0x1c1437e865911ca 0x20a0c4351256 0xd44610415d82ba)) (q (w 0x1226153875086cf 0xd4c303805506d9 0x50202ac15d059a 0xab464541418ade) (w 0xdb41a9835102bb 0xaac0ae460780aa 0x17fc2b78ca282bb 0xe5c563465998aa))) (q (q (w 0x1c4c1a986588dfb 0xc9418f831111de 0x181c1928a670c0e 0x181c16683668c0f) (w 0x15602a859d0dce 0x154193835505d1 0x2624122897280ab 0x1502174c123061a)) (q (w 0x54a1b3c64f048a 0x54e1b683670412 0x54c0ae8211052d 0x17fa0a9c36d00aa) (w 0x230447787131792 0x22d40a983110ade 0xa745704153917e 0x15bc1b680371132))))) (q (q (q (q (w 0x1efa14bc8ef0df6 0x1de4082812f156a 0xc843a9830b1116 0x57415782c71702) (w 0x41b688430dce 0x1543398671052e 0x173a0aec8b502a6 0x1e7422f8723056e)) (q (w 0x272c29383610a0a 0x22642ea8b911116 0x192c38984a30bfe 0x322c33988ef0bc6) (w 0x15437388430ef2 0xc9c18f831102a6 0x22d42b7815d064a 0xc941b08c4482a7))) (q (q (w 0x54c45f415d863e 0xb9c2ce8a8a82a7 0x367c140824506d2 0xa5e02a815306da) (w 0xda2190c44b0a55 0x167428d87d11456 0x54c02a82970a37 0x16cc67b85ac852f)) (q (w 0x15bc46988d50bfe 0x150457688b68a83 0x10a42628abf094a 0xdc109852b0a4e) (w 0x1c4c1888abb064e 0x23fc37f88ef0e3e 0x22e7c297197e 0x54c2e786078b3a)))) (q (q (q (w 0x7140838cfc8b9f 0x292c0ff815f153e 0x411882a50f8a 0x1e8c458886d0ff2) (w 0x10a42d9859d1092 0x17fc44f85db0a56 0x1bec3898d850ce2 0x9d447789eb0ce6)) (q (w 0x30dc347877f118a 0xc440a980550b9e 0xa5c1928327063e 0x1ba410c8b32820f) (w 0x177c35b86930c82 0x14ac21485408433 0x129437d87130dde 0x8c62f188ef0e5a))) (q (q (w 0x1c4c21682190bfd 0x129424e86ff11fe 0x178c13a8cbf11de 0x238443988530fbe) (w 0x225c44988950ee2 0xec45468a7e8433 0x14ac4e584290a82 0x23bc38982310eea)) (q (w 0x177c46784da8463 0x18042ba85730bba 0x136e477871f07b2 0x177c46782a50afd) (w 0x10a426286170c32 0x129424e852b0a4e 0x328c3bb827509b6 0x1fa442e88a10f36)))))) (q (q (q (q (q (w 0x1bfc47f871f0462 0x29fa13accbf11de 0x32ec295449d88be 0x119453f44db978e) (w 0xc4413a82188b9f 0x16d41928327063e 0xdc66782970b36 0x54c083859d0002)) (q (w 0xa5e15b872284eb 0x136c2e7849d17a1 0x333c01b8275113e 0x41c2ce859b0002) (w 0x16741b3410782a6 0x54c083836d06ba 0xd845ce427580aa 0x2aec2518248893b))) (q (q (w 0x2c041bb83948493 0x138c278820f165a 0x272c29585270cb2 0x92447782130e26) (w 0xc9c18f8311020e 0xd9a109c275064a 0x28dc382424986ba 0x9d6082892b03ba)) (q (w 0x914159830d0e86 0x20dc3d68d550ade 0xa744208767173a 0x22541598c3a8bb7) (w 0x16cc214852b0c83 0xdc2b78cbf0dfe 0x193e1b6829d06ba 0x56403a83cf00e5)))) (q (q (q (w 0xd0405e841504ae 0x251432a86c7067e 0x7740e386690cda 0x4140988b73086a) (w 0xc343a880b5056e 0x26412282b30612 0x1ddc43c8ca30f7a 0xbc00085db0c9e)) (q (w 0xba41b6829d06ba 0x8c203ac36d0fa2 0x8c665f86ff11fe 0x8c42edc3611945) (w 0xc440008ccf0b36 0x16741928327063e 0xc7c19383250432 0x16d408380750622))) (q (q (w 0x401b8ccf0b36 0x1540a982130b3a 0xc3413a875880eb 0xba412282b30efe) (w 0xd7414e80990d1e 0xbc1b687d10f8a 0xc941b08d148433 0x30dc44082190463)) (q (w 0x166c00080751166 0x54c08382130b3a 0xa7404c8b6c80eb 0x25741b687c31b3e) (w 0x166c43f8cbf12a6 0x54c463859d0002 0x712083c07500aa 0x1f0c0af809903ae))))) (q (q (q (q (w 0x41c193877d12ba 0x166c43f859d0002 0x19cc33881530f42 0x41e03a8055108e) (w 0x574556824906d9 0x41e03a8055020e 0x5760e78aa7033d 0x28ca109c12f046a)) (q (w 0x342c3348945052e 0x59410987c303ae 0x173c3be8c61111e 0x146c26d8327064a) (w 0x231c423886b0f42 0xdc44e859b10fe 0x54c083859d0002 0xe9a02ac07500aa))) (q (q (w 0xacc3be875703ba 0xd7414e8c4505d2 0xbc1b687d10f86 0x167400080550462) (w 0x54c03a88af020e 0x1d6192891c80ab 0xb3416183511471 0x133c51941078b32)) (q (w 0x57c64c82b71116 0x54e3ce8c970cd2 0xc0c2e48565092d 0xc82109cdc51b96) (w 0x75c3cf42199396 0x249422542318ef6 0x322a124c9cb0a56 0x1f9c22342758562)))) (q (q (q (w 0x2bb445e42c39312 0x22644608527098a 0x1542cc8001006e 0x342417a8c38859b) (w 0xdb41408369058e 0x1c5d78aea8643 0x26b44c1451b80ce 0x73c0e980670a36)) (q (w 0x54c421451b825e 0x1efc4fa87bf06b6 0x119410941539182 0x105c43d42138b32) (w 0x722327c66d0d8e 0xe5c421864f192a 0x44223845f091a 0x4c402880810172))) (q (q (w 0x14ac21482c3020a 0x9d43838283041e 0xc94193831f0f7e 0x54c00080371132) (w 0xc9c28d859f0426 0x166408380010642 0x1542d08055059a 0x322a0a9c355020f)) (q (w 0x54c02a807506ba 0x1542cc810706c2 0x122c5308a9682a7 0x171c24642138ad6) (w 0xc3444c82130aca 0x2b5c1168a8f04a2 0xe52109c59906da 0xc946a8422d954a)))))))) (q (q (q (q (q (q (q (w 0x1542cc80370426 0x4ac12542138002 0x1540a985990426 0x41e02a85a1020e) (w 0x41c02a8599117d 0x41e1b08a7280ab 0x2d920a9c4cf1419 0x20e43c58743010e)) (q (w 0x16bc3f58a968427 0xd5c02a424b88ca 0xd7c1b58366859b 0x1492190c2cd00aa) (w 0x23ec1b6451b883a 0xc8602a832106be 0xc8a1b3c36706d9 0x2e8c162809903ae))) (q (q (w 0xc8e5ce8c871922 0x25742ec8367064a 0xd8c2cd836506be 0xb3400080550642) (w 0xd9e27085ae8643 0xd9a2d7ca9d1515 0x5043d9436788ca 0x1f0c3de875d0e72)) (q (w 0x4ea0a0c35b18ee 0x20143a188370ade 0x211c42087670f5a 0x15bc2fa413b86b6) (w 0x171e3e187390f66 0x11942708dc306cd 0xd6c6ad85c68c9f 0xe9a09dc13b0c9e)))) (q (q (q (w 0x4ec3de87510912 0xacc109413b8b36 0x1eb45ce864903ae 0x1bb448887670f16) (w 0xba444c82b706ce 0xdb43e883650b5e 0xb340008037005e 0x84e373805506be)) (q (w 0x84a11ac2351335 0x1541af832111f6 0x1d343338aaa8427 0xacc0af8cb30b66) (w 0x1e543b8864111c2 0x20ec43987b7112a 0x2bfc16c43a7853a 0xa7409d82b31922))) (q (q (w 0xdc1748365074e 0x166c017836d0fa2 0x1541af83210426 0x1ce209dc2cd0002) (w 0x27d451e878103c6 0x321c0eb82c4874f 0x4ec1d382b305b2 0xdb43e8836505d2)) (q (w 0xc8402a835f005e 0xd941b183228277 0x4ec1938325046a 0xc841af82130b36) (w 0x4ee16680550002 0x1ed2109c4cd111d 0x322a11accab192a 0x16741af836317f6))))) (q (q (q (q (w 0x270a09dc0550276 0x4ec2a58001006e 0x1bc5038496859b 0xd9c25f84bb0aca) (w 0x1bd216cc46509c2 0x23342ba82270cf2 0x24ac2d882910046 0x254c557825907a2)) (q (w 0x23aa011c7f30dfe 0x1d402a859906be 0x1d602a83570276 0x266c234856901e1) (w 0x16644214227825e 0x2454011866c85d3 0x350c4eb8c95086a 0x1efc3bc87531116))) (q (q (w 0xb641d388bf10f6 0x152c30782f70bb2 0x4113835b05d2 0x4ec2cf859906ae) (w 0x8e02a8075059a 0xd94011812b11d5 0x15409d859906be 0x2602011c13b0b42)) (q (w 0xf8c2d240558252 0x286c078407587ca 0x10242cb40f1824a 0x65403a826b0b72) (w 0x6142f840758a6e 0xe8c4a88394824b 0x6240bd86b48277 0x20dc6908870844f)))) (q (q (q (w 0xb660c58bc0859b 0x332174c45f0b99 0xb3c55c40498092 0x6240c686da819b) (w 0xc8667186da859f 0x1244236838b185d 0xb660c782d88647 0x32b43da851310e1)) (q (w 0x15a60988b6a8813 0x15d63dd851310ed 0xd424a845d163d 0x144c43c45c78016) (w 0x272c2e346418f7a 0x4c434285690aea 0x196609889e08c9f 0x2ac54181911241))) (q (q (w 0x16940988007045e 0x2d04634864f0cb2 0x1ca44d985c6845f 0x161a327c68508ca) (w 0x151c2ba826d07c2 0xd840d9426d841e 0x308c541822b06ba 0x1a1413685c7171e)) (q (w 0x193c29b8007000a 0x15d2136c131045e 0x16e21f0c5c70b36 0xd340d985938b26) (w 0xc34187831f064a 0xd342c9430d8722 0xe44098830b18e2 0xd361318592861f)))))) (q (q (q (q (q (w 0x8ac187831f0365 0x1a145c78391061a 0x4c432783dd069a 0x8bc13683e1045e) (w 0x1934117859d0262 0x1022098c22f0b32 0x221a098c1310ad2 0x4c20d9c7bb0a22)) (q (w 0x193420441318c9a 0x8be0c7872a8457 0x255c136cc110729 0x137c26e84e3152e) (w 0xa3450084bb09c2 0x4c4342812f0606 0x293c2e980cd1366 0xa36232849108ca))) (q (q (w 0xc3635685130fb1 0x2914270860b152d 0x119434283c3097e 0x1374136824a861f) (w 0x61425d836709be 0xc34008830f00de 0xa34248812f0606 0x1a1406685d3149e)) (q (w 0x33623289b30262 0x92e3e285131101 0x12ec27084db0d09 0x28040c2868508ca) (w 0xf9425d84dd072a 0x1ca409889ad03f6 0x1a14066837d0dce 0x1f72066c4651366)))) (q (q (q (w 0xba20c2c6ad0a22 0x117c179426d8bd6 0x1a12146c0110d0a 0x1024146848d0a36) (w 0x6cc0988129030a 0x1022146c0cd025e 0xc0e37382e98b36 0x1a1414687eb15a1)) (q (w 0x61420481b30022 0x4c40668129025e 0xa36066812f0606 0x2aa2181c5e71425) (w 0x262434289ff0366 0xa3424880cd051a 0xa3622f84908367 0x334115864d0365))) (q (q (w 0x4a42d18562819b 0x12ec22e82f28253 0x1b8a0d9c68512b6 0x1efa115c0550262) (w 0x612179c88b0a22 0x8ac20481310252 0x1542cd830c8253 0x4a417481290262)) (q (w 0xf8c45381b280ab 0x2b44342412980aa 0x137445380550022 0x12ea094c6850252) (w 0x144c43e418587be 0x1efc289887a8367 0x6ce0d987c08457 0x1a12094c1290455))))) (q (q (q (q (w 0x99420242e9957a 0x130403685b90a4a 0x3341f285370d0a 0x99602a812905d2) (w 0x2e4c6ac89070381 0xe9c1ad81410a26 0x175c6448429088e 0x4431089ab0ade)) (q (w 0x92c0d986410aea 0x269434284e309ba 0x1fec09181050b36 0x9942ce800d00ea) (w 0x4a406682e900aa 0xca417541238262 0x1d40918a7d0afa 0x137c26e83950b3a))) (q (q (w 0x166c2ba82e904ca 0x4406686850252 0x1a1202ac055001a 0x15417940758a4e) (w 0x15602a84090b36 0x4c409782d9039d 0x112a094c0550247 0x2bc07841418cfa)) (q (w 0x4c44c1813103a6 0x4bc51f8055025e 0x283c19140af80aa 0x4a4057812f0922) (w 0x15609880cd00aa 0x5418640af8b3e 0x61452c40cd8022 0x3cc0338a2281e3)))) (q (q (q (w 0x8aa094c1cf03a6 0x2bc02a81858b32 0x4a2091c123015f 0x48c24880af0262) (w 0x4bc1d480af025e 0x207a02ac0af00aa 0x15602a87ab0a26 0x672057c00b0199)) (q (w 0x2622066c43d10b6 0x48e00580150266 0xc4418d89791441 0x137426f83950792) (w 0x27744d241298d0a 0x17fc38c859d0d3a 0x614320856f0456 0x4144d585d70252))) (q (q (w 0x6cc31089250cfa 0xe54270824b00aa 0x1d426e84df015e 0x15664485750d0a) (w 0x82c107859b1915 0x4a64a580af8422 0x1d402a8685143e 0x26cc1ca40559912)) (q (w 0x1542328cbb143e 0x1d426e84df1912 0x166c17980558d0a 0x284a02ac0550812) (w 0x2a8c509407585e2 0x674098c47f090a 0x4b456541858882 0x15632680548367))))))) (q (q (q (q (q (q (w 0x27820e0c12714dd 0x119c5df422b8232 0x88e0c782228497 0x9964648a1f12a9) (w 0x149a16cc3ab1315 0x332409842e996a6 0xbae1e0848c8263 0xbc61b689bd0e0d)) (q (w 0xdf41bd801516ed 0xc3665d8a0285e7 0x3e607c82b905c5 0x53c0aa82ef0205) (w 0xbbe02a88ee85c7 0x1252187c31b0ef1 0x1d2a018c031005a 0x15469087310112))) (q (q (w 0x12c2166c055059a 0x1cf418fc05502de 0x125401883ae8647 0x1eda1a6c12f1242) (w 0xd9e6ca87711966 0x24a21c8c44d1129 0x4b45b943e18112 0x102602a8022880b)) (q (w 0x113602a8d2318f5 0x14461c4838b09f9 0x2e2a289c0310165 0x111a28dc055043e) (w 0x26cc1164563914e 0xd3401c83ae845b 0xe6097849517ba 0x11321d7c959075d)))) (q (q (q (w 0xcf45b0444d82ca 0x2de432280010102 0x1b8c0ac831b12f6 0x22fc3a9882b0ef2) (w 0x4b424684530962 0x24941e08105023a 0x272c29585630896 0x19cc34680230382)) (q (w 0x1543138a79132e 0x15d618f87be8ad3 0x112c1e0848d08a6 0x15a427a852b0ac6) (w 0x265c226879d09e2 0x15431384c514f2 0x1b4408e8b3a8ac7 0x22fc2188cb70ef2))) (q (q (w 0x244449c86c91132 0x1efa2b4c0550c4e 0x21ec2b488990a1e 0x189c3398a790c96) (w 0x222c262856300aa 0x2d4c1d888fc8ac7 0x15a6451885d0fd2 0xf522bec4490a55)) (q (w 0x142c46743d58fae 0x16e644b87e90b27 0x208c2e3c2211351 0x7fc28583991a76) (w 0x16e42b788d5119e 0x114c257837107aa 0x5cc0ac834d14fe 0x162c2c685df0a7e))))) (q (q (q (q (w 0x1e942c9434d80aa 0xd343d987b70f5e 0x11fc5e7434d82de 0x2f742cc839994fe) (w 0x150c61043d58ac6 0x15bc46a458b8422 0x8e4349856903fe 0x14fc2c685df0bba)) (q (w 0x185c62b837107e6 0x114c1b084af0c32 0xf04515848d1842 0x162c5a984470762) (w 0x13140e08a310b3a 0x14ac27886270046 0x11a416943f380aa 0x29fc108858b0ad3))) (q (q (w 0x2c340ff458b96a6 0xf4c2c682a90bba 0x2142d685b30c7a 0x1ce40b981710ade) (w 0x1ecc3d787a50f56 0x12c425787b90f7a 0xf042468453063e 0xfcc2c583b10892)) (q (w 0x1b2437d87130dde 0x23bc396899712de 0x10a42cc8a791222 0xcec26283d50a56) (w 0x15431380230ac6 0x41538968810b 0x5640e880810b3a 0x114c18f84b10f86)))) (q (q (q (w 0x11241e08757091a 0x162c45c882f0a56 0x29e41ea8085132e 0xcec26280230b32) (w 0x21602a85630c4e 0xf41cd82210049 0x1614535881f0eda 0x23c2012c1fd10f2)) (q (w 0xbfa01ec89711c6 0x5fa0fec3190436 0xf40fe8823168e 0x14fc1a685dd004a) (w 0x19cc34e86190c2e 0x24e453c896f132e 0x5cc39686ef1222 0x15408e810502e2))) (q (q (w 0x8c0e881cf0102 0x114c25784b102b2 0x189c53c899714fe 0xe742e3402580aa) (w 0x5fc285849907a6 0x1ef43d987a50f56 0xfb401287b70f72 0x12c425784fd02e2)) (q (w 0x29fc229847f063e 0x265c28884c50046 0x1bbc488893914f2 0x158c04285990e5a) (w 0xf4a012c0550c4e 0x105c24d84a1073a 0x74408e80810efa 0x1f0c0ac8171167a)))))) (q (q (q (q (q (w 0x114c18f84b1095e 0x21fc45687f514fe 0x10c447880551172 0x1b24012889d10fe) (w 0x131453c8911132e 0x2142cc85110c4e 0x111a012c0550ac6 0x87c6cb84491636)) (q (w 0x221c295859d0002 0xe6201ec0551112 0xa9c303408597ba 0x1124214874b0b66) (w 0x221c0428b530a56 0x223c2cc88890ade 0x5c602a88ef0df6 0x155411d88cf0c2d))) (q (q (w 0x126433b86750a62 0x5fc536850b0b66 0x10b40b888830862 0x25bc49c86fb0dde) (w 0x29e448888ef0e5a 0x221442785b5098a 0x22242b788710fb6 0x223c31385630b32)) (q (w 0x1812012c055004a 0x13c427a8cc917e2 0x284c2f6852a82e3 0x12544058b5282ff) (w 0x14aa01cc12f0072 0x86e0e48105124a 0x88609783af0929 0x284a11dc27f0b01)))) (q (q (q (w 0x156c302434d9992 0x8ca1ccc4850fd6 0x15dc1d28c310b82 0xe5411681710467) (w 0x33242d083990a0a 0x17541778ae68733 0x14ac1cc817f0737 0x9466484c51396)) (q (w 0x15e42cc8d4e8733 0xd321cec50106ba 0xe64288839d0736 0x14aa012c025098a) (w 0x2d4c0b8822d0466 0x143a0b8c4f109ea 0x15742e4422d928a 0xcb42b442338c0a))) (q (q (w 0x2ac430485c90b96 0xe6e664817e8733 0xe761998a1517bd 0x5c62d08cc902e1) (w 0x2302012c6270049 0x231a1d7c0250b32 0x25a40bf83d38c56 0x1ac2c382a70b82)) (q (w 0x1a400085a50102 0x21bc0bc897b16f2 0xe40968a171062 0x111c3ac89251176) (w 0xf04246846909e2 0x1544598b530a56 0x22436a831e8073 0x114c01c87c502de))))) (q (q (q (q (w 0x24943ac848d020a 0x2d4c29584470782 0xcec262808509e2 0x9444888811166) (w 0x24ea01cc055075e 0x24d4082851b043e 0x7440e780810062 0x265c34e84b102b2)) (q (w 0x8844188a790ce6 0x21602a88bb098a 0x11a404283230f89 0x227c53f862f08a6) (w 0x13141d780390a22 0x9602a80251122 0xb4a01cc0551529 0xab45ef40858046))) (q (q (w 0x8861b08c9082ff 0x176a191c08b12d1 0x31921d7c35d1b1a 0x2c5c3ce43d58662) (w 0x4bc5bb43f380aa 0xfca216c1c10922 0xfce02a8a79132e 0x1e42257c3c115e9)) (q (w 0x13d6439887107f2 0x12445bb80ed0ba5 0x27ec06f8a628a1f 0x15443a87910f66) (w 0x103c64b87be8ac7 0x34a41da84710ac6 0x15d425985210a3e 0x265c32489391132)))) (q (q (q (w 0x1546558a791222 0x1544af81c28ac7 0x16061c488068aeb 0x1e522c5c4310f65) (w 0x29522c9c0551542 0x2a642d945b99956 0x23c42b7849914da 0x1e343cd850b0862)) (q (w 0x2c5c27a87a10f2e 0x244436e86fb0dae 0x13d602a851511de 0x223c6a2862d1225) (w 0x158a2e0c0550676 0x158e44c85c10b6a 0x18ac2e584690109 0x8442a189b3115e))) (q (q (w 0x10b2042c055129e 0x2a52216c48d0aca 0x267c44c8663194e 0x125408e8a2f00aa) (w 0xb4c2e5856503f6 0x13fc201840b06be 0x13143c2842d08fe 0x7044cf80230676)) (q (w 0x340c2e5442d80aa 0xcec0e0842d0dce 0x10b602a899f0046 0x12442e6811705a5) (w 0x351c02389308b83 0x11fc16981030b96 0x2b046ba85c108d2 0xcec26288990ac6))))))))) (q (q (q (q (q (q (q (q (w 0x2ed22b1c0550046 0x42d08a7f0ad2 0x267c011842d0ac6 0x941af833b010a) (w 0xfcc445442d80aa 0x158e315887e87e7 0x223a2b4c62b117d 0x15a41f945c18c56)) (q (w 0x14ac1e0848d08a6 0x16e602a85b887e7 0x131421683f30b01 0xfcc1b2802487e7) (w 0x10b631587c287e7 0xfca2e3c1d9002d 0x15241ca43f38e22 0x21627784f3010a))) (q (q (w 0x1e8439b82a7089d 0x1b5c2588b17156e 0x237a2edc0551222 0x222401e856f043e) (w 0x1b6201ec88f1042 0x11ac58b82a712d6 0x18ac3d08cb90eae 0x172c296803d0bb6)) (q (w 0xf0424684530c36 0x14ac5188429088e 0x7042cc859d0002 0x2141c684ef098a) (w 0x15419d802507e6 0x11ae405848c807b 0x1e4c3a581d91ab5 0x1ed402a88710132)))) (q (q (q (w 0x15f423584530b72 0x16e631588b888d7 0x1b1c20b85a70aa5 0x724335866d0dde) (w 0x143c08283970a5a 0x15419d8491091a 0x1b64338821a8bb7 0x16e42ed8453063e)) (q (w 0x158c2e0842d1956 0x16642be835b08d6 0x42628085007a 0x941f9833b0b3a) (w 0x13d42c9403d80aa 0x243c6cb421b933e 0x28bc5c4446b8b22 0x24fa27ac15d023a))) (q (q (w 0x13d43da8d4503b6 0x2224218821f08d6 0x21c444187931042 0xfb4201840b0436) (w 0x114c234847f09fe 0x16042cc899f14fe 0x430784c5007a 0xcec01283f30b3a)) (q (w 0xf6012836500aa 0x105c31584350ead 0xd6c0e4866d0d8e 0x4bc1cb842d1956) (w 0x158c248848d020a 0x17641d3421b80aa 0xc7c36c86711236 0x114c4cd842d06b6))))) (q (q (q (q (w 0x13dc042857d0436 0x8c4d6899f0b82 0xfcc2ce8001007a 0x154012833b098a) (w 0x2166558340807b 0x179412a8d470731 0x287c012833b007a 0xf631383d2804b)) (q (w 0x1f0c41781611585 0x86e02a877d0f42 0x1d021cccbd30a01 0x2f821e9c751043e) (w 0x15434443f38e5e 0x13d648f87d488d7 0x210a133c26703ed 0x941cc850186aa))) (q (q (w 0x21022c9c59d0b23 0x20643a188050646 0x2d4c011857d0b32 0x20dc41f85910732) (w 0x9442488470c4a 0x3382191c0550002 0x113c2a084990542 0x13f41f6843111e2)) (q (w 0x1c4c377850b1636 0x23bc39689390df6 0x210401b88191222 0xc8c28885991076) (w 0x211c31285930002 0x20dc41e88331092 0x164401284c50f9e 0xde1cc835500aa)))) (q (q (q (w 0xc8e10f8cb10f79 0x30c42f483330939 0x5c4012852b0736 0xd541cc8cc916a6) (w 0xd320b8c0370732 0x18a453c896f1522 0x9426288491076 0xdc0b885110b32)) (q (w 0x227a01bc0550b22 0xda0b8c62f0c4e 0x24aa01bc39906aa 0x2014315856f13ce) (w 0x20dc3a1808b108e 0x1542ce8001004a 0x291c1b18c848733 0xe642f282e512e2))) (q (q (w 0x42cc8841043e 0x253c421859d0afa 0x9440c883f006e 0x94421439980aa) (w 0xdb412980d48737 0x20141b1835f173a 0x33d436843ed853a 0x79438287670d1a)) (q (w 0x10c41f686e10b66 0x1eb46aa890887db 0x87c218856f07da 0x13fc00084030816) (w 0x20e42628b1b0b3a 0x20ec423862d106e 0x1664420878b0b02 0xe6c02a8025006e)))))) (q (q (q (q (q (w 0xd9401283991032 0x16041a643ed806e 0xfb438783650bca 0xe6601b83990736) (w 0x29521cdc0550e59 0xd5c1cc43ed80aa 0x9344b84399806e 0x211c3158022849b)) (q (w 0xd5c1cc802500aa 0xdc1cc892f006e 0x2c6c5f54023943e 0x21fa012c02314fe) (w 0x277c391403793fa 0x2c0c5a9415382a6 0xd044ef8a0c8733 0x70e02a81c28683))) (q (q (w 0x148a0e3c055038d 0x15428f449d80aa 0x71602a81c489fb 0x245a0e4c0550391) (w 0x15425944ff80aa 0x12c602a84b08967 0x147228fc0550a41 0x15425a451d80aa)) (q (w 0x105602a8414896b 0x104a20bc055082d 0x15420c441380aa 0x148602a87308833) (w 0x294a291c0551369 0x154479454180aa 0x164602a8a628b03 0x18022c9c0550c89)))) (q (q (q (w 0x15433945d980aa 0x17ae02a8a788bb7 0x188a2f6c0551221 0x1541a2460180aa) (w 0x181e02a8696868b 0x2cf22dbc0550b6d 0x15459c461b80aa 0x602a80008c43)) (q (w 0x2942311c05511f1 0x15458b464180aa 0x193602a8a888c8b 0x184a327c0551585) (w 0x15464b461380aa 0x199e02a8aec8cb3 0x31ea339c05512cd 0x154660467980aa))) (q (q (w 0x1a2602a8ca88d0b 0x32fa34bc055193d 0x15451946d580aa 0x1a8602a86a08dc3) (w 0x276234fc0550d3d 0x1544b446ed80aa 0x1c1602a8d288deb 0x3642387c0551689)) (q (w 0x15409e471980aa 0x1cae02a8a5a827b 0x1082396c0551a61 0x15455d442180aa) (w 0x178e02a85e28e63 0x17d239ec05514b9 0x1546ad45f580aa 0x171602a85c48fcf))))) (q (q (q (q (w 0xf623f4c0551285 0x1546d543d980aa 0x1fd602a8a7a8fe7 0x35e23b4c0550ed1) (w 0x15422747fb80aa 0x201e02a8d20889f 0x17b202ac0551a2d 0x280c012480b9a4e)) (q (w 0x20461b08da4804b 0x368a249c32d0925 0x282429242c7858e 0x70c4f78cae907f) (w 0x6660cc8d1c90b7 0x71a450c6270d1d 0x21c0e348af8112 0x2b5c0608b429167))) (q (q (w 0xcd408e86d102aa 0x1bf637e84168183 0x2cb2463c0790371 0x138c1cc48cd89c2) (w 0x1ada1ccc8671156 0x105a469c49b0942 0x49c35948d5872e 0x237e5bc81d3025a)) (q (w 0x105a475c47113f5 0x132428f48ef8132 0x10ec05f48f38856 0x23ee0af81c491f3) (w 0x1054669805f0c7d 0x36c35749038a3e 0x265428f40db88f6 0x27c04d86b288f7)))) (q (q (q (w 0x24262bc88b6920f 0x7a4487c11d0ef5 0x1aca488cce30eaa 0x237a08ac119022a) (w 0x1dec0f48755120e 0x4560938911022a 0x4543cf81e5121d 0x243e1598da4822b)) (q (w 0x2446198832b1731 0x1e7c1b0890f06da 0x7840ed877b0eaa 0x45608a87c103be) (w 0x3f4487ca751731 0x3692489c3611222 0x244c48ac14d008e 0x1d543cf83611222))) (q (q (w 0x73c3e081e103b6 0x244448a4913822a 0x2e6248ac361035a 0x24543cf49179a66) (w 0x4540f081db0eaa 0xd8448849159226 0x5dc359802702aa 0xa42013c1d300ce)) (q (w 0x23b4285861919ee 0x142449c868d0e3e 0xbbc416870f0ce6 0x230c20485ed0bb6) (w 0xd8c5a188c5133a 0x1fc443288a90562 0x142e26688130a2a 0x2234285891102a1))))))) (q (q (q (q (q (q (w 0x624073818b108a 0x30f4052890710fa 0x9c3cf81e70eaa 0x24543e081d30102) (w 0x9e08a891302b2 0x73c0bb890703a5 0x7943e087550f3e 0x9c3bd81df03d2)) (q (w 0x19c42ed4027822a 0x33a2285c1c9022b 0x9c44d88671156 0xd740bf8b98920f) (w 0x166445b491386c2 0xa4449584170a9e 0x21f43aa82a70ace 0x24ac1cc8c3e8a9f))) (q (q (w 0xe6627b88c50c4e 0x230c1cc82a9188d 0x22f42a780011226 0x1b2434686fb0e3e) (w 0x21942f685db05de 0xec426287550fe2 0x189c43388ab16a6 0x9c44d84f7118a)) (q (w 0x2d4c214844110fa 0x22ac48385270a56 0xaa6013889b10ce 0x112445e85990699) (w 0x219c2238527090a 0xaa43cf81e30eaa 0x9c44d88ab0ef6 0x12940fe88ce8733)))) (q (q (q (w 0x1cc42ff85ad0272 0x1fc443288b7187e 0x1a74461831b0c1e 0xbbc38986fb0bb6) (w 0x102441688bd0b32 0x14ac3bd84290732 0x226a0fec0271136 0x22ac68680270a56)) (q (w 0x1d54013889b10ce 0x1dec154879f03c6 0x23120fec1fd118a 0x219c45586271a1e) (w 0x22da1ccc0271136 0xe640fe454f8b3e 0xaa43cf81e30eaa 0x23b414841fd8ef6))) (q (q (w 0x176c339870f0d1a 0x219445485670553 0x149c0d7814e916f 0x81c10680c3119f) (w 0x226c0e981fd039e 0x9c44d852b004e 0x7f2483c1fd023a 0x30c4bc4913823a)) (q (w 0x74c293852b0f92 0x226c48389111226 0x7f2483c1fd004e 0x244e013889b0f92) (w 0xa0448981a91731 0x1ca489c1fd06da 0x10435986d719ae 0x53c07b85ed0186))))) (q (q (q (q (w 0x121c23f888d0336 0x1d5422484471406 0x211416a879f03b2 0xd4c141827f06c2) (w 0x13143e088671156 0x230c31585270a56 0xcc419a832b1222 0x9c44d8913064e)) (q (w 0x142a020c90703fa 0x7643aa80cb0102 0xd84422879f02be 0x18ac1b583530506) (w 0xcd4488814b1186 0x41448387c103fa 0x166c43e40f78082 0xb5645e80990337))) (q (q (w 0x17b40af86490392 0xacc4098a71108a 0x7643aa8b970732 0x41448387c10f3e) (w 0x10607b836d0082 0x1041ae87c91731 0x226c07b836d0502 0x34ba013c1fd004e)) (q (w 0x16740004041813a 0x7f610e82ba81ef 0x2362193c8d5091d 0xe5c4774399854e) (w 0xa0414180d491ab 0x1b2c33881c491b3 0x244e2cd86e6920f 0x149a2adc55b0dcd)))) (q (q (q (w 0xaf4180491589ee 0x2486081814e923b 0x24be00680711799 0x2bea483c9070829) (w 0x21c0e2493188fe 0x171442d8838926b 0x216e262851e8b8b 0x113237fc6ff0c01)) (q (w 0x189c440444d899e 0x1b8626786e09277 0x193a49fc9c90bd5 0x129415f464f82c2) (w 0x12961c58920857f 0xb5a490c4cb14c9 0x10ec28f494381ea 0x2556218849c92a3))) (q (q (w 0xf24acc31301c1 0x280c293495d86ca 0x259e4eb829092bf 0x37c238805b0d5d) (w 0x1b5c382864511ba 0x17b432481c5003a 0x15041da815f0c0e 0x136401c405b8072)) (q (w 0x175c30946458c52 0x1c161a881988d5f 0x87c46eca870bb5 0xd1615e834492d3) (w 0x25ae39a831b0ead 0x7d619481f506d9 0xe7a4b9c6270bd9 0x18403f49818766)))))) (q (q (q (q (q (w 0x2c6203fc0d301aa 0x1f945df40d387fa 0x201a3f2c00d0326 0x15ec1e64983821a) (w 0xae0158494879b 0x130a2bdc0990831 0x1dda4c5c4c113aa 0x26563de889703be)) (q (w 0x1eda4cbc48108d9 0x198c61d499b97da 0x1403d8050933b 0x1e1e3c3880880f7) (w 0x246a404c11511f5 0xac41b6491b822a 0x251415b8084934b 0x33ba4d5c6690612))) (q (q (w 0x10d420b49ad9992 0x26d6157836c9367 0xdb24decd091735 0x300420449c38556) (w 0x102419489c2938b 0x182417a8c909387 0x270c20483290452 0xca44db89bc8453)) (q (w 0x10245f980ed109a 0x1024194822906da 0x23da114c5a3138a 0xcc20483290b3e) (w 0xdb41408c5c91ef 0xb1c6cf49bd8256 0x17e41b682b30562 0xb1e2048bf30652)))) (q (q (q (w 0xb1c4e1c39d15ad 0xb1e204832911ee 0x2b5a47bc2811b45 0x2712122c36d048a) (w 0xb9c47b42c7858e 0xca42fc836d0256 0x8a419489c291ef 0xbd455849c58812)) (q (w 0x4ac1408c911393 0x8a416389c506da 0x26f2114c4090652 0x26dc313888106be) (w 0x167c2d742c78652 0xb1c19489b506da 0xca45f9830b0066 0x18ac62240338452))) (q (q (w 0xc2e1af82c786c6 0xca095c03d0256 0xce114812b11ee 0xf44cf886b1299) (w 0xe742b1862b0416 0xc2c01e45638452 0x2b5a2d7c5630452 0x16bc19485630066)) (q (w 0xd8c1af8c9091ef 0x23de2b188f70b46 0x23dc49d85a315ad 0xcc2b185af0652) (w 0x189434740338452 0x189c4624229988a 0x10241ab803c8ac7 0xcc0fa80330b5f))))) (q (q (q (q (w 0x7d604387b68067 0x1722113c18d044d 0x18bc4a845c98bca 0x24ee317895491ef) (w 0x4c2078c9a701e1 0x81c03d41318716 0x254650f8a7e80f7 0xc124aaca1f1809)) (q (w 0xe2c181430587ba 0x4ee1bb813a8607 0x24ba1eec38b1635 0xf24252492f80de) (w 0x1fd631487f4894b 0x1d2227c62b089d 0x287c01240759992 0x1cc63158730804b))) (q (q (w 0x178a481c6291205 0xe4c18145e38c56 0x3e618980f88607 0x1aba1c9c38707b9) (w 0x18bc3fd43dd8c4a 0x1cc62fc87308d5f 0x1fee198832b0011 0x10224d3c1650f29)) (q (w 0x138401e49bd933e 0x26f429389bd0812 0x27163158756937b 0xd7c0008bfb058d) (w 0x4ac4e2803d0116 0x2245d140338066 0xcc20449d59b02 0x275e31587a08067)))) (q (q (q (w 0x211a4aec95d0811 0xc9401749d98c56 0x7644d58b64805f 0x275c4e2802f085a) (w 0x4ac4ec824512ba 0x16bc5fd8033064a 0xb1c20489bd0b82 0xbe204803d06be)) (q (w 0x26bc6d183070611 0x272401783290bf2 0xbc194836d0502 0x27e2017c02f073a) (w 0x1e52019c74d1196 0x227c41d8883089a 0x91617a86088257 0x1dc2119c5e70465))) (q (q (w 0x2082163cd750c06 0x1762183c76f021a 0x5bc41b43098636 0x20ea192c7b310e2) (w 0x220c41187711306 0x115c0e243298f6e 0xb442e944098cb2 0x4540e2445788d2)) (q (w 0x16be4cd8038822b 0x21c43a481e10e39 0x43429046038f66 0xbfc16e80e08cb3) (w 0x319c3e1471d8602 0x133402d495d8f7a 0xa161428a9280b7 0x2b022d7c5af0f6d)))))))) (q (q (q (q (q (q (q (w 0xf8c092498386ba 0x109c1cb8556824b 0x1bdc10f80810b56 0x23122abc4290a36) (w 0x13407245ab98c6 0x3ac0fd85d2809b 0xf9424884bf16e6 0x3964828465006a)) (q (w 0x13f424e842f19a5 0x54e15e815287cb 0x92401c2571005 0x1efc3dd8be30b36) (w 0x1ec42e386b49357 0x171e0058011002a 0x1eec3a781d90f31 0x33ba3ddc5c7129a))) (q (q (w 0x76416249bd8f1e 0x27261af8ba31b02 0x82c198804d129d 0x13627784f70412) (w 0x253c2708023165d 0x1eec02689c9041e 0x82627b83a70b8e 0x1e2a3ddc9d51921)) (q (w 0x253a4e4c1611956 0x275627b87990f1e 0x272664a89c91071 0x277e3a981d90f39) (w 0x12e159804b00fd 0x208203fc5e504a9 0x1fc6d442559a56 0x154e3ff855293cf)))) (q (q (q (w 0x1ffe18d802f0f11 0x19424f5ca010045 0x7143c480571642 0x23e405e8291007e) (w 0x254c09e8649005e 0x14842f685db0caa 0xa9c36a8623010e 0x1e043d1878d0f06)) (q (w 0x202201fc0bb0596 0x10ec3224057810e 0xfe01f80570f8a 0xfc3ca80570f6d) (w 0xfe0b880bb1582 0x24e447b81a70179 0x36a202bc43b0cae 0x25c403f8cc905da))) (q (q (w 0x2f6040872a80ff 0x97206dc3b901b5 0x247c5a5413d8d06 0x9762be8a02834f) (w 0x1c3a03fc28500fd 0x1c0a142c67311da 0x16ca165c17d1986 0x27444ae42ed8dfe)) (q (w 0x3324161852a8773 0x19562be895e8ca3 0x33e2341c66f0d69 0x18542c68b4d05ba) (w 0x17f4121857319a2 0x1e343c187970c9a 0x1c7c38984d10bae 0x18ac1cd870b05de))))) (q (q (q (q (w 0xbc66a87888487 0x127c66986150b1a 0x1e5c177871f0486 0x175c315878d0f06) (w 0x15ce2c087a08487 0xe6c385852f01c5 0x1b34177871318ce 0x127c66886770dd2)) (q (w 0x134426a82430ae6 0x18ac3c687971756 0x1e543d085d70c1e 0x90e33387a081c7) (w 0x203c12140e381c6 0x8c59540e381c6 0x4b409386da8487 0x28c438885cc89a3))) (q (q (w 0x1e9c0f480168ae7 0x25422fec127025a 0x1b0c20942eb85d6 0x22c3a946158dba) (w 0x26c03d464d90f6 0xd741b0801280f7 0xe54119848c8d9b 0x25ec05589408467)) (q (w 0x132c01c478d83a2 0xd4c48848098c52 0x4b40c686b291f3 0x1aca4aec1d303a2) (w 0x73c0c6895f8062 0x1aca4f7c24712ba 0x27bc0e5802d17aa 0x72e017824712ba)))) (q (q (q (w 0xa3a37fc6ff0afd 0x1aca235c56708d6 0x25760d98ce308c2 0xd44017824705ad) (w 0x153e37a854e93df 0x27d631383571189 0x21c017882d0a9e 0x87c484454f854e)) (q (w 0x19ac49e830114e2 0x1cac18d80551186 0x1cae017882d021a 0x542484cb67009d) (w 0x9c395877b11f2 0x1d54043854f10fa 0x27bc3e082b71026 0x245a2a7c0e901da))) (q (q (w 0x243a395c8f906a6 0x2f4203490f86a6 0x94c1aa877b0462 0x20b41888b990566) (w 0x1cac4878353005e 0x3b416480e90a9e 0x27bc3e082b7001a 0x176a05ec02f163a)) (q (w 0x230c1ab88c50c4a 0x29d453840e98ce2 0x24d2118c3531222 0x9c49a42c983b2) (w 0x204c07482310eaa 0x176c346839881d3 0x95c46186250eaa 0x23144098231069e)))))) (q (q (q (q (q (w 0x2f4074815906ae 0x23e45eb8a70817b 0x25fc31b818d0d66 0x29c205ec0bd0f82) (w 0x2f419a8b43142a 0xbc32c882c817b 0x72c3e040e98ef6 0x9c4fa80bd01d2)) (q (w 0x3a62cd88bc817b 0xb543e0423190fa 0x2f640980bd0396 0xd8c1af839d1731) (w 0x72e2b1862b1186 0x5640b781d10f81 0x21c013891a85ab 0x153e3aa888d0f82))) (q (q (w 0xdb4188828505fd 0x1a74154829d0c4b 0x5e44af42a98bb6 0x4140e781d302ee) (w 0x20b445488650552 0x237a0bbc54f005e 0x21142a781770102 0x34ec18981fe82ef)) (q (w 0xcf410e82170b26 0x1a34147829104b2 0x7f417f41ff8bb6 0xa7c1b683110b26) (w 0x1dec0ff829d0546 0x73c0408105023a 0x5dc0ac817305aa 0x21943f885db0d3a)))) (q (q (q (w 0x2234017882d1152 0x21140e5854f0eaa 0x290a0bbc813017a 0x3a42b382a9020a) (w 0x153c0bb879f02ca 0xbc41688a910ca 0x2f40e5888d108a 0xb6c4e640e99026)) (q (w 0x96c12c821d042e 0xac414782911732 0x21943f8829d0566 0x5de017882d1152) (w 0x8e43bd810f0575 0x22a44328b991222 0x194a0fec02f105a 0x11d41e8807708b6))) (q (q (w 0xfb432081ab0c2e 0x7f41b188c50b56 0x1c3c339825b04b2 0x35c0bb8a2906da) (w 0x74c033819f0102 0x199405d8105039e 0x25bc2ed868d0bda 0x21143cf81650bd6)) (q (w 0x189203bc027111a 0x230a06bc5db0d3a 0xbfc1888319048a 0x19cc14282590576) (w 0x20b42ed869d0e1e 0x2e6443288a9005e 0x24406b82b30562 0x219403b82a9012e))))) (q (q (q (q (w 0x594017882d1152 0x1de44688450f3e 0x1f04048c0271a15 0x1924446884500ee) (w 0x219c4558ce90bda 0x204c45e80e90336 0x23aa03bc1cb017a 0x1a7c1fc8541085e)) (q (w 0x23cc36b88a9099a 0x2312074c5ed1272 0x157c01c84cb06ca 0x5de013840d12ba) (w 0x3a420780df0551 0x1334320869f07f2 0x9c0bb879f02ca 0xbc41688a910ca))) (q (q (w 0x211206fc5ed0dae 0x192444680bd0122 0x72c40982310bda 0x24406f87c08123) (w 0x72c03b889b0462 0x2f44228813111a 0x159c02b88b680ef 0xa745cc82b30eaa)) (q (w 0xd941b6879f06be 0xbc41683631222 0x18da02bc0270c5e 0x231426c879f02fa) (w 0x2f4422881300ae 0x2fa45cc405780ee 0x1e7c32288c506c6 0x128c461839d1022)))) (q (q (q (w 0xe431180570ef6 0x18bc2f68027081a 0xecc33b40578862 0x2994477847707e2) (w 0x26421886af0e66 0x24e408981c50e2a 0x17b429086490d92 0x15c3e08099004e)) (q (w 0x22a443287f10c5e 0x2f4422802f105a 0x200c20a40279026 0xa9c36388bd08d6) (w 0x159c62f86d5142e 0x23142b1852b0eaa 0x149c50184e10afa 0x226c4558867081a))) (q (q (w 0x66c4098077004e 0x63c4ba4027917a 0x1de086805480af 0x188c263842f0d6d) (w 0x24e447988d30a82 0x195c05f40918bda 0x131459b8732817b 0x131423d8414817f)) (q (w 0x37e26184bf079e 0xf3c36e885b0975 0x5640e2890711b6 0x167401340df81be) (w 0x10041fe80ce804f 0x2a1417f40cf87d2 0x5de218864481d3 0x112a013c0271179))))))) (q (q (w 0x1bf20cdc52b0b3e 0x7220d5c8af0112 0x119459341cb82de 0x7fe011852683fb) (w 0x8c6242847f0b99 0x8c3bf8667004d 0x339c50184c5129e 0x1dac3ba857d0a4e)) (w 0x1d8c153844e848b 0x1de42cc87770b3a 0x91439a852b0852 0x2458efa)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1425454),(1,1825580289944514897476308764278790),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(17,133605495619790),(18,8486529218331325087944),(19,1982578),(21,10067452039),(23,183),(24,1171591),(25,747783489994383614051980009510),(26,1720455),(27,9298276038911934242894),(28,576514084792041504),(30,16913465473),(31,76170591488721166876925969),(32,7674777866107433869448),(36,7674750842310646415500),(37,524949448326766572244862992529),(38,9335065932722246852761),(40,53198934853679317580349574),(42,10551893420373096783894),(43,120410416078987),(45,21269676413706892252499262635289862173),(58,9298280542513173078216),(59,86441110935733452277014553),(61,6494033124102673408139),(62,66498447057536491931697290),(63,139104933011676),(66,11585266932798737309746),(72,8275540061166663158907882950623257),(80,936862535503716487),(87,1876175),(90,927837191354318991),(91,1026919683100868776),(94,129660245848911147956289544),(95,100953386305333496042348558),(96,1121491976002461849),(97,114910240563337),(102,626471110756047178741516460226),(103,579418205555438929239906271368),(105,923349533773119624),(107,3570021033118331778291167169560598),(108,309514329630138465305336471574),(109,136128400686889749762659555718424179056646),(111,4442367676705420938909741954097166),(112,282270278373146871828672757766),(113,1116978477884399644),(114,1094503916833038530),(116,1396212645199396886),(120,1053963273782313099),(123,1925166),(124,126034796605192810220724249),(128,544757393989323757898312097932),(131,123156577886304),(133,1121483179171127326),(138,576478346570055694),(141,716156463526002742),(143,13577348630436500594705),(145,107214598815896),(146,8412701699742826209419),(148,8302030249097497796802),(149,623995230308496479277219315808),(152,136904030462159),(157,76472970792327787375550618),(158,1819486138248028170),(160,76171514204256367978053776),(169,37783396492986988307603485),(173,100615985537169),(174,8043618173089700036754),(184,16913268865),(186,626472923997202636549723193513),(187,563003285037121565),(191,16711540905),(192,1094495670428213395),(194,75264044999739703901675714),(195,990912328639144093),(204,564566551271195428713596698780),(205,1040455222672556176),(206,8412728724089973891266),(211,601709890642776143012215996550),(212,101167217713302),(213,100955857835763100998164497),(215,121508115734677),(217,10671497351),(224,16308756627),(225,1288047087694594070),(226,1288047087694594062),(227,1288047087694561294),(228,1288046537603203086),(229,10551947470165627813902),(230,932347937874485393),(234,96217939001479),(245,80273610948643),(250,8264852966542716051471),(251,873792345753075846),(252,873796743799586950),(253,124804368777350),(254,11585654290204105334843),(255,133605764055246),(256,873791246241448070),(257,873793445264703622),(258,873797843311214726),(260,9335065932719830728737),(265,9150566911255912357917),(268,123708884189328),(269,708176662587380121594640662619),(272,927840490560397390),(273,1058466873409265803),(274,10847144907794660253702),(275,842260551895662620),(276,9298276004824792498305),(277,113810125037703),(278,126039482375448200147853343),(279,986402128519151755),(280,133605495578802),(281,616567590331083663853393346754),(282,981871590654828571),(283,55919534564749182701256838),(285,102266259726495),(287,1026942225236975816),(289,8154442781860648566985),(290,136354542583832),(291,12550660243),(292,123708883779728),(293,8634062628074497925258),(294,1139547611231297705),(298,8043618185727237677083),(302,8412728729038447198353),(306,8966158076695788814540),(307,7158178969948368552070),(310,139104530112690),(311,1053944579064430763),(312,1053937981860438154),(313,128655344099466),(314,1053941280730841233),(322,316942875637783676450943328282),(326,16309198998),(331,1414228695392411677),(340,2596396037224723877486126872838158),(349,2028404386284037923462673126735878),(351,3858193635121068445878999949295236312476098566),(352,16711360617),(353,1026944424125579409),(354,810742502202245148),(355,8264852999535111446559),(356,10551749296388726538257),(357,120407194837127),(358,4422075381112613579960434238414870),(359,9150427321111833264248),(361,837769598330101906),(363,1089971177462849682),(364,13892837511),(369,7822122132917426733192),(370,1139547611231699126),(372,1026944423521960093),(373,126457931768014),(374,70375724154928),(375,3383424),(376,76171477058551796005568664),(377,133603750527158),(385,136905506996437),(386,76473229078273864857125019),(387,8043600154838469697559),(388,4722911482202137485337),(389,139104865288321),(390,73450656270317760810721474),(391,1053925883809046583),(398,774711505421729808),(399,12765561280206010277919),(400,74959267587867864047075448),(401,69519064483545852848431127),(402,8043708259925788049435),(403,12323370879628469723150),(404,4543799549296868539339439805825056),(407,136905506594969),(416,37783396492987538063376410),(418,4722884429266077171738),(422,136905574105288),(429,927828394320977935),(435,1008893188151312417),(448,14499591248083033849922),(456,67706487500997273770532895),(457,126458669998286),(460,1360112928807968785),(461,3440768),(462,2039977),(463,1468216364308684806),(464,1468229558448218118),(467,711654513233231905),(468,15503843478),(470,15503376519),(471,1121522761589727334),(476,7626810007714714941082748454371358),(478,123159329751184),(481,133606300934298),(485,1094503916765421707),(486,8523332621290513440904),(489,8486322008206566809616),(490,11745435801),(491,1486237360156401674),(492,576527279736946744),(494,563016481593196636),(496,86441775126610894857117713),(498,67797767510161627584789409332214644768),(499,73148720008353628869181578),(501,1053962173263995018),(502,576511335945879578),(503,9187190201017874784286),(505,945855989319712920),(508,12765583798204147130397),(509,37480722217142522764345388),(514,873796744672108682),(515,53199082445646305766228104),(516,86446239720617418101612558),(521,1504246261309063238),(522,1504246261309063182),(523,1504246261309030414),(524,1504245711217672206),(528,21270163250965454466994218359836917792),(534,136350046101534),(547,8412728724089973784721),(550,8965694149300729634845),(551,66527366348848),(554,14295490707),(555,133605830910099),(556,1522266157712302098),(560,10671595667),(566,1089990970819895442),(572,8265123232005697019962),(574,503638508511097501600358499547805483597858),(580,1035907085977919535),(585,16711852213),(590,12987084341976047943712),(594,63173790476715710720688274),(595,297135835857880420980431011864),(599,114912455286937),(600,1558296054712647706),(601,1558296054712582170),(602,1558295504352788506),(603,133055739748507),(616,1116980128896860280),(621,1135040711861280924),(626,9335079443522806939842),(628,1139539913039519898),(629,8412710713539151020189),(634,601709588411321238805166506118),(637,9335079443521531822237),(638,12987084341976316444704),(639,1585320401054146577),(640,15704760378),(641,113810125070475),(644,68727262158939),(645,576477796478664718),(646,1666466566462398514),(647,1094498968359354550),(648,1135030266232520905),(649,927837190414786698),(653,4722830383870988599310),(654,12987084341976316444752),(655,12987084341976316379168),(656,576478346570022926),(657,14508844000472858901004302),(663,23757373539),(664,23757471843),(666,1135044011537178808),(667,16242229475),(668,16242262243),(669,29922832695026112912244742),(672,576514084792107040),(674,1819518574713471015),(678,16712007833),(681,7261360160768999016160686343028808),(683,59489078611643519857781768764170559530),(685,15705383139),(688,8117553796212875042955),(692,16644915329),(696,6862891410292029530143),(697,74962366929137810527404178),(698,16926990787607296603275286),(700,16711999657),(701,12322780866295170981919),(702,15101141137),(703,7464236255726741517752486557253666),(704,563016481593032760),(706,30226244894692669982834698),(709,927828391167139870),(711,12987070831177366765585),(712,10551803340134145040406),(713,576491542320398358),(714,1139544861848600780),(715,16913375436),(727,623989487689222133035544346654),(731,7708172398800220013494626989596701),(732,136354877939814),(736,136354072633434),(737,16712097973),(738,86446239720617418101612566),(739,878288799226003489),(740,1139547611231699154),(743,8966153568147486605506),(748,576527280542253112),(749,3539072),(752,13724936101522781667380),(753,66527366414392),(757,3408000),(758,3506304),(759,15503392792),(760,8412701696994047139994),(761,1135043461982863540),(762,576517932210053137),(763,1135043461982617780),(765,878300895263424657),(766,5866744738157469376545),(768,3473536),(769,539804122637955667623062143054),(771,576478346570055702),(774,15369183352),(777,576529479565672540),(778,1589814654229102662),(781,12323141198251194712143),(784,55497297287835200326191574136708972610),(785,576514084523606048),(792,14351864145614343323654),(793,13651153631026661179442),(794,14499438098204019736582),(795,10671571097),(796,14315123789751604543522),(797,2312442300355490579888528234397714),(798,14942159955973048975366),(799,15089733908562725388294),(801,157783878352922),(802,563003285104230429),(803,2941239),(804,3514655),(805,3547451),(806,1053955572166418447),(807,10551947467966604615705),(808,136904298381457),(810,1026944424797028497),(811,3514641),(815,3449113),(816,3514649),(817,113259362132049),(819,68727597850716),(823,120407194738827),(824,3547423),(825,70372704010266),(826,3187043),(827,14315123807345938333762),(828,73448811159008440918695962),(829,990912328437547147),(830,1135044011537080521),(833,66194555391158202903085084),(834,10551803352778528759833),(836,544988887132012576),(838,3547439),(839,1135006073687965820),(840,9298276025712023183453),(841,14942313105852063088706),(843,544988887400448032),(846,3547447),(847,4722803382066648186909),(848,70372704010282),(851,11437526291494759424041),(852,13872496542762679066649),(853,80273610948709),(854,711649014735487006),(855,53332220174368),(856,1035908187906162790),(858,702641815480746012),(859,15052993570294320398402),(862,133055538389193),(863,113809252499590),(865,3383631),(867,3481935),(868,3514703),(870,125355601141907),(872,10671562894),(873,3383643),(874,3473533),(875,3514715),(877,1116972981198831736),(879,2892057),(880,1032515441575166157706720682010),(881,128652659474566),(883,15705358563),(886,576487143736950822),(887,3449191),(888,120407194837142),(890,4722830383871055749134),(891,11142297321521979711530),(892,1062978719843696715),(894,1504246261308645390),(895,2596457950850340616005146248609826),(896,1859759),(897,120407194837134),(898,68916815340717699916611740),(899,1135009373095297180),(900,3416435),(901,3449203),(903,70372703944730),(904,16645005533),(906,117570471193471488694116358),(907,111611101716619),(908,871584748658466996424765308960),(909,563003285842886688),(910,51509897194785923004818461721001803782),(912,11812544649),(913,1414180314733232157),(915,85222285762590),(916,1058469622188753101),(918,576523978181894170),(919,14094327955),(920,9298249010711395762232),(921,1504255607157899278),(926,5801308950768048777645503533146144),(927,10671562835),(944,684627416971264024),(948,62265435778921918492278872),(953,133605360787591),(962,15503450247),(963,8264925057129149480993),(966,6862977012776253407290),(979,87421308977176),(980,125355601141899),(989,62266321312731443424788495),(995,101166345224239),(996,15100879001),(998,1657393389329195085),(1000,1507501),(1001,128654538793098),(1002,8633918497494601515146),(1004,927821796849270862),(1006,981864992377716826),(1008,1008905283852796000),(1009,12987052816778052313120),(1010,8634062628076712738963),(1011,65892213129641477445771278),(1012,708167595791243854139286085654),(1013,133605831188693),(1015,133605831123122),(1017,4178636939805184104210838994542614),(1018,563003285641101341),(1019,10670530575),(1021,1026922431410020487),(1023,702628066148712473),(1026,837748699420827695),(1027,4722776342873476685846),(1028,563003285842821152),(1029,4722776328030002585614),(1030,16712007861),(1031,1843293),(1034,1612413468148555814),(1035,113810125013137),(1055,1121529363223412920),(1066,1008886590141939808),(1067,1711436585662947419),(1068,9298140900131283918875),(1071,1843281),(1079,1134987379708313724),(1098,1008905284121591904),(1104,1135006073687965825),(1111,10551893412126692392977),(1113,10551749296938616537105),(1123,8117274542246028517515),(1124,16309248198),(1125,1008901983707070513),(1126,9335142496116747673801),(1127,8301845566324644954248),(1128,1504255607157899334),(1130,12323321301549594304543),(1131,1720391),(1132,114360820310152),(1133,3383583),(1134,576490992228941846),(1136,1117019166458323040),(1137,9150621011629736509529),(1138,3449209),(1139,1693419988130259032),(1140,8486484160886587252763),(1142,247607957310063223079140941863),(1143,12322785372643577421855),(1144,53332488683599),(1145,106390194929469433955590176),(1146,990879339733221515),(1147,1585320401322639377),(1149,10551803340134145040398),(1150,309517956149306867213540851746),(1151,3481959),(1152,29319845682374531277381654),(1153,2158003661430264906565246617357488003359393888857611157510),(1154,133605428519114),(1156,900821090208653446),(1157,8412670175645416308881),(1158,133605830647955),(1161,15436898511),(1162,16980385949),(1164,61147003124509605997392493151005507650),(1166,11437499272096353927190),(1167,8965991420966902775942),(1168,12987070831177367150624),(1169,1135043461982617785),(1170,14027399318),(1171,4722722293080878473238),(1172,10551974489564368805902),(1173,13577380156182440050705),(1174,1139547611231568050),(1175,8929138465216331677835),(1176,121510330359961),(1177,87421510361227),(1178,10551749296938616569873),(1179,86871955701790),(1180,3514721),(1181,1585320401054588960),(1182,3449143),(1183,576524531696025650),(1184,837749804301860922),(1185,1089987120515678387),(1186,3416379),(1187,6862904954082770862138),(1188,1135009373028253852),(1189,68917073748282960456048834),(1190,1139536065151492290),(1191,9335079445721964413122),(1192,126457931743432),(1193,3481903),(1194,128108541395150),(1195,878304192523108507),(1196,18942837722587165978532398015749111814),(1197,14765744323),(1200,16980418780),(1201,2547999),(1202,819735405792378934),(1203,11142887342001365499918),(1204,4722830383871189966870),(1205,9150269686871960772624),(1206,1414193508872806426),(1208,139104933011640),(1209,3506301),(1210,113810125045899),(1211,113812004135051),(1212,121508384153736),(1213,96217939001483),(1214,87421510426771),(1216,1468222412025290758),(1217,1008905832937685025),(1218,842260551895662682),(1219,788217356300238987),(1220,1597590),(1221,76170591763467142023053466),(1222,2176968032516785356826),(1223,2176963526167573512214),(1224,1139547611231699122),(1225,14698143891),(1226,8486511167094544711713),(1227,1103514964244193426),(1228,9335034388280784339082),(1229,9298167939323516395550),(1230,123159127916625),(1231,16644833409),(1232,954862087452139666),(1233,14832279698),(1234,12349448337),(1235,8264843959346414444571),(1236,1612355193964904486),(1237,1013431425616298014),(1238,1121520016502046865),(1239,15369437304),(1240,8265123215508995563547),(1241,1504245710948802574),(1242,12349464721),(1243,16711983288),(1244,1135030266030686301),(1245,123159598211216),(1246,8412728724086416613404),(1247,14698438810),(1248,8486484158686758821927),(1249,136901547114640),(1250,136349106577424),(1251,1121529913046376658),(1252,8043618172539943247899),(1253,1843405),(1255,13208332681418425950255),(1256,9298275992726473170974),(1257,8265127720761850642528),(1258,1139534415615557660),(1259,136349911883804),(1260,136351925149754),(1261,10671571091),(1262,11437445227251558113302),(1263,1053928084375609375),(1264,113810125013127),(1265,8264857500385557954656),(1266,932332544174735503),(1267,9335174031210213441708),(1268,67705712670180088998838368),(1269,1094496219311980698),(1270,828759649557880982),(1272,13651108582383788974135),(1273,94018915745931),(1275,11437499272096421175334),(1279,13893181590),(1280,133605361270938),(1281,8412728729038447247554),(1282,11208409223),(1285,115462613680263),(1286,1711436585998639196),(1288,10671538323),(1291,16913375441),(1292,1302663),(1294,1507377),(1295,195),(1298,15101214927),(1299,1135044011537268948),(1300,1482928),(1301,12148129936),(1302,515043508832489561450664263814),(1303,62871522033746114272919691),(1304,102266796662930),(1306,10671513742),(1309,136905506963669),(1312,16309248150),(1314,1094498968963555482),(1316,6715398548333900587023),(1318,120410617782426),(1323,563003285842837578),(1324,8634067138824709456076),(1327,101715027345545),(1328,15101239453),(1330,1585320401323024416),(1332,96217939026059),(1334,1657384043480358991),(1335,16308682899),(1337,1008900885806555232),(1338,12349415569),(1339,111611101692043),(1344,1094477525197996179),(1346,1441849),(1355,9298276039463033012434),(1357,986403780672577675),(1361,15503868111),(1363,10671538315),(1369,14295441555),(1371,8486484144393913065499),(1374,16980386011),(1376,1008893188419747873),(1378,466993),(1380,1612416766616059942),(1382,82209907469565501607387150),(1383,138554908754132),(1386,10671472663),(1387,101166748074128),(1388,8412701700842472407194),(1390,120960977551387),(1391,1228883),(1393,12765709898993713274909),(1394,14094557385),(1396,8929066404872709161106),(1399,1765467133854670854),(1400,828755250437603473),(1401,819754099772031030),(1403,1228871),(1404,133605361311945),(1405,14094164121),(1406,8486511180284925698087),(1408,133055538430150),(1409,133056410894537),(1410,87421443252359),(1411,139103322202320),(1413,139104932528309),(1416,138555110105300),(1418,127007687123079),(1424,117570471175457090184601610),(1425,1121521663957368967),(1430,133055538405577),(1432,679959),(1434,6715331001493094449206),(1435,120960977158219),(1441,16711549081),(1443,74960116147105199498666038),(1444,1950089428668301334),(1446,309521583849251543470790049826),(1447,10671472775),(1448,123615100291544634567647238),(1449,8412728729037172129949),(1450,11812544665),(1451,11342651537),(1452,100066833702966),(1453,7748452219420131205149),(1454,601707171482019217629267410998),(1455,102816552386614),(1457,101716369547318),(1459,12349415561),(1461,13892763783),(1463,1950085030084952078),(1465,873796744135131270),(1467,8966135548799832473746),(1468,87421711663243),(1470,68917073748277462763585693),(1471,133605831172274),(1472,133605831172277),(1473,8966135553747634798738),(1474,8929066404873044705419),(1475,8412728729037641891997),(1476,981872140075745370),(1480,134156727894235),(1481,7600896314770914394139),(1482,9298167905236373741599),(1485,68915929865480813361356946),(1486,837768498281513018),(1487,986391134678106271),(1488,96217938993287),(1489,810742502202261534),(1490,9298276039463032791218),(1491,120409812025491),(1494,8264857502583775559738),(1497,10403102867),(1498,1099011912761753775),(1499,9150287705671201398812),(1500,9150566928848098377817),(1502,1302675),(1503,8634062630277010899082),(1505,102815814115470),(1507,1135030815786868892),(1509,9298248963432396005392),(1512,1135030815786959004),(1515,828755250840281223),(1516,11745353863),(1517,6789199049178161004692),(1518,1135028616763613340),(1519,16711549097),(1520,945855987910377618),(1521,15503441950),(1522,208915598835820),(1523,1058466873409249419),(1526,9298140884736309698590),(1530,128106997809320),(1531,5829855740962542395422),(1535,117112015798416),(1541,92369581219870),(1542,1121498023584841758),(1543,136904902647980),(1547,927841585306673206),(1548,819754100107386934),(1549,15101288605),(1550,7600878300365559554063),(1552,9298276039463032750258),(1554,120406858768467),(1556,7600761199081552486428),(1560,136903225057464),(1568,136355147202665),(1570,1116991675178483832),(1572,6715326496793754263686),(1579,124806650757288),(1588,16309248135),(1589,123157852962846),(1590,1058466323049701515),(1595,711647909250457630),(1598,13892829214),(1601,11437499272096421175318),(1603,810742502202212376),(1605,128654941454504),(1606,1026919682631098536),(1608,927840490828922958),(1609,8486430115490425069607),(1613,1139547611231748280),(1616,564568365803622983227350941789),(1617,1035926881885814886),(1618,47153494062834282639663137),(1619,702645114417979425),(1628,9150620988537844391975),(1629,133605361328329),(1634,10671571079),(1636,2040037),(1637,1053968760333262887),(1638,91282533493058971835424782),(1639,138555110088899),(1640,122408351372412926619615298),(1641,123315045737123898500644930),(1642,123617129618052973334986786),(1644,87421711753363),(1645,13208413748962376736815),(1646,96217939001489),(1649,87421711687819),(1651,15101190289),(1652,1026944423119003793),(1653,1396207703839662130),(1660,67133518578307852587661242631723483170),(1661,1360188245690073102),(1662,122406174417886809864421391),(1663,16712106137),(1664,1089998668676251814),(1671,1139536065151385745),(1677,9298140877039728304144),(1679,123314123386407213708361757),(1690,995412625906122888),(1692,1135035763588341853),(1694,1053955565656727567),(1699,16980402344),(1702,139104865288312),(1705,9298167906338033598497),(1706,7600896314764337471503),(1708,927820693310414895),(1715,6862891436128740794384),(1717,309514329630138465305269288977),(1719,981883686357368922),(1722,711654513232846881),(1725,9150566947541339070491),(1726,9150422813660022513722),(1728,810742502202146832),(1729,54408008319310178454085665),(1734,16711491729),(1739,91281943089141334170525734),(1740,7600761203479598972961),(1741,76170370100764090078830625),(1747,119858043002970)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574694 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x321a14fc30d0045 0xa7c29a832d06a6 0x1dd4295839d030a 0x149c1ab82450ed6) (w 0xa8e14f8526848b 0x112a16ac76b0eea 0x5062018141119a 0x1dfc31381650e59)) (q (w 0x280c4a7875b0ede 0x149c0a0857d19d2 0x1dac3ba82d5004e 0x9143b3802f0eca) (w 0xd8c4f342d58a56 0x149a1e8c5c3061b 0x1dd416a852b030a 0x11140cd42d58ed6))) (q (q (w 0x1dfa0cdc441087a 0x280c4a7876f02a6 0xe2c530875b0a4e 0xbc3b2876b0eea) (w 0xb543be82450ece 0x24946758d0087d3 0x112a1fec3c1078e 0x111c1fe843d9396)) (q (w 0xaf42ed869d07d2 0x1d9c3b58775004e 0xb543be862b048a 0xa8c0cd802f0eca) (w 0x66e3b587750336 0x2d4c11882970eb5 0x252c220819d0ede 0x176c3258527053e)))) (q (q (q (w 0x9143b3876b0eea 0xa5e16a877d0c56 0x1dfc3b781530eb5 0x11044a6894b16a6) (w 0xbc3b2876b0eea 0xb543be82450ece 0xa8e2938297004e 0x114c27086330efd)) (q (w 0x1dd401282eb165a 0x1c2c3b38027057a 0x1d9412282970736 0xb543be862b005e) (w 0x14ac15185270336 0x1cb4255893e8337 0x9162eb82bd0cce 0xa5e26384c90ced))) (q (q (w 0x338c0d984610ec1 0xb565bf80268547 0x17cc232818117c1 0xd841ae8c871b1a) (w 0xfa61518365005e 0x1c441ae8d8d190d 0x15ca1f4c3e906c2 0x11940fe85cd0e5e)) (q (w 0x16f40ac8c2483fb 0x175c15e872d0cce 0x192c38581fd004e 0x36343be85db0736) (w 0xd841ae8767190e 0xbc3b283e906aa 0x1dc41b2877f0c52 0x15dc319877c83fb))))) (q (q (q (q (w 0x340426185f108a6 0x85410f83970eee 0x1b243858301082e 0x17b41cd82bd0d3a) (w 0x2ba431487670bb6 0x2804219877f004e 0x1db4082876306ca 0x1a40e7897b00d6)) (q (w 0x5f43b080810152 0x1cd416589930e06 0x1dc43ba81fd06ce 0x1d820fec02f0eca) (w 0x329c33781b31326 0x7f63b881fd1aea 0x16743b1862f12d1 0x1ddc3bc802f0eca))) (q (q (w 0xaf40e981050bde 0x1d94013818d0ece 0x1dc404d81d1005e 0x1d8c66d877c87d3) (w 0x28c42968701125a 0x1bbc3bf845316ee 0x1d941cd844d07da 0x56401787770ece)) (q (w 0x17bc3b081d1031a 0x1dbc266862f07d2 0x6cc3b0809b0ee2 0x17b4364832687d3) (w 0x294079876d0862 0x49c0e981cf0102 0x18bc3ad8d7507d2 0x9a193c1fd0ee2)))) (q (q (q (w 0x1cb43bf822d845a 0xa8c3ae816f06ca 0xc9c0fe876f0bd6 0xbc3b8862f0eca) (w 0xff60cd877087d3 0x11163a08089103d 0x32e410f831b0eed 0x11ae316849c88b7)) (q (w 0xaf44fb8acd0601 0x1a1c3458657127a 0x15e445a8ccd043e 0x1d4c64d808b004e) (w 0xd7c64582b304a2 0x20ac50e836d0fa2 0x10a44a6887b005e 0x218c2b488a70a56))) (q (q (w 0x18bc44c86271182 0x11ec1b18c0e88f7 0x15a41ab88430ef2 0x2b5a23dc6271182) (w 0xcd46878527009a 0x189c2b488c108f6 0x218c453862f1132 0x189c460447b850e)) (q (w 0xbc315882e8957 0x131e086819a8977 0x111c29484f30095 0x13ce27084be8097) (w 0xa4c17f808115a9 0x1a943518953127a 0x153e5d280268a6b 0x9a2afc1ff004d)))))) (q (q (q (q (q (w 0x32ec01345638ba6 0x15de1cc87528acf 0x9c4c8855b1935 0x16ae31788948ab7) (w 0x267c0b28abd0b81 0x2f7c1b185aa8b83 0x83c45045d382e2 0x7422f7c2110416)) (q (w 0x25422f8ca35033e 0x289a1c1c37b0706 0xe4c012829f078e 0x1664293852b0b36) (w 0x287c23d85ef078f 0x170c2a1830c8be7 0xf9a172c02f05ca 0xe744e5800f191a))) (q (q (w 0x343c515847b05ca 0xc3614385f3143e 0x17cc186861d0a4d 0x26da186c5f306c6) (w 0xaf40b2898d0622 0x27541ab8b9d043e 0x209c4b088871146 0x8441c6820b041e)) (q (w 0x16641728027061a 0xb9623d802f0be6 0x151c2f784e10c3d 0x2af41e3430d8a92) (w 0x287c23d82e5061a 0xc362cc847a85cb 0xd7c1c6c2e50079 0xf9e315886a878f)))) (q (q (q (w 0x8a223dc2e50615 0xf1c19c847b0fa2 0x1df2114c2e5005e 0x16a42aa43c78c56) (w 0x24c33a85230a62 0x96c12c82bb0c72 0x21a445682bd043e 0x2514377831b0686)) (q (w 0x75c334866b0aea 0x263c15c81f10d0a 0x2f223dc4bb043e 0xa442aa868b0b4e) (w 0x19d4041803b0a62 0xacc15d8639138a 0xdb443488ad053a 0x1bbc17f83110636))) (q (q (w 0x7c410f8239127a 0x96c25d82bd0572 0x20c4e2403b84b2 0xa7415982bb0522) (w 0xc6c1b68869115a 0x96c25d82390622 0x84148408384b2 0x14c42aa85590b52)) (q (w 0x22b415d86390cea 0xae40f8821f10d2 0x96412d84bb057a 0xbfc34c88ff0c56) (w 0x8e401d86870106 0x12a01dc4bb043e 0x82c10383e704da 0x12e172838d0452))))) (q (q (q (q (w 0x254c1888a1d0ded 0xec1a186a50a6a 0x10b402589c503c6 0xadc15e802708f6) (w 0x16e410f8239131e 0x27642e084bb061a 0x8a41b289d706ae 0x57201dc38d05ca)) (q (w 0x12e2488a6f08ca 0x1a94188895319f5 0x9c15e896d131a 0x10b40e980810096) (w 0x170401d8105021a 0x16e410f835713b2 0xd944eb84bb061a 0xb941e382e5071a))) (q (q (w 0xf402685268077 0xf418583e70076 0x12e4d18150807b 0xf2402780070052) (w 0x149c29589790192 0xf419a8b430f92 0xcb42d5403b8076 0x13e4968026807b)) (q (w 0x174a041c0990395 0xf205ec03b041a 0x2f41b6803d8666 0x9442d540bd8076) (w 0xf40b88b0b0c16 0x5c405e83630076 0xc14274403d8076 0x5c64db8174817b)))) (q (q (q (w 0xee01d803d133d 0x3da01ec5a30001 0x30c421e41758076 0xc2c2d585a30a56) (w 0x415682af06d6 0x7c61af83630076 0xd8c1af81751915 0x8a40f88bde8453)) (q (w 0x7c40ba856883e3 0x7c6610802682eb 0x12aa114c5cb004d 0x5d401d80010b3a) (w 0x5d60c7897a8077 0x1df2128c59d117d 0x2a04013426d96aa 0xb9653780268573))) (q (q (w 0x1d5c3e181dd04d9 0x339c32a81fe84db 0x7fa182c02703ff 0x26408a41ff943e) (w 0x7a43b041158076 0xc361578b428617 0x1582176c03b05d9 0x2372196c3e309d6)) (q (w 0xec1a282bd0516 0xf4c0458c928667 0x564082833286d7 0xe3604081d103a6) (w 0xf1e2498a1f1359 0xf9e3d880991099 0x1f0a216cac90c15 0x1194013443d97ee))))))) (q (q (q (q (q (q (w 0x11ee2f4802688cb 0x9a255c5cd004d 0x14cc01344bb8ba2 0x148e48f802689d3) (w 0xb5a299c5b50a71 0x16d423642d78b6a 0x127601d849c88db 0x9a27ec03b09f9)) (q (w 0xec2ff45358bca 0x117e22f80268a73 0x9a231c463004d 0xec2d8446988d2) (w 0x151e01d85ac8a87 0x147a2a4c03b0c31 0xec28e451f8076 0x158601d86168a3b))) (q (q (w 0x9a2b4c5e7004d 0xec2d942d185a2 0x148601d85208b4f 0x14da2d4ca01004d) (w 0xec2a045378b6a 0x16ae52280268a83 0x164a2d6ca97004d 0x16d458045938076)) (q (w 0xbbe01d82ee8b63 0x176a2d9c03b0bb1 0xec1cd45b98076 0x170601d85ea8737) (w 0x18022e5c03b0bd9 0x1fac01345cd8076 0x174e3f780268ba3 0x16da2ecc03b0c0d)))) (q (q (q (w 0x28ec01345b78076 0x17962da8b028bb7 0x19f22f3c8c9004d 0x16d459645e98b6a) (w 0x17b62da86bc8bd7 0x9a2f7caf9004d 0x2e0c01341818302 0x17fe5c080268be7)) (q (w 0x2ba2300c03b0c45 0x16d45c246078b6a 0x18662da8ace8c2f 0x12da30ecb5d004d) (w 0xec49544b78b6a 0x188e4c880268c3f 0x2f2a312cbb5004d 0x31a401346278b6a))) (q (q (w 0x18ae5c880268c53 0x9a01cc03b0071 0xec309462d999e 0x18be5bb80268c27) (w 0x9a320c03b0ce5 0x9a329c03b0cf2 0x290401343c38786 0x19664b880268caf)) (q (w 0x1a7a332c03b0d41 0xec37646698076 0x19e601d86f48ce7 0x1c3a33ec03b124d) (w 0xec38c46858076 0x1a2e01d872c8d0f 0x1cc2210c03b0841 0xec2fa46998b6a))))) (q (q (q (q (w 0x1a7e01d87e68beb 0x9a2e7c5cf004d 0xec1ec44db89b6 0x1a8601d87f287b3) (w 0x9a351c03b0ed1 0xec40343038606 0x1ace48680268d4b 0x146a011c023004d)) (q (w 0x143c013451b8076 0x1af648280268a1f 0xfb2132c265004d 0xbcc01343ed8076) (w 0x7060e0802685e7 0x1136013803b0899 0x1d2166c03b0599 0x13d401340758b6a))) (q (q (w 0xde2da803689eb 0x23ca126c24d004d 0x16d441f46ed8076 0x17262e480268deb) (w 0x24ba2e1c5c3004d 0xec1a2470f8b6a 0x1c4601d880a868b 0x142a02dc03b00b5)) (q (w 0xec370450b8076 0x4ac01346e1804e 0xec49f412b8076 0x1cae2da89968e33) (w 0x9a396c9c7004d 0xec2ab40e581ca 0x1cc64f580268aaf 0xf92184c03b0611)))) (q (q (q (w 0xec2d743e58076 0xf2e1e580268b5f 0x9a194c03b0651 0xec06b445788ae) (w 0xa1601d828481af 0x9a2b9c573004d 0xec37f42338466 0x24601d80908dff)) (q (w 0x9a1dcc03b0771 0x69c013407f80fe 0xa361468026834f 0x250a154c03b0551) (w 0x33401347558b6a 0x1d6e3b98026819b 0x9a06fc03b01bd 0xa7c01342318462))) (q (q (w 0x5062da8140853f 0x9121e8c3d1004d 0xcbc013403b8076 0x9e0ff8026848b) (w 0xe6a0ffc35b12cd 0xfb2197c301127a 0x84c44e45b588a6 0x29c12386e28427)) (q (w 0x29e2ce8bd903a2 0x1b8a3b0c039113d 0x2f640c687638b3a 0x2efa053c0a70312) (w 0x10c4176476988ca 0x1dce15e85928ed7 0x1e823bdc3650f39 0x27a21fcc89d07f2)))))) (q (q (q (q (q (w 0x1abc41b479f8366 0x76c3df47c19076 0x6cc4b247e78f3a 0x1d043f5c46119c6) (w 0x1fbe0ef81e90f56 0x199a3f8c4b70921 0x199c41747f389b2 0x13ec48582429007)) (q (w 0x1e243a084ed09f2 0x207441181db03c2 0x822121c7ab104e 0x209c40e82431a1e) (w 0x94c06186d08487 0xe542438d3502a2 0x2074121811d095e 0x208a121c403104e))) (q (q (w 0x13ec4a7878903ca 0x1e22129c81d104e 0x7943d587410fd6 0x1d02257c1df03d2) (w 0x13dc3c481e30afa 0x1d9412984af1046 0xdb41af8c1884a7 0x208a257c36316c6)) (q (w 0x90c0f384ed8a56 0x90e12984af0e82 0x90c129c3650f11 0x79468788228487) (w 0x1d9440e88270f12 0x208a257c365095e 0x13ee0f384f98a4e 0x12bc3a083650f12)))) (q (q (q (w 0x2d6c3c442438486 0x46c4b281cf01e6 0x1d040f28765160a 0x208c0ed87ab03ce) (w 0x26c36844af8f12 0x76c3d584af895e 0x7943b281e70e82 0x1e244e587eb9046)) (q (w 0x12be29384ae900f 0x12bc3b281e509f1 0x13ec3a044af8f12 0x13e2257c789095e) (w 0x1e2425787ab03b6 0x13ee3f58788895f 0xac40648b6302ad 0x15f449883948193))) (q (q (w 0x12bc4e58827103a 0x49c32847eb89f6 0x1ec2f8809f12ca 0x11245af8af31406) (w 0x2074413852b17be 0x28a43f584fb095e 0x14ac333829e813f 0x90c418881d104e)) (q (w 0x20bc27d84af098a 0x27e27d8ce7013e 0x11bc29584290dfd 0x20c440d87cb0a0a) (w 0x201c27d84af0486 0x27c60c82db053a 0x2074413825d105e 0x30641e384fb095e))))) (q (q (q (q (w 0x1d9204fc4fb013e 0x27c3a081e30da2 0x14ac27d425d8f12 0x474467863685b7) (w 0x1f2406189790656 0x78c3b2825d05b6 0x1e24257809f0e82 0xcd4401409f89f6)) (q (w 0x111c24380c906da 0x207441383050a56 0x12bc26282431062 0x75c3b281d90e82) (w 0x27c3d5878909f6 0x55c061c1b5013f 0x27c1ae8c188193 0xdb2064c0c90196))) (q (q (w 0x352064c0c9018a 0x30640ab80c90186 0x30e04f815701fa 0x30c04f833116b1) (w 0x11c5ac809e8187 0x46c0a640c38186 0x3265aa88f5049e 0x3243d581e109f1)) (q (w 0x30c3a0809f16b2 0x3561b08b628193 0x55a064c09f0192 0x27c22583c901aa) (w 0x35606484030186 0x53c38180a90235 0x7841e485110f56 0x27c121882308a2)))) (q (q (q (w 0x3545be87410806 0x30c04f881d104e 0x25d44b240d58192 0x1eac66c822b166a) (w 0x354295882303c2 0x3f604f80c30e82 0x1eac0a7c1790c6d 0x354295882303c2)) (q (w 0x9760618741013e 0x73c37887f10045 0x1eac07e825d0236 0x354295882303c2) (w 0x30c3a0809f0192 0x46c0e781ad0193 0x35604f814f013e 0x208c06481b70a4d))) (q (q (w 0x27c06a87ab03c2 0x12aa061c0c30e82 0x17a417440c9856e 0x2e1c01140d58a56) (w 0x207406a852709c6 0x356121809f104e 0x138c22086670045 0x14ac41784c516a6)) (q (w 0x207441380d50a4e 0x35604f82431062 0x27c06a87ef1045 0x149a04fc0c30eca) (w 0x17ac01140c3970e 0x149c5a9844109c6 0x3562958827103a 0x149c07ec4e30045)))))))) (q (q (q (q (q (q (q (w 0x53e23281868237 0x14720c3c6110071 0x22c33c425d8852 0xba60af868a85b7) (w 0x19e21e3c0810cf1 0xfe44474403810e 0x11064d3888287f3 0xbfc06e82df0c75)) (q (w 0xcc400740dd85f6 0x76c35a44498656 0x78400b445190aa 0x48442a446f90aa) (w 0x12be2cd8022890f 0x1e6227cc3330a15 0x26f227dc77503ae 0x13bc27d819b03ae))) (q (q (w 0xd940dd83a7058e 0x74c2fe885489f7 0x49c4f14511969e 0x2e740b2868a8c23) (w 0x82c3cc83570c77 0xbc12183650422 0xddc2d8465186c6 0x194468784e109de)) (q (w 0x221c4288d0e86ef 0x1dba1bbc4e106ee 0x13be3a5879303c6 0x253c328c5eb0a55) (w 0x13840f1874f0e8e 0x275427086508de3 0xdde0cd83770de2 0x1ad2328cd750f6d)))) (q (q (q (w 0x1bc633781b31326 0x73c15e81590c81 0x91c093878b0c83 0x1c8406546ff83ca) (w 0xd7c6c182b30197 0x1ad404d81d100c6 0xbc12181b30dfe 0xddc32881e506c6)) (q (w 0x215237fc4fb06ca 0x1d3e0d9866f1326 0x1d963088a1110a9 0xccc15447758366) (w 0x224c01782430f0e 0x8dc1b6478790a6 0x2eb40828787055e 0x7440e9815900da))) (q (q (w 0x1bfc0d987750136 0xd941bb8651005e 0xd941bb832709f6 0x1dc40f1879489f7) (w 0xddc27d8ca70e9a 0xcac3f0437786ca 0x2f6a27dc60f0662 0xd8c1af8895035e)) (q (w 0x4740e784fb06da 0x6bc0a844fb86ee 0x6be560811d039e 0x79e6c081e70589) (w 0x6be1bb835f035d 0xcc4195836303cd 0xddc56084fb035e 0xad43e48376835f))))) (q (q (q (q (w 0xad614381af06c6 0x2e740b2873f07d9 0x41ea8d6f058a 0xd7c1b184c5056a) (w 0xad61bb81af09c2 0x2d546b7863b0589 0x90c1af8363056a 0xddc0d784e1005e)) (q (w 0x14cc2b542b586ae 0x6bc15a820889f7 0x2e740b0868a835f 0x844107888706ae) (w 0x90c270804d1a1e 0xddc2be89d5005e 0x6bc2be89ab143e 0x1e4c0ed8882809b))) (q (q (w 0x83e174883a8413 0x96429785450b75 0x87431e86e9067e 0xc040b58167043e) (w 0x1a7415e84f90b26 0xe6c38585b90c96 0x90c0de868a8487 0xad636385cc8487)) (q (w 0x17cc16a80ed0cad 0x10c430a851e81db 0xe5c40f84ed013e 0xf3c2b385e70bde) (w 0x16a45268395098a 0x119440e85ab097e 0xb52276c8270dce 0x119407684bf0692)))) (q (q (q (w 0x259463684ec8693 0x1194526862904ca 0x209c07682d505a2 0x654314861c85a3) (w 0x174416844ed81da 0x195a168c34909da 0x1bc314896501d6 0xd2623286bd097e)) (q (w 0x244a064c5d50191 0x13b616884651546 0x1b1c32a89b30e81 0x1644480866d1046) (w 0x20643c487ab183a 0x259463683cb031e 0x1b9c2c1873101d6 0x207c38085650ffa))) (q (q (w 0x195c1cb810509da 0xd2426286290bce 0x207404f846505a2 0xd9441840eb904e) (w 0x20342b6876a85a3 0xe6a1a4ca29053a 0x1140a643cb8e16 0x536348889c808b)) (q (w 0x62e0c5818f1281 0xce2276c29d0cf1 0xbc108820b1992 0x84615384028417) (w 0x19e2201cac50cf1 0x15bc4d482ed0822 0x1bbc10f89af143a 0x21dc00088270736)))))) (q (q (q (q (q (w 0x26a2057c02f015e 0x1834082841195ee 0x2bc188820b05fe 0x16e41cd869d0dde) (w 0xbc0008827043e 0x228c2cc88a6815f 0x167445340af815e 0x138c4ad40af815e)) (q (w 0x3bc4f2420b92ae 0x27448584268a67 0x159e04385208a8b 0x15ae032806f0371) (w 0xb5a2a2c0af0a89 0x181c3ea8271041a 0x1efc4598752841b 0x1f603e8ac084e3))) (q (q (w 0x72e63b81cb1009 0x1b8a16bc46f0d59 0x17be07785ab805a 0x25943588211002d) (w 0x131401c45f38d5a 0x4841b382708c1b 0x168c48580010be6 0x172c32485ef084e)) (q (w 0xbc07781050b3e 0xdec245845d0b36 0x8443a94271815e 0x225c0f085668bdf) (w 0x292429045678ea2 0x1efc2b385ef013e 0x15142d180010b3e 0xbc1bd810504e2)))) (q (q (q (w 0x9c62cd845d0916 0x1ddc304831b1971 0x16f4188821f0baa 0x210c15e8c830602) (w 0x83400086e30242 0x20ac34e870b0b46 0x114c08285b90736 0xf8c2cf84b901de)) (q (w 0x1194017859b04e2 0x1fa446385c484e3 0x1844dd84268b7b 0x15ae0dc88c70ad6) (w 0x724258833308f1 0x27c2b589c90412 0xccc42144b18b7a 0x5640e181c9013e))) (q (q (w 0x172c32486d70962 0x114c08285a30002 0x16c423f848318fa 0xbc2cd82710916) (w 0x31c34e80e88393 0x410f81b90b72 0x2842d18995058e 0x27c03e86e30242)) (q (w 0x11fc2418c7d020a 0xe3c1f5802f0b3e 0x6842cd848b0b62 0x1f613880ef0392) (w 0x216430088091771 0x17641948595069a 0xb409084270852 0xfac03e86e3020a))))) (q (q (q (q (w 0x1cac2f68c7d0392 0x16c423f838f01de 0x166c2cf82710916 0x564303407d805e) (w 0x56410640c78bb2 0x3bc08285a30bb2 0x166c03e802f18fa 0x4841aa82c681d3)) (q (w 0x6841aa84508343 0x1f40778c7d01d2 0x60e0c1856a81d3 0x8245ca8ae30f39) (w 0x172c36b83570306 0x1c603880c68307 0x10a428f85951371 0x1b744d88071084e))) (q (q (w 0x148404085d905de 0x60c2ec81590ad6 0x120c23f807d01d2 0x4142d8872b071e) (w 0x122c01780ef08a6 0x1c663e859b04e2 0x24c3a283d30e39 0x168c0008a49010e)) (q (w 0x148434e833b00a6 0xe52029c5b90bb2 0x15141ed80650092 0xdec4858065813a) (w 0x167c029407d815e 0x117c63e810500fa 0x14099848b00e2 0x8fa029c0ef005e)))) (q (q (q (w 0x2742a280790092 0x126057837b1216 0x172c32487e90079 0x17644e4804900f3) (w 0x51c020404988be 0x168c00085bd0fd2 0x176432481591392 0x1e203ec1050b96)) (q (w 0x2bc22f837b1216 0x414029804900fa 0x122c0388c7d04e2 0x3bc01780050266) (w 0x1d4c0f088988093 0x117c63e859b1216 0x2bc024837b00e2 0x42f7856680a7))) (q (q (w 0x14c2cf80650b46 0x117c63e859b020a 0x4cc1bd848b00e2 0x12404f80ef000a) (w 0xd9a024c0af005e 0x1e2029c46f0242 0x1240298271020a 0xf2032c0ef18fa)) (q (w 0x1e600b8521010e 0x1cd4180895905fd 0x2924043821f0e8a 0x1764290869d00b2) (w 0x168c00085670b72 0xcec03c80190242 0x3bc082805300ca 0x1242cf8c7d005e))))))) (q (q (q (q (q (q (w 0x34c1f5405380e2 0x9c4014802d0142 0x14c48580490b36 0x2bc038845f06f6) (w 0x25042d184f4805b 0x1f742ec86a502b2 0x9c40778105005a 0xdec0248c7d0b36)) (q (w 0xd94588402d80e2 0x11445fa82290a9a 0xa4127813316e6 0xe2420080d301a2) (w 0xbc077842707d6 0x1b9c63e82710916 0x242c2cd80490b3e 0x1c422f837b00a6))) (q (q (w 0x3bc2d580af005a 0x672016c0490b36 0xdec293852b08fe 0xb60168049815e) (w 0xb2029c4810699 0xf8c3714065825e 0x1c6016812d01de 0x239403f86a91a99)) (q (w 0x175452b839b10de 0xfac5c4822907fe 0x1e9c4b2820103f6 0x114c1bd8611080a) (w 0xf3c032804901de 0x1e60168071025a 0x23da03ec3f9108d 0x1d044108789099a)))) (q (q (q (w 0x2a453b409d9046 0x122c2d880790143 0xfaa03cc02d00e2 0x1c403c838f0142) (w 0x1b8a038c59b005a 0xe444c407981de 0x122c21384290143 0x166c26084c50092)) (q (w 0x31e016853300e2 0x31c2cd818f00f1 0x1e6016812d005a 0x26e2063c0ef0d7d) (w 0x2264054803916f2 0x227450e844e81a7 0xc0418882b70ab6 0x208c44b8afd05fe))) (q (q (w 0x3a61cd893d0002 0xadc1e985d31215 0xa9c542859305fe 0x24f42cd86e7053a) (w 0xbb2097c0af0736 0x10a42cd812f1882 0x131403f8b470002 0xdec07480390c02)) (q (w 0x166c213842901a6 0x122c2d1859f0152 0x124032807900e2 0x31a032c105005a) (w 0x1960168065025a 0x18445c4880910dd 0xb4096804901a6 0xe3c395859b0b2a))))) (q (q (q (q (w 0x1e4032846d08fe 0x2a4371406581de 0x166c0328429084e 0x3bc09680710916) (w 0x15c0164065805a 0x17f41008a2c80af 0x100408e812d0c22 0x74403783eb0712)) (q (w 0xb4077837b0846 0x1be2cd80650092 0x1bc2458533084d 0x14cc016406f805a) (w 0x1c4245842680e3 0x108c25c81d080e3 0x1be016806f00e2 0x3bc2cd80570dc5))) (q (q (w 0x110c029890a80af 0x15a029c0af06f6 0x165202bc02d025a 0x128c3ff869908fe) (w 0x1514240845f00fa 0x1b5c229837b033e 0xc9c0f282270b96 0x2264653843f00a6)) (q (w 0x124077811d025a 0x107420d859b0b3e 0x194037841f03a2 0x1b8a029c057005a) (w 0x744096805302f2 0xb42cd806f083e 0xd54287402d81de 0xb4551859b0dce)))) (q (q (q (w 0x210c48e882a80a7 0x19605787a880af 0x338c5f08041008e 0xd424686e3083a) (w 0x15a020c02d0b36 0x11e3de87ab043e 0x159c3f485ef013d 0x24f42e58649008e)) (q (w 0x1045bc83550736 0x421280530dc6 0x168c2cd848d006a 0x1060168aa3020a) (w 0x2bc0088ae50659 0x1d446b588ba808f 0x1ef444b88891082 0x11c017804080a7))) (q (q (w 0x2bc00880c3005a 0x206406c88308083 0x1eac04f88231042 0x15e5b38156808f) (w 0x14099814b16cd 0x11b4011406f805e 0x1be037806480e3 0x1bc0ab83610891)) (q (w 0x2bc01780050266 0x1d4c144839880df 0x2f9c0ff8ccd0f7e 0x1e62dc868d06b6) (w 0x19e410f81cb1b2d 0x1a3403c804700a6 0xbc2e585b90c92 0x41ad8365020a)))))) (q (q (q (q (q (w 0x1e6293899d06aa 0x19403c83a50799 0x1ca03cc527077a 0x1f65f383df04de) (w 0x230420a860310e5 0x1cc1e785cb0d92 0x41ad80b504de 0x365a063c599133a)) (q (w 0x3564324868d0106 0x172c2dc8c77100a 0x31c0298679043e 0x1e41ca807d008e) (w 0x2d41ad8527133a 0x44082802f0002 0x2bc1aa836106ca 0x3fc0a3804107aa))) (q (q (w 0x19401780050266 0x29d403781b5036e 0x4cc037814900ca 0x15a020c02f000a) (w 0xd8403281ad0892 0x2bc6744047815e 0x4cc023804080a7 0x2dba020c02f000a)) (q (w 0x11e33985b906d6 0x253202bc0af0729 0x2bc4a7406f815e 0x1f605784e480f3) (w 0x4a041c0af0339 0x2bc0074013815e 0x260578008801f 0x2b6205ac0af09d5)))) (q (q (q (w 0x2bc05b40c7815e 0x34e0578b9a816f 0x2c8a06cc0af088d 0x2bc65040e9815e) (w 0x3fe0578c8c81df 0x4ea097c0af0585 0x2bc132413b815e 0x5260578a02828f)) (q (w 0x6620a5c0af16a5 0x2bc6874183815e 0x9605780248333 0x1fea0cec0af0e09) (w 0x2bc09241a1815e 0x6d60578232824b 0x3320dbc0af0d99 0x2bc1e840cd815e))) (q (q (w 0x72605786548373 0x9a0e5c0af0609 0x2bc0c24027815e 0x7fe057829e830b) (w 0x1122061c0af0185 0x36c0a240af815e 0x1fa06dc3f50286 0xb41d4420d898a)) (q (w 0xdd44f842339546 0xad42bd423f86e6 0x8fa127c37106de 0xdbc4e7423f8796) (w 0x41432b426586ea 0x10a4583885284e3 0x1664132885c8513 0xa7e36286ef10c2))))) (q (q (q (q (w 0x213a15ac59b10c1 0x5640c884c507da 0x214c21481d10a52 0x234420987af0102) (w 0xad4425857b0832 0xdcc1b8836f053e 0x1fdc25a429f9002 0x1b1c36b87af0832)) (q (w 0x213c2e685cb049e 0x93e1b9837106de 0x2344209828910d9 0x1bcc47f86c90daa) (w 0x3b4274885d04ca 0xbdc1b8836f049e 0x8fc14f88611002 0x212a11fc29f1066))) (q (q (w 0x8fe430823f0b36 0x8fe11f859d10c1 0x8fe11f802f1035 0x2962127c3a500ad) (w 0x5b40e242658a0e 0x3642924289811e 0xad6011807e853f 0xb0e096812710dd)) (q (w 0x166458581710011 0x11840d9832082e3 0x1502182c75705ef 0x9fc07f43218946) (w 0xcb632181c28653 0xcce2ea84530975 0x34e21a6c6e701d9 0x8a21b5c4c500fe)))) (q (q (q (w 0x2c8414b42298baa 0x1504324842f0512 0xdbe11f85cb0c02 0x106431a842f15dd) (w 0x14843648113082a 0x70a1b8c23f0b96 0x2bea17ec2fd12c6 0x112a1b9c97d01e6)) (q (w 0x30c42b480d90106 0xcd467f852b1396 0xe3e08b849086eb 0x18fa1cac23f0c79) (w 0x8fc48c43a9847e 0xf2e11f8692877b 0x1ada1e6c23f0ced 0x8fc1c043d1847e))) (q (q (w 0xf6e11f86308703 0x18821f5c23f0c69 0x8fc47e43f9847e 0x106611f8b4c8803) (w 0x334220dc23f16a1 0x8fc669441d847e 0x108e11f8cfc883f 0xaea217c23f1641)) (q (w 0x8fc38a42bb847e 0xfee11f83fa887f 0x347a221c23f11d9 0x8fc0014447847e) (w 0x38611f80e08007 0x15fa210c23f0841 0x8fc4814449847e 0x114611f84a6889f))))))))) (q (q (q (q (q (q (q (q (w 0xf9202dc23f00b5 0x8fc06b43e5847e 0xa1611f828481af 0xaa2048c23f0121) (w 0x8fc14b42a9847e 0x90e11f8242852f 0x164a06dc23f01b5 0x2d242dc423f820a)) (q (w 0x11b62d0800088bf 0x3262d980c90b25 0x2722163c1bb058d 0x34020446f8376) (w 0xb1e16386508083 0x181a240c02f1461 0x76c02d4483805e 0x122e0dd86a080b7))) (q (q (w 0xb32178c02f05e1 0x27fc0a442cd8676 0x208c47b8740894f 0x1d4c01f88428963) (w 0x109c1d1813b024a 0x168c00080a10852 0x166c016822f08fe 0xf8c26084c50986)) (q (w 0x42bb87be807f 0x1a3401f860704ae 0x166c2d1800d0b72 0x130c016822f005e) (w 0xf8c261846507c6 0x4ee0f087be807f 0x4ec3db8211112d 0x401f809f0ea6)))) (q (q (q (w 0xbc2cf859b0b46 0xf8c261802d045e 0x130c260802d094e 0x19bc01fc01107c6) (w 0x7861f184c28277 0x1cc137827d01a1 0x1f4063898b0816 0xfc1f1867b016a)) (q (w 0x1ce008859b0b46 0xf8c00881490981 0x34057804a816b 0x22ec2ab87608097) (w 0x199c45f40af9062 0x1bbc2dc868d015e 0x3430382570736 0x12c16340af898a))) (q (q (w 0x98403e8075015e 0x181c26081250b3e 0x78401680b500e6 0xbc1f1800d0276) (w 0x168c008859b0002 0xe2c1d185448097 0xfc1f180110096 0x14aa01fc3e30b52)) (q (w 0x109424a404b8252 0xf8c261802d007e 0x1e0432287c4807f 0x24d43a940738f6e) (w 0x2be00085cb0c92 0xfc0ca859b0699 0xbc41540b5805e 0x1a2c42140c78b36))))) (q (q (q (q (w 0x166c0ac80b5018e 0xfe2cf803f032a 0x3b205ac465097d 0x191c17f40c788ae) (w 0x195c1cb81051352 0x12c29340d18bce 0x4a61858016824b 0x55a09dc3610639)) (q (w 0x4144c44157866e 0x2072117c30103c3 0x16843e94261805e 0x10c406f426f8b32) (w 0x24f410f822e81bf 0x2f0c1f3422f8736 0x146c04086e30b36 0x413786b104ae))) (q (q (w 0x1d8c0fb826103ee 0x9842ce827284c3 0x9f601782f284e7 0xbc4b282bd045d) (w 0x2504139800104fa 0x9bc35881f704c2 0x82e10589be845f 0xa243f1842f052d)) (q (w 0x1fe445886491272 0xfc401c42618996 0x172c364842b082a 0xecc1ed829684df) (w 0x12b420984150042 0x1502010c28902d2 0x12641e641698932 0x1924144842f06de)))) (q (q (q (w 0x45c24342738b96 0xa2615e834084fb 0x1f0a14bc5710f59 0x24da185c77d03be) (w 0xc6c6ba81df0b02 0x12aa18ec02f013e 0x17545f6846507e6 0x10f43d9830911e2)) (q (w 0xd940ef809f0616 0x35d4185843d063a 0x1a8a18ec02f03be 0xcde28a8bb71372) (w 0x338c0d988f10fb1 0xd36230851d0cc6 0x6cc43784cb0fb9 0xdbe2308d1b19c6))) (q (q (w 0xdbc1a684a30609 0xc740f281e9066e 0x7ea182c2ef0dba 0xd5426180ed00d6) (w 0xbc0be87030596 0x1a0a19bc99308ca 0x264c19b8ca70366 0xc1618e81e5060a)) (q (w 0x744000815901ad 0x57404d8625020a 0x1e5c3c786b50902 0xacc1ab81c10f16) (w 0xd7c1848d830baa 0x1e840d983630de2 0x27c0f28ca7176e 0xd9418e8305005e)))))) (q (q (q (q (q (w 0x128c18440d7860a 0xc163ab862702bb 0x128c1a6c5d70611 0x6cc67182f710de) (w 0x27c2308365060a 0x35c18e81e9005e 0xe8e0828640860b 0x1a741ab878b1906)) (q (w 0xc6c2c085b90f46 0x35c1828bb70f42 0xbc04f81e5063a 0x1e6c34e89dc81af) (w 0x168c000859f0b72 0x1e8440b831b020a 0x79428a82c7194e 0xc1606b802f013e))) (q (q (w 0x128c18d87730191 0xbdc4a08105005a 0x11840e681b3102e 0x17f44f040c98a06) (w 0x140c06481cd802e 0xbc04f81e908c2 0x167c2f187bc8193 0xc2c18d81df087a)) (q (w 0x27c06b83050192 0x4dc18040c9805e 0x35d206bc2bd13ee 0xfba085c3670216) (w 0x12aa09bc0c903be 0x9d62cd827508f6 0x14414181b10e0d 0x1a2c027827506da)))) (q (q (q (w 0x49c0ac84811b1a 0x6cc40b81d1005a 0x732027c33b014a 0x6c665384610a06) (w 0x74411389470f15 0x6c405281b3009e 0x7a4017809f026e 0x360a027c0c903ca)) (q (w 0x36343c5835306a2 0xd841aa8b9c826f 0x36340f2813706ba 0x166437141378192) (w 0x338c14e8679075e 0x9ec15d41b18002 0xbfc147821d042e 0x1a740b9833d0a92))) (q (q (w 0x164c154871f0d1a 0xdbc0b9c2ef0b72 0xc443b983370fba 0xd9443781b106da) (w 0x337408280810002 0x338c35581cf03a2 0x158a0d8c1b308c2 0x27c1f684530d16)) (q (w 0xd941b741cd805e 0x5640be87dd039a 0x338c05b8c570362 0x27c1ae846106c2) (w 0x36340d981e9005e 0x23620e6c0c9026e 0x5cc52f813904ba 0x28c35a8001024e))))) (q (q (q (q (w 0x1e8c4dc83110102 0xd8c1b6805100f6 0x1b7416282830562 0xbc04f82ef0692) (w 0x4dc6c681b30a2a 0x1e5c0278d990192 0x7340f286f10f26 0x74c5bc85fc809f)) (q (w 0x5ce1ce813a826f 0x7a4064804f194e 0x1a7410f80d6809f 0x324027810a81af) (w 0x27a027c51503be 0x1d9a064c02f0486 0x35d4027835507d2 0x329a085c51506ce))) (q (q (w 0x199a0e6c515064e 0x1df41b2877f1b36 0x7961ce806483bf 0x7f40ef80310252) (w 0xa8c09b84610a2a 0x77e085804f039a 0x2b628180ad0251 0x19c47a81010919)) (q (w 0x105c094839700c2 0x10cc2e586c90062 0x77c056876d0046 0xa8c39a81370102) (w 0x7f408581cd08c2 0x1e7a027c515009e 0x232c33c406188c2 0x22642cc80ad912e)))) (q (q (q (w 0x144405580810002 0xbc04f817910aa 0x2ae027806108c2 0x401780ad013d) (w 0x20403088990b32 0x73c3088a6903a2 0x2152055c04f0156 0xcec1238bad1266)) (q (w 0x1a2c32940ad8366 0x11044418795099e 0x167444c41019076 0x4041af889e8217) (w 0x40615982b1112a 0x28c408080cb00a1 0x3404d81d100c6 0x1d3c0d9802f013e))) (q (q (w 0x1e540f1874d015a 0x1d9402783fd0156 0x1e540f1874d0366 0x14602783fd0156) (w 0x26e423834d1091 0x17c40cf87271765 0x35c2dc40ab8376 0x3b437185990d62)) (q (w 0x27c4c9818b03f6 0x339c345811a8197 0x56406580ab128e 0x13c1fe802f013e) (w 0x157a055c1b300a2 0xd842fd40a5814a 0x1ad41ae836d00a6 0x1a2c2c981650622))))))) (q (q (q (q (q (q (w 0x4145c480a5057a 0x29609381b31282 0xdb436d80c50de9 0xaf42c983110636) (w 0x7ec4a080a501da 0x73c0e88105024e 0xff4017809f0156 0x2960d98051009e)) (q (w 0x73c055c9bf0809 0x2f42062c191173e 0x10141c3835706aa 0x8bc1a781cf018a) (w 0x2542065c1b3048e 0xfb437184530b32 0x21bc6738bc7099e 0x8bc06287dd06ae))) (q (q (w 0x89c0bd8159048e 0x14405281b30196 0x211c04b82be814b 0xe5c30284170136) (w 0x161c24683930aba 0x1f3c36486d71086 0x172c41c8837107a 0x8c25b84850d16)) (q (w 0x285c06c8527098a 0x18c5e38a2f0852 0x339c0ac818d00da 0x338c33789330332) (w 0x27c05280110e2e 0x14402783fd005e 0x1d0c0f1878a80c7 0x8c4041852a80db)))) (q (q (q (w 0x1b434585270046 0x27c0ac8179031e 0x18c02783fd005e 0x14400684810022) (w 0x1443988526801b 0x340e8806b0152 0xc444e1896a812f 0x1b404b82bd0b26)) (q (w 0xbc04f81a303c6 0x18c143804f07fa 0x26e00681cf020a 0x1e82052c17312d5) (w 0x164c188831b1386 0x27c143806d057a 0x17ac0a5406d805e 0x149c29580a989c6))) (q (q (w 0xff404d809700da 0x4140088063009e 0x360068051039e 0x1d44178808109d9) (w 0x49411981310be2 0x14ac041806f0a4e 0x17c41e3879a80db 0x78c15381250466)) (q (w 0xff4017809f00da 0x340318051009e 0x1e6c2cc879c80db 0x1e4404582a70cf2) (w 0x18c017809f0e6e 0x199c3ab409780da 0x6bc0a0809b8eb2 0x149c29584c503fe))))) (q (q (q (q (w 0x18c028809703c6 0x1b6036804f07fa 0x1b43a381e30f1d 0x1b6031804f07fa) (w 0x123c161866709a1 0x138c03883c10282 0x1314278814b01fa 0x30c293852b122a)) (q (w 0x340368461143e 0x1e8a006c06300a2 0x38a036c75903c6 0x1c62fc8667099e) (w 0x1e0c39b82a70891 0x16641e980dc812f 0x1cec6c087530472 0x177c2ee809703c6))) (q (q (w 0x15242b0853f0b1a 0x1c7c37d831b101e 0x27c2dc869d05de 0x13bc42f8071005e) (w 0x1b41a883530676 0x34028835506ae 0x25e02783fd00c6 0x644662822f0189)) (q (w 0x1ac2418730818b 0x149c062803f00d2 0x1a6123819103a2 0x1ae028800d012e) (w 0x25e3d081e30ead 0xd5c0c28bdd0895 0x25c29389cb0a56 0x1a4031804f07fa)))) (q (q (q (w 0xd540358051001a 0x3f2006ca1f001a 0x149c031c52b0152 0x199c04b40698186) (w 0x7fc1bb806d0282 0x13c1fe8a1f00d2 0x14429384c50a56 0x1ae00680010b46)) (q (w 0x8da036c15301c5 0x14c0cc870704fe 0x6cc4da82af0146 0x40538a1f00d6) (w 0x360178051001a 0x339c2be85a10049 0x1e429340518a4e 0x1ec40ee874680d7))) (q (q (w 0x164c15b854e812f 0x1d0c1b687010ee6 0xd541b282ad17be 0x77408680a50276) (w 0x13c1fe802f013e 0x2960068051074e 0x46c2c081390ee5 0x2f7c1b6826d0622)) (q (w 0x24dc60587ad055a 0x25c06180a506aa 0xbc04f8051074e 0x42c006804f07fa) (w 0x13c44c40a5809e 0x31657e832e8153 0xbc2cc8afd08bd 0x434054836d0622)))))) (q (q (q (q (q (w 0xff4017809f0f6e 0x294000800d009e 0x2a650f8052814b 0x48c02940a5814a) (w 0xacc1588a73005e 0x296006804f014a 0x32e293857d0049 0x339c2be85990049)) (q (w 0x3405282c70a4e 0x149c2be89aa81af 0x3640eb879c81b3 0x13c1fe800d058e) (w 0x18a052c0a501ae 0x13c1fe80970186 0x340528367074e 0x18e1f586b8809f))) (q (q (w 0x2941b3804f0a4d 0x17ac07e400d801a 0x287c034404f8296 0x29607187a2812f) (w 0x26ac225859b13bd 0x13429589cb17ba 0x26a06bc0970a4e 0x199c3e2409b83b2)) (q (w 0x504052809b0f86 0x131429580d70096 0x25c293804d0b8e 0x7fc0248a248097) (w 0x12c024c52b0a4e 0x672025c0970b8e 0x142a026c1c906a6 0x11bc23684f91aaa)))) (q (q (q (w 0x9c06c87c9009a 0x41467380250392 0x15f42958527025e 0x340258a1f004f) (w 0x12c054802f013e 0x1365ab800c8097 0x26e1ae83610d1d 0x41a054c04d06ca)) (q (w 0x12c0548da70996 0x160462240a9809a 0x14641b68311066a 0x26c62b889501da) (w 0x2a41b2835d06c2 0x134025800d005e 0x1a745428c828153 0x28341a08725037a))) (q (q (w 0x3b415e8b43188a 0x302c04d8c57173a 0x341b2835d06c2 0x2a4026802f013e) (w 0x16d4144856281af 0xdb462b8335188a 0x215a06ecb9d02de 0x192c38f896d0452)) (q (w 0x315c18f86d90da6 0x26a071cb9d02de 0x6dc6d38a3101ba 0xd941ae83611816) (w 0xbc04f80a901ae 0x2a61aa804d001a 0xbc04f824301d9 0x3c0f58c57173a))))) (q (q (q (q (w 0x158a06bc0090026 0x32407180dd88a6 0x35c0f58d6f0996 0x2e7462b8009112a) (w 0x1940db8a310136 0xd541b2835d1816 0x2a415782b10002 0x12c017809f009a)) (q (w 0x2e8c0ed889480cb 0x3443da409b858a 0x2f8c3de821f089a 0x41417f40a98fe6) (w 0x2064c21f0822 0x1ed407687010152 0x1e0414b809f089a 0xd8c1a98d530fe6))) (q (q (w 0xcc419a809b0f86 0x1edc006802f0622 0x2a603287810096 0x28c455984690b59) (w 0x45c32b40d183e2 0x11942ea84ab1462 0x113438f87b50ac2 0x2a44d240d785de)) (q (w 0x38c53a8ba281c7 0x13404d40a98152 0x2262026c04b00ca 0x83c3ca40e38fce) (w 0x76c5a180a481fb 0xac40548065001a 0xd4c07e804d06c6 0x12c017809f009a)))) (q (q (q (w 0x225a026c0a900ca 0x166406888e1102a 0xa141cd88990dde 0x27c15883631686) (w 0x20ec0af8893005e 0x42c00080a90f2a 0x340258065009a 0x26e5ab809a81a3)) (q (w 0x194025800d01a2 0x14b446b855881a3 0x8b410480ed08ca 0x1b542e0821f11fe) (w 0x16642ce879b0002 0x38c0ed802f013e 0xa5c02583631aa6 0x19400680d10136))) (q (q (w 0x13602680a90096 0x3402683530135 0x822026c04b00ca 0x12ac2e08465045a) (w 0x354c0ed8297014a 0x13643f980d68137 0x1edc3c087ad0f86 0x12ac23288828153)) (q (w 0x57c2e0868b0dc2 0x2a404d87951076 0x354c006802f013e 0xbd417386090096) (w 0x34026832b06be 0x136026835100ca 0x22032c04b1306 0x11609081a1008a)))))))) (q (q (q (q (q (q (w 0x3408b804105ad 0x26e025804d1582 0xd8419883911815 0x48404d40a99582) (w 0xf14484409b801a 0x3404d8155092a 0x340aa802b009a 0x19400680a90136)) (q (w 0x125a015c04b009a 0x8ac212801708d2 0x79a00bc11d0da2 0x12e1ea810b06ca) (w 0x1c02283650205 0x1ac41538678809b 0x167c00b86e70d66 0x402680b30b36))) (q (q (w 0x1241b1835f0096 0xbc04f828d1312 0x1b440338081023a 0x5e006802b0c6e) (w 0x12e1ab868b1281 0x4c5aa833117b5 0x8ac025404d81ce 0x18dc0ac86d100ce)) (q (w 0x6845eb80088097 0x474026804b0166 0xd8c31b86d100ce 0xac1af802f013e) (w 0x274a00bc017001a 0xd940cf8ca5157a 0x29c1b18ba1009a 0x1b44033811d002e)))) (q (q (q (w 0x34015835f0c6e 0x1a2c16a8998802f 0x1340fd894105a6 0x5c0d9835706c6) (w 0x474017809f06be 0x18dc0ac86d100ce 0xfb200bc00d0056 0x132c025c1fb01ba)) (q (w 0x80442a82d51ade 0x1340fd886f03f2 0x6cc31b815900ce 0x47436889890396) (w 0x26e0e0820280cb 0x262431b806700ca 0x19608e86d10366 0x27e0fd81f903e1))) (q (q (w 0x1c1b08353033d 0x1b4431b80670eb6 0x2a44d080448153 0x4741468637000e) (w 0x2a60d68150808b 0xcd449185b50975 0x35bc0f384cb0152 0x7e4100885505aa)) (q (w 0x19c02681fb10de 0xa3431b81590da2 0x4744c480650092 0x340158017008a) (w 0x1b4403380450136 0xac08e89890c6e 0x4740d44045801a 0x26e006832b0056))))) (q (q (q (q (w 0x33641b44045808a 0x19c1038201048e 0xb3a059c6370da2 0x261426786670182) (w 0x18dc35a8369014e 0x262405980a910de 0xa0402686d100ce 0x13631b811d06da)) (q (w 0x2a601583730019 0x12dc293850910a9 0x175c03387dd15f6 0x6440be87068167) (w 0x21bc36d82030166 0x13419a89890152 0x18dc3688067023a 0x11400b800d0056))) (q (q (w 0xac36880310136 0x13c293400d801a 0x8d434540178186 0x11614d80008057) (w 0xb92026c9b30ea5 0x5c295404f822e 0x26e0558b9e802f 0x1f740ac84810095)) (q (w 0x6cc671846102fa 0x2a6102809e8097 0xc6c3b982f306ca 0x2ae4a089650db6) (w 0x1a2c1b2836f0095 0x2ac0d8815902fa 0x25943d381050176 0x6cc230894102b6)))) (q (q (q (w 0x96c342404b99c6 0x24408781090752 0xd9434580648123 0xaa404882a306ba) (w 0x1aac0ad8965001a 0x6cc2308ce303d6 0x28c3ec87dd0002 0x205c0ac817d0102)) (q (w 0x250402581cf03a6 0x12e0d9846119c6 0x222c266800d0071 0x19c07986e280cb) (w 0x1b4457d86370062 0x163466a85388123 0xef42a38187083e 0x1fb445f8c41093e))) (q (q (w 0x11dc45a800d114a 0x15e43e88c8a8147 0x1b8a055c335048a 0xf0c07680c7032a) (w 0x14043ce40b38c52 0x11442388ae3063e 0x184c1da83f70dae 0x229438d88090b96)) (q (w 0x2443df8135001a 0x1b9c059888b06d6 0xbc32c88c10156 0x18242ea854d0bf2) (w 0x2cc41f640ab866a 0x13642b040b38bb2 0xbbc38f85d51182 0x18241aa879d06ae)))))) (q (q (q (q (q (w 0x1043ce40bb866a 0x41408b85910dc6 0x1c642298491006a 0x192405d8843057a) (w 0x18242ea80ab0b96 0xbc415800d066a 0x1b8a055c0910f7e 0x124401a81170082)) (q (w 0x3461b288c08177 0x1c2405d84530c66 0x20ac42182bd0b82 0x210c174879d005e) (w 0x2443df802f1056 0xd5406bc0ab117e 0x1fcc1ab88c081bb 0x1e7406b80ab117e))) (q (q (w 0x114c38c40d781ba 0x38e357887a81bb 0x53c07640e78b3e 0x1fd42628d390f3a) (w 0x3ce460800d0a82 0x282a07ec4cd0ef5 0x12641e541018242 0x230407987cd093e)) (q (w 0x155429883570dd2 0xbbc1cd86fb0dde 0xbc41588a5043e 0x22d437380d7117e) (w 0x2992081c0ab1882 0x14c42a984310146 0x127c24c83cd0cea 0x229446080f30f9a)))) (q (q (q (w 0x1b9c45f882b001a 0x1c4c37d86dd1882 0x22d41cd86ef05de 0x10c41de8a6481e7) (w 0x168c24f849910f6 0x1bec079860f0842 0x3445282ef0dba 0x445a88bf005e)) (q (w 0x40e05580d70206 0x108405985170145 0x3cc37d87130c1e 0x3b4445816f05de) (w 0x1b9c45a81031086 0xbc415800d114a 0x2ac45f80910f7e 0x1bb413940a381ae))) (q (q (w 0x3ce17786dd0d4a 0x3c405d8117032d 0x222c2328657016a 0x21ec53284c501e6) (w 0x22943f6849f0466 0x1efc017882b001a 0x35c05588bf0122 0xbbc36e88430146)) (q (w 0x2ee051800d01ce 0xd5c43d81771181 0x1b8c020803f0f3a 0x2440068121022e) (w 0x10606b86570176 0x132401082730bb1 0x127c34b86490d92 0x21ec35784310b96))))) (q (q (w 0x167c00688a50fda 0x22fc05180411116 0x1efc017882b0156 0x29c09940418122) (w 0x195c31480ed018e 0xc042a888d08123 0x130408285bf079e 0x3c40c7898708a6)) (q (w 0xe5c26b83f88147 0x4b40be84950f3a 0x2ae25488a503aa 0x28c05589930dc5) (w 0x1b240538843057a 0x1a742e087090b96 0x3401c84c50b72 0xa38862)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1425454),(1,222846737750257574251306500102),(4,98967590600839),(6,33),(7,98967590600843),(9,98967590600851),(11,123709689446557),(16,30512035821975053840924863109280808301809214152731),(17,121510666289266),(18,1035951624186085576),(19,68009235401678003683598391),(21,8043492070648114012215),(22,14161666199),(23,183),(24,1171591),(25,747783489994383614051980009510),(26,1720455),(27,9298276019114752237646),(28,53332488618016),(29,4612231017210325721143),(30,1695790),(31,14698537099),(32,15704727649),(34,792727004046802990),(35,69520835506133846121111594),(36,15101083762),(37,837756952402600033),(38,12323478962720924549134),(39,10268860530),(40,15100928145),(41,123708078530705),(42,10551893420373096783894),(43,116561924391106),(45,30226724568576032986357789),(48,1008893738242678880),(49,1472695771055865862),(50,1053962166082338845),(52,15101083805),(53,139103322046658),(54,614065412204744604098104877111),(55,139103322104002),(56,702630269467648091),(57,76170591488721168286089246),(58,9298280535915499159667),(59,86441110935733452277014553),(60,1139534415615557826),(61,6494033124102673408139),(62,1139532216458084546),(63,139104932823154),(65,1013426478418354370),(66,11585266932798737309746),(72,8338914709702414893170),(75,1843357),(77,66195588471883872850862218),(78,871577495546406289803884019744),(79,623996740358795194363834056818),(80,1053965464281677856),(81,318540686604198394205692229487718702841911),(82,1135043456009134108),(83,12550791327),(84,76171477094560799264915570),(86,1008909131539685472),(87,8633859931998217560090),(89,414381195644887066),(90,120960977158258),(91,98968060395688),(94,9335110971468977643692),(95,100953386305333496042348558),(96,1121491976002461849),(97,123708951249053),(98,569520124632220564321810636822),(99,1017933924523991154),(100,108210298381827194577412143),(101,126458938376337),(102,76473192180276620386910322),(103,579418205555438929239906271368),(104,15704760444),(105,7158147446950403104914),(106,123707273224246),(108,123705662513182),(109,25577393817150391245278141298661327990851740188678),(110,116006262300722),(111,66196436693304502038814734),(112,34456525915544701768908806),(113,1053955569012637728),(114,1058466873409552498),(116,136901614207111),(117,120408737988662),(118,1017933924792713330),(119,67707889489577873350295645),(120,1053963273782313099),(123,1925166),(124,126034796605192810220724249),(126,1139539355095507035),(127,98967590625448),(128,115462613704839),(131,123156577886304),(138,355810211233259546),(143,13577348630436500594705),(146,123709756661954),(149,76170591758953643703681120),(158,1819486138248028170),(160,75263934301254265863274611),(163,1040451924674576498),(164,1013431426891710658),(166,9298276029017134923869),(171,1121489226216669320),(174,544999333096251417),(180,544988887400488992),(184,626472924181561985397532491911),(186,120408268595339),(187,563003285037121565),(191,16711540905),(192,990912325082046578),(193,65893357062023359596052636),(197,8080511661237051899962),(204,139103321997457),(205,15100739608),(211,581890458266250536891381235826),(213,100955857835763100998164497),(217,10671497351),(218,75264155612640805295505522),(220,16980582514),(225,1288047087694594070),(226,1288047087694594062),(227,1288047087694561294),(228,123709756555409),(229,123708078432370),(240,1597463),(242,16711393419),(248,9298276030114096889970),(250,8264852966542716051471),(251,873792345753075846),(252,873796743799586950),(253,124804368777350),(255,8302030243599738224754),(256,873791246241448070),(257,873793445264703622),(258,873797843311214726),(261,1013430325769355422),(262,139104931954781),(264,463901001343295505),(265,9150593986731289845789),(268,123708884189328),(269,708176662587380121594640662619),(272,927840490560397390),(273,1058466873409265803),(274,10847144907794660253702),(275,842260551895662620),(277,113810125037703),(279,94018043199622),(281,1892559),(283,55919534564749182701256838),(285,102266259726495),(287,83016886444082),(292,123708883779728),(293,8634062628074497925258),(294,1139547606802047090),(295,1040448075846967490),(296,16644431992),(297,139100435169308),(298,8043618185727237677083),(304,583966414772609378673503750622413647503383),(306,5111746643766533032005462230925468),(307,7158178969948368552070),(311,436892599731879950),(312,14697775127),(313,1349331213576606419231832020547063060069867543),(318,1008890439305085024),(322,3689614557359649382426),(335,1013430876666085521),(346,1139547609553813618),(348,842266599142613106),(349,247605841542286926641138581510),(352,16711360617),(356,10551749296388726538257),(357,120407194837127),(358,65894057876106442438860822),(359,9150427321111833264248),(360,100066095235126),(362,124259512238194),(364,13892837511),(365,3800385093794521276433),(369,7822122132917426733192),(373,126457931768014),(374,6979977264),(375,413),(382,16926990841650492131721238),(385,136904634441842),(387,8043600154838469697559),(388,544999332492271641),(390,136900942962833),(391,1053925883809046583),(400,544988887400054809),(401,69519064483545852848431127),(402,8043708259925788049435),(404,12080996520),(406,2176904969476343283734),(409,1017911380173275219),(418,517946396431958042),(429,927828394320977935),(439,76170370132296434296004624),(440,138851324195685375636296540695680367312906),(441,10671562899),(442,1121520015293751410),(448,1769969634775760968),(449,15436726467),(454,5866582561836069412879),(455,14094114963),(458,1823976541990764550),(460,1360112928807968785),(461,420),(462,2039977),(463,1468216364308684806),(464,1468229558448218118),(465,716135566630379543),(468,1841990940500246534),(470,15503376519),(471,1121522761589727334),(476,931007081019862663705517293598),(478,7464233779847364013353575824097352),(485,1824012830304206920),(486,1747451636638908488),(488,1837523629186318408),(489,8486322008206566809616),(490,11745435801),(491,1486237360156401674),(492,66527433523256),(494,563016481593196636),(496,86441775126610894857117713),(498,1010265462141132823407404638240),(501,1769933346462318598),(502,50583642456090),(509,4575283473772280610860),(510,10201333784),(512,37782953631507184999530530),(513,463902101391925262),(515,53199082445646305766228104),(516,86446239720617418101612558),(522,1504246261309063182),(524,37783396465973088802471970),(525,15089702383366206349318),(526,14942425704640249831496),(528,307045703955139225257006268448),(529,14942074387581001416719),(534,13208990254245236752422),(543,14351832620417824284678),(545,30225322453892447301099559),(546,7600878292668978028559),(547,15052993577442286829597),(550,563012631691485213),(551,263428181326936634102202956220395304184451595774312454),(552,36271464338120168576712728),(554,14295490707),(555,124257364500594),(556,1522266157712302098),(557,614087779435475878840921088039),(561,120410819158130),(562,14698569842),(565,12987052816778656350240),(566,1892398),(567,981886983817388059),(572,8265123232005697019962),(574,503638508511097501600358499547805483597858),(576,12483715218),(577,842266599142604915),(580,1035907085977919535),(581,62266542601536204991356950),(585,16711852213),(590,1585320401054597152),(594,63173790476715710720688274),(599,129207449108594),(600,106393737087166692446355488),(601,1558296054712582170),(603,121510196109427),(611,1013393482733314071),(621,1135030814645649522),(628,129208120270962),(633,1139534415481421978),(634,579414578187675272741955616882),(637,8634121188616502034547),(638,1585320401323098144),(639,1585320401054146577),(640,15704760378),(644,68727262158939),(645,17044175241230),(646,1666466566462398514),(649,927837190414786698),(653,463901001343385614),(655,1585320401323032608),(656,17594266599438),(657,7158178972145177116786),(663,23757373539),(664,23757471843),(666,139104933027954),(667,15436898419),(668,1693419988130267192),(669,29922832695026112912244742),(672,53332488683552),(673,202317387923504),(687,123709689544818),(689,124258908258418),(697,74961555222845776997793906),(698,16926990787607296603275286),(700,16711999657),(701,12322780866295170981919),(702,15101141137),(706,30226244894692669982834698),(709,927828391167139870),(711,12987070831177366765585),(712,10551803340134145040406),(713,30790016974870),(715,16913375436),(723,202317119488048),(726,9298276030116244635762),(727,76170591758938245439946782),(731,940939013525403965817992208413),(732,432),(736,416),(737,16711590002),(738,86446239720617418101612566),(740,1139547610090717298),(741,428),(742,424),(743,8486488675487908905074),(744,124259646742642),(748,17594266632214),(749,136904366006386),(752,13724936101522781667380),(754,127008224387187),(755,14698463346),(756,1135044009322422387),(757,119860794826867),(762,57179906629649),(763,1135043461982617780),(767,124259512262770),(768,53332220182560),(771,6899902032168378056819),(774,121502545084448),(779,6899902034917157068915),(780,138554908508275),(781,12323141198251194712143),(783,1657381842778980369),(785,1139547610090455154),(788,14697947250),(789,134155586986098),(790,138555109695602),(791,8338874179505261527154),(793,13651153631026661179442),(795,10671571097),(796,14315123789751604543522),(804,3514655),(805,3547451),(806,1053955572166418447),(807,10551947467966604615705),(811,14698070130),(815,3449113),(816,3514649),(818,3959832618),(819,68727597850716),(820,436899197002973213),(823,120407194738827),(824,3547423),(825,26391433527334),(826,3187043),(828,463901001410535438),(830,355810211233259542),(835,106394622638973019944091680),(836,544988887132012576),(837,63225878470682),(838,3547439),(843,544988887400448032),(846,3547447),(847,8043483010116975058958),(850,409860003831472150),(851,11437526291494759424041),(852,13872496542762679066649),(854,711649014735487006),(855,53332220174368),(856,1035908187906162790),(857,124255217016946),(862,120960977551474),(865,3383631),(867,3481935),(868,3514703),(872,10671562894),(875,3514715),(877,1116972981198831736),(879,2892057),(881,128652659474566),(883,15705358563),(886,12986944727088460570656),(887,3449191),(891,11142297321521979711530),(892,1062978719843696715),(894,1504246261308645390),(896,1859759),(900,3416435),(901,3449203),(903,7490220367124035100787),(904,409845160357371918),(909,563003285842886688),(912,11812544649),(913,1414180314733232157),(916,1058469622188753101),(918,1121520566325100658),(919,14094327955),(920,995408780903792754),(921,1504255607157899278),(926,5801308950768048777645503533146144),(935,1008926723725729888),(938,950359589014364275),(948,8634062628074497851506),(962,15503450247),(966,6862977012776253407290),(989,62266321312731443424788495),(992,8265069188805604884512),(995,101166345224239),(996,15100879001),(998,1657393389329195085),(1002,8633918497494601515146),(1004,927821796849270862),(1009,12987052816778052313120),(1010,8634062628076712738963),(1018,563003285641101341),(1026,837748699420827695),(1028,563003285842821152),(1031,1843293),(1035,113810125013137),(1066,1008886590141939808),(1079,1134987379708313724),(1098,1008905284121591904),(1111,10551893412126692392977),(1125,1008901983707070513),(1128,1504255607157899334),(1130,12323321301549594304543),(1133,3383583),(1136,1117019166458323040),(1137,9150621011629736509529),(1139,1693419988130259032),(1140,8486484160886587252763),(1143,12322785372643577421855),(1147,1585320401322639377),(1149,10551803340134145040398),(1151,3481959),(1152,29319845682374531277381654),(1162,16980385949),(1168,12987070831177367150624),(1172,10551974489564368805902),(1178,10551749296938616569873),(1180,3514721),(1181,1585320401054588960),(1182,3449143),(1184,837749804301860922),(1186,3416379),(1188,1135009373028253852),(1193,3481903),(1194,128108541395150),(1202,819735405792378934),(1203,11142887342001365499918),(1206,1414193508872806426),(1209,3506301),(1211,113812004135051),(1216,1468222412025290758),(1218,842260551895662682),(1220,1597590),(1225,14698143891),(1229,9298167939323516395550),(1230,123159127916625),(1233,14832279698),(1236,1612355193964904486),(1238,1121520016502046865),(1240,8265123215508995563547),(1244,1135030266030686301),(1248,8486484158686758821927),(1253,1843405),(1256,9298275992726473170974),(1261,10671571091),(1270,828759649557880982),(1273,94018915745931),(1275,11437499272096421175334),(1282,11208409223),(1292,1302663),(1295,195),(1301,12148129936),(1318,120410617782426),(1323,563003285842837578),(1330,1585320401323024416),(1334,1657384043480358991),(1338,12349415569),(1357,986403780672577675),(1363,10671538315),(1371,8486484144393913065499),(1374,16980386011),(1390,120960977551387),(1391,1228883),(1400,828755250437603473),(1403,1228871),(1405,14094164121),(1406,8486511180284925698087),(1410,87421443252359),(1418,127007687123079),(1435,120960977158219),(1450,11812544665),(1451,11342651537),(1461,13892763783),(1481,7600896314770914394139),(1486,837768498281513018),(1487,986391134678106271),(1491,120409812025491),(1494,8264857502583775559738),(1502,1302675),(1503,8634062630277010899082),(1507,1135030815786868892),(1516,11745353863),(1519,16711549097),(1520,945855987910377618),(1521,15503441950),(1522,208915598835820),(1535,117112015798416),(1541,92369581219870),(1542,1121498023584841758),(1547,927841585306673206),(1549,15101288605),(1550,7600878300365559554063),(1556,7600761199081552486428),(1572,6715326496793754263686),(1579,124806650757288),(1589,123157852962846),(1590,1058466323049701515),(1595,711647909250457630),(1601,11437499272096421175318),(1605,128654941454504),(1608,927840490828922958),(1609,8486430115490425069607),(1617,1035926881885814886),(1628,9150620988537844391975),(1634,10671571079),(1637,1053968760333262887),(1651,15101190289),(1660,67133518578307852587661242631723483170),(1663,16712106137),(1692,1135035763588341853),(1694,1053955565656727567),(1699,16980402344),(1706,7600896314764337471503),(1715,6862891436128740794384),(1719,981883686357368922),(1725,9150566947541339070491),(1726,9150422813660022513722),(1734,16711491729)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574694 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4cc0028029019d 0x119c4688397092a 0xabc26084bf079e 0x1764040875302b2) (w 0x1efc086892907c2 0x192436484c50146 0x10c404885cb0072 0x168c38088b510f6)) (q (w 0xbc415800d0b42 0x1043bc84a10936 0x24604a841a8053 0xa400685a301c5) (w 0x2024068879c8053 0x3443d843100ca 0xa62d180291116 0x123418883970859))) (q (q (w 0x196082802d05fe 0x125423383ab0dc5 0x1612051c03f0922 0x1efc1f68a5702da) (w 0x194248881708a6 0x126c2508753086e 0x1c6c2c784cb1012 0x1043bc800d114a)) (q (w 0x445a821f081a 0xbbc36e882b0052 0xe6c37785b90d3a 0x322a055c02f0b3e) (w 0xfea05dc3631b1a 0x19cc2a1884304b2 0xa9c1ab849b0942 0x1d4c21d84ff11ee)))) (q (q (q (w 0x2ac460835f0176 0x87c0208779001a 0x20ac0148001116a 0x167c17786fb0dba) (w 0x19405140ab805e 0xe6c37780ab1116 0x410f85b90d3a 0x167c41588b50052)) (q (w 0xe2c0a34065805e 0x2d41af870e8147 0x5dc26288c10982 0x1b743c286e314ca) (w 0xd543ce819105de 0x172c32480770f7e 0x21ec017882b0fca 0x1043bc800d00ca))) (q (q (w 0x1942d280290002 0x4fc35740ab8052 0x87c15e89f70602 0x3437388b501da) (w 0x1043bc802f1056 0x1a74055884310f6 0xa400080650b72 0x1004150847c8177)) (q (w 0x182c2b68a6d05da 0x320c18883170626 0x186c05a8105057a 0x264c3c286e3031e) (w 0x299424d84a1098a 0x2ec2a5893b0862 0x1c2434e80770f7e 0x1b7437d86490d92))))) (q (q (q (q (w 0xbbc2e585c10b72 0x20ac00688a50fda 0x17e40208779005e 0xa4000806510f6) (w 0x299203bc0ab1086 0xbbc36e887b001a 0x3f469c406580ca 0x19603b888b00ca)) (q (w 0x341b2871b1181 0x1de403288bf0946 0xcb203bc79d0082 0xc6c17e85750886) (w 0x57445f40ab821a 0x1de4017882b00ca 0xbbc32e40bb8082 0x10fc32d80fb0286))) (q (q (w 0x400687ed0126 0x22fc251831b0052 0xbc415810d00ca 0x33e0b380410ef2) (w 0x11ac27e801b01b5 0x24f436e814505fe 0xc6c33588db0cbe 0x1774067401b8946)) (q (w 0x71c46080bb0bbe 0x4055816b0036 0x229403288bf0052 0x20ac3df810d0fda) (w 0x340208779005e 0x1e74280879d06ca 0x13142eb80b48037 0x1b7438984fd0d52)))) (q (q (q (w 0x5f41b288c105de 0x3403b888b0036 0x22fc251802f1056 0x1e74020877900ca) (w 0x58c12d83428037 0x25141d483571086 0x17041db84471182 0x1a241ec85410fea)) (q (w 0x400688a50fda 0x22fc251831b0052 0x424087801b00ca 0x1043bc802f1056) (w 0x178416f85928053 0x51203bc3cb0e1a 0xedc1df849d0dbe 0x128c18d83d900ee))) (q (q (w 0x1de403288bf0052 0x34017882b0082 0x136426b84d3114a 0x22fc25183090036) (w 0x20ac020877900ca 0x22fc2518541005e 0x34020877900ca 0x19419088be80ef)) (q (w 0x2ae00680410ef2 0x25140a181a512d9 0x320c34d86950cc2 0x2ec1ab88428177) (w 0x1dc05584d91182 0xc6c251801b0052 0x1043bc8065117e 0x6e006802f1056)))))) (q (q (q (q (q (w 0x1cb2014c25f0001 0x19444c404188c6 0x8941ca868080cb 0x23c0b5850a80ef) (w 0xc64112867f07d6 0x1a7415e8c830602 0x10e430040ab8b72 0x7bc0f682928177)) (q (w 0x3461d486ea819f 0x103c25940d78a62 0x1f8c13940db8072 0x1bb441e88471032) (w 0x20c2071c5cb1272 0x36c0a684cb04c2 0x172c32481c50bb2 0x38e071883a81b7))) (q (q (w 0x147a073c05306b5 0x6aa079c42b09aa 0x16e42e586710d92 0x14fc53640fb8866) (w 0x12641f240fd8a7a 0x3ce07987e307a2 0x1762081c113038d 0xea2048c5210122)) (q (w 0x42604881130222 0x6ec0e380e70915 0x51a073c5cb0c92 0x18e2085c4dd09be) (w 0x43e0b7843f110a 0xef208bc08f0389 0x46e37d8499093e 0x29943f184990779)))) (q (q (q (w 0x48607e84310d5e 0x172c36b816f01b5 0x48e27080e481b7 0x49e2b180f103f1) (w 0x392094c0df1139 0x2ca097ca65098a 0x46c34b41318996 0xef208dc2ef0d5e)) (q (w 0x212209bc37f07ea 0x20da09cc8391012 0x254081413b8862 0x19c437e81c6812b) (w 0x40e36e86c30dca 0x50e15a81311101 0x1812051c3890145 0x516232853512aa))) (q (q (w 0x1ae2f28a1f00d5 0x272c00b847f0a09 0x287c08284910a4e 0x52c00b85c48297) (w 0x1ac2e58649143e 0x20c42be8078802f 0x14a035c4450a4e 0x5c2af414f90a2)) (q (w 0x149c1d28148802f 0x52650f8105092a 0x1de11e81ed00ed 0x320c180808f02ce) (w 0x52407385210bb2 0x24f415e854b143e 0x172c32480950736 0x306c5c94151802e))))) (q (q (q (q (w 0x5440dd81490bb2 0x39c2364151802e 0x54400b8149106a 0x23ec0e4844481cf) (w 0x172c3c486490293 0x39c06a881d1032 0x149a073c017005e 0x5e00b80e70216)) (q (w 0x192073cc1b0915 0x11b20a8c599002e 0x1a9443881538cfa 0x5540a9883682ab) (w 0x42420d811682ab 0x1f6c442889101e6 0xbbc36e80db111e 0x102206dc5cb0c92))) (q (q (w 0x1684000809906ca 0x1664017889901b6 0x36e2e586490226 0x4c43c883651101) (w 0x21cc3eb832500b6 0x6ec06d887110ea 0x16e0aa8151002e 0x1f3c41c80e3106d)) (q (w 0x5c017815500b6 0x454236405b82a2 0xbc02d881f04aa 0x36e0178c1680b7) (w 0x38e15e8adf0c65 0x26447d83650f29 0x38c44f85a10002 0x2aa071c83b020a)))) (q (q (q (w 0x38c2ec805502ce 0xe6c324870b012a 0x227441d87df0b96 0xdc2055c0170a96) (w 0x106c0b586c107ae 0x264067811504de 0x152c2dc868d08da 0x44c08880e38952)) (q (w 0x20f409d844e8213 0x2cda08bc7e30f9e 0xe5c1d2857b00fa 0x56408b8849092a) (w 0x16840008d55022a 0xbbc2e586dd0d92 0x262408981110376 0x2ac0848847020a))) (q (q (w 0x1174127407d80b6 0x54a055c491092a 0x96c068407d80fa 0xdc33285bb0a5e) (w 0xe6c38582bd0fae 0x9642118cf881a3 0x172c3248345038a 0xe6c49e86a70e16)) (q (w 0xd945c94109857a 0x168400080d10212 0x152c0dd81110226 0x1f5c41b887510fe) (w 0xd94068410980fa 0x7c1f5867f044a 0x1640b38b930632 0x14842ec85930602))))))) (q (q (q (q (q (q (w 0xaf41cd893d0212 0x1f443f88370fae 0x16a03ec54b0376 0x346082807d0cae) (w 0x139c0a3410982a6 0x2e4c23280b5149a 0x4240dd85d902b2 0x1f602d807d01a2)) (q (w 0xcd4304850d0921 0x20ec3b882bd01a3 0x192404a80e28213 0x4ec46a40958b96) (w 0x1d0c18684950002 0x42407d80950ece 0x5c0828111021a 0x1c2c2e586c900b6))) (q (q (w 0xc0204ac07d0736 0xaf4641816700ee 0x25604a815280ef 0x41408680d10ed9) (w 0xcfa068c837057a 0x16400f80770516 0x34429085d90602 0x192c04a8837057a)) (q (w 0xe6c2dc893d0e16 0x19200fc07d0a96 0x7c01780ed09d2 0x7e02d801700fa) (w 0x16840008c1711dd 0x1b2440f8495072e 0x208c082802f0b96 0x1de00f802f002e)))) (q (q (q (w 0x164407982d10f11 0x1b7432480770122 0x208c41782ef0b96 0x2064412881f002e) (w 0x1f6017801f0f96 0x19c42628add0389 0x23bc08186cb0a3e 0xf7c2d08001183a)) (q (w 0x12441cb846712ca 0x6ec1d680ab092a 0x36c017881f103a 0xe8400c81328123) (w 0x114423386b9026a 0xecc1f8848d0702 0x11dc4778415072e 0x19b428f849d0d8e))) (q (q (w 0x460e80550206 0x152c0dd80910b42 0x17e4412881f00b6 0x5c411807d01b6) (w 0x167c03b801f005e 0x6618788be802f 0x226200bc00d002d 0xa8415d401b8036)) (q (w 0xbc076401f854a 0x11d422c40558dce 0x6a02dc5bf0b76 0x4dc01c40778b3a) (w 0x2bdc2bd407d886e 0x9bc20d86c107ae 0x6fc08980d1019e 0x1c2c2e586c9020a))))) (q (q (q (q (w 0x5ac2dc868d0736 0x19f464983008123 0x21fc06e8128812b 0x90429d831505c2) (w 0x146c33c89f704b2 0x1b3c02d852f043e 0x33c20d80910dd6 0x1c2c0b58167037e)) (q (w 0x44c25485b90d1a 0xaf400d859b012a 0x1dc000839b127a 0x16e345802f002e) (w 0xc044fb81bf0805 0xbc0b788e91382 0x5c1cd893d0002 0x16c3458091857a))) (q (q (w 0x7c37b405b80ee 0x21e443a801f867a 0x19f4049859b012a 0x24f40b582710a42) (w 0x2562dc868d0736 0x34604a82710bb1 0xc542aa82c11af5 0x1bac17d810f0a62)) (q (w 0x106c19e8259054a 0x44c183851b0cf2 0xe6c377893d037e 0xbc00b89c111d2) (w 0x7a06dc16f0fb6 0x36c29083010126 0x5ac47489c1110a 0xe6c49e802f02de)))) (q (q (q (w 0x7e00b85b90d1a 0x35a06dc14310e1 0x15bc43f40d783e6 0x21e464980db0aaa) (w 0x166c08a839b0dde 0x444089808d01ae 0x34400f85d9038a 0x400d802f00b6)) (q (w 0x5c03b85cb0c92 0x1e54578810680b7 0x225c108874d02be 0xff408289f70622) (w 0x2bf415e80c5021a 0xe6c49e802f0002 0x1dc02d868b002e 0xbc04a801e818b))) (q (q (w 0x166c439401f802e 0x16c062801f022a 0x7e03b80010036 0x207c60e80bf14c9) (w 0x6ec0ac82550b36 0x127c05d405b8002 0x2ee2cd881e812b 0x1b74364805b022a)) (q (w 0xbc00082ef0b96 0x2fe01780ea80b7 0x6c03b805b1045 0x7e006802f003e) (w 0x18c1cf405b9086 0x382031c1130222 0x24c18082ff05ba 0x4f202cc059043e)))))) (q (q (q (q (q (w 0x19e402e8277072a 0x44408981bf0a36 0x7142cd8d5480bb 0x21043e781bb00ba) (w 0x5c2e5864900b6 0x1de00f802f1032 0x1f2031c0631351 0x1cca03ec2ef0df6)) (q (w 0x17e04781c500be 0x1de02d807701ed 0x3da047c59b00b5 0x1dc290808f1aaa) (w 0x3400f805b0376 0x402e8114803f 0x70c02c81c680b7 0x16a02cc6710d3a))) (q (q (w 0x5c42087cf0b3a 0x3da00bc02f1032 0x166c41b80170cfa 0x16e092801e802f) (w 0xf241e08ba705c5 0x14ac4e58bff0896 0x7c26381c9012e 0x5243c44077820a)) (q (w 0x82c03b80d5011f 0x5c00f81bb005e 0x1e400984a48127 0x9a062c35f09ee) (w 0x24408a873d00a6 0x131c4c4859d0002 0x41400b801f0376 0x166c2e586490126)))) (q (q (q (w 0x1a7c2db806a8123 0x207406a88210f12 0x1b5c32580930122 0x172c2dc871f0c92) (w 0x5c00f802f05de 0x157c00f406b8b36 0x1ae2cd806b04e2 0x24600f80e701ed)) (q (w 0x1a94166814f08dd 0x1ac048801f0bb2 0x1d0a00bc0170b36 0x3400b406b8392) (w 0x246061801e802f 0x359a049cc1b003d 0x14845c980890392 0x16c00f81bb0bb2))) (q (q (w 0x23c40c40898126 0x1924049808900ee 0x16c017801f0b96 0x339c00f405b801a) (w 0x5c2d180ae80ef 0x24402d807708de 0x25c00f4077801a 0x176401384c68113)) (q (w 0x224237801f0376 0x5c017882b00b6 0x14141b180c4804f 0x14ac4e583d517fe) (w 0x41426380af0a4e 0x1dc00b801f0bb2 0x9c02d808908de 0x3400b802f1056))))) (q (q (q (q (w 0x1e3c27184bc802f 0x5640b7815f10a2 0x1762013c37906f6 0x3441a802703c2) (w 0x12fa00bc01f002e 0x166c00d401f88c6 0xf4c2c788ba804f 0xe8c180405b843e)) (q (w 0xb43174077857a 0xb60e881d30d66 0x188c2e480f50901 0x259c040802c8113) (w 0xb600086e7005e 0x150c13c83bb07f5 0xdb414e833f05da 0xd8c08d87c3181a))) (q (q (w 0x16e432587b90c1e 0x23e357803908ee 0xdb43ae89ed1815 0x27dc0828311027e) (w 0x1674000821f0602 0x16e434e87ad057a 0x1bec0478073002e 0xaf4177858b0d5e)) (q (w 0x1eb43db87b30f7a 0x87c03b4073802e 0x1832048c6b11282 0x24e3378223133a) (w 0x1a744c98a190121 0x9c03980930b72 0x3da057c59d0002 0x1a74017807715fa)))) (q (q (q (w 0x2bc062c83b0b72 0x16ba039c02700e6 0x1ef415e858b011e 0x5c3d687b70f66) (w 0x242047c2ef0df6 0x16e434e8a19177a 0x3466be87c0815f 0x34403b845b1905)) (q (w 0x3462dc869d005e 0x20dc53281e508f1 0x87c1b28ab681af 0x34406b80770d16) (w 0x2bc5538105023a 0x172c49c859d0002 0x35e04785b90d3a 0x1674057c0af0001))) (q (q (w 0x36e0138073011e 0x346082811d01a1 0x2ada06ec13b0271 0x270410f805b075e) (w 0x24e406880770d16 0x3742dc869d0b96 0x16740008aa7005e 0x1cc04780d701b6)) (q (w 0x270403b40d1804e 0x16e434e802f1072 0x23c06880c481af 0xe2039c073004e) (w 0x1ca047c58b1336 0x119c1c740738b32 0x1ce039801a818b 0x264c3c68bd90315)))))))) (q (q (q (q (q (q (q (w 0x132c09787b481a3 0x172c01c811b1272 0x1ecc5f187bd0f72 0x23a06dc0170b16) (w 0x24e4262807f025e 0x36c3e185cb0072 0x9c3d987b70b16 0xf3206dc01700e6)) (q (w 0x254210849900fa 0x10740b483ca80fb 0x1ba433a807d0f9a 0x410f85550a62) (w 0x21fc04a856f0b3a 0x1cc013887910ea 0xe6c37782ef0df6 0x172c49c812e80fb))) (q (q (w 0x1b445538512812b 0x238c6518b57023a 0xd7c1b186af0242 0x1bec2e58939004e) (w 0x376307859d05de 0x299408f836f1371 0x222440488ba81c3 0x25406e843101c2)) (q (w 0x36c039859d0002 0xbbc37d85cb1272 0x4bc10940dd80fa 0x3862e5893914ca) (w 0x24c0c082cb0db5 0x3843d08365029a 0x1f406e8a65098a 0x24e406d8073004e)))) (q (q (q (w 0x232c176407d8b96 0x3763a7859d133a 0x324019831114e9 0xd8c000889515fa) (w 0x225c017859d06be 0x17d400040e190e6 0x4ac030874d0b3a 0x227447080e101ba)) (q (w 0x1a74377807d10e6 0x9c2dc839b0d1a 0x1af203ec0db00e6 0x11944c985830ae6) (w 0x2f7a06ec02f01da 0x2260448d47049a 0x3b44c98a1903f5 0x882070c02f0126))) (q (q (w 0x11343c885c3073a 0x20dc44080e110e2 0x1f4044809501c3 0x256013807301b6) (w 0x19e4148805b1111 0xdbc02582a70116 0x24e40178a651372 0x2542dc868d0b96)) (q (w 0x406d802701c2 0x1cc03e80890b3a 0x1843a7812a8097 0x12c4398afd0066) (w 0x167434680010112 0x9c017807d0b72 0x6c2cc80db00e6 0x186158807a8097))))) (q (q (q (q (w 0x5c2039c20d0071 0x46c05e882f01d2 0x264c414853712ca 0x183c01788250b32) (w 0x1eac40f809306c6 0x9c4118c17002e 0x94a03dc02f0096 0x305c03d88210cd2)) (q (w 0xbc02580271046 0x5f44ed896480f7 0x5dc04987890596 0x1f6017881f1046) (w 0x1f4044c8091041 0x5c3d5807b1062 0x12c0178823182e 0x46c417407b804e))) (q (q (w 0x208c307882500e6 0x222039c02f1052 0x16640398831017e 0x207c4118c1700f6) (w 0x6c017804b004e 0x8cc4714027943e 0x1ce2b285e68097 0x2af43da89150109)) (q (w 0x1eb415e85b90c96 0x12bc293407b802e 0x1ec3d8812300fb 0x5c3df407b802e) (w 0x9203dc07b010b 0x166c29585270bd6 0x37403e4025957a 0x96013802500f6)))) (q (q (q (w 0x16e434e8ccb00ed 0x1f441a806e80fb 0x1ee03d85a30002 0x218c049c0cd0a55) (w 0x17ac03c407b80f6 0x1e6293852b157a 0x1e203ec07d1085 0x1542af407990c6)) (q (w 0x259a03cc07b00f2 0x1ee2dc868d0c9a 0x96013802500f1 0x1e663b835b0cf1) (w 0x66429381410371 0x166c04ac3830a56 0x287c0378094817b 0x112a012c027004a))) (q (q (w 0x166c29584010762 0x11c43948be50392 0x239c18c831508a6 0x274415e83b90c66) (w 0x1f143e187a50f62 0xbbc38f87130f5a 0x5c3de839b0e16 0x5c3d8812480df)) (q (w 0x173c27184da812b 0x1bc04a80bf81ca 0x1b2037c0170f62 0x1f0c3e287ad012e) (w 0x11343c0406d802e 0x1ed43e287b10186 0x1e040298078812b 0x1ec42ce844d0002)))))) (q (q (q (q (q (w 0x1ed40368095012f 0x1eb43de87c500de 0x17d4035406d802e 0x211c41b80010ade) (w 0x14aa035c0d11082 0x22ec319845305d6 0x1674000821f1972 0xbc03582bd00ee)) (q (w 0xe6c38585b90d3a 0x3da035c06d0b36 0x2c00880150122 0x1b42dc869d00d6) (w 0x1ac2cd80be80d7 0x1ac3168027004a 0x922035c027004a 0xc6c423406f823a))) (q (q (w 0x22ea048c07705fe 0x87c65c88410076 0x41408e83fd0122 0x405780d7154e) (w 0x1b428a802f0b3a 0x166c2af85b90d3a 0x1ae012806b004e 0xe1411785970b0d)) (q (w 0x2c008801506f2 0x1f4024400b86fa 0x4604285a30002 0x40ba8bd90dc5) (w 0x1b9c076899300fa 0x5600b802f0f7e 0x149c0e584b715f5 0x862036c06f0c6e)))) (q (q (q (w 0x40288069178e 0x5c00887bf00fa 0x442af4051802a 0x1ac4318051002a) (w 0x1132008c025004e 0x1e0409287b50056 0x1e407b40158186 0x1463de81c90057)) (q (w 0x16dc3c080530055 0x1443da87c50f7a 0x5402887b5012e 0x1f144b986d70f5a) (w 0xbbc38f85b90c96 0xb6a00ac0170f7a 0x1dc41b8743100a 0x1a742ce8001043e))) (q (q (w 0x540e4859b0b72 0x1be200bc59b017e 0xe342a184150b12 0x1674000823b0912) (w 0x1bec2e586c90a6e 0x21e421a884105de 0x540e487510b36 0x562cd80bf002e)) (q (w 0x5e29581410a4d 0x166c2af859b0196 0x214005c00b002a 0x49400b8054802b) (w 0x210a015c00b0392 0x1a74346802d00ee 0x466585a30b72 0x5400585a319ce))))) (q (q (q (q (w 0x222a016c0cb002b 0x5a028c79d0e46 0xac2af8015005a 0x2c4318015802a) (w 0x2e01380250022 0x2008c2690001 0xa640004025855a 0xb614380b88057)) (q (w 0x202ac2870b49 0xaac0004069852a 0x1be1438a2a80d7 0x203ec7010001) (w 0x34c00040918c2e 0x25e11b8000812b 0x13d2057c2870fa9 0xa1c06040b9850e))) (q (q (w 0x32e14387e48183 0x2019c2870065 0x94400040cd834e 0x34e133800081a3) (w 0x2053c0a70001 0x10c203400182fe 0x9e006802681af 0x36e006859f0015)) (q (w 0x1664005c00d0015 0x2e74030894081bb 0x6cc4d6849308aa 0x18606d8027002e) (w 0x2a070cabd004d 0x37442140e388da 0xe5c2b684fa81cf 0x1d4c02682a70c3e)))) (q (q (q (w 0xe3443d8199009b 0x36c03b821501c6 0x172c36482ef0df6 0x2c04285b90d3a) (w 0x157c073802701ba 0x38601380db01c2 0xf72071c0dd10c6 0x3e420c40e9901e)) (q (w 0x199c07484730a72 0x306c05287790032 0xbbc38985c100da 0x1c2c15e863303da) (w 0x22fc46085d70736 0x662dc869d00ee 0x230400c803b1115 0x21407180db117e))) (q (q (w 0x66073802701ba 0xc440e78443047d 0x22c4a48159051e 0x1d4c0378285054e) (w 0x21ec2dc868d00f6 0x37407188a501b6 0x21460d80e70392 0x9c005846d01ba)) (q (w 0x9c06d855e8017 0x374431800b0032 0xee06e80848033 0x149c67f84850c31) (w 0x6400a857900c2 0x157c07080270076 0x18601380db0016 0x14410a80530099))))))) (q (q (q (q (q (q (w 0x1a74325838d00ee 0x16e423686fb0d92 0x5417782bd0b96 0x9c01d801901c2) (w 0x37406d887b00c2 0x9c06d855f0016 0x1d02005ca1f0016 0x20c407b8199054e)) (q (w 0x131421486670b4e 0xbbc293852b0df6 0x1d0200ac02f103a 0x166c40f85f50332) (w 0x20a42b7881d01ee 0x9c005802f105e 0xee40e80be8033 0x166c00c8027002a))) (q (q (w 0x2c414882f0ade 0x1134410404d805e 0x5400c8831009a 0x3543c488190ade) (w 0x2c4178829004e 0x2c017882b005e 0x5405e8026802b 0x166c0e481408033)) (q (w 0x1b5c32585b71042 0x14ac2e585b90e3e 0x207440c82ef0a4e 0x5401380d50f12) (w 0xbc00580191062 0x157c017803a802b 0x2c00c80150b36 0xbc005882b004e)))) (q (q (q (w 0x2c017882b0b32 0x1fc0a280228017 0x149c2f48074802b 0x119406f40198a56) (w 0xee0448830804f 0x1363df88af0ea5 0x8e1818023053d 0x2a028c33b0015)) (q (w 0xd54005405386ae 0x1be07b801a80c3 0xd3c0488755177d 0x2a03ac00b06a2) (w 0x98c005407786a2 0x1fe135800a80f7 0x2a008c0110015 0x65400540858a46))) (q (q (w 0x22e0c9800a8113 0x2a05ec1910015 0x5ec00540bf831a 0x3760c4800a81b7) (w 0x2a06fc34f0015 0xd4c00540298052 0x38e1a3800a81c3 0x2a073c3590015)) (q (w 0x261400540e98696 0x3ce15c800a81db 0x2a07aca9b0015 0x24400540f98906) (w 0x41e0288bac8123 0x2a084cc6d0015 0x144001410f98d6 0x45e167800a8007))))) (q (q (q (q (w 0x2a08dc2270015 0x2e400540af815e 0x4760c1800a8173 0x2a065c0cb0015) (w 0x115c005411f8c0e 0x336066800a8243 0x2a091cb9f0015 0x29c00540d381a6)) (q (w 0x4964bb800a814f 0x2a04dc09b0015 0x14402e400b815a 0x146028805880bb) (w 0x31c2ff8035013d 0x1744078405988ca 0x18ac23280590bee 0xf140ab409f8bfe))) (q (q (w 0x15c07385e7016e 0x1409989a304ca 0x1da432b80b5149a 0x18a4042400588ca) (w 0x27c02080050112 0x1b9c06382d50bfe 0x15e07181f0800b 0xea056c0fd10e9)) (q (w 0x1fb4010403b982e 0x19c421886af14ca 0x1b2417786dd0b72 0xbbc37d80ad0b96) (w 0x4412580d28043 0x2b407b8074815b 0x13203ac03d0122 0x245aa84c701ae)))) (q (q (q (w 0x306c015806900ee 0x1924415887b0f7e 0x47c00880290b96 0x24401e8075000e) (w 0x137400f402b80de 0x1b9c08480cc803f 0x119427980350b5a 0x7e015806f003e)) (q (w 0x19240e38711060d 0x1c4460402b8b96 0x1dc07f8b550436 0x172c324802900c2) (w 0x7c02980f71116 0x131c3c4403580d2 0x172c32481c70056 0x13604b836c8057))) (q (q (w 0x9408f80770025 0xaa012c04d00d6 0x184058801316ae 0x384048811f00ee) (w 0x47a009c0250102 0xf43df8013000e 0x7c03780f7006a 0x1dc02980568027)) (q (w 0x4600886e70026 0x20ac0a5831b0b25 0x38408e8b550336 0x37c15b807700c2) (w 0x1dc079806f012a 0x7c07b805301be 0x46009801101a2 0x1dc3dd401381d2)))))) (q (q (q (q (q (w 0x71426381c90f92 0xa045028044803f 0x204415801f0406 0x1bc2ec8105038a) (w 0x1924045808902b2 0x4c07b803d0b96 0x4e07b87bf0022 0x564037814b0bb1)) (q (w 0x1efc02980130022 0x3fa008c00d01ee 0x601480770002 0x1bc00880530031) (w 0x2545ef80b68027 0x407980df01c2 0x6008801300ee 0x17640e284c70889))) (q (q (w 0x3aa00fc5cb0c92 0x1ab2012c5d9098e 0x5641ba80250c52 0x403e80890d66) (w 0x9603780110026 0x5643df8023003d 0x40378375007a 0x4400980f7004a)) (q (w 0x601780a7001a 0x19240e2801d0bb1 0x11b400040118b96 0x4e0b080b28003) (w 0xe4364841510e5 0xe641e9401d8b96 0xd6c023829318ee 0x223a00fc5cd12a6)))) (q (q (q (w 0x16c57e40238436 0x1c8420340259382 0xc42034029805a 0x1fc11780610086) (w 0x95c2cd801f0566 0xae03d80ff0002 0xac00380610051 0x166c07f801f0566)) (q (w 0x95c000807f00f6 0x8c038877e800f 0x8c5ab87528047 0x222c0b0864f0592) (w 0x384052803f001e 0x1efc4158061015e 0x15407185cb0c92 0x1e0298001000e))) (q (q (w 0x3fc2cd8d8d003d 0x1c12b800100f6 0x7e3aa872e801f 0x8e0708d8d01fd) (w 0xa3a014c0870ea5 0x8c014851b0912 0x95c3df882b000e 0x400785cd12a6)) (q (w 0x47c00f80de800f 0xc8c2c94007800e 0x3e1cd893d05f6 0x33c290805d0389) (w 0x17344a985cb0c92 0x1e03b8006803f 0x3242011c59b10f1 0x26a2014cd8d01c2))))) (q (q (q (q (w 0xdc43f88e71302 0x1f5c1d486bb0052 0x8c10f859b0e92 0x4408a80770222) (w 0x173447f82ef0e26 0x71404689350bb2 0x1c0ac85cb0c92 0x56408a80bb0002)) (q (w 0x1e2008c001000e 0x1eac087859b01b2 0x4600080110f7a 0x42011c0d90f6d) (w 0x2dac371401180a6 0x1764082808b0112 0x52c00d402b82b2 0x5642ec802b005b))) (q (q (w 0x45443d80070022 0x400381590022 0x1c00887be800f 0x462cc800780a6) (w 0x32c07c80770651 0x7140ac8579005a 0x4429085cb0c92 0xae000800700a6)) (q (w 0x264014c0770051 0xae000802b06b6 0x5dc010805f0005 0xe2e586c90c92) (w 0x18cc44e81c90ead 0x114c149839905f2 0x2ac07c8a4d04ae 0x1c2c2dc868d0196)))) (q (q (q (w 0xb408280010736 0x16e434680cf0006 0x56429081130222 0x42e58649038a) (w 0xac69e887b1182 0x40088053000e 0xc00887be8007 0x20aa001c0070b3e)) (q (w 0xbc00180070b32 0x7dc08f4003801a 0x21bc0bb87d8800f 0x37405f81070236) (w 0x3e44f980068023 0x21ca003c02f0006 0x27401c80250066 0x1a342e589391372))) (q (q (w 0x1a010c99d0b72 0xc6628003177a 0x1c0298010800f 0x14c01040118006) (w 0x1e1405e800101b6 0x440d9802f000e 0x4600d859b0006 0xae06e80bf0dc5)) (q (w 0x64008c00d0021 0x2200cc0530b32 0x5c03b80e11b1a 0x4400380190056) (w 0x1c408b40098006 0x36c05f80ed10de 0x24029800701ba 0x5e00181b30006))))))))) (q (q (q (q (q (q (w 0x80410283390f8d 0x1c06e80bf0002 0x5c0048003005e 0x42004c0031432) (w 0x26004800300da 0x80464540118b36 0x1c06e80bf0406 0x4403b82d90006)) (q (w 0x2001c0090006 0x1442dc40078cfa 0x1e08680068013 0x424096822f0135) (w 0x2f42328bbd0cae 0x5e01d88228023 0x66001810b0169 0x312439885830241))) (q (q (w 0x195c31480e517c2 0xae0018465005e 0x16e433e805110f1 0x1664016c0010006) (w 0x23c3db4031821a 0x14c01580310067 0x1ddc04c801e8063 0xac01980310eda)) (q (w 0x7e000859900a6 0xbc00f80eb002d 0xb200bc00300a6 0x8c03c401f821a) (w 0x7e000801f0f7a 0x20843c481610229 0x7c3d5881f01aa 0xbc000819b0056)))) (q (q (q (w 0x5e00b85150b32 0x1dba003c00710f6 0xc0818921004e 0xff421880010132) (w 0x14c003876d0efe 0x7e00b87be800f 0xbc00f80071055 0x5e2cf8007802e)) (q (w 0x7e003859b00c9 0x1d440b081c91111 0x176402880870f36 0x16e400084c70a42) (w 0x5c2cd87bf0006 0x20ac003801f0186 0x7e003859b005e 0x2222011c59b000d))) (q (q (w 0x22ec02588970e36 0x14c001809e804f 0x7c01186e70057 0x18a016c02f002e) (w 0x4c438d816d093e 0x1d7c3bf877d0ee2 0x87c028810d060e 0x16e4377802d004e)) (q (w 0x103400180010736 0x5c00f8053000e 0x240004027805e 0xadc0f840098006) (w 0xc6c373800f00ee 0x243bb88b90046 0xc0008027098e 0x2600b801f00a6))))) (q (q (q (q (w 0xc6c49e86ef0191 0x1d743de87c30736 0x5c00f80010012 0x242cd882a8013) (w 0x6d2003c02f000e 0xc0518465149a 0x442af4009817a 0x2a007c0030b36)) (q (w 0x8436e802914ca 0x444dc802f05de 0x1c0308001002a 0x56001859b0b32) (w 0xbc343800b0041 0x166c17786dd1372 0x400880530b32 0x1c00a800300c2))) (q (q (w 0xbc015400b8036 0x167c004855e8023 0x20c0ff40098006 0xc29585db0a4e) (w 0x2600780090dce 0x167c2af80bd0031 0x442af40158006 0x24a008c6e70006)) (q (w 0xb6405440178006 0x3c0088125002e 0x240018bbd002a 0x1e00680070016) (w 0x131435689010fb1 0x18a4072810504fa 0x42400380010cae 0x141a004c00308ca)))) (q (q (q (w 0x21409380f507fe 0x18a423280c505aa 0x2e0018041000e 0x1ce43a580130e6d) (w 0x1cc005400f801a 0x46029800300c2 0x2d5c070807718ad 0x4404f8015800e)) (q (w 0x16640018053005e 0x462cc8010802f 0x3d426283cf0039 0x27c58a81fb01e2) (w 0xbc003800d08ca 0xd6c2cc80cb00a6 0xc00b899d0002 0x13c00440118022))) (q (q (w 0x260038003001a 0x2400180110009 0x472002c02f00a6 0x1c5ab807701c2) (w 0x26e400988708013 0x18400280088023 0x14c01780208027 0x26c408a40178002)) (q (w 0xe400cc7b710e6 0x3ec008401b9372 0x6400d800f1852 0x400980611372) (w 0x16ba008c053000a 0x1edc39c87b30866 0x4c02980050022 0x2140914005801a)))))) (q (q (q (q (w 0x4641b9800303ee 0x4600380bd039e 0x1400380bd0c6d 0x80406080a88027) (w 0x4368863700ce 0x1c58283730006 0x282002c00500a6 0x14c00989b90b32)) (q (w 0x5c002899d00c2 0x34002801300c2 0x18400a800a800b 0x167c373400b80a6) (w 0xc2cd800b00b2 0x1401f8053005e 0x4e2cf80048017 0x26030800b0011))) (q (q (w 0x2e416a808b03f5 0x4040018001010a 0x1c00184650b36 0xa42005c005007e) (w 0x12c401288f703ea 0x3c49c868d054e 0x26e400485cb0b72 0x4c00080530016)) (q (w 0x60068061005e 0x5641f683330a11 0x4406f8d6f01de 0x7ec102886f10aa) (w 0x21410181f70402 0x1841158373024a 0xc02980050002 0x287c0018049000e)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z885 := (m.upC 17 0 [16, 19] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  intro h31 h53 h55 h56 h59 h61 h80 h94 h95 h96 h107 h108 h111 h123 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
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
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2574694 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4020,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z901 82),(R u98 Z1938 98),(R Z3094 u59 59)⟩,⟨⟨Z300,Z4113,Z300,Z300⟩,(R u94 (R u82 Z1113 82) 94),(R u98 Z2151 98),Z3505⟩,⟨(R Z509 u66 66),(R (R Z1367 u31 31) u59 59),Z2378,Z3830⟩,⟨Z651,(R u34 (R Z1729 u2 2) 34),(R Z2696 u120 120),Z3940⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4040,(R u1 Z101 1),(R u1 Z101 1)⟩,Z937,(R u119 Z1996 119),(R u63 Z3235 63)⟩,⟨⟨Z333,Z4141,Z333,Z333⟩,(R u56 Z1186 56),Z2241,Z3591⟩,⟨(R u107 Z547 107),Z1423,Z2459,Z3874⟩,⟨Z670,(R Z1770 u43 43),(R u127 (R u119 Z2850 119) 127),Z3959⟩⟩,⟨⟨⟨Z172,Z4059,Z172,Z172⟩,(R u18 Z981 18),Z2042,Z3328⟩,⟨⟨Z385,(R Z4161 u53 53),Z385,Z385⟩,Z1254,(R (R Z2326 u111 111) u125 125),Z3670⟩,⟨Z585,(R (R (R Z1470 u30 30) u31 31) u61 61),(R u34 (R u18 Z2561 18) 34),Z3901⟩,⟨(R Z745 u31 31),(R u98 Z1826 98),Z2946,Z3978⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4093 u53 53),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1057,(R u107 Z2094 107),Z3437⟩,⟨(R u1 Z423 1),(R u18 Z1303 18),Z2358,Z3762⟩,⟨Z622,(R u96 (R u94 Z1540 94) 96),(R u119 Z2627 119),Z3921⟩,⟨Z786,Z1892,Z2990,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4025,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z907 82),(R u98 Z1948 98),(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨⟨Z309,Z4127,Z309,Z309⟩,Z1130,(R u98 Z2163 98),Z3540⟩,⟨Z515,(R (R Z1389 u95 95) u123 123),(R u63 Z2385 63),Z3835⟩,⟨Z656,(R u98 Z1735 98),Z2753,Z3944⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4044,(R u65 Z116 65),(R u65 Z116 65)⟩,Z948,Z2011,(R u63 Z3267 63)⟩,⟨⟨Z341,Z4147,Z341,Z341⟩,(R u56 Z1201 56),Z2276,Z3596⟩,⟨(R u107 Z554 107),(R u96 Z1427 96),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3881⟩,⟨(R Z694 u30 30),(R u107 Z1789 107),(R u56 Z2877 56),Z3963⟩⟩,⟨⟨⟨Z185,Z4064,Z185,Z185⟩,(R u82 Z999 82),Z2055,Z3337⟩,⟨Z398,Z1267,Z2331,Z3686⟩,⟨Z594,(R u94 Z1479 94),(R u98 (R u82 Z2587 82) 98),Z3906⟩,⟨(R Z750 u31 31),(R u98 Z1838 98),(R (R Z2959 u123 123) u125 125),Z3982⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4099,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1064,(R u107 Z2106 107),Z3462⟩,⟨(R u65 Z440 65),(R u82 Z1322 82),Z2363,Z3773⟩,⟨Z631,(R u94 Z1551 94),(R u119 Z2639 119),Z3926⟩,⟨Z795,Z1901,Z2995,Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4029 u53 53),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z914 82),Z1965,Z3194⟩,⟨⟨Z316,Z4132,Z316,Z316⟩,(R (R Z1154 u31 31) u55 55),(R (R (R (R u107 Z2219 107) u108 108) u111 111) u123 123),Z3560⟩,⟨Z524,Z1394,(R u63 Z2398 63),Z3854⟩,⟨Z660,(R u98 Z1740 98),Z2787,Z3949⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4049,(R u65 Z127 65),(R u65 Z127 65)⟩,Z963,(R u56 Z2019 56),Z3317⟩,⟨⟨Z348,Z4151,Z348,Z348⟩,(R u96 Z1222 96),(R Z2299 u61 61),Z3633⟩,⟨(R u107 Z558 107),(R u96 Z1437 96),(R Z2513 u53 53),Z3885⟩,⟨(R u94 Z705 94),Z1799,(R u56 (R Z2883 u55 55) 56),Z3968⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4084,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1009 82),(R Z2063 u120 120),Z3351⟩,⟨(R Z403 u80 80),Z1280,Z2341,Z3726⟩,⟨(R (R Z614 u80 80) u108 108),(R u96 (R u94 Z1527 94) 96),Z2610,Z3912⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),Z1854,(R Z2963 u125 125),Z3986⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4104,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1072,(R u34 Z2119 34),Z3467⟩,⟨(R u65 Z449 65),(R u82 Z1329 82),Z2368,Z3789⟩,⟨Z637,(R u34 (R u1 Z1666 1) 34),(R u56 Z2653 56),Z3931⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1910 34),Z3007,Z4011⟩⟩⟩,⟨⟨⟨⟨Z88,Z4034,Z88,Z88⟩,Z924,(R Z1984 u55 55),(R (R Z3201 u30 30) u61 61)⟩,⟨⟨Z320,(R Z4136 u53 53),Z320,Z320⟩,(R u119 Z1171 119),Z2235,Z3577⟩,⟨Z543,Z1403,Z2448,Z3864⟩,⟨Z666,Z1752,(R u127 (R u119 Z2843 119) 127),Z3954⟩⟩,⟨⟨⟨Z141,Z4055,Z141,Z141⟩,Z970,(R u56 Z2028 56),Z3321⟩,⟨⟨Z352,Z4156,Z352,Z352⟩,Z1236,Z2320,Z3644⟩,⟨Z572,Z1444,Z2539,Z3897⟩,⟨(R Z719 u80 80),(R u34 Z1812 34),(R (R Z2933 u59 59) u61 61),Z3973⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4089,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1025,(R Z2086 u43 43),Z3399⟩,⟨(R u1 Z408 1),Z1286,Z2345,Z3741⟩,⟨Z618,(R u94 Z1534 94),(R (R Z2620 u55 55) u59 59),Z3917⟩,⟨Z779,Z1880,Z2968,Z3994⟩⟩,⟨⟨⟨Z275,Z4108,Z275,Z275⟩,(R u18 Z1083 18),(R u34 Z2134 34),Z3495⟩,⟨Z471,Z1355,Z2374,Z3816⟩,⟨Z646,(R u98 (R u65 Z1692 65) 98),Z2682,(R Z3935 u53 53)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1918 34),Z3071,Z4015⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4021,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z902 82),(R u98 Z1942 98),(R Z3096 u59 59)⟩,⟨⟨Z306,Z4124,Z306,Z306⟩,(R u94 (R u82 Z1119 82) 94),(R u98 Z2152 98),Z3524⟩,⟨(R Z510 u66 66),Z1370,Z2379,Z3831⟩,⟨Z652,(R u98 Z1730 98),(R u119 Z2738 119),Z3941⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4041,(R u1 Z104 1),(R u1 Z104 1)⟩,Z938,(R u119 Z2000 119),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z334,Z4142,Z334,Z334⟩,Z1188,Z2242,Z3593⟩,⟨(R u107 Z548 107),Z1424,Z2460,Z3875⟩,⟨Z671,(R u107 Z1777 107),(R u127 (R u119 Z2852 119) 127),Z3960⟩⟩,⟨⟨⟨Z173,(R Z4060 u53 53),Z173,Z173⟩,(R u18 Z985 18),Z2044,Z3331⟩,⟨⟨Z386,Z4165,Z386,Z386⟩,Z1260,(R (R Z2328 u111 111) u125 125),Z3680⟩,⟨Z588,(R (R (R Z1471 u30 30) u31 31) u61 61),(R u98 (R u82 Z2577 82) 98),Z3902⟩,⟨(R Z747 u31 31),(R u98 Z1828 98),Z2947,Z3979⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4094 u53 53),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1058,Z2096,Z3445⟩,⟨(R u1 Z426 1),(R Z1311 u30 30),Z2359,Z3763⟩,⟨Z626,(R u96 (R u94 Z1541 94) 96),Z2630,Z3922⟩,⟨Z788,Z1893,Z2991,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4026,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z909 82),(R u98 Z1949 98),(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨⟨Z310,(R Z4128 u53 53),Z310,Z310⟩,Z1141,(R u107 Z2211 107),Z3542⟩,⟨Z517,(R (R Z1390 u95 95) u123 123),(R u63 Z2390 63),Z3837⟩,⟨Z657,(R u98 Z1736 98),(R u56 Z2767 56),Z3945⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4045 u53 53),(R u65 Z118 65),(R u65 Z118 65)⟩,Z951,Z2013,(R u63 (R u56 Z3269 56) 63)⟩,⟨⟨Z343,Z4148,Z343,Z343⟩,(R u96 Z1210 96),Z2283,Z3613⟩,⟨Z555,(R u96 Z1432 96),(R (R (R (R Z2486 u80 80) u108 108) u111 111) u128 128),Z3882⟩,⟨(R Z695 u30 30),(R u107 Z1790 107),(R u56 Z2878 56),Z3964⟩⟩,⟨⟨⟨Z186,Z4079,Z186,Z186⟩,(R u82 Z1000 82),(R Z2060 u120 120),Z3339⟩,⟨(R Z400 u80 80),Z1273,Z2332,Z3688⟩,⟨Z599,(R u94 Z1481 94),Z2594,Z3908⟩,⟨Z761,(R u98 Z1841 98),(R (R Z2960 u123 123) u125 125),Z3983⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4100,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1069,Z2109,Z3463⟩,⟨(R u65 Z443 65),(R u82 Z1323 82),Z2364,Z3774⟩,⟨Z632,(R u96 (R u94 Z1643 94) 96),(R Z2644 u123 123),Z3927⟩,⟨Z830,Z1903,Z2997,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4031,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 (R Z916 u66 66) 82),(R Z1979 u55 55),(R Z3198 u61 61)⟩,⟨⟨Z317,Z4133,Z317,Z317⟩,(R (R Z1155 u31 31) u55 55),(R (R (R u107 Z2220 107) u108 108) u123 123),Z3564⟩,⟨Z529,Z1397,(R u63 Z2402 63),Z3858⟩,⟨Z663,(R u98 Z1742 98),Z2789,Z3951⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4051,(R u65 Z128 65),(R u65 Z128 65)⟩,Z964,Z2020,Z3318⟩,⟨⟨Z349,Z4152,Z349,Z349⟩,(R u96 Z1225 96),(R Z2300 u61 61),Z3635⟩,⟨Z559,(R u96 Z1438 96),Z2525,Z3886⟩,⟨(R u94 Z707 94),(R u34 Z1801 34),(R u56 (R Z2884 u55 55) 56),Z3969⟩⟩,⟨⟨⟨Z194,Z4085,Z194,Z194⟩,(R u82 Z1010 82),Z2064,Z3372⟩,⟨(R Z404 u80 80),Z1282,Z2342,Z3733⟩,⟨(R Z615 u108 108),(R u96 (R u94 Z1528 94) 96),(R (R Z2615 u55 55) u59 59),(R Z3913 u53 53)⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),Z1867,(R (R Z2964 u123 123) u125 125),Z3990⟩⟩,⟨⟨⟨Z244,Z4105,Z244,Z244⟩,Z1074,(R u34 Z2122 34),Z3488⟩,⟨(R u65 Z450 65),(R u94 (R u82 Z1331 82) 94),Z2369,Z3791⟩,⟨Z638,(R u34 (R u1 Z1668 1) 34),(R u56 Z2664 56),Z3932⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1911 34),Z3013,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4036,(R u1 Z91 1),(R u1 Z91 1)⟩,Z926,(R u119 Z1987 119),(R u94 Z3222 94)⟩,⟨⟨Z328,Z4138,Z328,Z328⟩,(R Z1176 u95 95),Z2236,Z3578⟩,⟨Z544,Z1404,Z2453,Z3866⟩,⟨Z667,Z1756,(R u127 (R u119 Z2846 119) 127),Z3955⟩⟩,⟨⟨⟨Z146,Z4056,Z146,Z146⟩,(R u18 Z971 18),(R u56 Z2031 56),Z3324⟩,⟨⟨Z353,Z4157,Z353,Z353⟩,Z1247,(R (R Z2323 u111 111) u125 125),Z3651⟩,⟨Z573,Z1447,(R u34 (R u18 Z2551 18) 34),Z3898⟩,⟨Z724,(R u34 Z1813 34),(R (R Z2934 u59 59) u61 61),Z3974⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4090,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1037,(R Z2088 u43 43),Z3412⟩,⟨(R u1 Z411 1),Z1288,Z2349,Z3756⟩,⟨Z619,(R u94 Z1535 94),(R u119 Z2621 119),Z3918⟩,⟨Z781,Z1882,Z2969,Z3997⟩⟩,⟨⟨⟨Z276,(R Z4109 u53 53),Z276,Z276⟩,(R u18 Z1089 18),(R u34 Z2135 34),Z3496⟩,⟨(R Z484 u2 2),(R (R Z1363 u31 31) u59 59),Z2375,Z3826⟩,⟨Z647,(R u98 (R u65 Z1694 65) 98),Z2683,Z3937⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1922 34),Z3086,Z4016⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4022,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z903 82),(R u98 Z1943 98),(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨⟨Z307,Z4125,Z307,Z307⟩,(R u94 (R u82 Z1120 82) 94),(R u98 Z2160 98),Z3536⟩,⟨Z512,Z1375,Z2380,Z3832⟩,⟨Z653,(R u98 Z1731 98),(R u119 Z2739 119),Z3942⟩⟩,⟨⟨⟨Z113,Z4042,Z113,Z113⟩,Z940,(R u119 Z2003 119),(R u63 Z3265 63)⟩,⟨⟨Z335,(R Z4143 u53 53),Z335,Z335⟩,(R u56 Z1189 56),Z2243,Z3594⟩,⟨Z550,(R u96 Z1425 96),(R (R (R Z2482 u108 108) u111 111) u128 128),Z3879⟩,⟨Z678,(R u107 Z1780 107),(R (R u119 Z2855 119) u120 120),Z3961⟩⟩,⟨⟨⟨Z175,Z4062,Z175,Z175⟩,(R u82 Z997 82),Z2046,Z3333⟩,⟨⟨Z389,Z4166,Z389,Z389⟩,Z1262,Z2329,Z3683⟩,⟨Z590,(R (R Z1473 u31 31) u61 61),(R u98 (R u82 Z2583 82) 98),Z3904⟩,⟨(R Z748 u31 31),(R u98 Z1829 98),Z2948,Z3980⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4097,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1059,(R u107 Z2102 107),Z3456⟩,⟨(R u65 Z434 65),(R u82 Z1316 82),Z2361,Z3764⟩,⟨Z628,(R u96 (R u94 Z1542 94) 96),(R u119 Z2632 119),Z3923⟩,⟨Z790,Z1898,Z2992,Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4027,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z910 82),Z1958,(R (R Z3123 u108 108) u128 128)⟩,⟨⟨Z314,Z4130,Z314,Z314⟩,(R (R Z1151 u31 31) u55 55),(R (R (R (R u107 Z2217 107) u108 108) u111 111) u123 123),Z3543⟩,⟨Z518,(R (R Z1392 u95 95) u123 123),(R u63 Z2392 63),Z3848⟩,⟨Z658,(R u98 Z1737 98),(R u56 Z2768 56),Z3947⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4047,(R u65 Z125 65),(R u65 Z125 65)⟩,Z952,(R u56 Z2014 56),(R u63 Z3270 63)⟩,⟨⟨Z344,Z4149,Z344,Z344⟩,(R u96 Z1213 96),Z2285,Z3620⟩,⟨(R u107 Z556 107),(R u96 Z1433 96),Z2488,Z3883⟩,⟨(R u94 Z703 94),(R u107 Z1792 107),(R u56 (R Z2880 u55 55) 56),Z3965⟩⟩,⟨⟨⟨Z187,Z4080,Z187,Z187⟩,(R u82 Z1007 82),(R Z2061 u120 120),Z3341⟩,⟨(R Z401 u80 80),Z1274,Z2333,Z3697⟩,⟨(R Z612 u80 80),Z1490,Z2597,Z3909⟩,⟨(R (R Z772 u80 80) u111 111),(R Z1850 u108 108),(R (R Z2961 u123 123) u125 125),Z3984⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4101,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1070,Z2115,Z3464⟩,⟨(R u65 Z446 65),(R u94 (R u82 Z1325 82) 94),Z2365,Z3784⟩,⟨Z633,(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),Z2647,Z3928⟩,⟨(R u18 (R u1 Z833 1) 18),Z1905,Z3003,(R Z4007 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4032,(R u65 Z32 65),(R u65 Z32 65)⟩,Z917,(R Z1982 u55 55),(R (R Z3199 u30 30) u61 61)⟩,⟨⟨Z318,Z4134,Z318,Z318⟩,(R u119 Z1159 119),(R (R (R (R u107 Z2221 107) u108 108) u111 111) u123 123),Z3574⟩,⟨Z539,Z1398,Z2435,Z3860⟩,⟨Z664,(R u98 (R Z1745 u66 66) 98),(R Z2802 u120 120),Z3952⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4052,(R u65 Z129 65),(R u65 Z129 65)⟩,Z966,(R u56 Z2021 56),Z3319⟩,⟨⟨Z350,(R Z4153 u53 53),Z350,Z350⟩,(R Z1231 u120 120),(R Z2302 u61 61),Z3639⟩,⟨Z565,(R u96 Z1439 96),Z2537,Z3895⟩,⟨(R u94 Z714 94),(R u34 Z1810 34),Z2912,Z3971⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4086,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z1011 82),Z2070,Z3395⟩,⟨(R Z405 u80 80),Z1283,Z2343,Z3735⟩,⟨(R (R Z616 u80 80) u108 108),(R u96 (R u94 Z1529 94) 96),(R (R Z2616 u55 55) u59 59),Z3915⟩,⟨(R (R Z776 u95 95) u111 111),(R Z1875 u53 53),Z2965,Z3992⟩⟩,⟨⟨⟨Z247,Z4106,Z247,Z247⟩,Z1076,(R u34 Z2125 34),Z3491⟩,⟨(R u65 Z452 65),(R u94 (R u82 Z1332 82) 94),Z2370,Z3810⟩,⟨Z643,(R u34 (R u1 Z1669 1) 34),(R u56 Z2665 56),Z3933⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1916 34),Z3016,Z4013⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4037,(R u1 Z99 1),(R u1 Z99 1)⟩,Z934,(R u119 Z1990 119),(R u94 Z3223 94)⟩,⟨⟨Z330,Z4139,Z330,Z330⟩,Z1182,Z2239,Z3579⟩,⟨(R u107 Z545 107),Z1414,Z2456,Z3868⟩,⟨Z668,Z1765,(R u127 (R u119 Z2847 119) 127),(R Z3956 u53 53)⟩⟩,⟨⟨⟨Z161,Z4057,Z161,Z161⟩,(R u18 Z972 18),Z2039,Z3325⟩,⟨⟨Z377,(R Z4159 u53 53),Z377,Z377⟩,Z1248,(R Z2324 u111 111),Z3661⟩,⟨Z574,Z1464,(R u34 (R u18 Z2557 18) 34),Z3899⟩,⟨Z725,(R u34 Z1814 34),(R (R Z2935 u59 59) u61 61),Z3975⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4091,(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z1048 u53 53),(R u107 Z2091 107),Z3432⟩,⟨(R u1 Z420 1),(R u18 Z1290 18),Z2356,Z3758⟩,⟨Z620,(R u96 (R u94 Z1538 94) 96),Z2623,Z3919⟩,⟨Z782,Z1886,Z2977,Z3998⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4111,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1103 82),(R u34 Z2137 34),Z3498⟩,⟨Z497,(R (R Z1364 u31 31) u59 59),Z2376,Z3828⟩,⟨Z648,(R u98 (R u65 Z1695 65) 98),Z2693,Z3938⟩,⟨(R u18 Z885 18),(R u98 Z1932 98),(R Z3092 u59 59),Z4017⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4024,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z906 82),(R u98 Z1944 98),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z308,Z4126,Z308,Z308⟩,Z1129,(R u98 Z2161 98),Z3539⟩,⟨Z513,Z1381,Z2381,Z3833⟩,⟨Z654,(R u98 Z1732 98),(R Z2751 u125 125),Z3943⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4043,(R u65 Z115 65),(R u65 Z115 65)⟩,Z941,(R Z2006 u111 111),(R u63 (R u56 Z3266 56) 63)⟩,⟨⟨Z340,(R Z4144 u53 53),Z340,Z340⟩,(R u56 Z1192 56),(R Z2247 u43 43),Z3595⟩,⟨(R u107 Z551 107),(R u96 Z1426 96),(R (R (R (R Z2484 u80 80) u108 108) u111 111) u128 128),Z3880⟩,⟨Z680,(R u107 Z1781 107),(R u56 Z2876 56),Z3962⟩⟩,⟨⟨⟨Z184,Z4063,Z184,Z184⟩,(R u82 Z998 82),Z2052,Z3335⟩,⟨⟨Z395,Z4167,Z395,Z395⟩,Z1265,Z2330,Z3684⟩,⟨Z593,(R u94 Z1478 94),(R u98 (R u82 Z2586 82) 98),Z3905⟩,⟨(R Z749 u31 31),(R u98 Z1837 98),Z2958,Z3981⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4098,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1063,(R u107 Z2103 107),Z3460⟩,⟨(R u65 Z437 65),(R u94 (R u82 Z1319 82) 94),Z2362,Z3765⟩,⟨Z630,(R u94 Z1546 94),(R u119 Z2633 119),Z3924⟩,⟨Z792,Z1900,Z2994,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4028,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z912 82),Z1962,Z3177⟩,⟨⟨Z315,Z4131,Z315,Z315⟩,(R (R Z1153 u31 31) u55 55),(R (R (R u107 Z2218 107) u108 108) u111 111),Z3559⟩,⟨Z520,(R (R Z1393 u95 95) u123 123),(R u63 Z2396 63),Z3849⟩,⟨Z659,(R u98 Z1739 98),(R Z2778 u53 53),Z3948⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4048,(R u65 Z126 65),(R u65 Z126 65)⟩,Z960,Z2016,(R u63 (R u56 Z3272 56) 63)⟩,⟨⟨Z346,Z4150,Z346,Z346⟩,(R u96 Z1216 96),(R Z2297 u61 61),Z3632⟩,⟨(R u107 Z557 107),Z1436,(R Z2511 u53 53),Z3884⟩,⟨Z704,Z1795,(R u56 (R Z2881 u55 55) 56),Z3967⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4083,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1008 82),(R Z2062 u120 120),Z3347⟩,⟨Z402,Z1277,Z2339,Z3706⟩,⟨(R (R Z613 u80 80) u108 108),(R (R Z1499 u95 95) u125 125),Z2604,Z3911⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),Z1852,(R Z2962 u123 123),Z3985⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4102,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1071,Z2117,Z3465⟩,⟨(R u65 Z447 65),(R u82 Z1328 82),Z2367,Z3787⟩,⟨Z634,(R u34 (R u1 Z1663 1) 34),(R u56 Z2652 56),Z3930⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1906 34),Z3004,(R Z4008 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4033,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z922,(R Z1983 u55 55),(R (R Z3200 u30 30) u61 61)⟩,⟨⟨Z319,Z4135,Z319,Z319⟩,(R u119 Z1162 119),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3575⟩,⟨(R u107 Z542 107),Z1402,Z2446,Z3861⟩,⟨Z665,Z1746,(R Z2805 u120 120),Z3953⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4053,(R u65 Z130 65),(R u65 Z130 65)⟩,Z967,(R u56 Z2025 56),Z3320⟩,⟨⟨Z351,Z4155,Z351,Z351⟩,Z1235,Z2309,Z3641⟩,⟨Z571,Z1440,Z2538,Z3896⟩,⟨(R u94 Z716 94),(R u34 Z1811 34),Z2922,Z3972⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4088,(R u1 Z199 1),(R u1 Z199 1)⟩,Z1023,Z2083,Z3397⟩,⟨Z406,Z1285,Z2344,Z3739⟩,⟨(R (R Z617 u80 80) u108 108),(R u96 (R u94 Z1530 94) 96),(R (R Z2619 u55 55) u59 59),Z3916⟩,⟨Z778,(R Z1877 u53 53),Z2966,Z3993⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4107,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u18 Z1077 18),(R u34 Z2128 34),Z3493⟩,⟨Z455,Z1341,Z2371,Z3813⟩,⟨Z645,(R u98 (R u65 Z1689 65) 98),Z2681,Z3934⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1917 34),Z3017,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4038,(R u1 Z100 1),(R u1 Z100 1)⟩,Z935,(R u119 Z1994 119),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z331,Z4140,Z331,Z331⟩,Z1185,Z2240,Z3589⟩,⟨Z546,(R u96 Z1421 96),Z2458,Z3873⟩,⟨Z669,(R Z1768 u43 43),(R u127 (R u119 Z2849 119) 127),Z3958⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4058,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u18 Z973 18),Z2041,Z3327⟩,⟨⟨Z378,(R Z4160 u53 53),Z378,Z378⟩,Z1251,(R (R Z2325 u111 111) u125 125),Z3665⟩,⟨Z575,(R (R (R Z1469 u30 30) u31 31) u61 61),(R u34 (R u18 Z2560 18) 34),Z3900⟩,⟨Z735,(R u34 Z1815 34),(R (R Z2938 u59 59) u61 61),(R Z3976 u53 53)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4092,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1051,(R u107 Z2093 107),Z3434⟩,⟨(R u1 Z421 1),(R u18 Z1297 18),Z2357,Z3760⟩,⟨Z621,(R u96 (R u94 Z1539 94) 96),(R u119 Z2626 119),Z3920⟩,⟨Z784,Z1887,Z2978,Z3999⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4112,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u94 (R u82 Z1107 82) 94),(R u98 Z2148 98),Z3500⟩,⟨Z498,(R (R Z1366 u31 31) u59 59),Z2377,Z3829⟩,⟨Z650,(R u34 Z1719 34),(R Z2695 u120 120),Z3939⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1936 98),(R Z3093 u59 59),Z4018⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
